(*
 * Copyright 2026 Google LLC
 *
 * Licensed under the Apache License, Version 2.0 (the "License");
 * you may not use this file except in compliance with the License.
 * You may obtain a copy of the License at
 *
 *     https://www.apache.org/licenses/LICENSE-2.0
 *
 * Unless required by applicable law or agreed to in writing, software
 * distributed under the License is distributed on an "AS IS" BASIS,
 * WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
 * See the License for the specific language governing permissions and
 * limitations under the License.
 *)

From Stdlib Require Import List Bool Lia.
Import ListNotations.
From AbstractUserSpec Require Import Caps Machine ThreadInvariant.
Set Primitive Projections.

(* Thread isolation: a step of one thread leaves every other thread's
   state (its registers, its stack and its trusted stack), and so its
   view, unchanged. An external event, which is a step of a device or of
   spill memory (StepExternal in Machine.v), leaves every thread's state
   and view unchanged.

   The theorem is thread_step_isolation, at the end of this file.
   Everything before it is lemmas for its proof. *)

Section ThreadIsolation.
  Context `{layout : Layout}.

  (* What the theorem is stated about, and what it assumes besides the
     invariant:
     - owns: which memory belongs to which thread (see ThreadInvariant.v).
     - layoutOk: the assumptions about the parameters (LayoutOk in
       ThreadInvariant.v).
     - execValid: the assumption about instructions (ExecValid in
       Machine.v).
     - sysValid: the assumption about system transitions (SysValid in
       Machine.v).
     - deviceValid: the assumption about devices (DeviceValid in
       Machine.v). *)
  Variable owns : list ThreadOwns.
  Hypothesis layoutOk : LayoutOk owns.
  Hypothesis execValid : ExecValid.
  (* What is assumed of every system transition (Machine.v) *)
  Hypothesis sysValid : SysValid.
  (* What is assumed of every device (Machine.v) *)
  Hypothesis deviceValid : DeviceValid.

  (* ---------------------------------------------------------------- *)
  (* Lists                                                             *)
  (* ---------------------------------------------------------------- *)

  Lemma Forall2_In_r [A B] (P : A -> B -> Prop) l1 l2 b :
    Forall2 P l1 l2 -> In b l2 -> exists a, In a l1 /\ P a b.
  Proof.
    intros hf. induction hf as [| x y l1 l2 hxy hf IH]; intros hin.
    - destruct hin.
    - destruct hin as [<- | hin].
      + exists x. split; [left; reflexivity | exact hxy].
      + destruct (IH hin) as (a & ha & hp). exists a. split; [right; exact ha | exact hp].
  Qed.

  Lemma Forall2_impl_In [A B] (P Q : A -> B -> Prop) l1 l2 :
    Forall2 P l1 l2 -> (forall a b, In a l1 -> P a b -> Q a b) -> Forall2 Q l1 l2.
  Proof.
    intros hf. induction hf as [| x y l1 l2 hxy hf IH]; intros hq; constructor.
    - apply hq; [left; reflexivity | exact hxy].
    - apply IH. intros a b ha. apply hq. right. exact ha.
  Qed.

  (* Splitting owns the way the threads are split *)
  Lemma Forall2_split [A B] (P : A -> B -> Prop) l pre t post :
    Forall2 P l (pre ++ t :: post) ->
    exists opre o opost,
      l = opre ++ o :: opost /\ Forall2 P opre pre /\ P o t /\ Forall2 P opost post.
  Proof.
    intros hf. apply Forall2_app_inv_r in hf. destruct hf as (opre & l2 & hpre & h2 & ->).
    inversion h2 as [| o ? opost ? hot hpost]; subst.
    exists opre, o, opost. auto.
  Qed.

  Lemma this_In [A] (l pre : list A) o post : l = pre ++ o :: post -> In o l.
  Proof. intros ->. apply in_elt. Qed.

  Lemma others_In [A] (l pre : list A) o post x :
    l = pre ++ o :: post -> In x (pre ++ post) -> In x l.
  Proof.
    intros -> h. apply in_or_app. apply in_app_or in h.
    destruct h as [h | h]; [left | right; right]; exact h.
  Qed.

  (* ---------------------------------------------------------------- *)
  (* Regions                                                           *)
  (* ---------------------------------------------------------------- *)

  Lemma SameBytesTags_trans r m1 m2 m3 : SameBytesTags r r m1 m2 -> SameBytesTags r r m2 m3 -> SameBytesTags r r m1 m3.
  Proof.
    intros [hb1 ht1] [hb2 ht2]. split.
    - intros a ha. rewrite (hb1 a ha). exact (hb2 a ha).
    - intros ca hca. rewrite (ht1 ca hca). exact (ht2 ca hca).
  Qed.

  Lemma SameBytesTags_sub rb rt rb' rt' m m' :
    SubsetB rb' rb -> SubsetB rt' rt ->
    SameBytesTags rb rt m m' -> SameBytesTags rb' rt' m m'.
  Proof.
    intros hb ht [h1 h2]. split.
    - intros a ha. exact (h1 a (hb a ha)).
    - intros ca (b & hin & hrb). apply h2. exists b. split; [exact hin | exact (ht b hrb)].
  Qed.

  Lemma same_cell ca a b :
    In a (capAddrBytes ca) -> In b (capAddrBytes ca) -> toCapAddr a = toCapAddr b.
  Proof.
    intros ha hb. apply capAddrBytes_spec in ha. apply capAddrBytes_spec in hb. congruence.
  Qed.

  Lemma SameOutside_SameOn r r2 m m' :
    SameOutside m m' r -> WholeCells r2 -> (forall a, r2 a = true -> r a = false) ->
    SameBytesTags r2 r2 m m'.
  Proof.
    intros [hb ht] hal hdis. split.
    - intros a ha. exact (hb a (hdis a ha)).
    - intros ca (b & hb' & hrb). apply ht. intros a ha. apply hdis.
      rewrite (hal a b (same_cell ca a b ha hb')). exact hrb.
  Qed.

  Lemma SameOutside_weaken r r' m m' :
    SameOutside m m' r -> (forall a, r a = true -> r' a = true) -> SameOutside m m' r'.
  Proof.
    intros [hb ht] hsub.
    assert (hneg : forall a, r' a = false -> r a = false).
    { intros a ha. destruct (r a) eqn:e; [|reflexivity]. rewrite (hsub a e) in ha. discriminate. }
    split.
    - intros a ha. exact (hb a (hneg a ha)).
    - intros ca hca. apply ht. intros a ha. exact (hneg a (hca a ha)).
  Qed.

  Lemma stackExtendRegionSp_region x a : stackExtendRegionSp x a = true -> region x a = true.
  Proof.
    destruct x as [[cu i | k cu i] | b]; cbn; try discriminate.
    unfold stackExtendRegion. intros h. apply andb_true_iff in h. apply h.
  Qed.

  Lemma WholeCells_threadMemOf o : OwnsOk owns -> In o owns -> WholeCells (threadMemOf o).
  Proof.
    intros [hown _] hin a b hab. destruct (hown o hin) as (hs & hp & _).
    unfold threadMemOf. rewrite (hs a b hab), (hp a b hab). reflexivity.
  Qed.

  Lemma trustedStack_not_stack o a :
    OwnsOk owns -> In o owns -> trustedStackOf o a = true ->
    stackOf o a = false /\ ~ SharedAddr owns a.
  Proof.
    intros [hown _] hin hp. destruct (hown o hin) as (_ & _ & hdis). split.
    - destruct (stackOf o a) eqn:e; [|reflexivity]. destruct (hdis a e hp).
    - intros [_ hsh]. specialize (hsh o hin). unfold threadMemOf in hsh. rewrite hp, orb_true_r in hsh.
      discriminate.
  Qed.

  Lemma other_not_stack pre o post ok a :
    OwnsOk owns -> owns = pre ++ o :: post -> In ok (pre ++ post) ->
    threadMemOf ok a = true -> stackOf o a = false /\ ~ SharedAddr owns a.
  Proof.
    intros [_ hdis] hsplit hk ha. split.
    - destruct (threadMemOf o a) eqn:e.
      + destruct (hdis pre o post hsplit ok hk a e ha).
      + unfold threadMemOf in e. apply orb_false_iff in e. apply e.
    - intros [_ hsh]. rewrite (hsh ok (others_In _ _ _ _ _ hsplit hk)) in ha. discriminate.
  Qed.

  Lemma trustedStackRegion_owns o t m :
    ThreadOk owns o t m -> trustedStackRegion t = trustedStackOf o.
  Proof. intros (htsp & _). unfold trustedStackRegion, trustedStackOf. rewrite htsp. reflexivity. Qed.

  (* ---------------------------------------------------------------- *)
  (* An instruction                                                    *)
  (* ---------------------------------------------------------------- *)

  (* An instruction changes nothing in a region made of whole cells, no
     address of which the thread can reach with Store *)
  Lemma exec_same_on_unreachable r g m t g1 m1 t1 out :
    (pcInSysCode (viewThread m t).(pcc) = false ->
     pcHasSystem (viewThread m t).(pcc) = false) ->
    exec g m t = (g1, m1, t1, out) -> WholeCells r ->
    (forall a, r a = true -> ReachableAddr m (heldAllRegs (viewThread m t)) a Perm.Store -> False) ->
    SameBytesTags r r m m1.
  Proof.
    intros hnosys hex hal noReach.
    destruct (execValid _ _ _ _ _ _ _ hnosys hex) as (_ & _ & (hcap & hdata & htag) & _).
    split.
    - intros a ha. destruct (hdata a) as [e | e]; [exact e | exfalso; eauto].
    - intros ca (b & hb & hrb). destruct (readTag m1 ca) eqn:e1.
      + assert (hrd : readCap m1 ca = Some (decode (readCapBytes m1 ca)))
          by (unfold readCap; rewrite e1; reflexivity).
        destruct (hcap ca _ hrd) as [[ht _] | (_ & cu & i & hri & hst)].
        * rewrite ht. exact e1.
        * exfalso. destruct hst as (hs & _ & hcov & _).
          apply (noReach b hrb). exists cu, i. auto.
      + destruct (readTag m ca) eqn:e0; [|reflexivity].
        destruct (htag ca e0) as [e | (a & ha & hra)]; [congruence |].
        exfalso. apply (noReach a); [|exact hra].
        rewrite (hal a b (same_cell ca a b ha hb)). exact hrb.
  Qed.

  (* An instruction changes nothing in a region that lies outside the
     thread's stack and belongs to some thread *)
  Lemma exec_same_on o r g m t g1 m1 t1 out :
    In o owns -> MemOk owns m -> ThreadOk owns o t m -> exec g m t = (g1, m1, t1, out) ->
    WholeCells r -> (forall a, r a = true -> stackOf o a = false /\ ~ SharedAddr owns a) ->
    SameBytesTags r r m m1.
  Proof.
    intros hin hmem (_ & hheld & _) hex hal hr.
    destruct (pcInSysCode (viewThread m t).(pcc)) eqn:epc.
    - (* the thread had entered the system: memory is unchanged *)
      destruct (execValid _ _ _ _ _ _ _ (PcOk_noSystem owns _ _ (proj2 hheld)) hex)
        as (_ & _ & _ & _ & _ & _ & _ & hsys & _).
      destruct (hsys epc) as (-> & _). split; intros; reflexivity.
    - apply (exec_same_on_unreachable r g m t g1 m1 t1 _
               (PcOk_noSystem owns _ _ (proj2 hheld)) hex hal).
      intros a ha hra. destruct (hr a ha) as [hns hnsh].
      destruct (ReachableAddr_ok owns o m _ a _ (capsizePos _ layoutOk) hin hmem
                  (RegsOk_user owns _ _ hheld epc) hra)
        as [e | e]; [congruence | contradiction].
  Qed.

  (* After an instruction the thread's registers and program counter are
     still Ok, and its trusted stack is as it was *)
  Lemma exec_ThreadOk o g m t g1 m1 t1 out :
    OwnsOk owns -> In o owns -> MemOk owns m -> ThreadOk owns o t m ->
    exec g m t = (g1, m1, t1, out) -> ThreadOk owns o t1 m1.
  Proof.
    intros hown hin hmem hok hex.
    pose proof (exec_same_on o (trustedStackOf o) g m t g1 m1 t1 _ hin hmem hok hex) as hsame.
    destruct (execValid _ _ _ _ _ _ _ (PcOk_noSystem owns _ _ (proj2 (proj1 (proj2 hok)))) hex)
      as (hsr & _ & _ & hregs & hpc & _ & _ & hsys & hnf).
    destruct (pcInSysCode (viewThread m t).(pcc)) eqn:epc.
    - (* the thread had entered the system: nothing changed *)
      destruct (hsys eq_refl) as (-> & -> & _). exact hok.
    - assert (hdec : Fetchable (viewThread m t).(pcc) \/ ~ Fetchable (viewThread m t).(pcc)).
      { unfold Fetchable, hasPerm. destruct (viewThread m t).(pcc) as [[cu i | k cu i] | b].
        - destruct (i.(rights).(perms) Perm.Exec) eqn:hexec; destruct (i.(addrs) cu) eqn:haddr.
          + left. exists cu, i. auto.
          + right. intros (cu' & i' & heq & _ & h). inversion heq; subst. congruence.
          + right. intros (cu' & i' & heq & h & _). inversion heq; subst. congruence.
          + right. intros (cu' & i' & heq & h & _). inversion heq; subst. congruence.
        - right. intros (cu' & i' & heq & _). discriminate heq.
        - right. intros (cu' & i' & heq & _). discriminate heq. }
      destruct hdec as [hfetch | hnotfetch].
      + destruct hok as (htsp & hheld & hframes).
        pose proof (RegsOk_user owns _ _ hheld epc) as hall.
        split; [|split].
        * rewrite hsr. exact htsp.
        * split.
          -- intros c hc.
             exact (ReachableCap_ok owns o m _ (capsizePos _ layoutOk) hin hmem hall c (hregs c hc)).
          -- destruct (pcc (viewThread m1 t1)) as [c | b] eqn:e.
             ++ exact (ReachableExec_ok owns o m _ (capsizePos _ layoutOk) hin hmem hall c (hpc hfetch c eq_refl)).
             ++ apply PcOk_ValOk. intros c e'. discriminate e'.
        * rewrite (fun h => proj1 (tsLocal _ layoutOk t t1 m m1 hsr h)); [exact hframes |].
          unfold trustedStackRegion. rewrite htsp. apply hsame.
          -- destruct hown as [hown _]. apply (hown o hin).
          -- intros a ha. exact (trustedStack_not_stack o a hown hin ha).
      + (* program counter is not fetchable: nothing changed *)
        destruct (hnf hnotfetch) as (-> & -> & _). exact hok.
  Qed.

  (* ---------------------------------------------------------------- *)
  (* A system transition                                               *)
  (* ---------------------------------------------------------------- *)

  Lemma stack_cap_sub o t m cu i :
    ThreadOk owns o t m -> StackCap (viewThread m t).(regContext).(crossCompartmentSaves).(stackPtr) cu i ->
    SubsetB i.(addrs) (stackOf o).
  Proof.
    intros (_ & [hheld _] & _) (hsp & hsl & _).
    assert (hok : CapOk owns (stackOf o) (Unsealed cu i)).
    { apply hheld. unfold heldNonPccRegs, regList, savedList. rewrite hsp. left. reflexivity. }
    exact (okStoreLocal _ _ _ (proj1 (hok eq_refl)) hsl).
  Qed.

  Lemma sys_return_outside o t m trustedStackMem m' v' forced :
    ThreadOk owns o t m -> trustedStackMem = trustedStackOf o ->
    SysReturn trustedStackMem m (viewThread m t) m' v' forced ->
    SameOutside m m' (threadMemOf o).
  Proof.
    intros (_ & _ & hframes) -> (f & rest & hts & _ & _ & _ & _ & _ & _ & hso).
    rewrite hts in hframes. inversion hframes as [| ? ? (_ & _ & _ & hsub & _) _]; subst.
    apply (SameOutside_weaken _ _ _ _ hso). intros a ha. unfold threadMemOf.
    apply orb_true_iff in ha. destruct ha as [ha | ha].
    - rewrite ha. apply orb_true_r.
    - rewrite (hsub a (stackExtendRegionSp_region _ _ ha)). reflexivity.
  Qed.

  Lemma stackExtendRegion_sub o cu i a :
    SubsetB i.(addrs) (stackOf o) -> trustedStackOf o a || stackExtendRegion cu i a = true -> threadMemOf o a = true.
  Proof.
    intros hsub ha. unfold threadMemOf. apply orb_true_iff in ha. destruct ha as [ha | ha].
    - rewrite ha. apply orb_true_r.
    - unfold stackExtendRegion in ha. apply andb_true_iff in ha. rewrite (hsub a (proj1 ha)). reflexivity.
  Qed.

  Lemma trustedStack_sub o a : trustedStackOf o a = true -> threadMemOf o a = true.
  Proof. intros ha. unfold threadMemOf. rewrite ha. apply orb_true_r. Qed.

  (* If memory agrees on a thread's stack and trusted stack, it agrees on
     the trusted stack named by the thread's register *)
  Lemma SameBytesTags_trustedStackRegion o t m m' :
    viewVal t.(trustedStackCapReg) = inl o.(trustedStackCap) ->
    SameBytesTags (threadMemOf o) (threadMemOf o) m m' -> SameBytesTags (trustedStackRegion t) (trustedStackRegion t) m m'.
  Proof.
    intros htsp.
    assert (hs : SubsetB (trustedStackRegion t) (threadMemOf o)).
    { intros a ha. apply trustedStack_sub.
      unfold trustedStackRegion in ha. rewrite htsp in ha. exact ha. }
    exact (SameBytesTags_sub _ _ _ _ m m' hs hs).
  Qed.

  (* A system transition changes only the thread's own memory *)
  Lemma sys_same_outside o t m m' v' out :
    ThreadOk owns o t m ->
    SysStep (trustedStackRegion t) m (viewThread m t) m' v' out ->
    SameOutside m m' (threadMemOf o).
  Proof.
    intros hok hsys. rewrite (trustedStackRegion_owns o t m hok) in hsys.
    destruct hsys as (_ & _ & hsys).
    destruct out as [entryRef | | cause value | | n | | |]; cbn in hsys; try contradiction.
    - destruct hsys as [hcall | [(e & hfail) | hret]].
      + destruct hcall as (rcu & ri & comp & e & _ & _ & hcs & _ & _ & hso & _).
        destruct hcs as (cu & i & cu' & i' & hstk & _).
        pose proof (stack_cap_sub o t m cu i hok hstk) as hsub.
        destruct hstk as [hsp _]. rewrite hsp in hso. cbn in hso.
        apply (SameOutside_weaken _ _ _ _ hso). intros a. apply stackExtendRegion_sub. exact hsub.
      + destruct hfail as (_ & _ & _ & _ & _ & hso).
        apply (SameOutside_weaken _ _ _ _ hso). apply trustedStack_sub.
      + exact (sys_return_outside o t m _ m' v' true hok eq_refl hret).
    - destruct hsys as (f & rest & hts & hsys). destruct (handling f).
      + destruct hsys as [hinst | [_ hret]].
        * destruct hinst as (cu & i & ctx & _ & _ & _ & _ & hso).
          apply (SameOutside_weaken _ _ _ _ hso). apply trustedStack_sub.
        * exact (sys_return_outside o t m _ m' v' true hok eq_refl hret).
      + exact (sys_return_outside o t m _ m' v' false hok eq_refl hsys).
    - destruct hsys as [hful | [hless | hunw]].
      + destruct hful as (f & rest & h & cu & i & cu' & i' & ctx & _ & _ & _ & hstk & hrest).
        pose proof (stack_cap_sub o t m cu i hok hstk) as hsub.
        destruct hrest as (_ & _ & _ & _ & _ & _ & _ & _ & hso).
        apply (SameOutside_weaken _ _ _ _ hso). intros a. apply stackExtendRegion_sub. exact hsub.
      + destruct hless as (f & rest & h & _ & _ & _ & _ & _ & _ & _ & hso).
        apply (SameOutside_weaken _ _ _ _ hso). apply trustedStack_sub.
      + destruct hunw as (f & rest & _ & _ & hret).
        exact (sys_return_outside o t m _ m' v' true hok eq_refl hret).
    (* The helper functions *)
    - destruct hsys as ((_ & _ & _ & hso) & _).
      apply (SameOutside_weaken _ _ _ _ hso). apply trustedStack_sub.
    - destruct hsys as ((_ & _ & _ & hso) & _).
      apply (SameOutside_weaken _ _ _ _ hso). apply trustedStack_sub.
    - destruct hsys as ((_ & _ & _ & hso) & _).
      apply (SameOutside_weaken _ _ _ _ hso). apply trustedStack_sub.
    - destruct hsys as ((_ & _ & _ & hso) & _).
      apply (SameOutside_weaken _ _ _ _ hso). apply trustedStack_sub.
    - destruct hsys as ((_ & _ & _ & hso) & _).
      apply (SameOutside_weaken _ _ _ _ hso). apply trustedStack_sub.
  Qed.

  (* ---------------------------------------------------------------- *)
  (* Isolation                                                         *)
  (* ---------------------------------------------------------------- *)

  (* A step of thread o changes nothing in the memory of another thread ok *)
  Lemma thread_step_same_on pre o post ok g m t g' m' t' :
    OwnsOk owns -> MemOk owns m ->
    owns = pre ++ o :: post -> ThreadOk owns o t m ->
    In ok (pre ++ post) ->
    ThreadStep g m t g' m' t' ->
    SameBytesTags (threadMemOf ok) (threadMemOf ok) m m'.
  Proof.
    intros hown hmem hsplit hok hk hstep.
    pose proof (this_In _ _ _ _ hsplit) as hin.
    pose proof (others_In _ _ _ _ _ hsplit hk) as hink.
    assert (hother : forall a, threadMemOf ok a = true -> stackOf o a = false /\ ~ SharedAddr owns a).
    { intros a ha. exact (other_not_stack pre o post ok a hown hsplit hk ha). }
    destruct hstep as [g' m' t' out hex | g1 m1 t1 out g' m' t' hex hsysf].
    2: destruct (sysValid _ _ _ _ _ _ _ hsysf) as (hsr & hsys & hsysread).
    - exact (exec_same_on o _ g m t g' m' t' _ hin hmem hok hex (WholeCells_threadMemOf ok hown hink) hother).
    - apply SameBytesTags_trans with (m2 := m1).
      + exact (exec_same_on o _ g m t g1 m1 t1 _ hin hmem hok hex (WholeCells_threadMemOf ok hown hink) hother).
      + pose proof (exec_ThreadOk o g m t g1 m1 t1 _ hown hin hmem hok hex) as hok1.
        apply (SameOutside_SameOn (threadMemOf o)).
        * exact (sys_same_outside o t1 m1 m' _ out hok1 hsys).
        * exact (WholeCells_threadMemOf ok hown hink).
        * destruct hown as [_ hdis]. intros a ha.
          destruct (threadMemOf o a) eqn:e; [|reflexivity].
          destruct (hdis pre o post hsplit ok hk a e ha).
  Qed.

  (* A memory update made with the caps held changes nothing in a region
     that is not reachable with Store *)
  Lemma update_same_on_unreachable r m held m1 :
    ValidMemUpdate m held m1 -> WholeCells r ->
    (forall a, r a = true -> ReachableAddr m held a Perm.Store -> False) ->
    SameBytesTags r r m m1.
  Proof.
    intros (hcap & hdata & htag) hal noReach. split.
    - intros a ha. destruct (hdata a) as [e | e]; [exact e | exfalso; eauto].
    - intros ca (b & hb & hrb). destruct (readTag m1 ca) eqn:e1.
      + assert (hrd : readCap m1 ca = Some (decode (readCapBytes m1 ca)))
          by (unfold readCap; rewrite e1; reflexivity).
        destruct (hcap ca _ hrd) as [[ht _] | (_ & cu & i & hri & hst)].
        * rewrite ht. exact e1.
        * exfalso. destruct hst as (hs & _ & hcov & _).
          apply (noReach b hrb). exists cu, i. auto.
      + destruct (readTag m ca) eqn:e0; [|reflexivity].
        destruct (htag ca e0) as [e | (a & ha & hra)]; [congruence |].
        exfalso. apply (noReach a); [|exact hra].
        rewrite (hal a b (same_cell ca a b ha hb)). exact hrb.
  Qed.

  (* An external event changes no thread *)
  Lemma external_threads s s' : StepExternal s s' -> s'.(threads) = s.(threads).
  Proof. intros [[h _] | [h _]]; exact h. Qed.

  (* An external event changes nothing in a region that is outside spill
     memory and is either not shared or in the system's code *)
  Lemma external_same_region s s' r :
    MemOk owns s.(mem) -> StepExternal s s' -> WholeCells r ->
    (forall a, r a = true -> spillMem a = false) ->
    (forall a, r a = true -> SharedAddr owns a -> sysCode a = false -> False) ->
    SameBytesTags r r s.(mem) s'.(mem).
  Proof.
    intros hmem [(_ & d & e & hdev) | (_ & _ & hsp)] hal hns hr.
    2: exact (SameOutside_SameOn spillMem r _ _ hsp hal hns).
    destruct (deviceValid _ _ _ _ _ _ hdev) as ((m1 & hupd & (hown & _)) & _).
    apply (SameBytesTags_trans r _ m1).
    - apply (update_same_on_unreachable r _ _ _ hupd hal).
      intros a ha (cu & i & hreach & _ & hia).
      destruct (deviceReachable_addr owns d _ cu i a layoutOk hmem hreach hia) as [h1 h2].
      exact (hr a ha h1 h2).
    - apply (SameOutside_SameOn (deviceMem d) r m1 _ hown hal).
      intros a ha. destruct (deviceMem d a) eqn:ed; [| reflexivity].
      destruct (hr a ha (deviceShared _ layoutOk d a ed)).
      destruct (sysCode a) eqn:es; [destruct (sysCodeNotDevice _ layoutOk d a es ed) | reflexivity].
  Qed.

  (* A device forges no cap: a cap in memory after its step was there
     before, or the device could reach it from the caps already in its
     memory. *)
  Lemma device_caps d e g m g' m' ca c b :
    device d e g m = (g', m') -> readCap m' ca = Some c ->
    In b (capAddrBytes ca) ->
    SameCapAddr m m' ca \/
      (ReachableCap m (deviceHeld d m) c /\ (MemOk owns m -> SharedAddr owns b)).
  Proof.
    intros hstep hrd hb.
    destruct (deviceValid _ _ _ _ _ _ hstep) as ((m1 & (hcap & _) & (_ & hdev)) & _).
    assert (htr : forall x y z, SameCapAddr x y ca -> SameCapAddr y z ca -> SameCapAddr x z ca).
    { intros x y z [h1 h2] [h3 h4]. split; [congruence |].
      intros a ha. rewrite (h2 a ha). exact (h4 a ha). }
    destruct (hdev ca c hrd) as [hs1 | (hdc & hreach & _)].
    - assert (hrd1 : readCap m1 ca = Some c) by (rewrite (readCap_same _ _ _ hs1); exact hrd).
      destruct (hcap ca c hrd1) as [hsame | (hreach & cu & i & hri & (_ & _ & hcov & _))].
      + left. exact (htr _ _ _ hsame hs1).
      + right. split; [exact hreach |]. intros hmem.
        exact (proj1 (deviceReachable_addr owns d _ cu i b layoutOk hmem hri (hcov b hb))).
    - right. split; [exact hreach |]. intros _. exact (deviceShared _ layoutOk d b (hdc b hb)).
  Qed.

  (* What is reachable from some caps is reachable from more *)
  Lemma ReachableCap_more m (held held' : Cap -> Prop) c :
    (forall x, held x -> held' x) -> ReachableCap m held c -> ReachableCap m held' c.
  Proof.
    intros hsub h. induction h as [x hx | y _ ih z yz | x _ ihx y z hl | x _ ihx y _ ihy z hs
                                  | x _ ihx y _ ihy z hu | y _ ih z hk].
    - exact (Refl _ _ x (hsub x hx)).
    - exact (StepRestrict _ _ y ih z yz).
    - exact (StepLoadCap _ _ x ihx y z hl).
    - exact (StepSeal _ _ x ihx y ihy z hs).
    - exact (StepUnseal _ _ x ihx y ihy z hu).
    - exact (StepLink _ _ y ih z hk).
  Qed.

  (* Whatever a thread can reach after a step of a device, it could
     have reached before from what it holds together with the caps
     already in the device's memory. *)
  Theorem device_no_forging d e g m g' m' held0 :
    device d e g m = (g', m') ->
    forall c, ReachableCap m' held0 c ->
              ReachableCap m (fun x => held0 x \/ deviceHeld d m x) c.
  Proof.
    intros hext.
    set (R0 := fun x => held0 x \/ deviceHeld d m x).
    assert (hmono : forall x, ReachableCap m (deviceHeld d m) x -> ReachableCap m R0 x)
      by (intros x; apply ReachableCap_more; intros y hy; right; exact hy).
    intros c h. induction h as [x hx | y _ ih z yz | x _ ihx y z hl | x _ ihx y _ ihy z hs
                               | x _ ihx y _ ihy z hu | y _ ih z hk].
    - apply Refl. left. exact hx.
    - exact (StepRestrict _ _ y ih z yz).
    - destruct hl as (cx & a & ca & -> & hl & hlc & hcov & hrd & ->).
      destruct (cell_nonempty ca (capsizePos _ layoutOk)) as (b & hb).
      destruct (device_caps _ _ _ _ _ _ ca y b hext hrd hb) as [hsame | [hreach _]].
      + apply (StepLoadCap _ _ _ ihx y). exists cx, a, ca.
        rewrite (readCap_same _ _ _ hsame). auto 10.
      + apply (StepRestrict _ _ y (hmono y hreach)). apply attenuateCap_Restrict.
    - exact (StepSeal _ _ x ihx y ihy z hs).
    - exact (StepUnseal _ _ x ihx y ihy z hu).
    - exact (StepLink _ _ y ih z hk).
  Qed.

  (* A step of spill memory changes no cap in a cell that has an address
     outside spill memory *)
  Lemma spill_mem_cell s s' ca b :
    StepSpillMem s s' -> In b (capAddrBytes ca) -> spillMem b = false ->
    SameCapAddr s.(mem) s'.(mem) ca.
  Proof.
    intros (_ & _ & hbytes & htags) hb hsb.
    assert (hns : forall a, In a (capAddrBytes ca) -> spillMem a = false).
    { intros a ha. rewrite (spillWhole _ layoutOk a b (same_cell ca a b ha hb)). exact hsb. }
    split; [exact (htags ca hns) | intros a ha; exact (hbytes a (hns a ha))].
  Qed.

  (* Whatever a thread can reach after a step of spill memory, it could
     have reached before. The step may store any cap in spill memory, but
     the thread can reach no cap with an address there. *)
  Theorem spill_mem_no_forging s s' o held0 :
    MemOk owns s.(mem) -> In o owns -> StepSpillMem s s' ->
    (forall c, held0 c -> CapOk owns (stackOf o) c) ->
    forall c, ReachableCap s'.(mem) held0 c -> ReachableCap s.(mem) held0 c.
  Proof.
    intros hmem hin hcs hheld.
    pose proof (ReachableCap_ok owns o s.(mem) held0 (capsizePos _ layoutOk) hin hmem hheld) as hok.
    intros c h. induction h as [x hx | y _ ih z yz | x _ ihx y z hl | x _ ihx y _ ihy z hs
                               | x _ ihx y _ ihy z hu | y _ ih z hk].
    - exact (Refl _ _ x hx).
    - exact (StepRestrict _ _ y ih z yz).
    - destruct hl as (cx & a & ca & -> & hl & hlc & hcov & hrd & ->).
      destruct (cell_nonempty ca (capsizePos _ layoutOk)) as (b & hb).
      assert (hsb : spillMem b = false).
      { destruct (okAddrs _ _ _ (proj1 (hok _ ihx eq_refl)) b (hcov b hb)) as [hst | hsh]; [| exact (proj1 hsh)].
        destruct (spillMem b) eqn:es; [| reflexivity].
        destruct (spillNotStack _ layoutOk b o es hin hst). }
      apply (StepLoadCap _ _ _ ihx y). exists cx, a, ca.
      rewrite (readCap_same _ _ _ (spill_mem_cell s s' ca b hcs hb hsb)). auto 10.
    - exact (StepSeal _ _ x ihx y ihy z hs).
    - exact (StepUnseal _ _ x ihx y ihy z hu).
    - exact (StepLink _ _ y ih z hk).
  Qed.

  (* The two above as one theorem, for any external event: whatever a
     thread can reach after it, it could have reached before from what it
     holds together with the caps already in the memory of the devices. *)
  Theorem external_no_forging s s' o held0 :
    MemOk owns s.(mem) -> In o owns -> StepExternal s s' ->
    (forall c, held0 c -> CapOk owns (stackOf o) c) ->
    forall c, ReachableCap s'.(mem) held0 c ->
              ReachableCap s.(mem) (fun x => held0 x \/ exists d, deviceHeld d s.(mem) x) c.
  Proof.
    intros hmem hin [(_ & d & e & hstep) | hcs] hheld c hc.
    - refine (ReachableCap_more _ _ _ c _ (device_no_forging _ _ _ _ _ _ held0 hstep c hc)).
      intros x [hx | hx]; [left; exact hx | right; exists d; exact hx].
    - refine (ReachableCap_more _ _ _ c _ (spill_mem_no_forging s s' o held0 hmem hin hcs hheld c hc)).
      intros x hx. left. exact hx.
  Qed.

  (* An external event changes no thread's stack or trusted stack *)
  Lemma external_same_on s s' o :
    OwnsOk owns -> MemOk owns s.(mem) -> In o owns -> StepExternal s s' ->
    SameBytesTags (threadMemOf o) (threadMemOf o) s.(mem) s'.(mem).
  Proof.
    intros hown hmem hin hext.
    apply (external_same_region s s' (threadMemOf o) hmem hext (WholeCells_threadMemOf o hown hin)).
    - intros a ha. destruct (spillMem a) eqn:hs; [| reflexivity].
      unfold threadMemOf, trustedStackOf in ha.
      destruct (stackOf o a) eqn:est; [destruct (spillNotStack _ layoutOk a o hs hin est) |].
      rewrite hs, andb_false_r in ha. discriminate.
    - intros a ha hsh _. rewrite (proj2 hsh o hin) in ha. discriminate.
  Qed.

  (* What it is. Take a state s that satisfies the invariant, and one
     step from s to s'. A step is one of two things, and the statement
     has one alternative for each.

     First alternative: a thread stepped. (That is one thread executing
     one instruction, followed by the system transition if the
     instruction entered the system.) Then there is one thread that
     stepped, and the step changed nothing of any other thread. In the
     order of the statement:
     - owns = opre ++ o :: opost: o is the entry in owns of the thread
       that stepped.
     - length opre = length pre: o is at the same position in owns as
       the thread that stepped is in the list of threads.
     - s.(threads) = pre ++ t :: post: t is the thread that stepped, as
       it was before the step.
     - s'.(threads) = pre ++ t' :: post: after the step that thread is
       t', and the list of threads is otherwise the same. So every
       other thread's registers are unchanged.
     - For every other thread's entry oi in owns: the memory before and
       after the step agree on that thread's stack and trusted stack
       (SameBytesTags (threadMemOf oi) (threadMemOf oi)). So every other thread's
       memory is unchanged.
     - For every other thread ti: its view is the same before and after
       the step.

     Second alternative: an external event happened. A step of a device
     may have changed the device's own memory, and shared memory
     reachable from the caps stored there. A step of spill memory may
     have changed spill memory. No thread stepped, and the step changed
     nothing of any thread. In the order of the statement:
     - s'.(threads) = s.(threads): every thread's registers are
       unchanged.
     - For every thread's entry oi in owns: the memory before and after
       the step agree on that thread's stack and trusted stack.
     - For every thread ti: its view is the same before and after the
       step.

     What it is for. It is the isolation property itself: no step of a
     thread, and no external event, changes another thread's registers,
     stack, trusted stack or view.

     What it does not say:
     - Shared memory may change. Every thread can read and write it.
       Device memory is part of it.
     - Spill memory may change. It is in no thread's stack or trusted
       stack, and no thread has a cap with an address in it.
     - globalRegs may change. It too is shared.
     - It is about one step, and it assumes the invariant of the state
       before the step. thread_invariant_preserved (in
       ThreadInvariantPreserved.v) shows the invariant still holds
       after the step, so the two together give isolation at every step
       of a run that starts in a state satisfying the invariant.
     - It is about threads only. It says nothing about compartments
       within one thread. *)
  Theorem thread_step_isolation s s' :
    ThreadInvariant owns s -> Step s s' ->
    (exists opre o opost pre t t' post,
        owns = opre ++ o :: opost /\ length opre = length pre /\
          s.(threads) = pre ++ t :: post /\
          s'.(threads) = pre ++ t' :: post /\
          (forall oi, In oi (opre ++ opost) -> SameBytesTags (threadMemOf oi) (threadMemOf oi) s.(mem) s'.(mem)) /\
          (forall ti, In ti (pre ++ post) -> viewThread s'.(mem) ti = viewThread s.(mem) ti))
    \/
    (s'.(threads) = s.(threads) /\
       (forall oi, In oi owns -> SameBytesTags (threadMemOf oi) (threadMemOf oi) s.(mem) s'.(mem)) /\
       (forall ti, In ti s.(threads) -> viewThread s'.(mem) ti = viewThread s.(mem) ti)).
  Proof.
    intros (hown & hmem & hthreads) [(pre & t & t' & post & hs & hstep & hs') | hext].
    - left.
      rewrite hs in hthreads.
      destruct (Forall2_split _ _ _ _ _ hthreads) as (opre & o & opost & hsplit & hpre & hok & hpost).
      exists opre, o, opost, pre, t, t', post.
      assert (hsame : forall oi, In oi (opre ++ opost) -> SameBytesTags (threadMemOf oi) (threadMemOf oi) s.(mem) s'.(mem)).
      { intros oi hk.
        exact (thread_step_same_on opre o opost oi _ _ t _ _ t' hown hmem hsplit hok hk hstep). }
      split; [exact hsplit |]. split; [exact (Forall2_length hpre) |].
      split; [exact hs |]. split; [exact hs' |]. split; [exact hsame |].
      intros ti hti.
      assert (hex : exists oi, In oi (opre ++ opost) /\ ThreadOk owns oi ti s.(mem)).
      { apply in_app_or in hti. destruct hti as [hti | hti].
        - destruct (Forall2_In_r _ _ _ _ hpre hti) as (oi & hk & h).
          exists oi. split; [apply in_or_app; left; exact hk | exact h].
        - destruct (Forall2_In_r _ _ _ _ hpost hti) as (oi & hk & h).
          exists oi. split; [apply in_or_app; right; exact hk | exact h]. }
      destruct hex as (oi & hk & (htsp & _)).
      exact (viewLocal _ layoutOk ti _ _ (SameBytesTags_trustedStackRegion oi ti _ _ htsp (hsame oi hk))).
    - right.
      split; [exact (external_threads s s' hext) |]. split.
      + intros oi hin. exact (external_same_on s s' oi hown hmem hin hext).
      + intros ti hti.
        destruct (Forall2_In_r _ _ _ _ hthreads hti) as (oi & hin & (htsp & _)).
        exact (viewLocal _ layoutOk ti _ _
                 (SameBytesTags_trustedStackRegion oi ti _ _ htsp (external_same_on s s' oi hown hmem hin hext))).
  Qed.

  (* What it is. thread_step_isolation with a single conclusion, the first
     alternative, for a state that has at least one thread.

     Why s.(threads) <> [] is needed. The conclusion names the thread
     that stepped ("there exist pre, t, post with
     s.(threads) = pre ++ t :: post"), so it asserts that a thread
     exists. An external event does not need a thread to change the
     state. So with no threads the premise Step s s' can hold, while the
     conclusion, which names a thread, cannot. Requiring at least one
     thread rules that case out.

     How to read it for an external event. No thread stepped. The
     statement still holds by taking any thread as t, with t' = t:
     every other thread is unchanged. (In fact t is unchanged too;
     thread_step_isolation's second alternative says that.) *)
  Theorem thread_step_isolation_nonempty s s' :
    ThreadInvariant owns s -> Step s s' -> s.(threads) <> [] ->
    exists opre o opost pre t t' post,
      owns = opre ++ o :: opost /\ length opre = length pre /\
        s.(threads) = pre ++ t :: post /\
        s'.(threads) = pre ++ t' :: post /\
        (forall oi, In oi (opre ++ opost) -> SameBytesTags (threadMemOf oi) (threadMemOf oi) s.(mem) s'.(mem)) /\
        (forall ti, In ti (pre ++ post) -> viewThread s'.(mem) ti = viewThread s.(mem) ti).
  Proof.
    intros hinv hstep hne.
    destruct (thread_step_isolation s s' hinv hstep) as [h | (hthr & hmemsame & hviews)].
    - exact h.
    - destruct hinv as (_ & _ & hthreads).
      destruct (threads s) as [| t post] eqn:hs; [contradiction |].
      destruct (Forall2_split _ _ [] t post hthreads) as (opre & o & opost & howns & hpre & _ & _).
      inversion hpre; subst opre.
      exists [], o, opost, [], t, t, post. cbn.
      split; [exact howns |]. split; [reflexivity |]. split; [reflexivity |].
      split; [exact hthr |]. split.
      + intros oi hin. apply hmemsame. rewrite howns. right. exact hin.
      + intros ti hin. apply hviews. right. exact hin.
  Qed.
End ThreadIsolation.
