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

From Stdlib Require Import List Bool Lia PeanoNat.
Import ListNotations.
From AbstractUserSpec Require Import Caps Machine ThreadInvariant ThreadIsolation.
Set Primitive Projections.

(* Preservation: every step keeps the thread invariant.

   The theorem is thread_invariant_preserved, at the end of this file.
   Everything before it is lemmas for its proof. *)

Section ThreadInvariantPreserved.
  Context `{layout : Layout}.

  (* What the theorem is stated about, and what it assumes besides the
     invariant (the same as for thread_step_isolation):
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

  Local Abbreviation CapOk := (CapOk owns).
  Local Abbreviation ValOk := (ValOk owns).
  Local Abbreviation InfoOk := (InfoOk owns).
  Local Abbreviation FrameOk := (FrameOk owns).
  Local Abbreviation MemOk := (MemOk owns).
  Local Abbreviation ThreadOk := (ThreadOk owns).
  Local Abbreviation PcOk := (PcOk owns).
  Local Abbreviation RegsOk := (RegsOk owns).

  (* ---------------------------------------------------------------- *)
  (* Lists                                                             *)
  (* ---------------------------------------------------------------- *)

  Lemma Forall_firstn [A] (P : A -> Prop) n l : Forall P l -> Forall P (firstn n l).
  Proof.
    intros h. revert n. induction h as [| x l hx h IH]; intros [| n]; cbn; auto.
  Qed.

  Lemma existsb_false_In [A] (f : A -> bool) l a :
    existsb f l = false -> In a l -> f a = false.
  Proof.
    intros hex hin. destruct (f a) eqn:e; [|reflexivity].
    assert (existsb f l = true) by (apply existsb_exists; exists a; auto). congruence.
  Qed.

  (* ---------------------------------------------------------------- *)
  (* Values                                                            *)
  (* ---------------------------------------------------------------- *)

  Section Values.
    Variable S : Addr -> bool.

    Lemma ValOk_inr b : ValOk S (inr b).
    Proof. intros c e. discriminate e. Qed.

    Lemma ValOk_zero : ValOk S zeroVal.
    Proof. apply ValOk_inr. Qed.

    Lemma ValOk_inl c : CapOk S c -> ValOk S (inl c).
    Proof. intros h c' e. injection e as <-. exact h. Qed.

    Lemma Forall_zero n : Forall (ValOk S) (repeat zeroVal n).
    Proof.
      apply Forall_forall. intros x hx. apply repeat_spec in hx. subst. apply ValOk_zero.
    Qed.

    Lemma Forall_cleared l : Forall (ValOk S) (cleared l).
    Proof. apply Forall_zero. Qed.

    Lemma Forall_keepFirstZeroRest n l : Forall (ValOk S) l -> Forall (ValOk S) (keepFirstZeroRest n l).
    Proof.
      intros h. unfold keepFirstZeroRest. apply Forall_app. split.
      - apply Forall_firstn. exact h.
      - apply Forall_zero.
    Qed.

    Lemma Forall_withPrefix pre l :
      Forall (ValOk S) pre -> Forall (ValOk S) (withPrefix pre l).
    Proof.
      intros h. unfold withPrefix. apply Forall_app. split; [exact h | apply Forall_zero].
    Qed.

    Lemma Forall_ValOk_iff l :
      Forall (ValOk S) l <-> (forall c, In (inl c) l -> CapOk S c).
    Proof.
      split.
      - intros h c hin. exact (proj1 (Forall_forall _ _) h _ hin c eq_refl).
      - intros h. apply Forall_forall. intros x hx c ->. exact (h c hx).
    Qed.

    (* RegsOk, register group by register group *)
    Definition ViewOk (v : ThreadView) : Prop :=
      PcOk S v.(pcc) /\
        Forall (ValOk S) (savedList v.(regContext).(crossCompartmentSaves)) /\
        Forall (ValOk S) v.(regContext).(argsRets) /\
        Forall (ValOk S) v.(regContext).(scratch).

    Lemma RegsOk_iff v : RegsOk S v <-> ViewOk v.
    Proof.
      split.
      - intros [h hpc]. split; [exact hpc | split; [|split]].
        + apply Forall_ValOk_iff. intros c hc. apply h. unfold heldNonPccRegs, regList.
          apply in_or_app. left. exact hc.
        + apply Forall_ValOk_iff. intros c hc. apply h. unfold heldNonPccRegs, regList.
          apply in_or_app. right. apply in_or_app. left. exact hc.
        + apply Forall_ValOk_iff. intros c hc. apply h. unfold heldNonPccRegs, regList.
          apply in_or_app. right. apply in_or_app. right. exact hc.
      - intros (hpc & hsv & hargs & hscr). split; [| exact hpc]. intros c hc.
        unfold heldNonPccRegs, regList in hc. apply in_app_or in hc. destruct hc as [hc | hc].
        + exact (proj1 (Forall_ValOk_iff _) hsv c hc).
        + apply in_app_or in hc. destruct hc as [hc | hc].
          * exact (proj1 (Forall_ValOk_iff _) hargs c hc).
          * exact (proj1 (Forall_ValOk_iff _) hscr c hc).
    Qed.

    Lemma savedList_inv s :
      Forall (ValOk S) (savedList s) ->
      ValOk S s.(stackPtr) /\ ValOk S s.(globalsPtr) /\ ValOk S s.(retAddr) /\
        Forall (ValOk S) s.(calleeSaved).
    Proof.
      unfold savedList. intros h.
      inversion h as [| ? ? h1 h']; subst.
      inversion h' as [| ? ? h2 h'']; subst.
      inversion h'' as [| ? ? h3 h4]; subst. auto.
    Qed.

    Lemma savedList_intro s :
      ValOk S s.(stackPtr) -> ValOk S s.(globalsPtr) -> ValOk S s.(retAddr) ->
      Forall (ValOk S) s.(calleeSaved) -> Forall (ValOk S) (savedList s).
    Proof.
      intros. unfold savedList.
      constructor; [assumption | constructor; [assumption | constructor; assumption]].
    Qed.

    (* A cap restricted from an unsealed cap that satisfies CapOk S *)
    Lemma CapOk_le cu i cu' i' :
      CapInfo_le i' i -> CapOk S (Unsealed cu i) -> CapOk S (Unsealed cu' i').
    Proof.
      intros hle. apply CapOk_Restrict. exists cu', i'. split; [reflexivity | exact hle].
    Qed.

    (* The saved return address may be one of the system's own. Then the
       program counter is at an address in the system's code, which PcOk
       allows. *)
    Lemma ResumeAt_ok ret pc' : ValOk S ret -> ResumeAt ret pc' -> PcOk S pc'.
    Proof.
      unfold ResumeAt. intros hok h.
      destruct ret as [[cu i | [[|] | dk] cu i] | b]; subst pc';
        try (apply PcOk_ValOk; apply ValOk_zero).
      exact (PcOk_sentry owns S _ cu i (hok _ eq_refl)).
    Qed.

    Lemma EnterAt_ok c a pc' : CapOk S c -> EnterAt c a pc' -> PcOk S pc'.
    Proof.
      intros hok (cu & i & i' & -> & -> & hle & _). apply PcOk_ValOk. apply ValOk_inl.
      exact (CapOk_le cu i a i' hle hok).
    Qed.

    Lemma stack_cap_ok sp cu i : ValOk S sp -> StackCap sp cu i -> SubsetB i.(addrs) S.
    Proof.
      intros hok (hsp & hsl & _). exact (okStoreLocal _ _ _ (proj1 (hok _ hsp eq_refl)) hsl).
    Qed.

    Lemma CalleeStack_ok sp sp' :
      ValOk S sp -> CalleeStack sp sp' ->
      ValOk S sp' /\ SubsetB (region sp) S.
    Proof.
      intros hok (cu & i & cu' & i' & hstk & -> & hle & _).
      pose proof (stack_cap_ok sp cu i hok hstk) as hsub.
      destruct hstk as [hsp _]. split.
      - apply ValOk_inl. exact (CapOk_le cu i cu' i' hle (hok _ hsp)).
      - rewrite hsp. exact hsub.
    Qed.

    Lemma Forall_map_att i l :
      (forall x, In (inl x) l -> CapOk S x) -> Forall (ValOk S) (map (attVal i) l).
    Proof.
      intros h. apply Forall_forall. intros y hy.
      apply in_map_iff in hy. destruct hy as (x & <- & hx).
      destruct x as [c | b]; cbn.
      - apply ValOk_inl. apply CapOk_attenuateCap. exact (h c hx).
      - apply ValOk_inr.
    Qed.

    Lemma ValOk_le v1 v2 : ValLe v1 v2 -> ValOk S v2 -> ValOk S v1.
    Proof.
      destruct v2 as [c2 | b2]; destruct v1 as [c1 | b1]; cbn; intro hle.
      - intro hok. apply ValOk_inl. exact (CapOk_Restrict owns _ _ _ hle (hok _ eq_refl)).
      - intros _. apply ValOk_inr.
      - discriminate hle.
      - intros _. apply ValOk_inr.
    Qed.

    Lemma Forall_ValLe l1 l2 :
      Forall2 ValLe l1 l2 -> Forall (ValOk S) l2 -> Forall (ValOk S) l1.
    Proof.
      induction 1 as [| x1 x2 l1 l2 hle _ ih]; intro hok; [constructor |].
      inversion hok as [| ? ? hx hl]; subst.
      constructor; [exact (ValOk_le x1 x2 hle hx) | exact (ih hl)].
    Qed.

    Lemma SavedLe_savedList s1 s2 :
      SavedLe s1 s2 -> Forall2 ValLe (savedList s1) (savedList s2).
    Proof.
      intros (h1 & h2 & h3 & h4).
      constructor; [exact h1 | constructor; [exact h2 | constructor; [exact h3 | exact h4]]].
    Qed.
  End Values.

  Lemma FrameOk_mk S sv comp n b :
    (forall c, In (inl c) (savedList sv) -> CapOk S c) ->
    CapOk S comp.(code) -> CapOk S comp.(globals) ->
    SubsetB (region sv.(stackPtr)) S ->
    (exists cu i, StackCap sv.(stackPtr) cu i) ->
    FrameOk S {| saved := sv; callee := comp; faults := n; handling := b |}.
  Proof. intros h1 h2 h3 h4 h5. exact (conj h1 (conj h2 (conj h3 (conj h4 h5)))). Qed.

  Lemma IsRetToken_ok o x : In o owns -> IsRetToken x -> ValOk (stackOf o) x.
  Proof.
    intros hin (cu & i & -> & hcu & hsub & hnl & hns & hnu). apply ValOk_inl. intros _. split.
    - apply (InfoOk_noAddrs owns o i hin). constructor.
      + intros a ha. right. exact (sysCodeShared _ layoutOk a (hsub a ha)).
      + intros a _ e. discriminate e.
      + intros h. rewrite hnl in h. discriminate.
      + intros _ _ _ hs. exact (hns hs).
      + exact hnu.
    - split; [intros a _ _; exists RetSentry, cu, i; split; [reflexivity | exact hcu]
             | intros _; exists RetSentry, cu, i; split; [reflexivity | exact hcu]].
  Qed.

  (* Establishing a compartment leaves only Ok caps in the registers *)
  Lemma Enter_ViewOk o v v' comp a args' :
    In o owns -> Enter v v' comp a args' ->
    CapOk (stackOf o) comp.(code) -> CapOk (stackOf o) comp.(globals) ->
    Forall (ValOk (stackOf o)) args' ->
    ValOk (stackOf o) v'.(regContext).(crossCompartmentSaves).(stackPtr) ->
    ViewOk (stackOf o) v'.
  Proof.
    intros hin (hpc & hgp & hra & hpres & hargs & hscr) hcode hglob hargs' hsp.
    split; [|split; [|split]].
    - exact (EnterAt_ok _ _ _ _ hcode hpc).
    - apply savedList_intro.
      + exact hsp.
      + rewrite hgp. apply ValOk_inl. exact hglob.
      + exact (IsRetToken_ok o _ hin hra).
      + rewrite hpres. apply Forall_cleared.
    - rewrite hargs. exact hargs'.
    - rewrite hscr. apply Forall_cleared.
  Qed.

  (* ---------------------------------------------------------------- *)
  (* Memory                                                            *)
  (* ---------------------------------------------------------------- *)

  (* An entry of owns whose stack meets o's memory is o *)
  Lemma same_owner pre o post o' b :
    OwnsOk owns -> owns = pre ++ o :: post -> In o' owns ->
    threadMemOf o b = true -> stackOf o' b = true -> o' = o.
  Proof.
    intros [_ hdis] hsplit hin' hb hst.
    rewrite hsplit in hin'. apply in_app_or in hin'.
    assert (hoth : In o' (pre ++ post) -> o' = o).
    { intros h. exfalso. apply (hdis pre o post hsplit o' h b hb).
      unfold threadMemOf. rewrite hst. reflexivity. }
    destruct hin' as [h | [h | h]].
    - apply hoth. apply in_or_app. left. exact h.
    - symmetry. exact h.
    - apply hoth. apply in_or_app. right. exact h.
  Qed.

  (* An instruction keeps memory Ok *)
  Lemma exec_MemOk pre o post g m t g1 m1 t1 out :
    OwnsOk owns -> owns = pre ++ o :: post -> MemOk m -> ThreadOk o t m ->
    exec g m t = (g1, m1, t1, out) -> MemOk m1.
  Proof.
    intros hown hn hmem (_ & hregs & _) hex.
    pose proof (this_In _ _ _ _ hn) as hin.
    destruct (execValid _ _ _ _ _ _ _ (PcOk_noSystem owns _ _ (proj2 hregs)) hex)
      as (_ & _ & (hcap & _) & _ & _ & _ & _ & hsys & _).
    destruct (pcInSysCode (viewThread m t).(pcc)) eqn:epc.
    { (* the thread had entered the system: memory is unchanged *)
      destruct (hsys eq_refl) as (-> & _). exact hmem. }
    pose proof (RegsOk_user owns _ _ hregs epc) as hheld.
    intros ca d b hrd hb.
    destruct (hcap ca d hrd) as [hsame | (hreach & cu & i & hri & hs & hsc & hcov & l & hl1 & hl2)].
    - rewrite <- (readCap_same _ _ _ hsame) in hrd. exact (hmem ca d b hrd hb).
    - destruct (isHandle d) eqn:hh.
      { split; [intros _ _ h | intros ? _ _ h]; congruence. }
      pose proof (ReachableCap_ok owns o m _ (capsizePos _ layoutOk) hin hmem hheld d hreach hh)
        as [dOk dSys].
      pose proof (proj1 (ReachableCap_ok owns o m _ (capsizePos _ layoutOk) hin hmem hheld _ hri eq_refl))
        as iOk.
      pose proof (hcov b hb) as hib.
      assert (hl2' : canBeStored (rights (infoOf d)) l = true) by (destruct d; exact hl2).
      split.
      + intros hsh _.
        assert (notouch : forall a, addrs (infoOf d) a = true -> stackOf o a = true -> False).
        { intros a ha hS. pose proof (okLocal _ _ _ dOk a ha hS) as e.
          destruct l.
          - pose proof (okStoreLocal _ _ _ iOk hl1 b hib) as hSb.
            pose proof (proj2 hsh o hin) as hsh'. unfold threadMemOf in hsh'. rewrite hSb in hsh'. discriminate.
          - congruence. }
        intros _. split; [| exact dSys]. constructor.
        * intros a ha. destruct (okAddrs _ _ _ dOk a ha) as [e | e]; [exfalso; eauto | right; exact e].
        * intros a ha e. discriminate e.
        * intros h a ha. exfalso. exact (notouch a ha (okStoreLocal _ _ _ dOk h a ha)).
        * exact (okReadOnly _ _ _ dOk).
        * exact (okSystemKey _ _ _ dOk).
      + intros o' hin' hst. destruct (okAddrs _ _ _ iOk b hib) as [e | e].
        * assert (o' = o).
          { apply (same_owner pre o post o' b hown hn hin'); [|exact hst].
            unfold threadMemOf. rewrite e. reflexivity. }
          subst o'. exact (fun _ => conj dOk dSys).
        * exfalso. pose proof (proj2 e o' hin') as e'. unfold threadMemOf in e'. rewrite hst in e'. discriminate.
  Qed.

  (* A system transition keeps memory Ok *)
  Lemma sys_MemOk pre o post m t m' :
    OwnsOk owns -> owns = pre ++ o :: post -> MemOk m -> ThreadOk o t m ->
    SameOutside m m' (threadMemOf o) ->
    SysStores (trustedStackRegion t) m (viewThread m t) m' ->
    MemOk m'.
  Proof.
    intros hown hn hmem hok [hbytes htags] hstores ca d b hrd hb.
    pose proof (this_In _ _ _ _ hn) as hin.
    destruct (existsb (threadMemOf o) (capAddrBytes ca)) eqn:ex.
    - apply existsb_exists in ex. destruct ex as (a0 & ha0 & hown0).
      assert (hbo : threadMemOf o b = true).
      { rewrite (WholeCells_threadMemOf owns o hown hin b a0 (same_cell ca b a0 hb ha0)). exact hown0. }
      split.
      + intros [_ hsh] _. rewrite (hsh o hin) in hbo. discriminate.
      + intros o' hin' hst.
        assert (o' = o) by exact (same_owner pre o post o' b hown hn hin' hbo hst). subst o'.
        destruct (hstores ca d hrd) as [hsame | [(a & ha & hpa) | [hheld _]]].
        * rewrite <- (readCap_same _ _ _ hsame) in hrd.
          exact (proj2 (hmem ca d b hrd hb) o hin hst).
        * exfalso. rewrite (trustedStackRegion_owns owns o t m hok) in hpa.
          destruct hown as [hown1 _]. destruct (hown1 o hin) as (_ & hpal & hdis).
          rewrite (hpal a b (same_cell ca a b ha hb)) in hpa.
          exact (hdis b hst hpa).
        * destruct hok as (_ & [hheldOk _] & _). exact (hheldOk d hheld).
    - assert (hsame : SameCapAddr m m' ca).
      { split.
        - apply htags. intros a ha. exact (existsb_false_In _ _ a ex ha).
        - intros a ha. apply hbytes. exact (existsb_false_In _ _ a ex ha). }
      rewrite <- (readCap_same _ _ _ hsame) in hrd. exact (hmem ca d b hrd hb).
  Qed.

  (* ---------------------------------------------------------------- *)
  (* The stepping thread, across a system transition                   *)
  (* ---------------------------------------------------------------- *)

  Section SysView.
    Variable o : ThreadOwns.
    Hypothesis hin : In o owns.
    Variable trustedStackMem : Addr -> bool.
    Variable m : Memory.
    Variable v : ThreadView.
    Variable m' : Memory.
    Variable v' : ThreadView.
    Hypothesis hmem : MemOk m.
    Hypothesis hview : ViewOk (stackOf o) v.
    Hypothesis hframes : Forall (FrameOk (stackOf o)) v.(trustedStack).

    Let Good : Prop :=
      ViewOk (stackOf o) v' /\ Forall (FrameOk (stackOf o)) v'.(trustedStack).

    Lemma top_frame f rest :
      v.(trustedStack) = f :: rest ->
      FrameOk (stackOf o) f /\ Forall (FrameOk (stackOf o)) rest.
    Proof.
      intros hts. rewrite hts in hframes.
      inversion hframes as [| ? ? hf hrest]; subst. auto.
    Qed.

    Lemma frame_saved f :
      FrameOk (stackOf o) f -> Forall (ValOk (stackOf o)) (savedList f.(saved)).
    Proof. intros (hsaved & _). apply Forall_ValOk_iff. exact hsaved. Qed.

    Lemma sysReturn_ok forced : SysReturn trustedStackMem m v m' v' forced -> Good.
    Proof.
      intros (f & rest & hts & hts' & hcur & hres & hargs & hscr & _).
      destruct (top_frame f rest hts) as [hf hrest].
      pose proof (frame_saved f hf) as hsaved.
      destruct hview as (_ & _ & hvargs & _).
      split; [|rewrite hts'; exact hrest].
      split; [|split; [|split]].
      - apply (ResumeAt_ok _ _ _ (proj1 (proj2 (proj2 (savedList_inv _ _ hsaved)))) hres).
      - rewrite hcur. exact hsaved.
      - rewrite hargs. destruct forced.
        + apply Forall_withPrefix. constructor; [apply ValOk_inr | constructor].
        + apply Forall_keepFirstZeroRest. exact hvargs.
      - rewrite hscr. apply Forall_cleared.
    Qed.

    Lemma sysCall_ok entryRef :
      CapOk (stackOf o) entryRef -> SysCall trustedStackMem m v m' v' entryRef -> Good.
    Proof.
      intros href (rcu & ri & comp & e & -> & hre & hcs & _ & _ & _ & hent & hts').
      destruct hview as (hpc & hsv & hvargs & hscr).
      destruct (savedList_inv _ _ hsv) as (hsp & _).
      destruct (entryLocal _ layoutOk m _ comp e hre)
        as ((ca1 & hcov1 & hrd1) & (ca2 & hcov2 & hrd2)).
      specialize (href systemKeyNotExport).
      assert (hnosys_ref : forall a, ri.(addrs) a = true -> sysCode a = false).
      { intros a ha. destruct (sysCode a) eqn:hs; [| reflexivity].
        exfalso. exact (SysSealed_data exportKey rcu ri a (proj2 href) ha hs). }
      pose proof (MemOk_covered owns o m _ ca1 _ (capsizePos _ layoutOk) hin hmem (proj1 href) hnosys_ref hcov1 hrd1)
        as hcode.
      pose proof (MemOk_covered owns o m _ ca2 _ (capsizePos _ layoutOk) hin hmem (proj1 href) hnosys_ref hcov2 hrd2)
        as hglob.
      destruct (CalleeStack_ok _ _ _ hsp hcs) as [hsp' hsub].
      split.
      - apply (Enter_ViewOk o v v' comp _ _ hin hent hcode hglob); [|exact hsp'].
        apply Forall_keepFirstZeroRest. exact hvargs.
      - rewrite hts'. constructor; [|exact hframes].
        apply FrameOk_mk; auto; [apply Forall_ValOk_iff; exact hsv |].
        destruct hcs as (cu & i & _ & _ & hstk & _). exists cu, i. exact hstk.
    Qed.

    Lemma sysCallFail_ok e : SysCallFail trustedStackMem m v m' v' e -> Good.
    Proof.
      intros (hres & hcur & hargs & hscr & hts & _).
      destruct hview as (hpc & hsv & hvargs & hvscr).
      split; [|rewrite hts; exact hframes].
      split; [|split; [|split]].
      - apply (ResumeAt_ok _ _ _ (proj1 (proj2 (proj2 (savedList_inv _ _ hsv)))) hres).
      - rewrite hcur. exact hsv.
      - rewrite hargs. apply Forall_withPrefix. constructor; [apply ValOk_inr | constructor].
      - rewrite hscr. apply Forall_cleared.
    Qed.

    Lemma markHandling_ok f : FrameOk (stackOf o) f -> FrameOk (stackOf o) (markHandling f).
    Proof. intros h. exact h. Qed.

    Lemma stackful_ok cause value : SysFaultStackful trustedStackMem m v m' v' cause value -> Good.
    Proof.
      intros (f & rest & h & cu & i & cu' & i' & ctx & hts & _ & _ & hstk & hsp' & hle
              & _ & _ & _ & _ & hent & hts' & _).
      destruct (top_frame f rest hts) as [hf hrest].
      destruct hview as (hpc & hsv & hvargs & hscr).
      destruct (savedList_inv _ _ hsv) as (hsp & _).
      destruct hstk as [hspeq _]. destruct hle as [hle _].
      assert (hspok : ValOk (stackOf o) v'.(regContext).(crossCompartmentSaves).(stackPtr)).
      { rewrite hsp'. apply ValOk_inl. exact (CapOk_le _ cu i cu' i' hle (hsp _ hspeq)). }
      destruct hf as (hsaved & hcode & hglob & hsub & hstkf).
      split.
      - apply (Enter_ViewOk o v v' _ _ _ hin hent hcode hglob); [|exact hspok].
        apply Forall_withPrefix.
        constructor; [exact hspok |].
        constructor; [apply ValOk_inr |]. constructor; [apply ValOk_inr | constructor].
      - rewrite hts'. constructor; [|exact hrest].
        unfold markHandling. apply FrameOk_mk; auto.
    Qed.

    Lemma stackless_ok cause value : SysFaultStackless trustedStackMem m v m' v' cause value -> Good.
    Proof.
      intros (f & rest & h & hts & _ & _ & _ & hcs & hent & hts' & _).
      destruct (top_frame f rest hts) as [hf hrest].
      pose proof (frame_saved f hf) as hsaved.
      destruct (savedList_inv _ _ hsaved) as (hfsp & _).
      destruct (CalleeStack_ok _ _ _ hfsp hcs) as [hsp' _].
      destruct hf as (hsv & hcode & hglob & hsub & hstkf).
      split.
      - apply (Enter_ViewOk o v v' _ _ _ hin hent hcode hglob); [|exact hsp'].
        apply Forall_withPrefix.
        constructor; [apply ValOk_inr |]. constructor; [apply ValOk_inr | constructor].
      - rewrite hts'. constructor; [|exact hrest].
        unfold markHandling. apply FrameOk_mk; auto.
    Qed.

    Lemma install_ok f rest :
      v.(trustedStack) = f :: rest -> SysInstall trustedStackMem m v m' v' f rest -> Good.
    Proof.
      intros hts (cu & i & ctx & (_ & hstk & hrc) & hregs & hpc & hts' & _).
      destruct (top_frame f rest hts) as [hf hrest].
      destruct hview as (_ & hsv & _).
      destruct (savedList_inv _ _ hsv) as (hsp & _).
      destruct hstk as [hspeq _].
      pose proof (hsp _ hspeq eq_refl) as [iOk iSys].
      assert (hnosys_i : forall a, i.(addrs) a = true -> sysCode a = false).
      { intros a ha. destruct (sysCode a) eqn:hs; [| reflexivity].
        exfalso. exact (SysSealed_unsealed cu i a iSys ha hs). }
      assert (hctx : forall x,
                 In (inl x) (regList ctx.(faultRegs)) ->
                 CapOk (stackOf o) x).
      { intros x hx.
        destruct (contextLocal _ layoutOk m _ _ ctx hrc x hx) as (ca & hcov & hrd).
        exact (MemOk_covered owns o m _ ca x (capsizePos _ layoutOk) hin hmem iOk hnosys_i hcov hrd). }
      destruct hf as (hsaved & hcode & hglob & hsub & hstkf).
      destruct hregs as (hregSv & hregAr & hregSc).
      split.
      - split; [|split; [|split]].
        + destruct hpc as (_ & _ & _ & [[_ hpc] | [_ [b hpc]]]); [exact (EnterAt_ok _ _ _ _ hcode hpc) |].
          (* Plain bytes are not a cap *)
          rewrite hpc. apply PcOk_ValOk. intros c hc _. discriminate hc.
        + eapply Forall_ValLe; [exact (SavedLe_savedList _ _ hregSv) |].
          change (Forall (ValOk (stackOf o))
                    (map (attVal i) (savedList ctx.(faultRegs).(crossCompartmentSaves)))).
          apply Forall_map_att. intros x hx. apply hctx. unfold regList.
          apply in_or_app. left. exact hx.
        + eapply Forall_ValLe; [exact hregAr |].
          change (Forall (ValOk (stackOf o)) (map (attVal i) ctx.(faultRegs).(argsRets))).
          apply Forall_map_att. intros x hx. apply hctx. unfold regList.
          apply in_or_app. right. apply in_or_app. left. exact hx.
        + eapply Forall_ValLe; [exact hregSc |].
          change (Forall (ValOk (stackOf o)) (map (attVal i) ctx.(faultRegs).(scratch))).
          apply Forall_map_att. intros x hx. apply hctx. unfold regList.
          apply in_or_app. right. apply in_or_app. right. exact hx.
      - rewrite hts'. constructor; [|exact hrest].
        unfold markHandling. apply FrameOk_mk; auto.
    Qed.

    Lemma keptOrCleared_ok l l' :
      Forall (ValOk (stackOf o)) l -> KeptOrCleared l l' -> Forall (ValOk (stackOf o)) l'.
    Proof.
      intros hl h. induction h as [| x x' l l' hx h ih]; [constructor |].
      inversion hl as [| ? ? hx1 hl1]; subst. constructor; [| exact (ih hl1)].
      destruct hx as [-> | ->]; [exact hx1 | apply ValOk_inr].
    Qed.

    Lemma answer_ok x :
      ValOk (stackOf o) x -> Answer v v' x ->
      Forall (ValOk (stackOf o)) v'.(regContext).(argsRets).
    Proof.
      intros hx (others & heq & hk). destruct hview as (_ & _ & hargs & _).
      rewrite heq. constructor; [exact hx |].
      refine (keptOrCleared_ok _ _ _ hk).
      destruct hargs; [constructor | assumption].
    Qed.

    Lemma helper_ok :
      HelperReturn trustedStackMem m v m' v' ->
      Forall (ValOk (stackOf o)) v'.(regContext).(argsRets) ->
      Forall (FrameOk (stackOf o)) v'.(trustedStack) -> Good.
    Proof.
      intros (hres & hcur & hscr & _) hargs hfr.
      destruct hview as (_ & hsv & _ & hvscr).
      split; [| exact hfr]. split; [| split; [| split]].
      - apply (ResumeAt_ok _ _ _ (proj1 (proj2 (proj2 (savedList_inv _ _ hsv)))) hres).
      - rewrite hcur. exact hsv.
      - exact hargs.
      - rewrite hscr. exact hvscr.
    Qed.

    Lemma recoverStack_ok : SysRecoverStack trustedStackMem m v m' v' -> Good.
    Proof.
      intros (hh & hts' & f & rest & sp & hts & hcs & hans).
      destruct (top_frame f rest hts) as [hf _].
      destruct (savedList_inv _ _ (frame_saved f hf)) as (hsp & _).
      destruct (CalleeStack_ok _ _ _ hsp hcs) as [hsp' _].
      apply (helper_ok hh (answer_ok _ hsp' hans)). rewrite hts'. exact hframes.
    Qed.

    Lemma setter_ok n b :
      HelperReturn trustedStackMem m v m' v' ->
      Forall (ValOk (stackOf o)) v'.(regContext).(argsRets) ->
      (exists f rest, v.(trustedStack) = f :: rest /\
         v'.(trustedStack) = {| saved := f.(saved); callee := f.(callee);
                                faults := n f; handling := b f |} :: rest) ->
      Good.
    Proof.
      intros hh hargs (f & rest & hts & hts').
      destruct (top_frame f rest hts) as [(h1 & h2 & h3 & h4 & h5) hrest].
      apply (helper_ok hh hargs).
      rewrite hts'. constructor; [apply FrameOk_mk; assumption | exact hrest].
    Qed.

    Lemma sys_view_ok out :
      (forall r, out = CompartmentCall r -> CapOk (stackOf o) r) ->
      SysStep trustedStackMem m v m' v' out -> Good.
    Proof.
      intros href (_ & _ & hsys).
      destruct out as [entryRef | | cause value | | n | | |]; cbn in hsys; try contradiction.
      - destruct hsys as [hcall | [(e & hfail) | hret]].
        + exact (sysCall_ok entryRef (href _ eq_refl) hcall).
        + exact (sysCallFail_ok e hfail).
        + exact (sysReturn_ok true hret).
      - destruct hsys as (f & rest & hts & hsys). destruct (handling f).
        + destruct hsys as [hinst | [_ hret]].
          * exact (install_ok f rest hts hinst).
          * exact (sysReturn_ok true hret).
        + exact (sysReturn_ok false hsys).
      - destruct hsys as [hful | [hless | (f & rest & _ & _ & hret)]].
        + exact (stackful_ok cause value hful).
        + exact (stackless_ok cause value hless).
        + exact (sysReturn_ok true hret).
      - destruct hsys as (hh & hts' & hans).
        apply (helper_ok hh (answer_ok _ (ValOk_inr _ _) hans)). rewrite hts'. exact hframes.
      - destruct hsys as (hh & hts' & hans).
        apply (helper_ok hh (answer_ok _ (ValOk_inr _ _) hans)). rewrite hts'. exact hframes.
      - exact (recoverStack_ok hsys).
      - destruct hsys as (hh & hk & hfr).
        destruct hview as (_ & _ & hargs & _).
        exact (setter_ok faults (fun _ => false) hh (keptOrCleared_ok _ _ hargs hk) hfr).
      - destruct hsys as (hh & f & rest & hts & hans & hts').
        apply (setter_ok (fun _ => 0) handling hh (answer_ok _ (ValOk_inr _ _) hans)).
        exists f, rest. split; [exact hts | exact hts'].
    Qed.
  End SysView.

  (* ---------------------------------------------------------------- *)
  (* One thread step                                                   *)
  (* ---------------------------------------------------------------- *)

  Lemma thread_step_preserved pre o post g m t g' m' t' :
    OwnsOk owns -> MemOk m -> owns = pre ++ o :: post -> ThreadOk o t m ->
    ThreadStep g m t g' m' t' ->
    MemOk m' /\ ThreadOk o t' m'.
  Proof.
    intros hown hmem hn hok hstep.
    pose proof (this_In _ _ _ _ hn) as hin.
    destruct hstep as [g' m' t' out hex | g1 m1 t1 out g' m' t' hex hsysf].
    2: destruct (sysValid _ _ _ _ _ _ _ hsysf) as (hsr & hsys & hsysread).
    2: pose proof (proj1 hsys) as hstores.
    - split.
      + exact (exec_MemOk pre o post g m t g' m' t' _ hown hn hmem hok hex).
      + exact (exec_ThreadOk owns layoutOk execValid o g m t g' m' t' _ hown hin hmem hok hex).
    - pose proof (exec_MemOk pre o post g m t g1 m1 t1 _ hown hn hmem hok hex) as hmem1.
      pose proof (exec_ThreadOk owns layoutOk execValid o g m t g1 m1 t1 _ hown hin hmem hok hex)
        as hok1.
      pose proof (sys_same_outside owns o t1 m1 m' _ out hok1 hsys) as hso.
      split.
      + exact (sys_MemOk pre o post m1 t1 m' hown hn hmem1 hok1 hso hstores).
      + assert (href : forall r, out = CompartmentCall r -> CapOk (stackOf o) r).
        { intros r ->. destruct hok as (_ & hregs & _).
          destruct (execValid _ _ _ _ _ _ _ (PcOk_noSystem owns _ _ (proj2 hregs)) hex)
            as (_ & _ & _ & _ & _ & hcall & _ & hsysE & _).
          destruct (pcInSysCode (viewThread m t).(pcc)) eqn:epc.
          - (* the thread had entered the system: r comes from the
               registers alone *)
            destruct (hsysE eq_refl) as (_ & _ & _ & hcallE).
            exact (ReachableCap_ok owns o m _ (capsizePos _ layoutOk) hin hmem (proj1 hregs) r
                     (hcallE r eq_refl)).
          - exact (ReachableCap_ok owns o m _ (capsizePos _ layoutOk) hin hmem
                     (RegsOk_user owns _ _ hregs epc) r (hcall r eq_refl)). }
        destruct hok1 as (htsp & hheld1 & hframes1).
        destruct (sys_view_ok o hin _ m1 _ m' _ hmem1
                    (proj1 (RegsOk_iff _ _) hheld1) hframes1 out href hsys)
          as [hview' hframes'].
        split; [|split].
        * rewrite hsr. exact htsp.
        * apply RegsOk_iff. exact hview'.
        * exact hframes'.
  Qed.

  (* ---------------------------------------------------------------- *)
  (* Preservation                                                      *)
  (* ---------------------------------------------------------------- *)

  (* What it is. Take a state s that satisfies the invariant, and one
     step from s to s'. Then s' satisfies the invariant too, with the
     same owns. That is, after the step:
     - OwnsOk still holds. (It is about owns alone, and owns did not
       change.)
     - MemOk holds of the new memory: every cap now stored in shared
       memory satisfies CapOk noAddrs, and every cap now stored in a
       thread's stack satisfies CapOk with S being that thread's stack.
     - ThreadOk holds of every thread in the new memory: of the thread
       that stepped, with its new registers and new frames, and of
       every other thread, which the step did not change.
     The step may be one of a thread, or an external event (see Step in
     Machine.v). In an external event no thread stepped.
     A cap that a device stores is one it could reach from the caps in
     its memory, so it satisfies CapOk noAddrs, and the cell it is stored
     in is shared. A step of spill memory may change spill cells in any
     way, but MemOk says nothing about them. So MemOk still holds.

     What it is for. thread_step_isolation assumes the invariant of the
     state before a step. This theorem supplies that assumption for the
     next step. So in a run that starts in a state satisfying the
     invariant, every state satisfies it, and thread_step_isolation applies
     to every step.

     That owns is the same before and after means no step moves memory
     from one thread to another, or between a thread and shared memory.

     What it does not say:
     - That there is a state satisfying the invariant to start from.
       No initial state is shown here.
     - Anything about globalRegs: the invariant does not constrain
       it. *)
  Theorem thread_invariant_preserved s s' :
    ThreadInvariant owns s -> Step s s' -> ThreadInvariant owns s'.
  Proof.
    intros (hown & hmem & hthreads) [(pre & t & t' & post & hs & hstep & hs') | hext].
    - (* a thread stepped *)
      rewrite hs in hthreads.
      destruct (Forall2_split _ _ _ _ _ hthreads) as (opre & o & opost & hsplit & hpre & hok & hpost).
      destruct (thread_step_preserved opre o opost _ _ t _ _ t' hown hmem hsplit hok hstep)
        as [hmem' hok'].
      assert (hother : forall ok tk, In ok (opre ++ opost) ->
                                     ThreadOk ok tk s.(mem) -> ThreadOk ok tk s'.(mem)).
      { intros ok tk hk (htsp & hheld & hframes).
        pose proof (thread_step_same_on owns layoutOk execValid sysValid opre o opost ok _ _ t _ _ t'
                      hown hmem hsplit hok hk hstep) as hsame.
        pose proof (viewLocal _ layoutOk tk _ _ (SameBytesTags_trustedStackRegion ok tk _ _ htsp hsame)) as hv.
        split; [exact htsp | split].
        - rewrite hv. exact hheld.
        - rewrite hv. exact hframes. }
      split; [exact hown | split; [exact hmem' |]].
      rewrite hs'.
      assert (hall : Forall2 (fun ok tk => ThreadOk ok tk s'.(mem))
                       (opre ++ o :: opost) (pre ++ t' :: post));
        [| rewrite <- hsplit in hall; exact hall].
      apply Forall2_app; [|constructor].
      + apply (Forall2_impl_In _ _ _ _ hpre). intros ok tk hk. apply hother.
        apply in_or_app. left. exact hk.
      + exact hok'.
      + apply (Forall2_impl_In _ _ _ _ hpost). intros ok tk hk. apply hother.
        apply in_or_app. right. exact hk.
    - (* an external event *)
      pose proof (external_threads s s' hext) as hthr.
      split; [exact hown | split].
      + (* A changed cell outside spill memory holds a cap the device could
           reach, so it is Ok in shared memory, and the cell itself is
           shared. *)
        intros ca c b hrd hb.
        destruct (spillMem b) eqn:hsb.
        { split.
          - intros [hns _] _. rewrite hns in hsb. discriminate.
          - intros o hin hst. exfalso. exact (spillNotStack _ layoutOk b o hsb hin hst). }
        assert (hc : SameCapAddr s.(mem) s'.(mem) ca \/
                       ((exists d, ReachableCap s.(mem) (deviceHeld d s.(mem)) c) /\ SharedAddr owns b)).
        { destruct hext as [(_ & d & e & hdev) | hcs].
          - destruct (device_caps owns layoutOk deviceValid _ _ _ _ _ _ ca c b hdev hrd hb) as [h | [h1 h2]].
            + left. exact h.
            + right. split; [exists d; exact h1 | exact (h2 hmem)].
          - left. exact (spill_mem_cell owns layoutOk s s' ca b hcs hb hsb). }
        destruct hc as [hsame | [(d & hreach) hshared]].
        * rewrite <- (readCap_same _ _ _ hsame) in hrd. exact (hmem ca c b hrd hb).
        * split.
          -- intros _ _. exact (deviceReachable_ok owns d _ c layoutOk hmem hreach).
          -- intros o hin hst. exfalso. pose proof (proj2 hshared o hin) as hn.
             unfold threadMemOf in hn. rewrite hst in hn. discriminate.
      + rewrite hthr.
        apply (Forall2_impl_In _ _ _ _ hthreads). intros ok tk hk (htsp & hheld & hframes).
        pose proof (external_same_on owns layoutOk deviceValid s s' ok hown hmem hk hext) as hsame.
        pose proof (viewLocal _ layoutOk tk _ _ (SameBytesTags_trustedStackRegion ok tk _ _ htsp hsame)) as hv.
        split; [exact htsp | split].
        * rewrite hv. exact hheld.
        * rewrite hv. exact hframes.
  Qed.
End ThreadInvariantPreserved.
