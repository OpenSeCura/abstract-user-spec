From Stdlib Require Import List Bool Lia.
Import ListNotations.
From AbstractUserSpec Require Import Caps Machine ThreadInvariant ThreadIsolation
  ThreadInvariantPreserved.

(* Thread confidentiality: a step of a thread does not depend on memory
   that is hidden from the thread.

   thread_isolation says a step does not change another thread's memory.
   It does not say the step does not read it. This file says that.

   The theorems, in the order they appear, after the helper lemmas:
   - thread_confidentiality_reachable: a step depends only on the
     thread's reachable state (ContainsReachable). It is the main one.
   - thread_step_writes: a step changes only the thread's reachable
     state and the stack given to the innermost call.
   - thread_confidentiality: the first theorem, with the reachable state
     replaced by everything visible to the thread (visibleTo). Unlike
     the first, it can be applied step after step.
   - thread_confidentiality_based_on_ThreadInvariant: the same as
     thread_confidentiality, stated on whole state invariants;
   - thread_step_writes_based_on_ThreadInvariant: the same as
     thread_step_writes, stated on whole state invariants. *)

Section ThreadConfidentiality.
  Context `{layout : Layout}.

  (* One ThreadOwns per thread, as in ThreadInvariant.v *)
  Variable owns : list ThreadOwns.
  (* What is assumed of the parameters (ThreadInvariant.v) *)
  Hypothesis layoutOk : LayoutOk owns.
  (* What is assumed of every instruction (Machine.v) *)
  Hypothesis execValid : ExecValid.

  (* The address a is shared: SharedAddr, as a bool *)
  Definition sharedBool (a : Addr) : bool :=
    negb (spillMem a) && forallb (fun o => negb (ownB o a)) owns.

  (* What it is. The addresses visible to the thread with entry o in
     owns:
     - the thread's stack;
     - the thread's trusted stack. The thread has no cap with an address
       in it, but the system reads and writes the frames there when the
       thread enters the system;
     - every shared address.

     Every other address is hidden from the thread: the stacks and
     trusted stacks of the other threads, and spill memory.

     What it is for. thread_confidentiality says a step of the thread
     depends only on memory at visible addresses. *)
  Definition visibleTo (o : ThreadOwns) : Addr -> bool :=
    fun a => ownB o a || sharedBool a.

  (* ---------------------------------------------------------------- *)
  (* Helpers                                                           *)
  (* ---------------------------------------------------------------- *)

  Lemma sharedBool_spec a : sharedBool a = true <-> SharedAddr owns a.
  Proof.
    unfold sharedBool, SharedAddr.
    rewrite andb_true_iff, negb_true_iff, forallb_forall. split.
    - intros [h1 h2]. split; [exact h1 |]. intros o hin. apply negb_true_iff. exact (h2 o hin).
    - intros [h1 h2]. split; [exact h1 |]. intros o hin. apply negb_true_iff. exact (h2 o hin).
  Qed.

  Lemma Aligned_sharedBool : OwnsOk owns -> Aligned sharedBool.
  Proof.
    intros hown a b hab. apply eq_true_iff_eq. rewrite !sharedBool_spec. unfold SharedAddr.
    rewrite (spillWhole _ layoutOk a b hab). split.
    - intros [h1 h2]. split; [exact h1 |]. intros o hin.
      rewrite <- (Aligned_ownB owns o hown hin a b hab). exact (h2 o hin).
    - intros [h1 h2]. split; [exact h1 |]. intros o hin.
      rewrite (Aligned_ownB owns o hown hin a b hab). exact (h2 o hin).
  Qed.

  Lemma sharedBool_not_own o a : In o owns -> sharedBool a = true -> ownB o a = false.
  Proof. intros hin h. apply sharedBool_spec in h. exact (proj2 h o hin). Qed.

  Lemma own_visible o a : ownB o a = true -> visibleTo o a = true.
  Proof. intros h. unfold visibleTo. rewrite h. reflexivity. Qed.

  Lemma SameOn_sym r m m' : SameOn r m m' -> SameOn r m' m.
  Proof.
    intros [hb ht]. split.
    - intros a ha. symmetry. exact (hb a ha).
    - intros ca hca. symmetry. exact (ht ca hca).
  Qed.

  Lemma SameOn_union r1 r2 m m' :
    SameOn r1 m m' -> SameOn r2 m m' -> SameOn (fun a => r1 a || r2 a) m m'.
  Proof.
    intros [hb1 ht1] [hb2 ht2]. split.
    - intros a ha. apply orb_true_iff in ha. destruct ha as [ha | ha]; [exact (hb1 a ha) | exact (hb2 a ha)].
    - intros ca (b & hb & hrb). apply orb_true_iff in hrb. destruct hrb as [hrb | hrb].
      + apply ht1. exists b. split; assumption.
      + apply ht2. exists b. split; assumption.
  Qed.

  (* The memory that has ma's bytes at the addresses in R, and ma's tags
     on the cells with an address in R, and is mb everywhere else *)
  Definition mergeMem (R : Addr -> bool) (ma mb : Memory) : Memory :=
    {| readByte := fun a => if R a then ma.(readByte) a else mb.(readByte) a;
       readTag := fun ca => if existsb R (capAddrBytes ca)
                            then ma.(readTag) ca else mb.(readTag) ca |}.

  Lemma merge_SameOutside R ma mb : SameOutside mb (mergeMem R ma mb) R.
  Proof.
    split.
    - intros a ha. cbn. rewrite ha. reflexivity.
    - intros ca hca. cbn.
      assert (e : existsb R (capAddrBytes ca) = false).
      { destruct (existsb R (capAddrBytes ca)) eqn:e; [| reflexivity].
        apply existsb_exists in e. destruct e as (b & hb & hrb).
        rewrite (hca b hb) in hrb. discriminate. }
      rewrite e. reflexivity.
  Qed.

  Lemma merge_SameOn r R m1 m1' n1 :
    SameOn r m1 n1 -> SameOutside m1 m1' R -> SameOn r m1' (mergeMem R m1' n1).
  Proof.
    intros [hb ht] [hob hot]. split.
    - intros a ha. cbn. destruct (R a) eqn:e; [reflexivity |].
      rewrite <- (hob a e). exact (hb a ha).
    - intros ca hca. cbn. destruct (existsb R (capAddrBytes ca)) eqn:e; [reflexivity |].
      rewrite <- (hot ca (fun a ha => existsb_false_In _ _ a e ha)). exact (ht ca hca).
  Qed.

  Lemma merge_Zeroed R Z ma mb : SubsetB Z R -> Zeroed ma Z -> Zeroed (mergeMem R ma mb) Z.
  Proof.
    intros hsub hz a ha. destruct (hz a ha) as [h1 h2]. cbn.
    assert (e : existsb R (capAddrBytes (toCapAddr a)) = true).
    { apply existsb_exists. exists a. split; [apply capAddrBytes_spec; reflexivity | exact (hsub a ha)]. }
    rewrite e, (hsub a ha). split; assumption.
  Qed.

  (* R is the region a system rule may write. Each address of R is in
     the trusted stack ts, or in r (where m1 and n1 agree), or in a cell
     the rule left untagged. *)
  Lemma merge_stores r R ts v m1 m1' n1 :
    SameOn r m1 n1 -> SameOutside m1 m1' R ->
    SubsetB (region v.(regContext).(crossCompartmentSaves).(stackPtr)) r ->
    (forall a, R a = true ->
               ts a = true \/ r a = true \/ m1'.(readTag) (toCapAddr a) = false) ->
    SysStores ts m1 v m1' -> SysStores ts n1 v (mergeMem R m1' n1).
  Proof.
    intros [hb ht] [hob hot] hsp hR hst ca d hrd.
    destruct (existsb R (capAddrBytes ca)) eqn:e.
    2:{ left. split.
        - cbn. rewrite e. reflexivity.
        - intros a ha. cbn. rewrite (existsb_false_In _ _ a e ha). reflexivity. }
    destruct (existsb ts (capAddrBytes ca)) eqn:ets.
    { right. left. apply existsb_exists in ets. destruct ets as (a & ha & hta).
      exists a. split; assumption. }
    assert (htagm : readTag (mergeMem R m1' n1) ca = readTag m1' ca).
    { cbn. rewrite e. reflexivity. }
    unfold readCap in hrd. rewrite htagm in hrd.
    destruct (readTag m1' ca) eqn:et; [| discriminate]. injection hrd as hd.
    (* every address of the cell in R is in r *)
    assert (hRr : forall a, In a (capAddrBytes ca) -> R a = true -> r a = true).
    { intros a ha hRa. destruct (hR a hRa) as [h | [h | h]].
      - rewrite (existsb_false_In _ _ a ets ha) in h. discriminate.
      - exact h.
      - apply capAddrBytes_spec in ha. rewrite ha, et in h. discriminate. }
    assert (hrdA : readCap m1' ca = Some (decode (readCapBytes m1' ca))).
    { unfold readCap. rewrite et. reflexivity. }
    destruct (hst ca _ hrdA) as [[hst1 hsb1] | [h | [hheld hcov]]].
    - left. split.
      + rewrite htagm, <- et, <- hst1. symmetry.
        apply existsb_exists in e. destruct e as (b & hbin & hRb).
        apply ht. exists b. split; [exact hbin | exact (hRr b hbin hRb)].
      + intros a ha. cbn. destruct (R a) eqn:eR; [| reflexivity].
        rewrite <- (hsb1 a ha). symmetry. exact (hb a (hRr a ha eR)).
    - right. left. exact h.
    - right. right. split; [| exact hcov].
      assert (hbytes : readCapBytes (mergeMem R m1' n1) ca = readCapBytes m1' ca).
      { unfold readCapBytes. apply map_ext_in. intros a ha. cbn.
        destruct (R a) eqn:eR; [reflexivity |].
        rewrite <- (hob a eR). symmetry. exact (hb a (hsp a (hcov a ha))). }
      rewrite hbytes in hd. rewrite <- hd. exact hheld.
  Qed.

  Lemma SameOutside_trans R m1 m2 m3 :
    SameOutside m1 m2 R -> SameOutside m2 m3 R -> SameOutside m1 m3 R.
  Proof.
    intros [hb1 ht1] [hb2 ht2]. split.
    - intros a ha. rewrite (hb1 a ha). exact (hb2 a ha).
    - intros ca hca. rewrite (ht1 ca hca). exact (ht2 ca hca).
  Qed.

  (* ---------------------------------------------------------------- *)
  (* The reachable state                                               *)
  (* ---------------------------------------------------------------- *)

  (* What it is. The set of addresses r contains the reachable state of
     thread t in memory m. That is, r has:
     1. every address in every unsealed cap the thread can reach
        (ReachableCap, from the caps in its registers and its program
        counter);
     2. every address in every cap the thread can reach that is sealed
        with the export key. The thread cannot read through such a cap,
        but on a compartment call the system reads the export table at
        those addresses (readEntry);
     3. every address of the thread's trusted stack. The thread has no
        cap with an address in it, but the system reads the frames
        there.
     r may have more addresses than these.

     Addresses in other sealed caps are not required to be in r: a
     sentry, or a cap sealed with a key the thread cannot unseal with.
     Nothing is read through those in this step. (If the thread can
     unseal a cap, the unsealed cap is itself reachable, and 1 applies.)

     What it is for. It is the memory a step of the thread may depend
     on (thread_confidentiality_reachable) and, with the stack of the
     innermost call, the memory the step may change
     (thread_step_writes). *)
  Definition ContainsReachable (r : Addr -> bool) (m : Memory) (t : Thread) : Prop :=
    (forall cu i, ReachableCap m (heldAllRegs (viewThread m t)) (Unsealed cu i) ->
                  SubsetB i.(addrs) r) /\
      (forall cu i, ReachableCap m (heldAllRegs (viewThread m t)) (Sealed (inr exportKey) cu i) ->
                    SubsetB i.(addrs) r) /\
      SubsetB (trustedStackRegion t) r.

  (* After an instruction, the trusted stack and the addresses in the
     stack pointer are still in r *)
  Lemma after_exec r g m t g1 m1 t1 out :
    ContainsReachable r m t -> exec g m t g1 m1 t1 out ->
    SubsetB (trustedStackRegion t1) r /\
      SubsetB (region (viewThread m1 t1).(regContext).(crossCompartmentSaves).(stackPtr)) r.
  Proof.
    intros (hun & _ & hts) hex.
    destruct (execValid _ _ _ _ _ _ _ hex) as (hsr & _ & _ & hregs & _).
    split.
    - intros a ha. apply hts. unfold trustedStackRegion in *. rewrite hsr in ha. exact ha.
    - destruct (stackPtr (crossCompartmentSaves (regContext (viewThread m1 t1))))
        as [[cu i | k cu i] | b] eqn:e; cbn; try (intros a ha; discriminate ha).
      apply (hun cu i). apply hregs. unfold heldNonPccRegs, regList, savedList.
      rewrite e. left. reflexivity.
  Qed.

  (* ---------------------------------------------------------------- *)
  (* An instruction                                                    *)
  (* ---------------------------------------------------------------- *)

  Lemma exec_transfer r g mA mB t g1 m1 t1 out :
    ContainsReachable r mA t -> SameOn r mA mB ->
    exec g mA t g1 m1 t1 out ->
    exists n1, exec g mB t g1 n1 t1 out /\ SameOn r m1 n1.
  Proof.
    intros (hun & _ & hts) hsame hex.
    destruct (execValid _ _ _ _ _ _ _ hex) as (_ & _ & _ & _ & _ & _ & hread & _).
    apply (hread r mB).
    - intros a p (cu & i & hr & _ & ha). exact (hun cu i hr a ha).
    - exact hsame.
    - exact (viewLocal _ layoutOk t _ _ (SameOn_sub _ _ _ _ hts hsame)).
  Qed.

  (* An instruction changes memory only at addresses in r *)
  Lemma exec_writes r g m t g1 m1 t1 out :
    ContainsReachable r m t -> exec g m t g1 m1 t1 out -> SameOutside m m1 r.
  Proof.
    intros (hun & _ & _) hex.
    destruct (execValid _ _ _ _ _ _ _ hex) as (_ & _ & (hcap & hdata & htag) & _).
    split.
    - intros a ha. destruct (hdata a) as [h | (cu & i & hr & _ & hia)]; [exact h |].
      rewrite (hun cu i hr a hia) in ha. discriminate.
    - intros ca hca. destruct (readTag m1 ca) eqn:e1.
      + assert (hrd : readCap m1 ca = Some (decode (readCapBytes m1 ca))).
        { unfold readCap. rewrite e1. reflexivity. }
        destruct (hcap ca _ hrd) as [[ht _] | (_ & cu & i & hr & _ & _ & hcov & _)].
        * rewrite ht. exact e1.
        * exfalso. destruct (cell_nonempty ca (capsizePos _ layoutOk)) as (b & hb).
          pose proof (hun cu i hr b (hcov b hb)) as hx. rewrite (hca b hb) in hx. discriminate.
      + destruct (readTag m ca) eqn:e0; [| reflexivity].
        destruct (htag ca e0) as [h | (a & ha & cu & i & hr & _ & hia)].
        * rewrite h in e1. discriminate.
        * pose proof (hun cu i hr a hia) as hx. rewrite (hca a ha) in hx. discriminate.
  Qed.

  (* ---------------------------------------------------------------- *)
  (* A system transition                                               *)
  (* ---------------------------------------------------------------- *)

  (* The stack given to the innermost call: the addresses on the
     extendable side of the caller's saved stack pointer, in the top
     frame. A return zeroes it. *)
  Definition topFrameStack (v : ThreadView) : Addr -> bool :=
    match v.(trustedStack) with
    | f :: _ => stackExtendRegionSp f.(saved).(stackPtr)
    | [] => fun _ => false
    end.

  Section Sys.
    Variable r : Addr -> bool.
    Variable ts : Addr -> bool.
    (* m1 and n1: the two memories before the transition. m1': the memory
       after the transition from m1. v and v': the view before and after. *)
    Variables m1 n1 m1' : Memory.
    Variables v v' : ThreadView.
    Hypothesis hsame : SameOn r m1 n1.
    Hypothesis hts : SubsetB ts r.
    Hypothesis hsp : SubsetB (region v.(regContext).(crossCompartmentSaves).(stackPtr)) r.
    Hypothesis hst : SysStores ts m1 v m1'.

    Lemma stackCap_sub cu i :
      StackCap v.(regContext).(crossCompartmentSaves).(stackPtr) cu i -> SubsetB i.(addrs) r.
    Proof. intros [e _] a ha. apply hsp. rewrite e. exact ha. Qed.

    Lemma canInstall_transfer m m2 cu i ctx :
      SameOn r m m2 -> CanInstall m v cu i ctx -> CanInstall m2 v cu i ctx.
    Proof.
      intros hs (h1 & hstk & h3 & h4 & hrd).
      split; [exact h1 | split; [exact hstk | split; [exact h3 | split; [exact h4 |]]]].
      rewrite <- hrd. apply (contextReads _ layoutOk).
      exact (SameOn_sub _ _ _ _ (stackCap_sub cu i hstk) hs).
    Qed.

    (* What is needed of the memory after the transition from n1, when
       the rule may write the region R *)
    Lemma merged R :
      SameOutside m1 m1' R ->
      (forall a, R a = true ->
                 ts a = true \/ r a = true \/ m1'.(readTag) (toCapAddr a) = false) ->
      SysStores ts n1 v (mergeMem R m1' n1) /\
        SameOutside n1 (mergeMem R m1' n1) R /\
        SameOn r m1' (mergeMem R m1' n1).
    Proof.
      intros hso hR. split; [| split].
      - exact (merge_stores r R ts v m1 m1' n1 hsame hso hsp hR hst).
      - apply merge_SameOutside.
      - exact (merge_SameOn r R m1 m1' n1 hsame hso).
    Qed.

    Lemma ts_only a : ts a = true ->
                      ts a = true \/ r a = true \/ m1'.(readTag) (toCapAddr a) = false.
    Proof. intros h. left. exact h. Qed.

    Lemma sysReturn_transfer forced :
      SysReturn ts m1 v m1' v' forced ->
      exists n1', SysStores ts n1 v n1' /\ SysReturn ts n1 v n1' v' forced /\ SameOn r m1' n1'.
    Proof.
      intros (f & rest & hfr & h1 & h2 & h3 & h4 & h5 & hz & hso).
      destruct (merged _ hso) as (hstB & hsoB & hsB).
      { intros a ha. apply orb_true_iff in ha. destruct ha as [ha | ha].
        - left. exact ha.
        - right. right. exact (proj2 (hz a ha)). }
      eexists. split; [exact hstB |]. split; [| exact hsB].
      exists f, rest. do 6 (split; [assumption |]). split; [| exact hsoB].
      apply merge_Zeroed; [| exact hz]. intros a ha. rewrite ha. apply orb_true_r.
    Qed.

    Lemma sys_transfer out :
      (forall cu i, out = CompartmentCall (Sealed (inr exportKey) cu i) -> SubsetB i.(addrs) r) ->
      SysStep ts m1 v m1' v' out ->
      exists n1', SysStep ts n1 v n1' v' out /\ SameOn r m1' n1'.
    Proof.
      intros hentry [_ hsys].
      assert (hret : forall forced, SysReturn ts m1 v m1' v' forced ->
                                    forall P : Memory -> Prop,
                                      (forall n1', SysReturn ts n1 v n1' v' forced -> P n1') ->
                                      exists n1', (SysStores ts n1 v n1' /\ P n1') /\ SameOn r m1' n1').
      { intros forced h P hP. destruct (sysReturn_transfer forced h) as (n' & a1 & a2 & a3).
        exists n'. split; [split; [exact a1 | exact (hP n' a2)] | exact a3]. }
      destruct out as [| | | entryRef | | cause value]; cbn in hsys |- *; try contradiction.
      - destruct hsys as [hcall | [(e & hfail) | hr]].
        + destruct hcall as (rcu & ri & comp & e & heq & hre & hcs & hroom & hz & hso & hent & hts').
          destruct (merged _ hso) as (hstB & hsoB & hsB).
          { intros a ha. apply orb_true_iff in ha. destruct ha as [ha | ha].
            - left. exact ha.
            - right. left. exact (hsp a (stackExtendRegionSp_region _ _ ha)). }
          eexists. split; [split; [exact hstB |] | exact hsB]. left.
          exists rcu, ri, comp, e. split; [exact heq |]. split.
          { rewrite <- hre. apply (entryReads _ layoutOk). subst entryRef. cbn.
            exact (SameOn_sub _ _ _ _ (hentry rcu ri eq_refl) hsame). }
          split; [exact hcs |]. split; [exact hroom |]. split.
          { apply merge_Zeroed; [| exact hz].
            destruct hcs as (cu & i & cu' & i' & [hspeq _] & hsp' & _ & _ & _ & hsub & _).
            rewrite hsp', hspeq. cbn. intros a ha. rewrite (hsub a ha). apply orb_true_r. }
          split; [exact hsoB |]. split; assumption.
        + destruct hfail as (a1 & a2 & a3 & a4 & a5 & hso).
          destruct (merged _ hso ts_only) as (hstB & hsoB & hsB).
          eexists. split; [split; [exact hstB |] | exact hsB]. right. left. exists e.
          do 5 (split; [assumption |]). exact hsoB.
        + apply (hret true hr). intros n' h. right. right. exact h.
      - destruct hsys as (f & rest & hfr & hsys). destruct (handling f) eqn:eh.
        + destruct hsys as [hinst | [hno hr]].
          * destruct hinst as (cu & i & ctx & hcan & h2 & h3 & h4 & hso).
            destruct (merged _ hso ts_only) as (hstB & hsoB & hsB).
            eexists. split; [split; [exact hstB |] | exact hsB].
            exists f, rest. split; [exact hfr |]. rewrite eh. left.
            exists cu, i, ctx. split; [exact (canInstall_transfer _ _ cu i ctx hsame hcan) |].
            do 3 (split; [assumption |]). exact hsoB.
          * apply (hret true hr). intros n' h. exists f, rest. split; [exact hfr |].
            rewrite eh. right. split; [| exact h].
            intros (cu & i & ctx & hcan). apply hno. exists cu, i, ctx.
            exact (canInstall_transfer _ _ cu i ctx (SameOn_sym _ _ _ hsame) hcan).
        + apply (hret false hsys). intros n' h. exists f, rest. split; [exact hfr |].
          rewrite eh. exact h.
      - destruct hsys as [hful | [hless | hunw]].
        + destruct hful as (f & rest & h & cu & i & cu' & i' & ctx & a1 & a2 & a3 & hstk & hsp'
                            & hequiv & a7 & hrd & a9 & a10 & a11 & a12 & hso).
          destruct (merged _ hso) as (hstB & hsoB & hsB).
          { intros a ha. apply orb_true_iff in ha. destruct ha as [ha | ha].
            - left. exact ha.
            - right. left. unfold stackExtendRegion in ha. apply andb_true_iff in ha.
              exact (stackCap_sub cu i hstk a (proj1 ha)). }
          eexists. split; [split; [exact hstB |] | exact hsB]. left.
          exists f, rest, h, cu, i, cu', i', ctx. do 7 (split; [assumption |]). split.
          { rewrite <- hrd. apply (contextReads _ layoutOk).
            apply (SameOn_sub r); [| exact hsB].
            intros a ha. exact (stackCap_sub cu i hstk a (addrsLe _ _ (proj1 hequiv) a ha)). }
          do 4 (split; [assumption |]). exact hsoB.
        + destruct hless as (f & rest & h & a1 & a2 & a3 & a4 & a5 & a6 & a7 & hso).
          destruct (merged _ hso ts_only) as (hstB & hsoB & hsB).
          eexists. split; [split; [exact hstB |] | exact hsB]. right. left.
          exists f, rest, h. do 7 (split; [assumption |]). exact hsoB.
        + destruct hunw as (f & rest & a1 & a2 & hr).
          apply (hret true hr). intros n' h. right. right. exists f, rest.
          split; [assumption | split; [assumption | exact h]].
    Qed.

    (* A system transition changes memory only at addresses in r and in
       the stack given to the innermost call *)
    Lemma sys_writes out :
      SysStep ts m1 v m1' v' out ->
      SameOutside m1 m1' (fun a => r a || topFrameStack v a).
    Proof.
      intros [_ hsys].
      assert (hw : forall R, SameOutside m1 m1' R -> (forall a, R a = true -> r a = true) ->
                             SameOutside m1 m1' (fun a => r a || topFrameStack v a)).
      { intros R hso hsub. apply (SameOutside_weaken _ _ _ _ hso).
        intros a ha. rewrite (hsub a ha). reflexivity. }
      assert (hret : forall forced, SysReturn ts m1 v m1' v' forced ->
                                    SameOutside m1 m1' (fun a => r a || topFrameStack v a)).
      { intros forced (f & rest & hfr & _ & _ & _ & _ & _ & _ & hso).
        apply (SameOutside_weaken _ _ _ _ hso). intros a ha. unfold topFrameStack. rewrite hfr.
        apply orb_true_iff in ha. destruct ha as [ha | ha].
        - rewrite (hts a ha). reflexivity.
        - rewrite ha. apply orb_true_r. }
      destruct out as [| | | entryRef | | cause value]; cbn in hsys; try contradiction.
      - destruct hsys as [hcall | [(e & hfail) | hr]].
        + destruct hcall as (rcu & ri & comp & e & _ & _ & _ & _ & _ & hso & _).
          apply (hw _ hso). intros a ha. apply orb_true_iff in ha. destruct ha as [ha | ha].
          * exact (hts a ha).
          * exact (hsp a (stackExtendRegionSp_region _ _ ha)).
        + destruct hfail as (_ & _ & _ & _ & _ & hso). exact (hw _ hso hts).
        + exact (hret true hr).
      - destruct hsys as (f & rest & hfr & hsys). destruct (handling f).
        + destruct hsys as [hinst | [_ hr]].
          * destruct hinst as (cu & i & ctx & _ & _ & _ & _ & hso). exact (hw _ hso hts).
          * exact (hret true hr).
        + exact (hret false hsys).
      - destruct hsys as [hful | [hless | hunw]].
        + destruct hful as (f & rest & h & cu & i & cu' & i' & ctx & _ & _ & _ & hstk & hrest).
          destruct hrest as (_ & _ & _ & _ & _ & _ & _ & _ & hso).
          apply (hw _ hso). intros a ha. apply orb_true_iff in ha. destruct ha as [ha | ha].
          * exact (hts a ha).
          * unfold stackExtendRegion in ha. apply andb_true_iff in ha.
            exact (stackCap_sub cu i hstk a (proj1 ha)).
        + destruct hless as (f & rest & h & _ & _ & _ & _ & _ & _ & _ & hso). exact (hw _ hso hts).
        + destruct hunw as (f & rest & _ & _ & hr). exact (hret true hr).
    Qed.
  End Sys.

  (* ---------------------------------------------------------------- *)
  (* Confidentiality                                                   *)
  (* ---------------------------------------------------------------- *)

  (* What it is. Take a thread t and a set of addresses r that contains
     the thread's reachable state in memory mA (ContainsReachable r mA
     t). Take another memory mB that agrees with mA on r. It may differ
     in any way at the addresses outside r.

     Suppose the thread takes a step from mA: the global registers
     become gs' and g', the memory mA', and the thread t'.

     Then the thread can take the same step from mB: with the same new
     global registers gs' and g', the same new thread t', and a new
     memory mB' that agrees with mA' on r.

     What it is for. It says a step of a thread depends only on the
     thread's reachable state: its registers, the memory in the caps it
     can reach, and its trusted stack. In particular a step does not
     depend on memory of the thread's own stack that the running
     compartment has no cap to, nor on shared memory that it has no cap
     to, such as another compartment's globals.

     It does not assume the invariant. It uses only what is assumed of
     instructions (ExecValid) and of the readers (LayoutOk).

     thread_confidentiality below is this theorem with r being all the
     addresses visible to the thread.

     What it does not say:
     - It is about one step, and it cannot always be repeated. After the
       step, the thread's reachable state may have addresses that are
       not in r: a compartment call makes the callee's code and globals
       reachable, a return makes the caller's registers reachable again,
       and a jump to a sentry makes the code it seals reachable. The
       conclusion says mA' and mB' agree on r. It does not say they
       agree on the newly reachable addresses, and they need not: those
       addresses were outside r, where mA and mB may differ. To apply
       the theorem to the next step, agreement on the new reachable
       state must come from elsewhere.
     - r is any set that contains the reachable state, so it may be
       bigger. With a bigger r more is assumed (agreement on more
       memory) and more is concluded.
     - It says the same step is possible from mB, not that it is the
       only one. Every result possible from mA is possible from mB. *)
  Theorem thread_confidentiality_reachable r t gs g mA mB gs' g' mA' t' :
    ContainsReachable r mA t ->
    SameOn r mA mB ->
    ThreadStep gs g mA t gs' g' mA' t' ->
    exists mB', ThreadStep gs g mB t gs' g' mB' t' /\ SameOn r mA' mB'.
  Proof.
    intros hreach hsame hstep.
    destruct hstep as [g' m' t' out hex huser | g1 m1 t1 out gs' g' m' t' hex hsr hsys].
    - destruct (exec_transfer r g mA mB t g' m' t' out hreach hsame hex) as (n1 & hexB & hs1).
      exists n1. split; [| exact hs1]. exact (StepUser gs g mB t g' n1 t' out hexB huser).
    - destruct (exec_transfer r g mA mB t g1 m1 t1 out hreach hsame hex) as (n1 & hexB & hs1).
      destruct (after_exec r g mA t g1 m1 t1 out hreach hex) as (hts1 & hsp1).
      pose proof (viewLocal _ layoutOk t1 _ _ (SameOn_sub _ _ _ _ hts1 hs1)) as hv1.
      destruct (sys_transfer r _ m1 n1 m' (viewThread m1 t1) (viewThread m' t')
                  hs1 hsp1 (proj1 hsys) out) as (n' & hsysB & hsn');
        [| exact hsys |].
      { intros cu i ->.
        destruct (execValid _ _ _ _ _ _ _ hex) as (_ & _ & _ & _ & _ & hcall & _).
        exact (proj1 (proj2 hreach) cu i (hcall _ eq_refl)). }
      assert (hts' : SubsetB (trustedStackRegion t') r).
      { intros a ha. apply hts1. unfold trustedStackRegion in *. rewrite hsr in ha. exact ha. }
      pose proof (viewLocal _ layoutOk t' _ _ (SameOn_sub _ _ _ _ hts' hsn')) as hvn'.
      exists n'. split; [| exact hsn'].
      apply (StepSystem gs g mB t g1 n1 t1 out gs' g' n' t' hexB hsr).
      rewrite hv1, hvn'. exact hsysB.
  Qed.

  (* What it is. Take a thread t, with entry o in owns, in a memory m
     that satisfies the invariant for this thread (MemOk m and
     ThreadOk o t m). Take a set of addresses r that contains the
     thread's reachable state. Suppose the thread takes a step, and the
     memory becomes m'.

     Then m and m' are the same outside two sets of addresses
     (SameOutside):
     - r;
     - the stack given to the innermost call (topFrameStack): the
       addresses on the extendable side of the caller's saved stack
       pointer, in the top frame of the trusted stack before the step.

     What it is for. With thread_confidentiality_reachable it says: a
     step of a thread depends only on the thread's reachable state, and
     changes only the thread's reachable state and the stack given to
     the innermost call.

     The second set is there because of a return. On a return the system
     zeroes the whole stack the callee was given. The callee may have
     narrowed or lost its stack pointer by then, so part of that stack
     may no longer be in a cap it can reach. Which addresses are zeroed
     is fixed by the frame, and what is written there is zero, whatever
     the callee did.

     The invariant is used for one thing: an instruction does not change
     the frames, so the top frame when the system transition happens is
     the top frame before the step. *)
  Theorem thread_step_writes r o t gs g m gs' g' m' t' :
    OwnsOk owns -> In o owns -> MemOk owns m -> ThreadOk owns o t m ->
    ContainsReachable r m t ->
    ThreadStep gs g m t gs' g' m' t' ->
    SameOutside m m' (fun a => r a || topFrameStack (viewThread m t) a).
  Proof.
    intros hown hin hmem hok hreach hstep.
    assert (hw : forall m2, SameOutside m m2 r ->
                            SameOutside m m2 (fun a => r a || topFrameStack (viewThread m t) a)).
    { intros m2 h. apply (SameOutside_weaken _ _ _ _ h). intros a ha. rewrite ha. reflexivity. }
    destruct hstep as [g' m' t' out hex huser | g1 m1 t1 out gs' g' m' t' hex hsr hsys].
    - exact (hw _ (exec_writes r g m t g' m' t' out hreach hex)).
    - apply SameOutside_trans with (m2 := m1).
      { exact (hw _ (exec_writes r g m t g1 m1 t1 out hreach hex)). }
      destruct (after_exec r g m t g1 m1 t1 out hreach hex) as (hts1 & hsp1).
      assert (hfr : (viewThread m1 t1).(trustedStack) = (viewThread m t).(trustedStack)).
      { pose proof (exec_same_on owns layoutOk execValid o (trustedStackOf o) g m t g1 m1 t1 out
                      hin hmem hok hex) as hs0.
        destruct (execValid _ _ _ _ _ _ _ hex) as (hsr1 & _).
        apply (tsLocal _ layoutOk t t1 m m1 hsr1).
        unfold trustedStackRegion. rewrite (proj1 hok). apply hs0.
        - destruct hown as [hown1 _]. apply (hown1 o hin).
        - intros a ha. exact (trustedStack_not_stack owns o a hown hin ha). }
      pose proof (sys_writes r _ m1 m' _ _ hts1 hsp1 out hsys) as hso.
      unfold topFrameStack in *. rewrite hfr in hso. exact hso.
  Qed.

  (* What it is. Take a thread t, with entry o in owns, and two memories
     mA and mB that agree on the addresses visible to that thread
     (SameOn (visibleTo o) mA mB). They may differ in any way at the
     hidden addresses: the other threads' stacks and trusted stacks, and
     spill memory.

     Suppose mA satisfies the invariant for this thread (MemOk mA and
     ThreadOk o t mA), and the thread takes a step from mA: the global
     registers become gs' and g', the memory mA', and the thread t'.

     Then the thread can take the same step from mB: with the same new
     global registers gs' and g', the same new thread t', and a new
     memory mB' that agrees with mA' on the addresses visible to the
     thread.

     It follows from thread_confidentiality_reachable with r := visibleTo o.
     MemOk and ThreadOk are used for one thing: every address in every cap
     the thread can reach is in the thread's stack or is shared
     (ReachableCap_infoOk), so it is visible to the thread.

     What it is for. It is the confidentiality property: a thread's step
     does not depend on what is at the hidden addresses. So the thread
     learns nothing of what other threads have in their stacks and
     trusted stacks, nor of what is in spill memory. Whatever those hold,
     the thread's registers, and everything visible to the thread, come
     out the same.

     With thread_isolation, which says the step does not change the
     other threads' memory, a thread neither reads nor writes another
     thread's memory.

     What it does not say:
     - The other threads' registers do not appear at all: ThreadStep
       takes only the one thread t, so its step cannot depend on them.
     - A thread's step may depend on shared memory, globalRegs and
       globalSysRegs, and another thread may have changed them.
     - It is about one step. To repeat it, the invariant must hold after
       the step (thread_invariant_preserved), and mA' and mB' agree on
       the visible addresses, which is the conclusion here.
     - It says the same step is possible from mB, not that it is the
       only one: a step may have more than one result (for example a
       compartment call may fail). Every result possible from mA is
       possible from mB. *)
  Theorem thread_confidentiality o t gs g mA mB gs' g' mA' t' :
    OwnsOk owns -> In o owns -> MemOk owns mA -> ThreadOk owns o t mA ->
    SameOn (visibleTo o) mA mB ->
    ThreadStep gs g mA t gs' g' mA' t' ->
    exists mB', ThreadStep gs g mB t gs' g' mB' t' /\ SameOn (visibleTo o) mA' mB'.
  Proof.
    intros hown hin hmem hok. apply thread_confidentiality_reachable.
    assert (hvis : forall c a, ReachableCap mA (heldAllRegs (viewThread mA t)) c ->
                               (infoOf c).(addrs) a = true -> visibleTo o a = true).
    { intros c a hr ha.
      pose proof (ReachableCap_infoOk owns o mA _ (capsizePos _ layoutOk) hin hmem
                    (RegsOk_infoOk owns _ _ (proj1 (proj2 hok))) c hr) as hcok.
      destruct (okAddrs _ _ _ hcok a ha) as [h | h].
      - apply own_visible. unfold ownB. rewrite h. reflexivity.
      - unfold visibleTo. rewrite (proj2 (sharedBool_spec a) h). apply orb_true_r. }
    split; [| split].
    - intros cu i hr a ha. exact (hvis _ a hr ha).
    - intros cu i hr a ha. exact (hvis _ a hr ha).
    - rewrite (trustedStackRegion_owns owns o t mA hok). intros a ha.
      apply own_visible. apply trustedStack_sub. exact ha.
  Qed.
  (* The same theorem as thread_confidentiality, stated on whole states:
     it assumes ThreadInvariant, the invariant of the full system, of
     the state sA, and has the same structure as thread_isolation. *)
  Theorem thread_confidentiality_based_on_ThreadInvariant sA sA' :
    ThreadInvariant owns sA -> StepThread sA sA' ->
    exists opre o opost pre t t' post,
      owns = opre ++ o :: opost /\ length opre = length pre /\
        sA.(threads) = pre ++ t :: post /\
        sA'.(threads) = pre ++ t' :: post /\
        forall sB preB postB,
          sB.(threads) = preB ++ t :: postB ->
          sB.(globalRegs) = sA.(globalRegs) ->
          sB.(globalSysRegs) = sA.(globalSysRegs) ->
          SameOn (visibleTo o) sA.(mem) sB.(mem) ->
          exists sB',
            StepThread sB sB' /\
              sB'.(threads) = preB ++ t' :: postB /\
              sB'.(globalRegs) = sA'.(globalRegs) /\
              sB'.(globalSysRegs) = sA'.(globalSysRegs) /\
              SameOn (visibleTo o) sA'.(mem) sB'.(mem).
  Proof.
    intros (hown & hmem & hthreads) (pre & t & t' & post & hs & hstep & hs').
    pose proof hthreads as hth. rewrite hs in hth.
    destruct (Forall2_split _ _ _ _ _ hth) as (opre & o & opost & hsplit & hpre & hok & hpost).
    exists opre, o, opost, pre, t, t', post.
    split; [exact hsplit |]. split; [exact (Forall2_length hpre) |].
    split; [exact hs |]. split; [exact hs' |].
    intros sB preB postB hsB hg hgs hsame.
    pose proof (this_In _ _ _ _ hsplit) as hin.
    rewrite <- hg, <- hgs in hstep.
    destruct (thread_confidentiality o t _ _ _ _ _ _ _ t' hown hin hmem hok hsame hstep)
      as (mB' & hstepB & hsameB).
    exists {| mem := mB'; globalRegs := sA'.(globalRegs);
              globalSysRegs := sA'.(globalSysRegs); threads := preB ++ t' :: postB |}.
    split; [| split; [reflexivity | split; [reflexivity | split; [reflexivity | exact hsameB]]]].
    exists preB, t, t', postB. split; [exact hsB | split; [exact hstepB | reflexivity]].
  Qed.
  (* The same theorem as thread_step_writes, stated on whole states: it
     assumes ThreadInvariant, the invariant of the full system, of the
     state s, and has the same structure as thread_isolation. *)
  Theorem thread_step_writes_based_on_ThreadInvariant s s' :
    ThreadInvariant owns s -> StepThread s s' ->
    exists opre o opost pre t t' post,
      owns = opre ++ o :: opost /\ length opre = length pre /\
        s.(threads) = pre ++ t :: post /\
        s'.(threads) = pre ++ t' :: post /\
        forall r,
          ContainsReachable r s.(mem) t ->
          SameOutside s.(mem) s'.(mem)
            (fun a => r a || topFrameStack (viewThread s.(mem) t) a).
  Proof.
    intros (hown & hmem & hthreads) (pre & t & t' & post & hs & hstep & hs').
    pose proof hthreads as hth. rewrite hs in hth.
    destruct (Forall2_split _ _ _ _ _ hth) as (opre & o & opost & hsplit & hpre & hok & hpost).
    exists opre, o, opost, pre, t, t', post.
    split; [exact hsplit |]. split; [exact (Forall2_length hpre) |].
    split; [exact hs |]. split; [exact hs' |].
    intros r hreach.
    pose proof (this_In _ _ _ _ hsplit) as hin.
    exact (thread_step_writes r o t _ _ _ _ _ _ t' hown hin hmem hok hreach hstep).
  Qed.
End ThreadConfidentiality.
