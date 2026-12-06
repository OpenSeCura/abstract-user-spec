From Stdlib Require Import List Bool Lia.
Import ListNotations.
From AbstractUserSpec Require Import Caps Machine ThreadInvariant ThreadIsolation
  ThreadInvariantPreserved.

(* Thread confidentiality: a step of a thread does not depend on memory
   that is hidden from the thread. The theorem, thread_confidentiality,
   is at the end of the file.

   thread_isolation says a step does not change another thread's memory.
   It does not say the step does not read it. This file says that. *)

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

  (* The memory that is ma on the cells with an address in r, and mb
     everywhere else. (When r is made of whole cells.) *)
  Definition mergeMem (r : Addr -> bool) (ma mb : Memory) : Memory :=
    {| readByte := fun a => if r a then ma.(readByte) a else mb.(readByte) a;
       readTag := fun ca => if existsb r (capAddrBytes ca)
                            then ma.(readTag) ca else mb.(readTag) ca |}.

  Lemma merge_SameOn r ma mb : SameOn r ma (mergeMem r ma mb).
  Proof.
    split.
    - intros a ha. cbn. rewrite ha. reflexivity.
    - intros ca (b & hb & hrb). cbn.
      assert (e : existsb r (capAddrBytes ca) = true).
      { apply existsb_exists. exists b. split; assumption. }
      rewrite e. reflexivity.
  Qed.

  Lemma merge_SameOutside r R m1 m1' n1 :
    SameOn r m1 n1 -> SameOutside m1 m1' R -> SameOutside n1 (mergeMem r m1' n1) R.
  Proof.
    intros [hb ht] [hob hot]. split.
    - intros a ha. cbn. destruct (r a) eqn:e; [| reflexivity].
      rewrite <- (hob a ha). symmetry. exact (hb a e).
    - intros ca hca. cbn. destruct (existsb r (capAddrBytes ca)) eqn:e; [| reflexivity].
      rewrite <- (hot ca hca). symmetry. apply ht.
      apply existsb_exists in e. destruct e as (b & hb' & hrb). exists b. split; assumption.
  Qed.

  Lemma merge_Zeroed r R ma mb : SubsetB R r -> Zeroed ma R -> Zeroed (mergeMem r ma mb) R.
  Proof.
    intros hsub hz a ha. destruct (hz a ha) as [h1 h2]. cbn.
    assert (e : existsb r (capAddrBytes (toCapAddr a)) = true).
    { apply existsb_exists. exists a. split; [apply capAddrBytes_spec; reflexivity | exact (hsub a ha)]. }
    rewrite e, (hsub a ha). split; assumption.
  Qed.

  Lemma merge_stores r ts v m1 m1' n1 :
    Aligned r -> SameOn r m1 n1 ->
    SysStores ts m1 v m1' -> SysStores ts n1 v (mergeMem r m1' n1).
  Proof.
    intros hal [hb ht] hst ca d hrd.
    destruct (existsb r (capAddrBytes ca)) eqn:e.
    - pose proof e as e'. apply existsb_exists in e'. destruct e' as (b & hbin & hrb).
      assert (hall : forall a, In a (capAddrBytes ca) -> r a = true).
      { intros a ha. rewrite (hal a b (same_cell ca a b ha hbin)). exact hrb. }
      assert (hsame' : SameCapAddr m1' (mergeMem r m1' n1) ca).
      { split.
        - cbn. rewrite e. reflexivity.
        - intros a ha. cbn. rewrite (hall a ha). reflexivity. }
      rewrite <- (readCap_same _ _ _ hsame') in hrd.
      destruct (hst ca d hrd) as [[hst1 hsb1] | [h | h]];
        [left | right; left; exact h | right; right; exact h].
      split.
      + cbn. rewrite e. rewrite <- hst1. symmetry. apply ht. exists b. split; assumption.
      + intros a ha. cbn. rewrite (hall a ha). rewrite <- (hsb1 a ha). symmetry.
        exact (hb a (hall a ha)).
    - left. split.
      + cbn. rewrite e. reflexivity.
      + intros a ha. cbn. rewrite (existsb_false_In _ _ a e ha). reflexivity.
  Qed.

  (* ---------------------------------------------------------------- *)
  (* An instruction                                                    *)
  (* ---------------------------------------------------------------- *)

  (* If two memories agree on a thread's stack and trusted stack, the
     thread's view is the same in both *)
  Lemma view_same o t m m' :
    ThreadOk owns o t m -> SameOn (ownB o) m m' -> viewThread m' t = viewThread m t.
  Proof.
    intros (htsp & _) hs.
    exact (viewLocal _ layoutOk t _ _ (SameOn_trustedStackRegion o t _ _ htsp hs)).
  Qed.

  Lemma exec_transfer o g mA mB t g1 m1 t1 out :
    In o owns -> MemOk owns mA -> ThreadOk owns o t mA ->
    SameOn (visibleTo o) mA mB ->
    exec g mA t g1 m1 t1 out ->
    exists n1, exec g mB t g1 n1 t1 out /\ SameOn (visibleTo o) m1 n1.
  Proof.
    intros hin hmem hok hsame hex.
    destruct (execValid _ _ _ _ _ _ _ hex) as (_ & _ & _ & _ & _ & _ & hread).
    apply (hread (visibleTo o) mB).
    - intros a p hr.
      destruct (ReachableAddr_ok owns o mA _ a p (capsizePos _ layoutOk) hin hmem
                  (proj1 (proj2 hok)) hr) as [h | h].
      + apply own_visible. unfold ownB. rewrite h. reflexivity.
      + unfold visibleTo. rewrite (proj2 (sharedBool_spec a) h). apply orb_true_r.
    - exact hsame.
    - apply (view_same o); [exact hok |].
      exact (SameOn_sub _ _ _ _ (own_visible o) hsame).
  Qed.

  (* ---------------------------------------------------------------- *)
  (* A system transition                                               *)
  (* ---------------------------------------------------------------- *)

  Section Sys.
    Variable o : ThreadOwns.
    Variable t1 : Thread.
    Variable ts : Addr -> bool.
    (* m1 and n1: the two memories before the transition. m1': the memory
       after the transition from m1. *)
    Variables m1 n1 m1' : Memory.
    Variable v' : ThreadView.
    Hypothesis hok : ThreadOk owns o t1 m1.
    Hypothesis hsame : SameOn (ownB o) m1 n1.

    Local Abbreviation v := (viewThread m1 t1).
    (* The memory after the transition from n1 *)
    Local Abbreviation n1' := (mergeMem (ownB o) m1' n1).

    Lemma canInstall_transfer m m2 cu i ctx :
      SameOn (ownB o) m m2 -> CanInstall m v cu i ctx -> CanInstall m2 v cu i ctx.
    Proof.
      intros hs (h1 & hstk & h3 & h4 & hrd).
      split; [exact h1 | split; [exact hstk | split; [exact h3 | split; [exact h4 |]]]].
      rewrite <- hrd. apply (contextReads _ layoutOk).
      apply (SameOn_sub (ownB o)); [| exact hs].
      intros a ha. unfold ownB. rewrite (stack_cap_sub owns o t1 m1 cu i hok hstk a ha). reflexivity.
    Qed.

    Lemma sysReturn_transfer forced :
      SysReturn ts m1 v m1' v' forced -> SysReturn ts n1 v n1' v' forced.
    Proof.
      intros (f & rest & hts & h1 & h2 & h3 & h4 & h5 & hz & hso). exists f, rest.
      do 6 (split; [assumption |]). split.
      - apply merge_Zeroed; [| exact hz]. intros a ha.
        destruct hok as (_ & _ & hframes). rewrite hts in hframes.
        inversion hframes as [| ? ? (_ & _ & _ & hsub) _]; subst.
        unfold ownB. rewrite (hsub a (stackExtendRegionSp_region _ _ ha)). reflexivity.
      - exact (merge_SameOutside _ _ _ _ _ hsame hso).
    Qed.

    Lemma sys_transfer out :
      OwnsOk owns -> In o owns ->
      (forall r, out = CompartmentCall r -> SameOn (infoOf r).(addrs) m1 n1) ->
      SysStep ts m1 v m1' v' out -> SysStep ts n1 v n1' v' out.
    Proof.
      intros hown hin hentry [hst hsys]. split.
      { exact (merge_stores _ _ _ _ _ _ (Aligned_ownB owns o hown hin) hsame hst). }
      destruct out as [| | | entryRef | | cause value]; cbn in hsys |- *; try contradiction.
      - destruct hsys as [hcall | [(e & hfail) | hret]].
        + left.
          destruct hcall as (rcu & ri & comp & e & heq & hre & hcs & hroom & hz & hso & hent & hts').
          exists rcu, ri, comp, e. split; [exact heq |]. split.
          { rewrite <- hre. apply (entryReads _ layoutOk). exact (hentry _ eq_refl). }
          split; [exact hcs |]. split; [exact hroom |]. split.
          { apply merge_Zeroed; [| exact hz].
            destruct hcs as (cu & i & cu' & i' & hstk & hsp' & _ & _ & _ & hsub & _).
            rewrite hsp'. cbn. intros a ha.
            pose proof (hsub a ha) as hx. unfold stackExtendRegion in hx.
            apply andb_true_iff in hx. unfold ownB.
            rewrite (stack_cap_sub owns o t1 m1 cu i hok hstk a (proj1 hx)). reflexivity. }
          split; [exact (merge_SameOutside _ _ _ _ _ hsame hso) |]. split; assumption.
        + right. left. exists e. destruct hfail as (a1 & a2 & a3 & a4 & a5 & hso).
          do 5 (split; [assumption |]). exact (merge_SameOutside _ _ _ _ _ hsame hso).
        + right. right. exact (sysReturn_transfer true hret).
      - destruct hsys as (f & rest & hts & hsys). exists f, rest. split; [exact hts |].
        destruct (handling f).
        + destruct hsys as [hinst | [hno hret]].
          * left. destruct hinst as (cu & i & ctx & hcan & h2 & h3 & h4 & hso).
            exists cu, i, ctx. split; [exact (canInstall_transfer _ _ cu i ctx hsame hcan) |].
            do 3 (split; [assumption |]). exact (merge_SameOutside _ _ _ _ _ hsame hso).
          * right. split.
            -- intros (cu & i & ctx & hcan). apply hno. exists cu, i, ctx.
               exact (canInstall_transfer _ _ cu i ctx (SameOn_sym _ _ _ hsame) hcan).
            -- exact (sysReturn_transfer true hret).
        + exact (sysReturn_transfer false hsys).
      - destruct hsys as [hful | [hless | hunw]].
        + left.
          destruct hful as (f & rest & h & cu & i & cu' & i' & ctx & a1 & a2 & a3 & hstk & hsp'
                            & hequiv & a7 & hrd & a9 & a10 & a11 & a12 & hso).
          exists f, rest, h, cu, i, cu', i', ctx. do 7 (split; [assumption |]). split.
          { rewrite <- hrd. apply (contextReads _ layoutOk).
            apply (SameOn_sub (ownB o)); [| apply merge_SameOn].
            intros a ha. unfold ownB.
            rewrite (stack_cap_sub owns o t1 m1 cu i hok hstk a (addrsLe _ _ (proj1 hequiv) a ha)).
            reflexivity. }
          do 4 (split; [assumption |]). exact (merge_SameOutside _ _ _ _ _ hsame hso).
        + right. left. destruct hless as (f & rest & h & a1 & a2 & a3 & a4 & a5 & a6 & a7 & hso).
          exists f, rest, h. do 7 (split; [assumption |]).
          exact (merge_SameOutside _ _ _ _ _ hsame hso).
        + right. right. destruct hunw as (f & rest & a1 & a2 & hret). exists f, rest.
          split; [assumption | split; [assumption | exact (sysReturn_transfer true hret)]].
    Qed.
  End Sys.

  (* ---------------------------------------------------------------- *)
  (* Confidentiality                                                   *)
  (* ---------------------------------------------------------------- *)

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
    intros hown hin hmem hok hsame hstep.
    destruct (in_split o owns hin) as (opre & opost & hsplit).
    destruct hstep as [g' m' t' out hex huser | g1 m1 t1 out gs' g' m' t' hex hsr hsys].
    - destruct (exec_transfer o g mA mB t g' m' t' out hin hmem hok hsame hex) as (n1 & hexB & hs1).
      exists n1. split; [| exact hs1]. exact (StepUser gs g mB t g' n1 t' out hexB huser).
    - destruct (exec_transfer o g mA mB t g1 m1 t1 out hin hmem hok hsame hex) as (n1 & hexB & hs1).
      pose proof (exec_MemOk owns layoutOk execValid opre o opost g mA t g1 m1 t1 out
                    hown hsplit hmem hok hex) as hmem1.
      pose proof (exec_ThreadOk owns layoutOk execValid o g mA t g1 m1 t1 out hown hin hmem hok hex)
        as hok1.
      pose proof (SameOn_sub _ _ _ _ (own_visible o) hs1) as hs1O.
      pose proof (view_same o t1 m1 n1 hok1 hs1O) as hv1.
      set (n' := mergeMem (ownB o) m' n1).
      assert (htsp' : viewVal t'.(trustedStackCapReg) = inl o.(trustedStackCap)).
      { rewrite hsr. exact (proj1 hok1). }
      pose proof (viewLocal _ layoutOk t' m' n'
                    (SameOn_trustedStackRegion o t' _ _ htsp' (merge_SameOn (ownB o) m' n1))) as hvn'.
      pose proof (sys_same_outside owns o t1 m1 m' _ out hok1 hsys) as hso.
      exists n'. split.
      + apply (StepSystem gs g mB t g1 n1 t1 out gs' g' n' t' hexB hsr).
        rewrite hv1, hvn'.
        apply (sys_transfer o t1 _ m1 n1 m' _ hok1 hs1O out hown hin); [| exact hsys].
        intros r ->.
        destruct (execValid _ _ _ _ _ _ _ hex) as (_ & _ & _ & _ & _ & hcall & _).
        pose proof (ReachableCap_ok owns o mA _ (capsizePos _ layoutOk) hin hmem
                      (proj1 (proj2 hok)) r (hcall r eq_refl)) as hrok.
        apply (SameOn_sub (visibleTo o)); [| exact hs1].
        intros a ha. destruct (okAddrs _ _ _ hrok a ha) as [h | h].
        * apply own_visible. unfold ownB. rewrite h. reflexivity.
        * unfold visibleTo. rewrite (proj2 (sharedBool_spec a) h). apply orb_true_r.
      + apply SameOn_union; [apply merge_SameOn |].
        pose proof (Aligned_sharedBool hown) as hal.
        assert (hdis : forall a, sharedBool a = true -> ownB o a = false).
        { intros a. exact (sharedBool_not_own o a hin). }
        apply SameOn_trans with (m2 := m1).
        { apply SameOn_sym. exact (SameOutside_SameOn (ownB o) sharedBool m1 m' hso hal hdis). }
        apply SameOn_trans with (m2 := n1).
        { apply (SameOn_sub (visibleTo o)); [| exact hs1].
          intros a ha. unfold visibleTo. rewrite ha. apply orb_true_r. }
        exact (SameOutside_SameOn (ownB o) sharedBool n1 n'
                 (merge_SameOutside _ _ _ _ _ hs1O hso) hal hdis).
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
End ThreadConfidentiality.
