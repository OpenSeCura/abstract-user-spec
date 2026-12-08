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
     memory the thread may read (ContainsReadable). It is the main one.
   - thread_step_writes: a step changes only the memory the thread may
     write (ContainsWritable) and the stack given to the innermost call.
   - thread_confidentiality: the first theorem, with the memory the
     thread may read replaced by everything visible to the thread
     (visibleTo). Unlike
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
  (* What is assumed of every system transition (Machine.v) *)
  Hypothesis sysValid : SysValid.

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

  Lemma SameOutside_trans R m1 m2 m3 :
    SameOutside m1 m2 R -> SameOutside m2 m3 R -> SameOutside m1 m3 R.
  Proof.
    intros [hb1 ht1] [hb2 ht2]. split.
    - intros a ha. rewrite (hb1 a ha). exact (hb2 a ha).
    - intros ca hca. rewrite (ht1 ca hca). exact (ht2 ca hca).
  Qed.

  (* ---------------------------------------------------------------- *)
  (* What a step may read and write                                    *)
  (* ---------------------------------------------------------------- *)

  (* What it is. The set of addresses r contains what a step of thread
     t in memory m may write. "Can reach" below is ReachableCap, from
     the caps in the thread's registers and its program counter. r has:
     1. every address in every unsealed cap the thread can reach that
        has the Store permission. An instruction writes there;
     2. every address of the thread's trusted stack. The system writes
        the frames there.
     r may have more addresses than these.

     When the thread enters the system, the system also writes through
     the stack pointer: it zeroes the stack it gives a callee, and it
     spills a fault context. It does so only if the stack pointer has
     the Store permission (StackCap), so 1 has those addresses.

     Not required: addresses in a cap without the Store permission, and
     addresses in any sealed cap. Nothing is written through those in
     this step.

     What it is for. With the stack of the innermost call, it is the
     memory a step of the thread may change (thread_step_writes). *)
  Definition ContainsWritable (r : Addr -> bool) (m : Memory) (t : Thread) : Prop :=
    (forall cu i, ReachableCap m (heldAllRegs (viewThread m t)) (Unsealed cu i) ->
                  hasPerm i Perm.Store -> SubsetB i.(addrs) r) /\
      SubsetB (trustedStackRegion t) r.

  (* After an instruction, the trusted stack and the addresses in the
     stack pointer, if it is a stack cap, are still in r *)
  Lemma after_exec r g m t g1 m1 t1 out :
    ContainsWritable r m t -> exec g m t = (g1, m1, t1, out) ->
    SubsetB (trustedStackRegion t1) r /\
      forall cu i,
        StackCap (viewThread m1 t1).(regContext).(crossCompartmentSaves).(stackPtr) cu i ->
        SubsetB i.(addrs) r.
  Proof.
    intros (hstore & hts) hex.
    destruct (execValid _ _ _ _ _ _ _ hex) as (hsr & _ & _ & hregs & _).
    split.
    - intros a ha. apply hts. unfold trustedStackRegion in *. rewrite hsr in ha. exact ha.
    - intros cu i (e & _ & _ & _ & hst & _). apply (hstore cu i); [| exact hst].
      apply hregs. unfold heldNonPccRegs, regList, savedList. rewrite e. left. reflexivity.
  Qed.

  (* ---------------------------------------------------------------- *)
  (* An instruction                                                    *)
  (* ---------------------------------------------------------------- *)

  (* What it is. The sets of addresses rb and rt contain what a step of
     thread t in memory m may read: rb the bytes, rt the tags. "Can
     reach" below is ReachableCap, from the caps in the thread's
     registers and its program counter.
     1. rb has every address in every unsealed cap the thread can reach
        that has the Load permission. An instruction reads bytes there.
     2. rb has every address in the program counter, if it can be
        fetched through (Fetchable). The instruction is fetched from
        there.
     3. rt has every address in every unsealed cap the thread can reach
        that has the Load and LoadCap permissions. An instruction reads
        tags there.
     4. rb and rt have every address in every cap the thread can reach
        that is sealed with the export key. On a compartment call the
        system reads the export table there (readEntry).
     5. rb and rt have every address of the thread's trusted stack. The
        system reads the frames there.
     rb and rt may have more addresses than these.

     When the thread enters the system, the system also reads a fault
     context through the stack pointer. It does so only if the stack
     pointer has the Load and LoadCap permissions (StackCap), so 1 and
     3 have those addresses.

     Not required: addresses in a cap without the Load permission, and
     addresses in a sentry or in a cap sealed with a key the thread
     cannot unseal with. Nothing is read through those in this step.

     What it is for. It is the memory a step of the thread may depend
     on (thread_confidentiality_reachable). *)
  Definition ContainsReadable (rb rt : Addr -> bool) (m : Memory) (t : Thread) : Prop :=
    (forall cu i, ReachableCap m (heldAllRegs (viewThread m t)) (Unsealed cu i) ->
                  hasPerm i Perm.Load -> SubsetB i.(addrs) rb) /\
      (Fetchable (viewThread m t).(pcc) ->
       SubsetB (region (viewThread m t).(pcc)) rb) /\
      (forall cu i, ReachableCap m (heldAllRegs (viewThread m t)) (Unsealed cu i) ->
                    hasPerm i Perm.Load -> hasPerm i Perm.LoadCap -> SubsetB i.(addrs) rt) /\
      (forall cu i, ReachableCap m (heldAllRegs (viewThread m t)) (Sealed (inr exportKey) cu i) ->
                    SubsetB i.(addrs) rb /\ SubsetB i.(addrs) rt) /\
      (SubsetB (trustedStackRegion t) rb /\ SubsetB (trustedStackRegion t) rt).

  Lemma SameBytesTags_sub rb rt r m m' :
    SubsetB r rb -> SubsetB r rt -> SameBytesTags rb rt m m' -> SameOn r m m'.
  Proof.
    intros hb ht [h1 h2]. split.
    - intros a ha. exact (h1 a (hb a ha)).
    - intros ca (b & hin & hrb). apply h2. exists b. split; [exact hin | exact (ht b hrb)].
  Qed.

  Lemma exec_transfer rb rt g mA mB t g1 m1 t1 out :
    ContainsReadable rb rt mA t -> SameBytesTags rb rt mA mB ->
    exec g mA t = (g1, m1, t1, out) ->
    exists n1, exec g mB t = (g1, n1, t1, out) /\ SameBytesTags rb rt m1 n1.
  Proof.
    intros (hload & hpc & htag & _ & htsb & htst) hsame hex.
    destruct (execValid _ _ _ _ _ _ _ hex) as (_ & _ & _ & _ & _ & _ & hread & _).
    apply (hread rb rt mB).
    - intros a (cu & i & hr & hp & ha). exact (hload cu i hr hp a ha).
    - exact hpc.
    - exact htag.
    - exact hsame.
    - exact (viewLocal _ layoutOk t _ _ (SameBytesTags_sub _ _ _ _ _ htsb htst hsame)).
  Qed.

  (* After an instruction, the trusted stack and the addresses in the
     stack pointer, if it is a stack cap, are still in rb and rt *)
  Lemma after_exec_readable rb rt g m t g1 m1 t1 out :
    ContainsReadable rb rt m t -> exec g m t = (g1, m1, t1, out) ->
    (SubsetB (trustedStackRegion t1) rb /\ SubsetB (trustedStackRegion t1) rt) /\
      forall cu i,
        StackCap (viewThread m1 t1).(regContext).(crossCompartmentSaves).(stackPtr) cu i ->
        SubsetB i.(addrs) rb /\ SubsetB i.(addrs) rt.
  Proof.
    intros (hload & _ & htag & _ & hts) hex.
    destruct (execValid _ _ _ _ _ _ _ hex) as (hsr & _ & _ & hregs & _).
    split.
    - unfold trustedStackRegion in *. rewrite hsr. exact hts.
    - intros cu i (e & _ & hl & hlc & _).
      assert (hr : ReachableCap m (heldAllRegs (viewThread m t)) (Unsealed cu i)).
      { apply hregs. unfold heldNonPccRegs, regList, savedList. rewrite e. left. reflexivity. }
      split; [exact (hload cu i hr hl) | exact (htag cu i hr hl hlc)].
  Qed.

  (* An instruction changes memory only at addresses in r *)
  Lemma exec_writes r g m t g1 m1 t1 out :
    ContainsWritable r m t -> exec g m t = (g1, m1, t1, out) -> SameOutside m m1 r.
  Proof.
    intros (hun & _) hex.
    destruct (execValid _ _ _ _ _ _ _ hex) as (_ & _ & (hcap & hdata & htag) & _).
    split.
    - intros a ha. destruct (hdata a) as [h | (cu & i & hr & hp & hia)]; [exact h |].
      rewrite (hun cu i hr hp a hia) in ha. discriminate.
    - intros ca hca. destruct (readTag m1 ca) eqn:e1.
      + assert (hrd : readCap m1 ca = Some (decode (readCapBytes m1 ca))).
        { unfold readCap. rewrite e1. reflexivity. }
        destruct (hcap ca _ hrd) as [[ht _] | (_ & cu & i & hr & hp & _ & hcov & _)].
        * rewrite ht. exact e1.
        * exfalso. destruct (cell_nonempty ca (capsizePos _ layoutOk)) as (b & hb).
          pose proof (hun cu i hr hp b (hcov b hb)) as hx. rewrite (hca b hb) in hx. discriminate.
      + destruct (readTag m ca) eqn:e0; [| reflexivity].
        destruct (htag ca e0) as [h | (a & ha & cu & i & hr & hp & hia)].
        * rewrite h in e1. discriminate.
        * pose proof (hun cu i hr hp a hia) as hx. rewrite (hca a ha) in hx. discriminate.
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
    (* m1 and m1': the memory before and after the transition. v and v':
       the view before and after. *)
    Variables m1 m1' : Memory.
    Variables v v' : ThreadView.
    Hypothesis hts : SubsetB ts r.
    Hypothesis stackCap_sub : forall cu i,
        StackCap v.(regContext).(crossCompartmentSaves).(stackPtr) cu i -> SubsetB i.(addrs) r.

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
      destruct out as [entryRef | | cause value]; cbn in hsys; try contradiction.
      - destruct hsys as [hcall | [(e & hfail) | hr]].
        + destruct hcall as (rcu & ri & comp & e & _ & _ & hcs & _ & _ & hso & _).
          apply (hw _ hso). intros a ha. apply orb_true_iff in ha. destruct ha as [ha | ha].
          * exact (hts a ha).
          * destruct hcs as (cu & i & _ & _ & hstk & _).
            rewrite (proj1 hstk) in ha. cbn in ha. unfold stackExtendRegion in ha.
            apply andb_true_iff in ha. exact (stackCap_sub cu i hstk a (proj1 ha)).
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

  (* What it is. Take a thread t and two sets of addresses rb and rt
     that contain what a step of the thread may read in memory mA: rb
     the bytes, rt the tags (ContainsReadable rb rt mA t). Take another
     memory mB that agrees with mA on the bytes at rb and the tags at rt
     (SameBytesTags). It may differ in any way elsewhere.

     Suppose the thread takes a step from mA: globalRegs
     becomes g', the memory mA', and the thread t'.

     Then the thread takes the same step from mB: with the same new
     globalRegs g', the same new thread t', and a new
     memory mB' that agrees with mA' on the bytes at rb and the tags at
     rt.

     What it is for. It says a step of a thread depends only on its
     registers and on the memory it may read: bytes through a cap with
     the Load permission, tags through a cap with Load and LoadCap, the
     instruction through the program counter, and what the system
     reads for it (its trusted stack, its stack, the export table). In
     particular a step does not depend on:
     - memory in a cap the thread has without the Load permission (for
       example a write-only cap);
     - memory of the thread's own stack that the running compartment
       has no cap to;
     - shared memory that it has no cap to, such as another
       compartment's globals.

     It does not assume the invariant. It uses only what is assumed of
     instructions (ExecValid), of system transitions (SysValid) and of
     the readers (LayoutOk).

     thread_confidentiality below is this theorem with rb and rt both
     being all the addresses visible to the thread.

     What it does not say:
     - It is about one step, and it cannot always be repeated. After the
       step, the thread may be able to read addresses that are not in rb
       or rt: a compartment call makes the callee's code and globals
       reachable, a return makes the caller's registers reachable again,
       and a jump to a sentry makes the code the sentry seals reachable. The
       conclusion says mA' and mB' agree at rb and rt. It does not say
       they agree on the newly readable addresses, and they need not:
       those addresses were outside rb and rt, where mA and mB may
       differ. To apply the theorem to the next step, agreement on the
       newly readable memory must come from elsewhere.
     - rb and rt are any sets that contain what may be read, so they may
       be bigger. With bigger sets more is assumed (agreement on more
       memory) and more is concluded.

     A step has one result (exec and sys are functions), so the step
     from mB is the only one. *)
  Theorem thread_confidentiality_reachable rb rt t g mA mB g' mA' t' :
    ContainsReadable rb rt mA t ->
    SameBytesTags rb rt mA mB ->
    ThreadStep g mA t g' mA' t' ->
    exists mB', ThreadStep g mB t g' mB' t' /\ SameBytesTags rb rt mA' mB'.
  Proof.
    intros hreach hsame hstep.
    destruct hstep as [g' m' t' out hex | g1 m1 t1 out g' m' t' hex hsysf].
    2: destruct (sysValid _ _ _ _ _ _ _ hsysf) as (hsr & hsys & hsysread).
    - destruct (exec_transfer rb rt g mA mB t g' m' t' _ hreach hsame hex) as (n1 & hexB & hs1).
      exists n1. split; [| exact hs1]. exact (StepUser g mB t g' n1 t' _ hexB).
    - destruct (exec_transfer rb rt g mA mB t g1 m1 t1 _ hreach hsame hex) as (n1 & hexB & hs1).
      destruct (after_exec_readable rb rt g mA t g1 m1 t1 _ hreach hex) as (hts1 & hsp1).
      destruct (hsysread rb rt n1 hts1 hsp1) as (n' & hsysB & hsn'); [| exact hs1 |].
      { intros cu i ->.
        destruct (execValid _ _ _ _ _ _ _ hex) as (_ & _ & _ & _ & _ & hcall & _).
        destruct hreach as (_ & _ & _ & hent & _).
        exact (hent cu i (hcall _ eq_refl)). }
      exists n'. split; [| exact hsn'].
      exact (StepSystem g mB t g1 n1 t1 out g' n' t' hexB hsysB).
  Qed.

  (* What it is. Take a thread t, with entry o in owns, in a memory m
     that satisfies the invariant for this thread (MemOk m and
     ThreadOk o t m). Take a set of addresses r that contains what
     a step of the thread may write (ContainsWritable r m t). Suppose
     the thread takes a step, and the memory becomes m'.

     Then m and m' are the same outside two sets of addresses
     (SameOutside):
     - r;
     - the stack given to the innermost call (topFrameStack): the
       addresses on the extendable side of the caller's saved stack
       pointer, in the top frame of the trusted stack before the step.

     What it is for. It says a step of a thread changes only the
     memory it may write (through a cap with the Store permission,
     and what the system writes for it: its trusted stack and its
     stack) and the stack given to the innermost call. In particular a
     step does not change memory in a cap the thread has without the
     Store permission (for example a read-only cap).

     The second set is there because of a return. On a return the system
     zeroes the whole stack the callee was given. The callee may have
     narrowed or lost its stack pointer by then, so part of that stack
     may no longer be in a cap it can reach. Which addresses are zeroed
     is fixed by the frame, and what is written there is zero, whatever
     the callee did.

     The invariant is used for one thing: an instruction does not change
     the frames, so the top frame when the system transition happens is
     the top frame before the step. *)
  Theorem thread_step_writes r o t g m g' m' t' :
    OwnsOk owns -> In o owns -> MemOk owns m -> ThreadOk owns o t m ->
    ContainsWritable r m t ->
    ThreadStep g m t g' m' t' ->
    SameOutside m m' (fun a => r a || topFrameStack (viewThread m t) a).
  Proof.
    intros hown hin hmem hok hreach hstep.
    assert (hw : forall m2, SameOutside m m2 r ->
                            SameOutside m m2 (fun a => r a || topFrameStack (viewThread m t) a)).
    { intros m2 h. apply (SameOutside_weaken _ _ _ _ h). intros a ha. rewrite ha. reflexivity. }
    destruct hstep as [g' m' t' out hex | g1 m1 t1 out g' m' t' hex hsysf].
    2: destruct (sysValid _ _ _ _ _ _ _ hsysf) as (hsr & hsys & hsysread).
    - exact (hw _ (exec_writes r g m t g' m' t' _ hreach hex)).
    - apply SameOutside_trans with (m2 := m1).
      { exact (hw _ (exec_writes r g m t g1 m1 t1 _ hreach hex)). }
      destruct (after_exec r g m t g1 m1 t1 _ hreach hex) as (hts1 & hsp1).
      assert (hfr : (viewThread m1 t1).(trustedStack) = (viewThread m t).(trustedStack)).
      { pose proof (exec_same_on owns layoutOk execValid o (trustedStackOf o) g m t g1 m1 t1 _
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
     ThreadOk o t mA), and the thread takes a step from mA: globalRegs
     becomes g', the memory mA', and the thread t'.

     Then the thread can take the same step from mB: with the same new
     globalRegs g', the same new thread t', and a new
     memory mB' that agrees with mA' on the addresses visible to the
     thread.

     It follows from thread_confidentiality_reachable with rb and rt both
     visibleTo o.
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
     - A thread's step may depend on shared memory and globalRegs, and
       another thread may have changed them.
     - It is about one step. To repeat it, the invariant must hold after
       the step (thread_invariant_preserved), and mA' and mB' agree on
       the visible addresses, which is the conclusion here.

     A step has one result (exec and sys are functions), so the step
     from mB is the only one. *)
  Theorem thread_confidentiality o t g mA mB g' mA' t' :
    OwnsOk owns -> In o owns -> MemOk owns mA -> ThreadOk owns o t mA ->
    SameOn (visibleTo o) mA mB ->
    ThreadStep g mA t g' mA' t' ->
    exists mB', ThreadStep g mB t g' mB' t' /\ SameOn (visibleTo o) mA' mB'.
  Proof.
    intros hown hin hmem hok.
    apply (thread_confidentiality_reachable (visibleTo o) (visibleTo o)).
    assert (hvis : forall c, ReachableCap mA (heldAllRegs (viewThread mA t)) c ->
                             SubsetB (infoOf c).(addrs) (visibleTo o)).
    { intros c hr a ha.
      pose proof (ReachableCap_infoOk owns o mA _ (capsizePos _ layoutOk) hin hmem
                    (RegsOk_infoOk owns _ _ (proj1 (proj2 hok))) c hr) as hcok.
      destruct (okAddrs _ _ _ hcok a ha) as [h | h].
      - apply own_visible. unfold ownB. rewrite h. reflexivity.
      - unfold visibleTo. rewrite (proj2 (sharedBool_spec a) h). apply orb_true_r. }
    assert (hts : SubsetB (trustedStackRegion t) (visibleTo o)).
    { rewrite (trustedStackRegion_owns owns o t mA hok). intros a ha.
      apply own_visible. apply trustedStack_sub. exact ha. }
    split; [| split; [| split; [| split]]].
    - intros cu i hr _. exact (hvis _ hr).
    - intros (cu & i & e & _). rewrite e. apply (hvis (Unsealed cu i)). apply Refl. left. exact e.
    - intros cu i hr _ _. exact (hvis _ hr).
    - intros cu i hr. split; exact (hvis _ hr).
    - split; exact hts.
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
          SameOn (visibleTo o) sA.(mem) sB.(mem) ->
          exists sB',
            StepThread sB sB' /\
              sB'.(threads) = preB ++ t' :: postB /\
              sB'.(globalRegs) = sA'.(globalRegs) /\
              SameOn (visibleTo o) sA'.(mem) sB'.(mem).
  Proof.
    intros (hown & hmem & hthreads) (pre & t & t' & post & hs & hstep & hs').
    pose proof hthreads as hth. rewrite hs in hth.
    destruct (Forall2_split _ _ _ _ _ hth) as (opre & o & opost & hsplit & hpre & hok & hpost).
    exists opre, o, opost, pre, t, t', post.
    split; [exact hsplit |]. split; [exact (Forall2_length hpre) |].
    split; [exact hs |]. split; [exact hs' |].
    intros sB preB postB hsB hg hsame.
    pose proof (this_In _ _ _ _ hsplit) as hin.
    rewrite <- hg in hstep.
    destruct (thread_confidentiality o t _ _ _ _ _ t' hown hin hmem hok hsame hstep)
      as (mB' & hstepB & hsameB).
    exists {| mem := mB'; globalRegs := sA'.(globalRegs);
              threads := preB ++ t' :: postB |}.
    split; [| split; [reflexivity | split; [reflexivity | exact hsameB]]].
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
          ContainsWritable r s.(mem) t ->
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
    exact (thread_step_writes r o t _ _ _ _ t' hown hin hmem hok hreach hstep).
  Qed.
End ThreadConfidentiality.
