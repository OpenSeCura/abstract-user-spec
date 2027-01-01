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
From AbstractUserSpec Require Import Caps Machine ThreadInvariant ThreadIsolation
  ThreadInvariantPreserved.

(* Noninterference and confidentiality of a thread, for one step.
   Noninterference: a step of a thread does not depend on memory that is
   hidden from the thread. Confidentiality: what a thread has does not
   affect a step of anything else.

   thread_step_isolation says a step does not change another thread's
   memory. It does not say the step does not read it. This file says that.

   The theorems, in the order they appear, after the helper lemmas:
   - thread_step_noninterference_reachable: a step depends only on the
     memory that the thread may load from or fetch instructions from, or
     that the system reads for it (DependsOn). It is the main one.
   - thread_step_writes: a step changes only the memory the thread may
     write (ContainsWritable) and the stack given to the innermost call.
     (EverWrites.v has versions for any number of steps.)
   - thread_step_noninterference: the first theorem, with that memory
     replaced by everything visible to the thread (visibleTo). Unlike
     the first, it can be applied step after step. (EverReach.v has a
     version of the first for any number of steps of one thread, and
     GroupEverReach.v for any number of steps of several threads and
     external events.)
   - thread_step_noninterference_based_on_ThreadInvariant: the same as
     thread_step_noninterference, stated on whole state invariants;
   - thread_step_writes_based_on_ThreadInvariant: the same as
     thread_step_writes, stated on whole state invariants;
   - other_thread_not_read: a step of a thread does not depend on
     another thread's memory;
   - external_step_confidentiality: an external event does not depend on a
     thread's state (its registers, its stack and its trusted stack);
   - thread_step_confidentiality: the two above as one theorem, for any
     step that is not a step of that thread;
   - thread_confidentiality: the same for any number of steps. *)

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
  (* What is assumed of every device (Machine.v) *)
  Hypothesis deviceValid : DeviceValid.

  (* The address a is shared: SharedAddr, as a bool *)
  Definition sharedBool (a : Addr) : bool :=
    negb (spillMem a) && forallb (fun o => negb (threadMemOf o a)) owns.

  (* What it is. The addresses visible to the thread with entry o in
     owns:
     - the thread's stack;
     - the thread's trusted stack. The thread has no cap with an address
       in it, but the system reads and writes the frames there when the
       thread enters the system;
     - every shared address.

     Every other address is hidden from the thread: the stacks and
     trusted stacks of the other threads, and spill memory.

     What it is for. thread_step_noninterference says a step of the thread
     depends only on memory at visible addresses. *)
  Definition visibleTo (o : ThreadOwns) : Addr -> bool :=
    fun a => threadMemOf o a || sharedBool a.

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

  Lemma WholeCells_sharedBool : OwnsOk owns -> WholeCells sharedBool.
  Proof.
    intros hown a b hab. apply eq_true_iff_eq. rewrite !sharedBool_spec. unfold SharedAddr.
    rewrite (spillWhole _ layoutOk a b hab). split.
    - intros [h1 h2]. split; [exact h1 |]. intros o hin.
      rewrite <- (WholeCells_threadMemOf owns o hown hin a b hab). exact (h2 o hin).
    - intros [h1 h2]. split; [exact h1 |]. intros o hin.
      rewrite (WholeCells_threadMemOf owns o hown hin a b hab). exact (h2 o hin).
  Qed.

  Lemma sharedBool_not_own o a : In o owns -> sharedBool a = true -> threadMemOf o a = false.
  Proof. intros hin h. apply sharedBool_spec in h. exact (proj2 h o hin). Qed.

  Lemma threadMemOf_visible o a : threadMemOf o a = true -> visibleTo o a = true.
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
    (pcInSysCode (viewThread m t).(pcc) = false ->
     pcHasSystem (viewThread m t).(pcc) = false) ->
    ContainsWritable r m t -> exec g m t = (g1, m1, t1, out) ->
    SubsetB (trustedStackRegion t1) r /\
      forall cu i,
        StackCap (viewThread m1 t1).(regContext).(crossCompartmentSaves).(stackPtr) cu i ->
        SubsetB i.(addrs) r.
  Proof.
    intros hnosys (hstore & hts) hex.
    destruct (execValid _ _ _ _ _ _ _ hnosys hex) as (hsr & _ & _ & hregs & _).
    split.
    - intros a ha. apply hts. unfold trustedStackRegion in *. rewrite hsr in ha. exact ha.
    - intros cu i (e & _ & _ & _ & hst & _). apply (hstore cu i); [| exact hst].
      apply hregs. unfold heldNonPccRegs, regList, savedList. rewrite e. left. reflexivity.
  Qed.

  (* ---------------------------------------------------------------- *)
  (* An instruction                                                    *)
  (* ---------------------------------------------------------------- *)

  (* What it is. The sets of addresses rb and rt contain what a step of
     thread t in memory m may depend on: rb the bytes, rt the tags.
     These are what the step may load, what it may fetch as
     instructions, and what the system reads for it. "Can reach" below
     is ReachableCap, from the caps in the thread's registers and its
     program counter.
     1. rb has every address in every unsealed cap the thread can reach
        that has the Load permission. An instruction loads bytes there.
     2. rb has every address in the program counter, if it can be
        fetched through (Fetchable). The instruction is fetched from
        there. The thread does not get these bytes in a register, but
        what the step does depends on them.
     3. rt has every address in every unsealed cap the thread can reach
        that has the Load and LoadCap permissions. An instruction loads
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
     cannot unseal with. Nothing is loaded or fetched through those in
     this step.

     What it is for. It is the memory a step of the thread may depend
     on (thread_step_noninterference_reachable). *)
  Definition DependsOn (rb rt : Addr -> bool) (m : Memory) (t : Thread) : Prop :=
    (forall cu i, ReachableCap m (heldForExec (viewThread m t)) (Unsealed cu i) ->
                  hasPerm i Perm.Load -> SubsetB i.(addrs) rb) /\
      (Fetchable (viewThread m t).(pcc) ->
       SubsetB (region (viewThread m t).(pcc)) rb) /\
      (forall cu i, ReachableCap m (heldForExec (viewThread m t)) (Unsealed cu i) ->
                    hasPerm i Perm.Load -> hasPerm i Perm.LoadCap -> SubsetB i.(addrs) rt) /\
      (forall cu i, ReachableCap m (heldForExec (viewThread m t)) (Sealed (inr exportKey) cu i) ->
                    SubsetB i.(addrs) rb /\ SubsetB i.(addrs) rt) /\
      (SubsetB (trustedStackRegion t) rb /\ SubsetB (trustedStackRegion t) rt).

  Lemma exec_transfer rb rt g mA mB t g1 m1 t1 out :
    (pcInSysCode (viewThread mA t).(pcc) = false ->
     pcHasSystem (viewThread mA t).(pcc) = false) ->
    DependsOn rb rt mA t -> SameBytesTags rb rt mA mB ->
    exec g mA t = (g1, m1, t1, out) ->
    exists n1, exec g mB t = (g1, n1, t1, out) /\ SameBytesTags rb rt m1 n1.
  Proof.
    intros hnosys (hload & hpc & htag & _ & htsb & htst) hsame hex.
    destruct (execValid _ _ _ _ _ _ _ hnosys hex) as (_ & _ & _ & _ & _ & _ & hread & _).
    apply (hread rb rt mB).
    - intros a (cu & i & hr & hp & ha). exact (hload cu i hr hp a ha).
    - exact hpc.
    - exact htag.
    - exact hsame.
    - exact (viewLocal _ layoutOk t _ _ (SameBytesTags_sub _ _ _ _ _ _ htsb htst hsame)).
  Qed.

  (* After an instruction, the trusted stack and the addresses in the
     stack pointer, if it is a stack cap, are still in rb and rt *)
  Lemma after_exec_readable rb rt g m t g1 m1 t1 out :
    (pcInSysCode (viewThread m t).(pcc) = false ->
     pcHasSystem (viewThread m t).(pcc) = false) ->
    DependsOn rb rt m t -> exec g m t = (g1, m1, t1, out) ->
    (SubsetB (trustedStackRegion t1) rb /\ SubsetB (trustedStackRegion t1) rt) /\
      forall cu i,
        StackCap (viewThread m1 t1).(regContext).(crossCompartmentSaves).(stackPtr) cu i ->
        SubsetB i.(addrs) rb /\ SubsetB i.(addrs) rt.
  Proof.
    intros hnosys (hload & _ & htag & _ & hts) hex.
    destruct (execValid _ _ _ _ _ _ _ hnosys hex) as (hsr & _ & _ & hregs & _ & _ & _ & hsys & _).
    split.
    - unfold trustedStackRegion in *. rewrite hsr. exact hts.
    - intros cu i (e & _ & hl & hlc & _).
      assert (hr : ReachableCap m (heldForExec (viewThread m t)) (Unsealed cu i)).
      { unfold heldForExec. destruct (pcInSysCode (viewThread m t).(pcc)) eqn:epc.
        - destruct (hsys eq_refl) as (-> & -> & _).
          apply Refl. unfold heldNonPccRegs, regList, savedList. rewrite e. left. reflexivity.
        - apply hregs. unfold heldNonPccRegs, regList, savedList. rewrite e. left. reflexivity. }
      split; [exact (hload cu i hr hl) | exact (htag cu i hr hl hlc)].
  Qed.

  (* An instruction changes memory only at addresses in r *)
  Lemma exec_writes r g m t g1 m1 t1 out :
    (pcInSysCode (viewThread m t).(pcc) = false ->
     pcHasSystem (viewThread m t).(pcc) = false) ->
    ContainsWritable r m t -> exec g m t = (g1, m1, t1, out) -> SameOutside m m1 r.
  Proof.
    intros hnosys (hun & _) hex.
    destruct (execValid _ _ _ _ _ _ _ hnosys hex) as (_ & _ & (hcap & hdata & htag) & _).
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
      intros (_ & _ & hsys).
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
      destruct out as [entryRef | | cause value | | n | | |]; cbn in hsys; try contradiction.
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
      (* The helper functions *)
      - destruct hsys as ((_ & _ & _ & hso) & _). exact (hw _ hso hts).
      - destruct hsys as ((_ & _ & _ & hso) & _). exact (hw _ hso hts).
      - destruct hsys as ((_ & _ & _ & hso) & _). exact (hw _ hso hts).
      - destruct hsys as ((_ & _ & _ & hso) & _). exact (hw _ hso hts).
      - destruct hsys as ((_ & _ & _ & hso) & _). exact (hw _ hso hts).
    Qed.
  End Sys.

  (* ---------------------------------------------------------------- *)
  (* Noninterference                                                   *)
  (* ---------------------------------------------------------------- *)

  (* What it is. Take a thread t whose program counter does not have the
     System permission outside sysCode, and two sets of addresses rb and
     rt that contain what a step of the thread may depend on in memory
     mA: rb the bytes, rt the tags (DependsOn rb rt mA t). Take another
     memory mB that agrees with mA on the bytes at rb and the tags at rt
     (SameBytesTags). It may differ in any way elsewhere.

     Suppose the thread takes a step from mA: globalRegs
     becomes g', the memory mA', and the thread t'.

     Then the thread takes the same step from mB: with the same new
     globalRegs g', the same new thread t', and a new
     memory mB' that agrees with mA' on the bytes at rb and the tags at
     rt.

     What it is for. It says a step of a thread depends only on its
     registers and on some of the memory: bytes through a cap with the
     Load permission, tags through a cap with Load and LoadCap, the
     instruction through the program counter, and what the system reads
     for it (its trusted stack, its stack, the export table). In
     particular a step does not depend on:
     - memory in a cap the thread has without the Load permission (for
       example a write-only cap);
     - memory of the thread's own stack that the running compartment
       has no cap to;
     - shared memory that it has no cap to, such as another
       compartment's globals.

     It does not assume the full invariant (only that the program
     counter has no System permission outside sysCode). It uses only
     what is assumed of instructions (ExecValid), of system transitions
     (SysValid) and of the readers (LayoutOk).

     thread_step_noninterference below is this theorem with rb and rt both
     being all the addresses visible to the thread.

     What it does not say:
     - It is about one step, and it cannot always be repeated with the
       same rb and rt. DependsOn is about what the thread can reach in
       this step (ReachableCap). After the step, the next one may depend
       on addresses that are not in rb or rt: a compartment call makes
       the callee's code and globals reachable, a return makes the
       caller's registers reachable again, and a jump to a sentry makes
       the code the sentry seals reachable. The conclusion says mA' and
       mB' agree at rb and rt. It does not say they agree on these new
       addresses, and they need not: those addresses were outside rb and
       rt, where mA and mB may differ. If DependsOn still holds of rb
       and rt after the step, the theorem can be applied to the next
       step. thread_noninterference (EverReach.v) does this for any
       number of steps of one thread: there rb and rt contain what the
       thread can ever depend on (DependsOnEver), which also has what
       the calls, returns and jumps above make reachable. That keeps
       holding after each step of the thread.
     - rb and rt are any sets that contain what the step may depend on,
       so they may be bigger. With bigger sets more is assumed
       (agreement on more memory) and more is concluded.

     A step has one result (exec and sys are functions), so the step
     from mB is the only one. *)
  Theorem thread_step_noninterference_reachable rb rt t g mA mB g' mA' t' :
    (pcInSysCode (viewThread mA t).(pcc) = false ->
     pcHasSystem (viewThread mA t).(pcc) = false) ->
    DependsOn rb rt mA t ->
    SameBytesTags rb rt mA mB ->
    ThreadStep g mA t g' mA' t' ->
    exists mB', ThreadStep g mB t g' mB' t' /\ SameBytesTags rb rt mA' mB'.
  Proof.
    intros hnosys hreach hsame hstep.
    destruct hstep as [g' m' t' out hex | g1 m1 t1 out g' m' t' hex hsysf].
    2: destruct (sysValid _ _ _ _ _ _ _ hsysf) as (hsr & hsys & hsysread).
    - destruct (exec_transfer rb rt g mA mB t g' m' t' _ hnosys hreach hsame hex) as (n1 & hexB & hs1).
      exists n1. split; [| exact hs1]. exact (StepUser g mB t g' n1 t' _ hexB).
    - destruct (exec_transfer rb rt g mA mB t g1 m1 t1 _ hnosys hreach hsame hex) as (n1 & hexB & hs1).
      destruct (after_exec_readable rb rt g mA t g1 m1 t1 _ hnosys hreach hex) as (hts1 & hsp1).
      destruct (hsysread rb rt n1 hts1 hsp1) as (n' & hsysB & hsn'); [| exact hs1 |].
      { intros cu i ->.
        destruct (execValid _ _ _ _ _ _ _ hnosys hex) as (_ & _ & _ & _ & _ & hcall & _ & hsyse & _).
        destruct hreach as (_ & _ & _ & hent & _).
        apply (hent cu i). unfold heldForExec.
        destruct (pcInSysCode (viewThread mA t).(pcc)) eqn:epc.
        - exact (proj2 (proj2 (proj2 (hsyse eq_refl))) _ eq_refl).
        - exact (hcall _ eq_refl). }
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
    pose proof (PcOk_noSystem owns _ _ (proj2 (proj1 (proj2 hok)))) as hnosys.
    destruct hstep as [g' m' t' out hex | g1 m1 t1 out g' m' t' hex hsysf].
    2: destruct (sysValid _ _ _ _ _ _ _ hsysf) as (hsr & hsys & hsysread).
    - exact (hw _ (exec_writes r g m t g' m' t' _ hnosys hreach hex)).
    - apply SameOutside_trans with (m2 := m1).
      { exact (hw _ (exec_writes r g m t g1 m1 t1 _ hnosys hreach hex)). }
      destruct (after_exec r g m t g1 m1 t1 _ hnosys hreach hex) as (hts1 & hsp1).
      assert (hfr : (viewThread m1 t1).(trustedStack) = (viewThread m t).(trustedStack)).
      { pose proof (exec_same_on owns layoutOk execValid o (trustedStackOf o) g m t g1 m1 t1 _
                      hin hmem hok hex) as hs0.
        destruct (execValid _ _ _ _ _ _ _ hnosys hex) as (hsr1 & _).
        apply (fun h => proj1 (tsLocal _ layoutOk t t1 m m1 hsr1 h)).
        unfold trustedStackRegion. rewrite (proj1 hok). apply hs0.
        - destruct hown as [hown1 _]. apply (hown1 o hin).
        - intros a ha. exact (trustedStack_not_stack owns o a hown hin ha). }
      pose proof (sys_writes r _ m1 m' _ _ hts1 hsp1 out hsys) as hso.
      unfold topFrameStack in *. rewrite hfr in hso. exact hso.
  Qed.

  (* Everything a step of a thread may depend on is visible to the
     thread *)
  Lemma visibleTo_readable o t mA :
    OwnsOk owns -> In o owns -> MemOk owns mA -> ThreadOk owns o t mA ->
    DependsOn (visibleTo o) (visibleTo o) mA t.
  Proof.
    intros hown hin hmem hok.
    assert (hinfo : forall i, InfoOk owns (stackOf o) i -> SubsetB i.(addrs) (visibleTo o)).
    { intros i hi a ha.
      destruct (okAddrs _ _ _ hi a ha) as [h | h].
      - apply threadMemOf_visible. unfold threadMemOf. rewrite h. reflexivity.
      - unfold visibleTo. rewrite (proj2 (sharedBool_spec a) h). apply orb_true_r. }
    assert (hvis : forall c, ReachableCap mA (heldForExec (viewThread mA t)) c -> isHandle c = false ->
                             SubsetB (infoOf c).(addrs) (visibleTo o)).
    { intros c hr hh. apply hinfo.
      exact (proj1 (ReachableCap_ok owns o mA _ (capsizePos _ layoutOk) hin hmem
                      (RegsOk_forExec owns _ _ (proj1 (proj2 hok))) c hr hh)). }
    assert (hts : SubsetB (trustedStackRegion t) (visibleTo o)).
    { rewrite (trustedStackRegion_owns owns o t mA hok). intros a ha.
      apply threadMemOf_visible. apply trustedStack_sub. exact ha. }
    split; [| split; [| split; [| split]]].
    - intros cu i hr _. exact (hvis _ hr eq_refl).
    - intros (cu & i & e & _). rewrite e. apply hinfo.
      exact (proj1 (proj2 (proj1 (proj2 hok))) (Unsealed cu i) e eq_refl).
    - intros cu i hr _ _. exact (hvis _ hr eq_refl).
    - intros cu i hr. split; exact (hvis _ hr systemKeyNotExport).
    - split; exact hts.
  Qed.

  (* What it is. Take a thread t, with entry o in owns, and two memories
     mA and mB that agree on the addresses visible to that thread
     (SameBytesTags (visibleTo o) (visibleTo o) mA mB). They may differ
     in any way at the hidden addresses: the other threads' stacks and
     trusted stacks, and spill memory.

     Suppose mA satisfies the invariant for this thread (MemOk mA and
     ThreadOk o t mA), and the thread takes a step from mA: globalRegs
     becomes g', the memory mA', and the thread t'.

     Then the thread can take the same step from mB: with the same new
     globalRegs g', the same new thread t', and a new
     memory mB' that agrees with mA' on the addresses visible to the
     thread.

     It follows from thread_step_noninterference_reachable with rb and rt
     both visibleTo o.
     MemOk and ThreadOk are used for one thing: every address in every cap
     the thread can reach via heldForExec is in the thread's stack or is
     shared (ReachableCap_ok), so it is visible to the thread.

     What it is for. It is the noninterference property: a thread's step
     does not depend on what is at the hidden addresses. So the thread
     learns nothing of what other threads have in their stacks and
     trusted stacks, nor of what is in spill memory. Whatever those hold,
     the thread's registers, and everything visible to the thread, come
     out the same.

     With thread_step_isolation, which says the step does not change the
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
  Theorem thread_step_noninterference o t g mA mB g' mA' t' :
    OwnsOk owns -> In o owns -> MemOk owns mA -> ThreadOk owns o t mA ->
    SameBytesTags (visibleTo o) (visibleTo o) mA mB ->
    ThreadStep g mA t g' mA' t' ->
    exists mB', ThreadStep g mB t g' mB' t' /\ SameBytesTags (visibleTo o) (visibleTo o) mA' mB'.
  Proof.
    intros hown hin hmem hok.
    apply (thread_step_noninterference_reachable (visibleTo o) (visibleTo o)).
    { exact (PcOk_noSystem owns _ _ (proj2 (proj1 (proj2 hok)))). }
    exact (visibleTo_readable o t mA hown hin hmem hok).
  Qed.
  (* The same theorem as thread_step_noninterference, stated on whole
     states: it assumes ThreadInvariant, the invariant of the full system,
     of the state sA, and has the same structure as
     thread_step_isolation. *)
  Theorem thread_step_noninterference_based_on_ThreadInvariant sA sA' :
    ThreadInvariant owns sA -> StepThread sA sA' ->
    exists opre o opost pre t t' post,
      owns = opre ++ o :: opost /\ length opre = length pre /\
        sA.(threads) = pre ++ t :: post /\
        sA'.(threads) = pre ++ t' :: post /\
        forall sB preB postB,
          sB.(threads) = preB ++ t :: postB ->
          sB.(globalRegs) = sA.(globalRegs) ->
          SameBytesTags (visibleTo o) (visibleTo o) sA.(mem) sB.(mem) ->
          exists sB',
            StepThread sB sB' /\
              sB'.(threads) = preB ++ t' :: postB /\
              sB'.(globalRegs) = sA'.(globalRegs) /\
              SameBytesTags (visibleTo o) (visibleTo o) sA'.(mem) sB'.(mem).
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
    destruct (thread_step_noninterference o t _ _ _ _ _ t' hown hin hmem hok hsame hstep)
      as (mB' & hstepB & hsameB).
    exists {| mem := mB'; globalRegs := sA'.(globalRegs);
              threads := preB ++ t' :: postB |}.
    split; [| split; [reflexivity | split; [reflexivity | exact hsameB]]].
    exists preB, t, t', postB. split; [exact hsB | split; [exact hstepB | reflexivity]].
  Qed.
  (* The same theorem as thread_step_writes, stated on whole states: it
     assumes ThreadInvariant, the invariant of the full system, of the
     state s, and has the same structure as thread_step_isolation. *)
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
  (* ---------------------------------------------------------------- *)
  (* Confidentiality                                                   *)
  (* ---------------------------------------------------------------- *)

  (* The addresses that are not in the stack or trusted stack of the
     thread with entry oj, and not in spill memory *)
  Definition outsideThread (oj : ThreadOwns) : Addr -> bool :=
    fun a => negb (threadMemOf oj a) && negb (spillMem a).

  Lemma split_other [A] (l p1 : list A) x q1 p2 y q2 :
    l = p1 ++ x :: q1 -> l = p2 ++ y :: q2 -> length p1 <> length p2 ->
    In y (p1 ++ q1).
  Proof.
    intros ->. revert p2. induction p1 as [| a p1 ih]; intros [| b p2] h hlen; simpl in *.
    - contradiction.
    - injection h as _ ->. apply in_elt.
    - injection h as -> _. left. reflexivity.
    - injection h as _ h. right. apply (ih p2 h). lia.
  Qed.

  Lemma visible_outside opre oj opost o :
    OwnsOk owns -> owns = opre ++ oj :: opost -> In o (opre ++ opost) ->
    SubsetB (visibleTo o) (outsideThread oj).
  Proof.
    intros hown hsplit hin a ha. unfold outsideThread. apply andb_true_iff.
    unfold visibleTo in ha. apply orb_true_iff in ha. destruct ha as [ha | ha].
    - split; apply negb_true_iff.
      + destruct (threadMemOf oj a) eqn:e; [| reflexivity].
        destruct (proj2 hown opre oj opost hsplit o hin a e ha).
      + destruct (spillMem a) eqn:e; [| reflexivity].
        unfold threadMemOf in ha. apply orb_true_iff in ha. destruct ha as [ha | ha].
        * destruct (spillNotStack _ layoutOk a o e (others_In _ _ _ _ _ hsplit hin) ha).
        * unfold trustedStackOf in ha. rewrite e in ha. rewrite andb_false_r in ha. discriminate.
    - apply sharedBool_spec in ha. destruct ha as [hsp hall].
      split; apply negb_true_iff; [| exact hsp].
      exact (hall oj (this_In _ _ _ _ hsplit)).
  Qed.

  Lemma DependsOn_sub rb rt rb' rt' m t :
    SubsetB rb rb' -> SubsetB rt rt' ->
    DependsOn rb rt m t -> DependsOn rb' rt' m t.
  Proof.
    intros hb ht (h1 & h2 & h3 & h4 & h5). split; [| split; [| split; [| split]]].
    - intros cu i hr hp a ha. exact (hb a (h1 cu i hr hp a ha)).
    - intros hf a ha. exact (hb a (h2 hf a ha)).
    - intros cu i hr hp hq a ha. exact (ht a (h3 cu i hr hp hq a ha)).
    - intros cu i hr. destruct (h4 cu i hr) as [x y].
      split; intros a ha; [exact (hb a (x a ha)) | exact (ht a (y a ha))].
    - destruct h5 as [x y].
      split; intros a ha; [exact (hb a (x a ha)) | exact (ht a (y a ha))].
  Qed.

  (* Take two threads: one with entry oj in owns, and another, t, with
     entry o. Take two memories mA and mB that agree everywhere except
     in the first thread's stack and trusted stack and in spill memory
     (outsideThread oj). Then a step of t from mA is also a step of t
     from mB, with the same new globalRegs and new thread, and the new
     memories again agree everywhere except there.

     So a step of a thread does not depend on another thread's memory.
     mA must satisfy the invariant for t (MemOk, ThreadOk). *)
  Theorem other_thread_not_read opre oj opost o t g mA mB g' mA' t' :
    OwnsOk owns -> owns = opre ++ oj :: opost -> In o (opre ++ opost) ->
    MemOk owns mA -> ThreadOk owns o t mA ->
    SameBytesTags (outsideThread oj) (outsideThread oj) mA mB ->
    ThreadStep g mA t g' mA' t' ->
    exists mB', ThreadStep g mB t g' mB' t' /\
                  SameBytesTags (outsideThread oj) (outsideThread oj) mA' mB'.
  Proof.
    intros hown hsplit hin hmem hok.
    apply (thread_step_noninterference_reachable (outsideThread oj) (outsideThread oj)).
    { exact (PcOk_noSystem owns _ _ (proj2 (proj1 (proj2 hok)))). }
    pose proof (visible_outside opre oj opost o hown hsplit hin) as hsub.
    apply (DependsOn_sub _ _ _ _ _ _ hsub hsub).
    exact (visibleTo_readable o t mA hown (others_In _ _ _ _ _ hsplit hin) hmem hok).
  Qed.

  (* A device depends only on shared memory: if two memories agree on a
     set r that has all of shared memory, they agree on r after the same
     step of the device *)
  Lemma device_transfer r d e g mA mB g' mA' :
    MemOk owns mA -> (forall a, SharedAddr owns a -> r a = true) ->
    SameBytesTags r r mA mB -> device d e g mA = (g', mA') ->
    exists mB', device d e g mB = (g', mB') /\ SameBytesTags r r mA' mB'.
  Proof.
    intros hmem hsh hsame hstep.
    destruct (deviceValid _ _ _ _ _ _ hstep) as (_ & hread).
    apply (hread r r mB).
    - intros a ha. exact (hsh a (deviceShared _ layoutOk d a ha)).
    - intros a ha. exact (hsh a (deviceShared _ layoutOk d a ha)).
    - intros a (cu & i & hr & _ & ha).
      exact (hsh a (proj1 (deviceReachable_addr owns d _ cu i a layoutOk hmem hr ha))).
    - intros cu i hr _ _ a ha.
      exact (hsh a (proj1 (deviceReachable_addr owns d _ cu i a layoutOk hmem hr ha))).
    - exact hsame.
  Qed.

  (* A step of spill memory does not depend on memory at all: if it can
     change mA to mA', it can make the same change to spill memory in any
     mB. If mA and mB agree on some addresses, the new memories do too. *)
  Lemma spill_mem_transfer rb rt mA mB mA' :
    SameOutside mA mA' spillMem -> SameBytesTags rb rt mA mB ->
    exists mB', SameOutside mB mB' spillMem /\ SameBytesTags rb rt mA' mB'.
  Proof.
    intros [hb ht] [sb st].
    exists {| readByte := fun a => if spillMem a then mA'.(readByte) a else mB.(readByte) a;
              readTag := fun ca => if existsb spillMem (capAddrBytes ca) then mA'.(readTag) ca
                                   else mB.(readTag) ca |}.
    split; split; cbn.
    - intros a ha. rewrite ha. reflexivity.
    - intros ca hca. destruct (existsb spillMem (capAddrBytes ca)) eqn:e; [| reflexivity].
      apply existsb_exists in e. destruct e as (a & ha & hs). rewrite (hca a ha) in hs. discriminate.
    - intros a ha. destruct (spillMem a) eqn:e; [reflexivity |].
      rewrite <- (hb a e). exact (sb a ha).
    - intros ca hca. destruct (existsb spillMem (capAddrBytes ca)) eqn:e; [reflexivity |].
      rewrite <- ht; [exact (st ca hca) |]. intros a ha. destruct (spillMem a) eqn:hs; [| reflexivity].
      assert (h : existsb spillMem (capAddrBytes ca) = true) by (apply existsb_exists; exists a; auto).
      congruence.
  Qed.

  (* What a step is: a step of the n-th thread (counting from 0), a step
     of the device d with the event e, or a step of spill memory *)
  Inductive Label :=
  | StepOfThread (n : nat)
  | StepOfDevice (d : Device) (e : Event)
  | StepOfSpillMem.

  (* StepThread, StepDevice and StepSpillMem (Machine.v), with the
     thread, or the device and the event, named by the label l *)
  Definition StepLabelled (l : Label) (s s' : State) : Prop :=
    match l with
    | StepOfThread n =>
        exists pre t t' post,
          length pre = n /\ s.(threads) = pre ++ t :: post /\
            ThreadStep s.(globalRegs) s.(mem) t s'.(globalRegs) s'.(mem) t' /\
            s'.(threads) = pre ++ t' :: post
    | StepOfDevice d e =>
        s'.(threads) = s.(threads) /\
          device d e s.(globalRegs) s.(mem) = (s'.(globalRegs), s'.(mem))
    | StepOfSpillMem => StepSpillMem s s'
    end.

  Lemma StepLabelled_Step l s s' : StepLabelled l s s' -> Step s s'.
  Proof.
    destruct l as [n | d e |].
    - intros (pre & t & t' & post & _ & hs & hstep & hs'). left.
      exists pre, t, t', post. split; [exact hs | split; [exact hstep | exact hs']].
    - intros (hthr & hstep). right. left. split; [exact hthr |]. exists d, e. exact hstep.
    - intros hcs. right. right. exact hcs.
  Qed.

  Lemma label_cases l : (exists n, l = StepOfThread n) \/ (forall n, l <> StepOfThread n).
  Proof.
    destruct l as [n | d e |]; [left; exists n; reflexivity | right; intros n h; discriminate h
                               | right; intros n h; discriminate h].
  Qed.

  (* A step that is not a step of a thread is an external event *)
  Lemma external_label l s s' :
    (forall n, l <> StepOfThread n) -> StepLabelled l s s' -> StepExternal s s'.
  Proof.
    destruct l as [n | d e |]; intros hl hstep.
    - destruct (hl n eq_refl).
    - left. split; [exact (proj1 hstep) | exists d, e; exact (proj2 hstep)].
    - right. exact hstep.
  Qed.

  (* The states sA and sB are the same except for the n-th thread
     (counting from 0), which has entry oj in owns:
     - their lists of threads are the same, except that the n-th
       thread (its registers and program counter) may differ: tA in sA,
       tB in sB;
     - they have the same globalRegs;
     - their memories agree everywhere except in that thread's stack
       and trusted stack, and in spill memory. *)
  Definition SameExceptThread (n : nat) (oj : ThreadOwns) (sA sB : State) : Prop :=
    (exists pre tA tB post,
        length pre = n /\ sA.(threads) = pre ++ tA :: post /\
          sB.(threads) = pre ++ tB :: post) /\
      sB.(globalRegs) = sA.(globalRegs) /\
      SameBytesTags (outsideThread oj) (outsideThread oj) sA.(mem) sB.(mem).

  Lemma nth_error_here [A] (pre : list A) x post :
    nth_error (pre ++ x :: post) (length pre) = Some x.
  Proof. induction pre as [| a pre ih]; simpl; [reflexivity | exact ih]. Qed.

  Lemma nth_error_other [A] (pre : list A) x y post k :
    k <> length pre ->
    nth_error (pre ++ x :: post) k = nth_error (pre ++ y :: post) k.
  Proof.
    revert k. induction pre as [| a pre ih]; intros [| k] h; simpl in *;
      try reflexivity; [contradiction | apply ih; lia].
  Qed.

  (* Two lists that differ only at position n, said by position *)
  Lemma split_to_nth [A] n (lA lB : list A) :
    (exists pre x y post,
        length pre = n /\ lA = pre ++ x :: post /\ lB = pre ++ y :: post) ->
    n < length lA /\ length lB = length lA /\
      forall k, k <> n -> nth_error lB k = nth_error lA k.
  Proof.
    intros (pre & x & y & post & <- & -> & ->).
    split; [rewrite length_app; simpl; lia |].
    split; [rewrite !length_app; reflexivity |].
    intros k hk. apply nth_error_other. exact hk.
  Qed.

  Lemma nth_to_split [A] n (lA lB : list A) :
    n < length lA -> length lB = length lA ->
    (forall k, k <> n -> nth_error lB k = nth_error lA k) ->
    exists pre x y post,
      length pre = n /\ lA = pre ++ x :: post /\ lB = pre ++ y :: post.
  Proof.
    revert n lB. induction lA as [| a lA ih]; intros n [| b lB] hlt hlen hnth;
      simpl in *; try lia.
    destruct n as [| n].
    - exists [], a, b, lA. split; [reflexivity |]. split; [reflexivity |]. simpl. f_equal.
      apply nth_error_ext. intros k. exact (hnth (S k) ltac:(lia)).
    - destruct (ih n lB) as (pre & x & y & post & hl & -> & ->);
        [lia | lia | intros k hk; exact (hnth (S k) ltac:(lia)) |].
      exists (a :: pre), x, y, post. simpl. split; [lia |]. split; [reflexivity |].
      f_equal. pose proof (hnth 0 ltac:(lia)) as h. simpl in h. congruence.
  Qed.

  (* Take two states that differ only in one thread's state and in spill
     memory (SameExceptThread). Then an external event l from sA is also
     a step from sB, and the new states again differ only there.

     So an external event does not depend on a thread's state. This is
     where DeviceValid's last part is used. Of the invariant, only MemOk
     of sA is needed: with it, what a device can reach is shared
     memory. *)
  Theorem external_step_confidentiality opre oj opost l sA sB sA' :
    owns = opre ++ oj :: opost ->
    MemOk owns sA.(mem) ->
    SameExceptThread (length opre) oj sA sB ->
    (forall n, l <> StepOfThread n) ->
    StepLabelled l sA sA' ->
    exists sB', StepLabelled l sB sB' /\ SameExceptThread (length opre) oj sA' sB'.
  Proof.
    intros hsplit hmem (hthr & hg & hsame) hl hstep. destruct l as [n | d e |].
    - destruct (hl n eq_refl).
    - destruct hstep as (hthrA & hstep).
      assert (hsh : forall a, SharedAddr owns a -> outsideThread oj a = true).
      { intros a [hsp hall].
        unfold outsideThread. rewrite hsp, (hall oj (this_In _ _ _ _ hsplit)). reflexivity. }
      destruct (device_transfer (outsideThread oj) d e _ _ sB.(mem) _ _ hmem hsh hsame hstep)
        as (mB' & hstepB & hsameB).
      exists {| mem := mB'; globalRegs := sA'.(globalRegs); threads := sB.(threads) |}.
      split; [split; [reflexivity |] | split; [| split; [reflexivity | exact hsameB]]].
      + simpl. rewrite hg. exact hstepB.
      + simpl. rewrite hthrA. exact hthr.
    - destruct hstep as (hthrA & hgA & hso).
      destruct (spill_mem_transfer _ _ _ _ _ hso hsame) as (mB' & hsoB & hsameB).
      exists {| mem := mB'; globalRegs := sB.(globalRegs); threads := sB.(threads) |}.
      split; [split; [reflexivity | split; [reflexivity | exact hsoB]] |].
      split; [simpl; rewrite hthrA; exact hthr |]. split; [exact (eq_trans hg (eq_sym hgA)) | exact hsameB].
  Qed.

  (* Take two states that differ only in the state of the thread with
     entry oj and in spill memory (SameExceptThread), where sA satisfies
     the invariant. Take a step l from sA that is not a step of that
     thread: a step of another thread, or an external event. Then l is
     also a step from sB, and the new states again differ only there.

     The thread with entry oj is the one at position length opre. *)
  Theorem thread_step_confidentiality opre oj opost l sA sB sA' :
    owns = opre ++ oj :: opost ->
    ThreadInvariant owns sA ->
    SameExceptThread (length opre) oj sA sB ->
    l <> StepOfThread (length opre) ->
    StepLabelled l sA sA' ->
    exists sB', StepLabelled l sB sB' /\ SameExceptThread (length opre) oj sA' sB'.
  Proof.
    intros hsplit hinv hsameS hne hstepL. destruct l as [n | d e |].
    2, 3: refine (external_step_confidentiality opre oj opost _ sA sB sA' hsplit (proj1 (proj2 hinv)) hsameS
                    _ hstepL); intros n h; discriminate h.
    destruct hinv as (hown & hmem & hthreads).
    destruct hsameS as (hthr & hg & hsame).
    destruct hstepL as (pre & t & t' & post & hlen & hs & hstep & hs').
    pose proof hthreads as hth. rewrite hs in hth.
    destruct (Forall2_split _ _ _ _ _ hth) as (opre' & o & opost' & hsplit' & hpre & hok & hpost).
    assert (hin : In o (opre ++ opost)).
    { apply (split_other owns opre oj opost opre' o opost' hsplit hsplit').
      intros heq. apply hne. rewrite heq, (Forall2_length hpre), hlen. reflexivity. }
    destruct (other_thread_not_read opre oj opost o t _ _ sB.(mem) _ _ t'
                hown hsplit hin hmem hok hsame hstep) as (mB' & hstepB & hsameB).
    assert (hnk : n <> length opre) by (intros heq; apply hne; rewrite heq; reflexivity).
    destruct (split_to_nth _ _ _ hthr) as (hltT & hlenT & hnth).
    assert (hB : nth_error sB.(threads) n = Some t).
    { rewrite (hnth n hnk), hs, <- hlen. apply nth_error_here. }
    destruct (nth_error_split _ _ hB) as (preB & postB & hsB & hlenB).
    exists {| mem := mB'; globalRegs := sA'.(globalRegs); threads := preB ++ t' :: postB |}.
    split; [| split; [simpl; apply nth_to_split |]].
    - exists preB, t, t', postB. simpl.
      split; [exact hlenB |]. split; [exact hsB |].
      split; [rewrite hg; exact hstepB | reflexivity].
    - rewrite hs'. rewrite hs in hltT. rewrite !length_app in *. simpl in *. exact hltT.
    - rewrite hs'. rewrite hsB, hs in hlenT.
      rewrite !length_app in *. simpl in *. exact hlenT.
    - intros k hk. rewrite hs'. destruct (Nat.eq_dec k n) as [hkn | hkn].
      + subst k. transitivity (Some t').
        * rewrite <- hlenB. apply nth_error_here.
        * symmetry. rewrite <- hlen. apply nth_error_here.
      + rewrite (nth_error_other preB t' t postB k) by lia.
        rewrite (nth_error_other pre t' t post k) by lia.
        rewrite <- hsB, <- hs. exact (hnth k hk).
    - split; [reflexivity | exact hsameB].
  Qed.

  (* A run: the steps named by the list of labels, one after another *)
  Inductive Run : list Label -> State -> State -> Prop :=
  | RunDone s : Run [] s s
  | RunStep l ls s s1 s' : StepLabelled l s s1 -> Run ls s1 s' -> Run (l :: ls) s s'.

  (* Take two states that differ only in the state of the thread with
     entry oj and in spill memory (SameExceptThread), where sA satisfies
     the invariant. Take a run from sA in which that thread does not
     step. Then the same run (the same threads stepping in the same
     order, and the same external events) can be taken from sB, and the
     final states again differ only there.

     So what a thread has in its registers, its stack and its trusted
     stack does not affect anything else: the other threads' registers
     and memory, shared memory, and globalRegs.

     That thread must not step otherwise it may write what it has to shared
     memory. *)
  Theorem thread_confidentiality opre oj opost ls sA sB sA' :
    owns = opre ++ oj :: opost ->
    ThreadInvariant owns sA ->
    SameExceptThread (length opre) oj sA sB ->
    ~ In (StepOfThread (length opre)) ls ->
    Run ls sA sA' ->
    exists sB', Run ls sB sB' /\ SameExceptThread (length opre) oj sA' sB'.
  Proof.
    intros hsplit hinv hsame hnot hrun. revert sB hinv hsame hnot.
    induction hrun as [s | l ls s s1 s' hstep hrun ih]; intros sB hinv hsame hnot.
    - exists sB. split; [apply RunDone | exact hsame].
    - destruct (thread_step_confidentiality opre oj opost l s sB s1 hsplit hinv hsame) with (2 := hstep)
        as (sB1 & hstepB & hsame1).
      { intros ->. apply hnot. left. reflexivity. }
      destruct (ih sB1) as (sB' & hrunB & hsame').
      + exact (thread_invariant_preserved owns layoutOk execValid sysValid deviceValid _ _ hinv
                 (StepLabelled_Step _ _ _ hstep)).
      + exact hsame1.
      + intros h. apply hnot. right. exact h.
      + exists sB'. split; [exact (RunStep _ _ _ _ _ hstepB hrunB) | exact hsame'].
  Qed.
End ThreadConfidentiality.
