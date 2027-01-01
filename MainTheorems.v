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
  ThreadInvariantPreserved ThreadConfidentiality SystemCode ReadOnly CompartmentCall
  EverReach GroupEverReach EverWrites Isolate.

(* The main theorems. Everything before this file is definitions, and lemmas
   and smaller theorems for their proofs.

   Isolation: what the others do does not affect it.
   - thread_isolation: while a thread does not step, its registers, its
     stack and its trusted stack stay the same;
   - group_isolation: while nothing in a group steps, its threads stay the
     same, and so does all memory that nothing outside the group can ever
     write;
   - isolate_isolation: an isolate steps, so it changes. But whatever the
     others do at the same time, the isolate changes in the same way, except
     for changes through globalRegs, the order of its own steps, and the
     events of its devices.

   Noninterference: what it can never read does not affect it.
   - thread_noninterference: while only one thread steps, what it does does
     not depend on memory that it can never read;
   - group_noninterference: the same for a group, while only the group
     steps;
   - isolate_noninterference: the same for an isolate, while everything
     else runs at the same time, with the same three exceptions as
     isolate_isolation.

   Confidentiality: what it has does not affect the others, so they cannot
   learn it.
   - thread_confidentiality: while a thread does not step, what the others
     do does not depend on its registers, its stack or its trusted stack;
   - group_confidentiality: while nothing in a group steps, what the others
     do does not depend on the registers of its threads, or on memory that
     the others can never read.
   There is none for an isolate: the others may read what it writes.

   Compartments: what a compartment call and a return give the code that
   runs next.
   - callee_reaches_only: after a compartment call, the callee reaches
     only what the caller passed, its own code and globals, its own
     fresh stack, and the system's return address;
   - caller_reaches_only: after a return, the caller reaches only what
     it had saved and the return values.

   Memory that never changes:
   - read_only_unchanged: no step changes read-only memory;
   - system_code_unchanged: no step changes the system's code;
   - system_code_step_confidentiality: a step of a thread that has not
     entered the system does not depend on what the system's code is, so
     the thread cannot learn it. *)

Section MainTheorems.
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

  (* ---------------------------------------------------------------- *)
  (* Noninterference                                                   *)
  (* ---------------------------------------------------------------- *)

  (* What it is. Take a thread t, with entry o in owns, in a memory mA
     that satisfies the invariant for this thread (MemOk mA and ThreadOk
     o t mA). Take two sets of addresses rb and rt that contain what the
     thread may ever depend on, starting in mA: rb the bytes, rt the
     tags (DependsOnEver rb rt mA t). Take another memory mB that agrees
     with mA on the bytes at rb and the tags at rt (SameBytesTags). It
     may differ in any way elsewhere.

     Suppose the thread takes any number of steps from mA: globalRegs
     becomes g', the memory mA', and the thread t'.

     Then the thread can take the same number of steps from mB to the
     same new globalRegs g', the same new thread t', and a new memory mB'
     that agrees with mA' on the bytes at rb and the tags at rt.

     What it is for. It is thread_step_noninterference_reachable for any
     number of steps. In particular, what the thread does, for as long as
     it runs alone, does not depend on:
     - memory that it can only ever reach through caps with neither the
       Load nor the Exec permission (for example a write-only cap);
     - shared memory that it can never get a cap to, such as the globals
       of a compartment that no chain of calls from this thread reaches.

     What it does not say:
     - It is about one thread running alone. If another thread or a
       device steps in between, it may store a cap in shared
       memory that this thread then loads, and the thread may then
       depend on addresses that are not in rb or rt.
       group_noninterference below is about several threads and external
       events together.
     - It does not separate the compartments the thread does call. Once
       the thread can ever reach a compartment, that compartment's code
       and globals are in rb for all the steps. For what one step
       depends on, thread_step_noninterference_reachable says more. *)
  Theorem thread_noninterference pre o post rb rt g mA t g' mA' t' :
    OwnsOk owns -> owns = pre ++ o :: post ->
    MemOk owns mA -> ThreadOk owns o t mA -> DependsOnEver rb rt mA t ->
    forall mB, SameBytesTags rb rt mA mB ->
    ThreadRun g mA t g' mA' t' ->
    exists mB', ThreadRun g mB t g' mB' t' /\ SameBytesTags rb rt mA' mB'.
  Proof.
    intros hown hsplit hmem hok hC mB hs hrun. revert hmem hok hC mB hs.
    induction hrun as [| g m t g1 m1 t1 g' m' t' hstep hrun ih];
      intros hmem hok hC mB hs.
    - exists mB. split; [constructor | exact hs].
    - destruct (thread_step_noninterference_reachable owns layoutOk execValid sysValid rb rt t g m mB g1 m1 t1
                  (PcOk_noSystem owns _ _ (proj2 (proj1 (proj2 hok)))) (DependsOnEver_now _ _ _ _ hC) hs hstep)
        as (n1 & hB & hs1).
      destruct (thread_step_preserved owns layoutOk execValid sysValid pre o post _ _ t _ _ t1 hown hmem hsplit hok hstep)
        as [hmem1 hok1].
      destruct (ih hmem1 hok1 (DependsOnEver_step owns layoutOk execValid sysValid pre o post _ _ _ _ _ _ _ _ hown hmem hsplit hok hstep hC) n1 hs1)
        as (mB' & hr & hs').
      exists mB'. split; [econstructor; eauto | exact hs'].
  Qed.

  (* What it is. Take a state sA that satisfies ThreadInvariant, and two
     sets of addresses rb and rt that contain what the group may ever
     depend on, starting in sA (DependsOnEverGroup rb rt sA). Take
     another state sB that is the same as far as the group can tell
     (SameForGroup): the same globalRegs, the same threads in the group,
     and a memory that agrees on the bytes at rb and the tags at rt.
     Everything else may differ in any way.

     Take a run from sA in which every step is in the group. Then the
     same run (the same threads stepping in the same order, and the same
     external events) can be taken from sB, and the final states are
     again the same as far as the group can tell.

     What it is for. It says what a group of threads and external events
     does, for as long as nothing else happens, does not depend on:
     - the registers of the threads that are not in the group;
     - memory that nothing in the group can ever load or fetch from.
       This has the stacks and trusted stacks of the threads that are
       not in the group, and also shared memory, such as the globals of
       a compartment that no thread of the group can ever call, or the
       memory of a device that is not in the group.

     Two cases of it:
     - G has one thread and nothing else: one thread running alone,
       as in thread_noninterference;
     - G has everything but one thread: the case of
       thread_confidentiality below. There rb and rt
       are everything outside that thread's stack and trusted stack and
       spill memory. Here they may be smaller.
       That theorem is proved from this one. *)
  Theorem group_noninterference G rb rt ls sA sB sA' :
    ThreadInvariant owns sA ->
    DependsOnEverGroup G rb rt sA ->
    SameForGroup G rb rt sA sB ->
    (forall l, In l ls -> G l = true) ->
    Run ls sA sA' ->
    exists sB', Run ls sB sB' /\ SameForGroup G rb rt sA' sB'.
  Proof.
    intros hinv hC hsame hls hrun. revert sB hinv hC hsame hls.
    induction hrun as [s | l ls s s1 s' hstep hrun ih]; intros sB hinv hC hsame hls.
    - exists sB. split; [apply RunDone | exact hsame].
    - assert (hg : G l = true) by (apply hls; left; reflexivity).
      destruct (group_step_noninterference owns layoutOk execValid sysValid deviceValid G rb rt l s sB s1 hinv hC hsame hg hstep) as (sB1 & hB & hsame1).
      destruct (ih sB1) as (sB' & hrunB & hsame').
      + exact (thread_invariant_preserved owns layoutOk execValid sysValid deviceValid _ _ hinv
                 (StepLabelled_Step _ _ _ hstep)).
      + exact (DependsOnEverGroup_step owns layoutOk execValid sysValid deviceValid G rb rt l s s1 hinv hg hstep hC).
      + exact hsame1.
      + intros l' hl'. apply hls. right. exact hl'.
      + exists sB'. split; [exact (RunStep _ _ _ _ _ hB hrunB) | exact hsame'].
  Qed.

  (* What it is. Take two states sA and sB that satisfy ThreadInvariant, in
     both of which I is an isolate (Isolate), with the same rb and rt
     containing what it may ever depend on. Suppose that sA and sB are the
     same for the isolate (SameForIsolate). Take a run from sA to sA' and a
     run from sB to sB'. In each, the steps of the isolate are interleaved
     with any steps of the other threads and devices, and of spill memory
     (IsolateRun). Suppose that
     - the isolate takes the same steps in both runs, in the same order:
       the same threads and devices step, the devices with the same
       events;
     - each of those steps starts with the same globalRegs in both runs.
     Then
     - each step of the isolate also leaves the same globalRegs in both
       runs;
     - sA' and sB' are the same for the isolate: its threads' registers and
       program counters, and all the memory that it may ever depend on.

     What it is for. It says that nothing outside an isolate can affect
     it, while running at the same time, except through:
     - globalRegs. Every thread reads and changes them: for example, the
       count of instructions executed;
     - the order of steps by the isolate's threads and devices;
     - the events of the isolate's own devices.
     Those are the same in the two runs because the theorem assumes it.

     The others may do completely different things in the two runs. What
     they have at the start does not matter either: their registers, and
     memory that the isolate can never depend on, may differ in any way
     between sA and sB.

     Two isolates. If two groups are both isolates, then neither can affect
     the other, except through the same three (by writing to globalRegs, by
     affecting scheduling through yield, etc., or by affecting the events
     of a device through external means). So neither can learn anything
     about the other in any other way. *)
  Theorem isolate_noninterference I rb rt stepsA stepsB sA sB sA' sB' :
    ThreadInvariant owns sA -> Isolate I rb rt sA ->
    ThreadInvariant owns sB -> Isolate I rb rt sB ->
    SameForIsolate I rb rt sA sB ->
    IsolateRun I stepsA sA sA' -> IsolateRun I stepsB sB sB' ->
    map (fun x => (x.(stepLabel), x.(globalsBefore))) stepsA =
      map (fun x => (x.(stepLabel), x.(globalsBefore))) stepsB ->
    stepsA = stepsB /\ SameForIsolate I rb rt sA' sB'.
  Proof.
    revert stepsB sA sB. induction stepsA as [| x stepsA ih]; intros [| y stepsB] sA sB hiA hA hiB hB hsame hrA hrB he;
      try discriminate he;
      destruct (IsolateRun_next owns layoutOk execValid sysValid deviceValid I rb rt _ _ _ hrA hiA hA) as (a1 & sa & hiA1 & hA1 & hnA);
      destruct (IsolateRun_next owns layoutOk execValid sysValid deviceValid I rb rt _ _ _ hrB hiB hB) as (b1 & sb & hiB1 & hB1 & hnB);
      pose proof (SameForIsolate_trans _ _ _ _ _ _ (SameForIsolate_trans _ _ _ _ _ _ (SameForIsolate_sym _ _ _ _ _ sa) hsame) sb) as hs1.
    - subst a1 b1. split; [reflexivity | exact hs1].
    - destruct x as [l gA gA'], y as [l' gB gB']. cbn in he. injection he as <- <- he.
      destruct hnA as (hl & ga & a2 & hstA & ga' & hrA2). destruct hnB as (_ & gb & b2 & hstB & gb' & hrB2). cbn in *.
      pose proof hA1 as (hcs & hdep & _).
      destruct (group_step_noninterference owns layoutOk execValid sysValid deviceValid I rb rt l a1 b1 a2 hiA1 hdep)
        as (b2' & hstB' & hg2 & hm2 & ht2); [split; [congruence | exact hs1] | exact hl | exact hstA |].
      assert (hne : l <> StepOfSpillMem) by congruence.
      pose proof (StepLabelled_functional l b1 b2' b2 hne hstB' hstB) as ->.
      destruct (ih stepsB a2 b2) as [-> hs2]; try assumption.
      + exact (thread_invariant_preserved owns layoutOk execValid sysValid deviceValid _ _ hiA1 (StepLabelled_Step _ _ _ hstA)).
      + exact (Isolate_step owns layoutOk execValid sysValid deviceValid I rb rt l a1 a2 hiA1 hstA hA1).
      + exact (thread_invariant_preserved owns layoutOk execValid sysValid deviceValid _ _ hiB1 (StepLabelled_Step _ _ _ hstB)).
      + exact (Isolate_step owns layoutOk execValid sysValid deviceValid I rb rt l b1 b2 hiB1 hstB hB1).
      + split; assumption.
      + split; [| exact hs2]. subst. rewrite hg2. reflexivity.
  Qed.

  (* ---------------------------------------------------------------- *)
  (* Isolation                                                         *)
  (* ---------------------------------------------------------------- *)

  (* What it is. Take a state s that satisfies ThreadInvariant, and the n-th
     thread (counting from 0), with entry o in owns. Take a run from s to
     s' in which that thread does not step: the steps are those of the
     other threads, and external events. Then
     - the thread is the same in s' as in s (its registers and its program
       counter);
     - the memory of s and s' agree on its stack and trusted stack;
     - its view is the same.

     What it is for. It is thread_step_isolation (ThreadIsolation.v) for
     any number of steps: nothing the other threads do, and no external
     event, changes this thread's registers, stack, trusted stack or view,
     however long they run.

     Nothing about what can be reached is needed. The addresses it is
     about are fixed by owns, and ThreadInvariant holds after every step. *)
  Theorem thread_isolation n o ls s s' :
    ThreadInvariant owns s -> nth_error owns n = Some o ->
    ~ In (StepOfThread n) ls -> Run ls s s' ->
    exists t,
      nth_error s.(threads) n = Some t /\ nth_error s'.(threads) n = Some t /\
        SameBytesTags (threadMemOf o) (threadMemOf o) s.(mem) s'.(mem) /\
        viewThread s'.(mem) t = viewThread s.(mem) t.
  Proof.
    intros hinv hno hnot hrun.
    assert (h : nth_error s'.(threads) n = nth_error s.(threads) n /\
                SameBytesTags (threadMemOf o) (threadMemOf o) s.(mem) s'.(mem)).
    { revert hinv hnot. induction hrun as [s | l ls s s1 s' hstep hrun ih]; intros hinv hnot.
      - split; [reflexivity | split; reflexivity].
      - destruct ih as (ih1 & ih2).
        + exact (thread_invariant_preserved owns layoutOk execValid sysValid deviceValid _ _ hinv
                   (StepLabelled_Step _ _ _ hstep)).
        + intros h. apply hnot. right. exact h.
        + assert (h1 : nth_error s1.(threads) n = nth_error s.(threads) n /\
                       SameBytesTags (threadMemOf o) (threadMemOf o) s.(mem) s1.(mem)).
          { apply (step_same_on owns layoutOk execValid sysValid deviceValid n o l s s1 hinv hno); [| exact hstep].
            intros ->. apply hnot. left. reflexivity. }
          destruct h1 as (h1 & h2).
          split; [rewrite ih1; exact h1 | exact (SameBytesTags_trans _ _ _ _ h2 ih2)]. }
    destruct h as (h1 & h2).
    assert (hlt : n < length s.(threads)).
    { rewrite <- (Forall2_length (proj2 (proj2 hinv))). apply nth_error_Some. congruence. }
    apply nth_error_Some in hlt. destruct (nth_error s.(threads) n) as [t |] eqn:hn; [| congruence].
    exists t. split; [reflexivity |]. split; [exact h1 |]. split; [exact h2 |].
    destruct (nth_ok owns s n t hinv hn) as (_ & o' & _ & _ & _ & hno' & hok).
    rewrite hno in hno'. injection hno' as <-.
    exact (viewLocal _ layoutOk t _ _ (SameBytesTags_trustedStackRegion o t _ _ (proj1 hok) h2)).
  Qed.

  (* What it is. Take a group G, a state s that satisfies ThreadInvariant,
     and a set of addresses r that contains what everything outside the
     group may ever write, starting in s (ContainsGroupWritable). Take a
     run from s to s' in which nothing in the group steps. Then
     - every thread in the group is as thread_isolation says: its
       registers, its program counter, its stack, its trusted stack and its
       view are the same in s and s';
     - the memories of s and s' are the same outside r.

     What it is for. It is thread_isolation for a group. The first part
     needs nothing of r. The second part is about the rest of the memory
     that the group uses: shared memory that the others can never get a cap
     with the Store permission to, such as the globals of a compartment
     that only the group calls.

     It is about runs in which the group does not step. isolate_isolation
     is about runs in which it does. *)
  Theorem group_isolation G r ls s s' :
    ThreadInvariant owns s ->
    ContainsGroupWritable (fun l => negb (G l)) r s ->
    (forall l, In l ls -> G l = false) -> Run ls s s' ->
    (forall n o, G (StepOfThread n) = true -> nth_error owns n = Some o ->
       exists t,
         nth_error s.(threads) n = Some t /\ nth_error s'.(threads) n = Some t /\
           SameBytesTags (threadMemOf o) (threadMemOf o) s.(mem) s'.(mem) /\
           viewThread s'.(mem) t = viewThread s.(mem) t) /\
      SameOutside s.(mem) s'.(mem) r.
  Proof.
    intros hinv hC hnot hrun. split.
    - intros n o hg hno. apply (thread_isolation n o ls s s' hinv hno); [| exact hrun].
      intros hin. rewrite (hnot _ hin) in hg. discriminate hg.
    - apply (group_writes owns layoutOk execValid sysValid deviceValid (fun l => negb (G l)) r ls s s' hinv hC); [| exact hrun].
      intros l hin. rewrite (hnot l hin). reflexivity.
  Qed.

  (* What it is. Take a state s that satisfies ThreadInvariant and in which
     I is an isolate. Take two runs from s, to sA and to sB, in which the
     isolate takes the same steps, and sees the same globalRegs before each
     of them. Then sA and sB are the same for the isolate. It is a special
     case of isolate_noninterference where the initial state is the same.

     What it is for. The two runs differ only in what the others do. So it
     says that nothing the others do, while running at the same time,
     affects the isolate, except through the three that
     isolate_noninterference lists.

     This is why it is called isolation. thread_isolation and
     group_isolation say that a thread or a group that does not step stays
     the same, whatever the others do. An isolate does step, so it changes.
     But it changes in the same way, whatever the others do. *)
  Theorem isolate_isolation I rb rt stepsA stepsB s sA sB :
    ThreadInvariant owns s -> Isolate I rb rt s ->
    IsolateRun I stepsA s sA -> IsolateRun I stepsB s sB ->
    map (fun x => (x.(stepLabel), x.(globalsBefore))) stepsA =
      map (fun x => (x.(stepLabel), x.(globalsBefore))) stepsB ->
    stepsA = stepsB /\ SameForIsolate I rb rt sA sB.
  Proof.
    intros hinv hisl hA hB. apply (isolate_noninterference I rb rt stepsA stepsB s s); try assumption. apply SameForIsolate_refl.
  Qed.

  (* ---------------------------------------------------------------- *)
  (* Confidentiality                                                   *)
  (* ---------------------------------------------------------------- *)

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
     memory.

     It is proved from group_noninterference, with
     - the group G being every step except those of the thread with entry
       oj: the steps of all the other threads, and all external events;
     - rb and rt both being every address outside that thread's stack
       and trusted stack and outside spill memory (outsideThread oj). By
       visible_DependsOnEverGroup (GroupEverReach.v), that contains what
       the group may ever depend on.
     The group theorem says more: rb and rt may be smaller than
     outsideThread oj. They can leave out shared memory that the group can
     never load or fetch from, such as the globals of a compartment that no
     thread of the group can ever call. So the run does not depend on that
     memory either. *)
  Theorem thread_confidentiality opre oj opost ls sA sB sA' :
    owns = opre ++ oj :: opost ->
    ThreadInvariant owns sA ->
    SameExceptThread (length opre) oj sA sB ->
    ~ In (StepOfThread (length opre)) ls ->
    Run ls sA sA' ->
    exists sB', Run ls sB sB' /\ SameExceptThread (length opre) oj sA' sB'.
  Proof.
    intros hs hinv (hthr & hg & hm) hnot hrun.
    destruct (split_to_nth _ _ _ hthr) as (hlt & hlen & hnth).
    set (G := fun l => match l with StepOfThread n => negb (n =? length opre) | _ => true end).
    assert (hG : forall n, G (StepOfThread n) = true <-> n <> length opre)
      by (intros n; cbn; rewrite negb_true_iff; apply Nat.eqb_neq).
    pose proof (proj1 hinv) as hown.
    destruct (group_noninterference G (outsideThread oj) (outsideThread oj) ls sA sB sA' hinv)
      as (sB' & hrB & hg' & hm' & hn').
    - apply (visible_DependsOnEverGroup owns layoutOk); [exact hinv | |].
      + intros a [h1 h2]. unfold outsideThread.
        rewrite h1, (h2 oj (this_In _ _ _ _ hs)). reflexivity.
      + intros n o hgn hn a ha. apply hG in hgn.
        apply (visible_outside owns layoutOk opre oj opost o hown hs); [| apply threadMemOf_visible; exact ha].
        rewrite hs in hn. exact (nth_other_In opre oj opost n o hn hgn).
    - split; [exact hg | split; [exact hm |]]. intros n hn. apply hnth. apply hG. exact hn.
    - intros [n | d e |] hl; [| reflexivity | reflexivity]. apply hG. intros ->. exact (hnot hl).
    - exact hrun.
    - exists sB'. split; [exact hrB |]. split; [| split; [exact hg' | exact hm']].
      pose proof (run_length _ _ _ hrun). pose proof (run_length _ _ _ hrB).
      apply nth_to_split; [lia | lia |]. intros k hk. apply hn'. apply hG. exact hk.
  Qed.

  (* What it is. Take a group G, a state sA that satisfies ThreadInvariant,
     and two sets of addresses rb and rt that contain what everything
     outside the group may ever depend on, starting in sA
     (DependsOnEverGroup). Take another state sB that is the same for
     everything outside the group (SameForGroup). What the group has may
     differ in any way: its threads' registers, stacks and trusted stacks,
     and all other memory outside rb and rt.

     Take a run from sA in which nothing in the group steps. Then the same
     run can be taken from sB, and the final states are again the same for
     everything outside the group.

     What it is for. It is thread_confidentiality for a group. It is
     group_noninterference for the group of everything outside G, and
     is stated here because it is read the other way: as what the others
     can learn of G. *)
  Theorem group_confidentiality G rb rt ls sA sB sA' :
    ThreadInvariant owns sA ->
    DependsOnEverGroup (fun l => negb (G l)) rb rt sA ->
    SameForGroup (fun l => negb (G l)) rb rt sA sB ->
    (forall l, In l ls -> G l = false) ->
    Run ls sA sA' ->
    exists sB', Run ls sB sB' /\ SameForGroup (fun l => negb (G l)) rb rt sA' sB'.
  Proof.
    intros hinv hC hsame hnot hrun.
    apply (group_noninterference
             (fun l => negb (G l)) rb rt ls sA sB sA' hinv hC hsame); [| exact hrun].
    intros l hin. rewrite (hnot l hin). reflexivity.
  Qed.

  (* ---------------------------------------------------------------- *)
  (* Compartments                                                      *)
  (* ---------------------------------------------------------------- *)

  (* Take a compartment call that succeeds (SysCall), to the entry e of
     the compartment comp, from memory m and view v to memory m' and
     view v'. Suppose the caller's stack pointer has no key to seal or
     unseal with (NoKeys). Then every cap c the callee can reach
     afterwards is one of:
     - reachable from what the callee is given (CalleeGiven);
     - a cap to its own stack only (OnlyStack). Nothing is loaded from
       that stack: it is zeroed;
     - a return sentry into the system's code (SysRetSentry).

     So the callee reaches nothing of the caller's except through what
     the caller passed. *)
  Theorem callee_reaches_only ts m v m' v' entryRef comp e c :
    SysCall ts m v m' v' entryRef ->
    readEntry m entryRef = Some (comp, e) ->
    NoKeys v.(regContext).(crossCompartmentSaves).(stackPtr) ->
    ReachableCap m' (heldAllRegs v') c ->
    ReachableCap m' (CalleeGiven comp e v v') c \/
      OnlyStack v'.(regContext).(crossCompartmentSaves).(stackPtr) c \/
      SysRetSentry c.
  Proof.
    intros (rcu & ri & comp0 & e0 & -> & hre & hcs & _ & hz & _ & henter & _) hentry hnk h.
    assert (heq : comp0 = comp /\ e0 = e) by (rewrite hre in hentry; injection hentry; auto).
    destruct heq as [-> ->].
    destruct henter as (_ & hgl & hret & hcsv & hargs & hscr).
    induction h as [c inPf | y _ IHy z yz | x _ IHx y z xyz
                   | x _ IHx y _ IHy z xyz | x _ IHx y _ IHy z xyz
                   | y _ IHy z yz].
    - destruct inPf as [hpc | hreg].
      { left. apply Refl. left. exact hpc. }
      unfold heldNonPccRegs, regList, savedList in hreg. simpl in hreg.
      destruct hreg as [hsp | [hg | [hr | hrest]]].
      + right. left.
        destruct hcs as (cu & i & cu' & i' & hstk & hsp' & hle & _).
        rewrite hsp' in hsp. injection hsp as <-.
        destruct (hnk cu i (proj1 hstk)) as [hs hu].
        split; [| split].
        * intros a ha. rewrite hsp'. exact ha.
        * intros k. simpl. destruct (sealK i' k) eqn:ek; [| reflexivity].
          rewrite <- (hs k). symmetry. exact (sealKLe _ _ hle k ek).
        * intros k. simpl. destruct (unsealK i' k) eqn:ek; [| reflexivity].
          rewrite <- (hu k). symmetry. exact (unsealKLe _ _ hle k ek).
      + left. apply Refl. right. left. rewrite hgl in hg. injection hg as ->. reflexivity.
      + right. right. destruct hret as (cu & i & hra & _ & hsub & _).
        rewrite hra in hr. injection hr as <-. exists cu, i. split; [reflexivity | exact hsub].
      + apply in_app_or in hrest. destruct hrest as [hc | hrest].
        { rewrite hcsv in hc. destruct (not_in_zeros _ _ hc). }
        apply in_app_or in hrest. destruct hrest as [ha | hs].
        * left. apply Refl. right. right. rewrite hargs in ha. exact (in_keepFirst _ _ _ ha).
        * rewrite hscr in hs. destruct (not_in_zeros _ _ hs).
    - destruct IHy as [ry | [sy | ty]].
      + left. exact (StepRestrict _ _ y ry z yz).
      + right. left. apply (OnlyStack_le _ y z); [| exact sy].
        destruct y as [cy iy | k cy iy]; simpl in yz.
        * destruct yz as (cu' & i' & -> & hle). exact hle.
        * destruct yz as (i' & -> & hsle). exact (CapInfo_sealed_le_le _ _ hsle).
      + right. right. destruct ty as (cu & i & -> & hsub). simpl in yz.
        destruct yz as (i' & -> & hsle). exists cu, i'. split; [reflexivity |].
        intros a ha. exact (hsub a (addrsLe _ _ (CapInfo_sealed_le_le _ _ hsle) a ha)).
    - destruct IHx as [rx | [sx | tx]].
      + left. exact (StepLoadCap _ _ x rx y z xyz).
      + destruct xyz as (cx & a & ca & -> & _ & _ & hcov & hrd & _).
        destruct sx as (hsub & _). simpl in hsub.
        pose proof (capAddrBytes_len ca) as hlen.
        destruct (capAddrBytes ca) as [| a0 l] eqn:el.
        { simpl in hlen. pose proof (capsizePos _ layoutOk). lia. }
        assert (hin : In a0 (capAddrBytes ca)) by (rewrite el; left; reflexivity).
        destruct (hz a0 (hsub a0 (hcov a0 hin))) as [_ htag].
        rewrite (proj1 (capAddrBytes_spec a0 ca) hin) in htag.
        unfold readCap in hrd. rewrite htag in hrd. discriminate.
      + destruct xyz as (cx & a & ca & -> & _). destruct tx as (? & ? & heq & _). discriminate.
    - destruct IHx as [rx | [sx | tx]].
      + destruct IHy as [ry | [sy | ty]].
        * left. exact (StepSeal _ _ x rx y ry z xyz).
        * right. left. destruct xyz as (cx & a & k & cy & i & _ & _ & -> & _ & ->). exact sy.
        * destruct xyz as (cx & a & k & cy & i & _ & _ & -> & _).
          destruct ty as (? & ? & heq & _). discriminate.
      + destruct xyz as (cx & a & k & cy & i & -> & hk & _).
        destruct sx as (_ & hsk & _). simpl in hsk. rewrite hsk in hk. discriminate.
      + destruct xyz as (cx & a & k & cy & i & -> & _).
        destruct tx as (? & ? & heq & _). discriminate.
    - destruct IHx as [rx | [sx | tx]].
      + destruct IHy as [ry | [sy | ty]].
        * left. exact (StepUnseal _ _ x rx y ry z xyz).
        * right. left. destruct xyz as (cx & a & k & cy & i & _ & _ & -> & ->). exact sy.
        * destruct xyz as (cx & a & k & cy & i & _ & _ & -> & _).
          destruct ty as (? & ? & heq & _). discriminate.
      + destruct xyz as (cx & a & k & cy & i & -> & hk & _).
        destruct sx as (_ & _ & hsk). simpl in hsk. rewrite hsk in hk. discriminate.
      + destruct xyz as (cx & a & k & cy & i & -> & _).
        destruct tx as (? & ? & heq & _). discriminate.
    - destruct IHy as [ry | [sy | ty]].
      + left. exact (StepLink _ _ y ry z yz).
      + right. left. destruct yz as (cy & i & cu & -> & _ & ->). exact sy.
      + destruct yz as (cy & i & cu & -> & _). destruct ty as (? & ? & heq & _). discriminate.
  Qed.

  (* Take a return (SysReturn; forced or not) that pops the frame f,
     from memory m and view v to memory m' and view v'. Then every cap
     the caller can reach afterwards is reachable from what it gets
     back (CallerGets).

     So the caller reaches nothing of the callee's except through the
     return values, and through memory it could already reach. On a
     forced return there are no return values. *)
  Theorem caller_reaches_only ts m v m' v' forced f rest c :
    SysReturn ts m v m' v' forced ->
    v.(trustedStack) = f :: rest ->
    ReachableCap m' (heldAllRegs v') c ->
    ReachableCap m' (CallerGets f v v') c.
  Proof.
    intros (f0 & rest0 & hts & _ & hccs & _ & hargs & hscr & _) htsf.
    rewrite hts in htsf. injection htsf as -> _.
    apply ReachableCap_origin. clear c. intros c [hpc | hreg].
    { left. exact hpc. }
    unfold heldNonPccRegs, regList in hreg. rewrite hccs in hreg.
    apply in_app_or in hreg. destruct hreg as [hs | hrest].
    { right. left. exact hs. }
    apply in_app_or in hrest. destruct hrest as [ha | hs].
    - right. right. rewrite hargs in ha. destruct forced.
      + unfold withPrefix in ha. simpl in ha. destruct ha as [ha | ha]; [discriminate |].
        destruct (not_in_zeros _ _ ha).
      + exact (in_keepFirst _ _ _ ha).
    - rewrite hscr in hs. destruct (not_in_zeros _ _ hs).
  Qed.

  (* ---------------------------------------------------------------- *)
  (* Memory that never changes                                         *)
  (* ---------------------------------------------------------------- *)

  (* No step changes read-only memory (readOnlyMem): neither a step of a
     thread, nor an external event *)
  Theorem read_only_unchanged s s' :
    ThreadInvariant owns s -> Step s s' ->
    SameBytesTags readOnlyMem readOnlyMem s.(mem) s'.(mem).
  Proof.
    intros (hown & hmem & hthreads) [(pre & t & t' & post & hs & hstep & hs') | hext].
    - rewrite hs in hthreads.
      destruct (Forall2_split _ _ _ _ _ hthreads) as (opre & o & opost & hsplit & hpre & hok & hpost).
      pose proof (this_In _ _ _ _ hsplit) as hin.
      destruct hstep as [g' m' t' out hex | g1 m1 t1 out g' m' t' hex hsysf].
      + exact (exec_readOnly owns layoutOk execValid o _ _ t _ _ t' _ hin hmem hok hex).
      + destruct (sysValid _ _ _ _ _ _ _ hsysf) as (hsr & hsys & hsysread).
        apply (SameBytesTags_trans readOnlyMem s.(mem) m1 m').
        * exact (exec_readOnly owns layoutOk execValid o _ _ t _ m1 t1 _ hin hmem hok hex).
        * pose proof (exec_ThreadOk owns layoutOk execValid o _ _ t _ m1 t1 _ hown hin hmem hok hex)
            as hok1.
          apply (SameOutside_SameOn (threadMemOf o) readOnlyMem m1 m'
                   (sys_same_outside owns o t1 m1 m' _ out hok1 hsys) (readOnlyWhole _ layoutOk)).
          intros a ha. exact (proj2 (readOnlyShared _ layoutOk a ha) o hin).
    - destruct hext as [(_ & d & e & hstep) | (_ & _ & hsp)].
      2: { apply (SameOutside_SameOn spillMem readOnlyMem _ _ hsp (readOnlyWhole _ layoutOk)).
           intros a ha. exact (proj1 (readOnlyShared _ layoutOk a ha)). }
      destruct (deviceValid _ _ _ _ _ _ hstep) as ((m1 & hupd & (hdev & _)) & _).
      apply (SameBytesTags_trans readOnlyMem _ m1).
      + apply (update_same_on_unreachable readOnlyMem _ _ _ hupd (readOnlyWhole _ layoutOk)).
        intros a ha (cu & i & hr & hs & hia).
        exact (okReadOnly _ _ _ (proj1 (deviceReachable_ok owns d _ _ layoutOk hmem hr eq_refl)) a hia ha hs).
      + apply (SameOutside_SameOn (deviceMem d) readOnlyMem m1 _ hdev (readOnlyWhole _ layoutOk)).
        intros a ha. destruct (deviceMem d a) eqn:ed; [| reflexivity].
        destruct (readOnlyNotDevice _ layoutOk d a ha ed).
  Qed.

  (* No step changes the system's code. *)
  Theorem system_code_unchanged s s' :
    ThreadInvariant owns s -> Step s s' -> SameBytesTags sysCode sysCode s.(mem) s'.(mem).
  Proof.
    intros (hown & hmem & hthreads) [(pre & t & t' & post & hs & hstep & hs') | hext].
    - rewrite hs in hthreads.
      destruct (Forall2_split _ _ _ _ _ hthreads) as (opre & o & opost & hsplit & hpre & hok & hpost).
      exact (thread_step_sysCode owns layoutOk execValid sysValid o _ _ t _ _ t' hown (this_In _ _ _ _ hsplit) hmem hok hstep).
    - apply (external_same_region owns layoutOk deviceValid s s' sysCode hmem hext (sysCodeWhole _ layoutOk)).
      + intros a ha. exact (proj1 (sysCodeShared _ layoutOk a ha)).
      + intros a ha _ hn. rewrite ha in hn. discriminate.
  Qed.

  (* What it is. Take a thread t, with entry o in owns, in a memory mA that
     satisfies the invariant for this thread (MemOk mA and ThreadOk o t
     mA). Suppose that its program counter is not at an address in the
     system's code. Take another memory mB that agrees with mA on everything
     visible to the thread (its stack, its trusted stack and the whole
     shared memory), except perhaps the system's code (visibleExceptSysCode).
     So the system's code may be anything in mB.

     Suppose the thread takes a step from mA: globalRegs becomes g', the
     memory mA', and the thread t'. Then the thread can take the same step
     from mB: with the same new globalRegs g', the same new thread t', and a
     new memory mB' that agrees with mA' on the same addresses.

     What it is for. It says that what the system's code is does not affect
     a thread, so the thread cannot learn it. That the thread cannot change
     it is system_code_unchanged.

     It is thread_step_noninterference (ThreadConfidentiality.v) with the
     system's code hidden from the thread too. If the program counter is at
     an address in the system's code, the step is the system's own, and this
     says nothing about it. *)
  Theorem system_code_step_confidentiality o t g mA mB g' mA' t' :
    OwnsOk owns -> In o owns -> MemOk owns mA -> ThreadOk owns o t mA ->
    pcInSysCode (viewThread mA t).(pcc) = false ->
    SameBytesTags (visibleExceptSysCode owns o) (visibleExceptSysCode owns o) mA mB ->
    ThreadStep g mA t g' mA' t' ->
    exists mB', ThreadStep g mB t g' mB' t' /\
                  SameBytesTags (visibleExceptSysCode owns o) (visibleExceptSysCode owns o) mA' mB'.
  Proof.
    intros hown hin hmem hok hpc.
    exact (thread_step_noninterference_reachable owns layoutOk execValid sysValid
             (visibleExceptSysCode owns o) (visibleExceptSysCode owns o) t g mA mB g' mA' t'
             (PcOk_noSystem owns _ _ (proj2 (proj1 (proj2 hok))))
             (visibleExceptSysCode_DependsOn owns layoutOk o t mA hin hmem hok hpc)).
  Qed.
End MainTheorems.
