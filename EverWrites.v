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
  ThreadInvariantPreserved ThreadConfidentiality EverReach GroupEverReach.

(* What any number of steps may change in memory.

   thread_step_writes (ThreadConfidentiality.v) is about one step. Its
   set r contains what the thread can write in this step, and after the
   step the thread may be able to write more. This file replaces what the
   thread can reach in this step by what it can ever reach
   (ThreadEverReachable in EverReach.v, GroupEverReachable in
   GroupEverReach.v), which no step makes bigger. So the same r works
   for any number of steps.

   The theorems, in the order they appear, after the helper lemmas:
   - thread_writes: any number of steps of a thread change only the
     memory the thread can ever write (ContainsEverWritable);
   - group_writes: the same for a group of threads and external
     events (ContainsGroupWritable);
   - visible_ContainsGroupWritable: shared memory, the stacks and trusted
     stacks of the group's threads, and spill memory if the group has
     steps of it, contain the memory the group can ever write;
   - thread_isolation: thread_step_isolation (ThreadIsolation.v) for any
     number of steps: a run in which a thread does not step leaves that
     thread's registers, program counter, stack and trusted stack
     unchanged;
   - group_isolation: the same for a group: if nothing in the group steps,
     its threads stay the same, and so does all memory that nothing outside
     the group can ever write. *)

Section EverWrites.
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
  (* Helpers                                                           *)
  (* ---------------------------------------------------------------- *)

  Lemma SameOutside_refl m r : SameOutside m m r.
  Proof. split; reflexivity. Qed.

  (* A memory update made with the caps held changes memory only at
     addresses in caps that are reachable and have the Store permission *)
  Lemma update_writes r m held m1 :
    ValidMemUpdate m held m1 ->
    (forall cu i, ReachableCap m held (Unsealed cu i) -> hasPerm i Perm.Store ->
                  SubsetB i.(addrs) r) ->
    SameOutside m m1 r.
  Proof.
    intros (hcap & hdata & htag) hun. split.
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
  (* One thread                                                        *)
  (* ---------------------------------------------------------------- *)

  (* What it is. The set of addresses r contains what the thread t,
     starting in memory m, may ever write by its own steps. "Can ever
     reach" below is ThreadEverReachable (EverReach.v). r has:
     1. every address in every unsealed cap the thread can ever reach
        that has the Store permission;
     2. every address of the thread's trusted stack. The system writes
        the frames there.
     r may have more addresses than these.

     What it is for. It is ContainsWritable (ThreadConfidentiality.v),
     with ThreadEverReachable in place of ReachableCap. It keeps holding
     after a step of the thread (ContainsEverWritable_step). *)
  Definition ContainsEverWritable (r : Addr -> bool) (m : Memory) (t : Thread) : Prop :=
    (forall cu i, ThreadEverReachable m t (Unsealed cu i) -> hasPerm i Perm.Store ->
                  SubsetB i.(addrs) r) /\
      SubsetB (trustedStackRegion t) r.

  (* What an instruction leaves for the system transition that follows it:
     - it changed memory only at addresses in r;
     - the frames are the same;
     - the addresses in the stack pointer, if it is a stack cap, are in r *)
  Lemma exec_ever r o g m t g1 m1 t1 out :
    OwnsOk owns -> In o owns -> MemOk owns m -> ThreadOk owns o t m ->
    ContainsEverWritable r m t -> exec g m t = (g1, m1, t1, out) ->
    SameOutside m m1 r /\
      (viewThread m1 t1).(trustedStack) = (viewThread m t).(trustedStack) /\
      t1.(trustedStackCapReg) = t.(trustedStackCapReg) /\
      forall cu i,
        StackCap (viewThread m1 t1).(regContext).(crossCompartmentSaves).(stackPtr) cu i ->
        SubsetB i.(addrs) r.
  Proof.
    intros hown hin hmem hok (h1 & _) hex.
    pose proof (PcOk_noSystem owns _ _ (proj2 (proj1 (proj2 hok)))) as hnosys.
    destruct (execValid _ _ _ _ _ _ _ hnosys hex) as (hsr & _ & hupd & hregs & _ & _ & _ & hsys & _).
    assert (hsp : forall cu i,
      StackCap (viewThread m1 t1).(regContext).(crossCompartmentSaves).(stackPtr) cu i ->
      heldNonPccRegs (viewThread m1 t1) (Unsealed cu i)).
    { intros cu i (e & _). unfold heldNonPccRegs, regList, savedList. rewrite e. left. reflexivity. }
    destruct (pcInSysCode (viewThread m t).(pcc)) eqn:epc.
    - destruct (hsys eq_refl) as (-> & -> & _).
      split; [apply SameOutside_refl |]. split; [reflexivity |]. split; [reflexivity |].
      intros cu i hst. apply (h1 cu i); [| exact (proj1 (proj2 (proj2 (proj2 (proj2 hst)))))].
      apply ERefl. left. unfold heldForExec. rewrite epc. exact (hsp cu i hst).
    - assert (hall : forall c, ReachableCap m (heldAllRegs (viewThread m t)) c -> ThreadEverReachable m t c).
      { apply Reach_EverReachable. intros c hc. apply ERefl. left. unfold heldForExec. rewrite epc. exact hc. }
      split; [| split; [| split; [exact hsr |]]].
      + apply (update_writes r m _ m1 hupd). intros cu i hr hp. exact (h1 cu i (hall _ hr) hp).
      + apply (tsLocal _ layoutOk t t1 m m1 hsr).
        rewrite (trustedStackRegion_owns owns o t m hok).
        apply (exec_same_on owns layoutOk execValid o _ g m t g1 m1 t1 _ hin hmem hok hex).
        * apply (proj1 hown o hin).
        * intros a ha. exact (trustedStack_not_stack owns o a hown hin ha).
      + intros cu i hst. apply (h1 cu i); [| exact (proj1 (proj2 (proj2 (proj2 (proj2 hst)))))].
        exact (hall _ (hregs _ (hsp cu i hst))).
  Qed.

  (* If r satisfies condition 1 of ContainsEverWritable, it has, for
     every frame, the stack given to the call the frame is for *)
  Lemma frame_stack r o m t f :
    ThreadOk owns o t m ->
    (forall cu i, ThreadEverReachable m t (Unsealed cu i) -> hasPerm i Perm.Store ->
                  SubsetB i.(addrs) r) ->
    In f (viewThread m t).(trustedStack) ->
    SubsetB (stackExtendRegionSp f.(saved).(stackPtr)) r.
  Proof.
    intros hok h1 hf a ha. apply stackExtendRegionSp_region in ha.
    destruct (proj1 (Forall_forall _ _) (proj2 (proj2 hok)) f hf) as (_ & _ & _ & _ & cu & i & hst).
    rewrite (proj1 hst) in ha. cbn in ha.
    apply (h1 cu i); [| exact (proj1 (proj2 (proj2 (proj2 (proj2 hst))))) | exact ha].
    apply ERefl. right. left. exists f. split; [exact hf |]. left.
    unfold savedList. rewrite (proj1 hst). left. reflexivity.
  Qed.

  (* One step changes memory only at addresses in r, and afterwards r
     still contains what the thread may ever write *)
  Lemma ContainsEverWritable_step pre o post r g m t g' m' t' :
    OwnsOk owns -> MemOk owns m -> owns = pre ++ o :: post -> ThreadOk owns o t m ->
    ThreadStep g m t g' m' t' -> ContainsEverWritable r m t ->
    SameOutside m m' r /\ ContainsEverWritable r m' t'.
  Proof.
    intros hown hmem hsplit hok hstep hC.
    pose proof (this_In _ _ _ _ hsplit) as hin.
    pose proof (ThreadEverReachable_step owns layoutOk execValid sysValid pre o post _ _ _ _ _ _
                  hown hmem hsplit hok hstep) as hev.
    pose proof (step_tsreg owns execValid sysValid o _ _ _ _ _ _ hok hstep) as htsr.
    pose proof hC as (h1 & h2).
    split; [| split].
    - destruct hstep as [g' m' t' out hex | g1 m1 t1 out g' m' t' hex hs].
      + destruct (exec_ever r o _ _ _ _ _ _ _ hown hin hmem hok hC hex) as (hso & _). exact hso.
      + destruct (exec_ever r o _ _ _ _ _ _ _ hown hin hmem hok hC hex) as (hso & hfr & hsr & hsp).
        destruct (sysValid _ _ _ _ _ _ _ hs) as (_ & hsys & _).
        assert (hts1 : SubsetB (trustedStackRegion t1) r)
          by (unfold trustedStackRegion in *; rewrite hsr; exact h2).
        apply (SameOutside_trans r m m1 m' hso).
        apply (SameOutside_weaken _ _ _ _ (sys_writes r _ m1 m' _ _ hts1 hsp out hsys)).
        intros a ha. apply orb_true_iff in ha. destruct ha as [ha | ha]; [exact ha |].
        unfold topFrameStack in ha. rewrite hfr in ha.
        destruct (viewThread m t).(trustedStack) as [| f rest] eqn:hts; [discriminate ha |].
        exact (frame_stack r o m t f hok h1 ltac:(rewrite hts; left; reflexivity) a ha).
    - intros cu i hr. exact (h1 cu i (hev _ hr)).
    - unfold trustedStackRegion in *. rewrite htsr. exact h2.
  Qed.

  (* What it is. Take a thread t, with entry o in owns, in a memory m
     that satisfies the invariant for this thread (MemOk m and
     ThreadOk o t m). Take a set of addresses r that contains what the
     thread may ever write, starting in m (ContainsEverWritable r m t).
     Suppose the thread takes any number of steps, and the memory becomes
     m'. Then m and m' are the same outside r (SameOutside).

     What it is for. It is thread_step_writes (ThreadConfidentiality.v)
     for any number of steps. In particular, however long the thread runs
     alone, it does not change:
     - memory that it can only ever reach through caps without the Store
       permission (for example read-only caps);
     - shared memory that it can never get a cap to, such as the globals
       of a compartment that no chain of calls from this thread reaches.

     What it does not say. It is about one thread running alone. Another
     thread or a device may store a cap in shared memory that this
     thread then loads and writes through. group_writes below is
     about several threads and external events together. *)
  Theorem thread_writes pre o post r g m t g' m' t' :
    OwnsOk owns -> owns = pre ++ o :: post ->
    MemOk owns m -> ThreadOk owns o t m -> ContainsEverWritable r m t ->
    ThreadRun g m t g' m' t' ->
    SameOutside m m' r.
  Proof.
    intros hown hsplit hmem hok hC hrun. revert hmem hok hC.
    induction hrun as [| g m t g1 m1 t1 g' m' t' hstep hrun ih]; intros hmem hok hC.
    - apply SameOutside_refl.
    - destruct (ContainsEverWritable_step pre o post r _ _ _ _ _ _ hown hmem hsplit hok hstep hC)
        as (hso & hC1).
      destruct (thread_step_preserved owns layoutOk execValid sysValid pre o post _ _ t _ _ t1
                  hown hmem hsplit hok hstep) as [hmem1 hok1].
      exact (SameOutside_trans r m m1 m' hso (ih hmem1 hok1 hC1)).
  Qed.

  (* ---------------------------------------------------------------- *)
  (* A group of threads and external events                            *)
  (* ---------------------------------------------------------------- *)

  Section Group.
    (* The group: the steps that may happen, as in GroupEverReach.v *)
    Variable G : Label -> bool.

    (* What it is. The set of addresses r contains what the group may ever
       write by its own steps, starting in the state s. "Can ever reach"
       below is GroupEverReachable (GroupEverReach.v). r has:
       1. every address in every unsealed cap the group can ever reach
          that has the Store permission;
       2. for every thread in the group, every address of its trusted
          stack;
       3. for every device in the group, every address of its memory,
          which the device writes directly, without a cap;
       4. if the group has steps of spill memory, every address of
          spill memory.
       r may have more addresses than these.

       1 and 2 are those of ContainsEverWritable, for all the threads in
       the group taken together. *)
    Definition ContainsGroupWritable (r : Addr -> bool) (s : State) : Prop :=
      (forall cu i, GroupEverReachable G s (Unsealed cu i) -> hasPerm i Perm.Store ->
                    SubsetB i.(addrs) r) /\
      (forall n t, G (StepOfThread n) = true -> nth_error s.(threads) n = Some t ->
                   SubsetB (trustedStackRegion t) r) /\
      (forall d, HasDevice G d -> SubsetB (deviceMem d) r) /\
      (G StepOfSpillMem = true -> SubsetB spillMem r).

    (* One step of the group changes memory only at addresses in r, and
       afterwards r still contains what the group may ever write *)
    Lemma ContainsGroupWritable_step r l s s' :
      ThreadInvariant owns s -> G l = true -> StepLabelled l s s' -> ContainsGroupWritable r s ->
      SameOutside s.(mem) s'.(mem) r /\ ContainsGroupWritable r s'.
    Proof.
      intros hinv hg hstep (h1 & h2 & h3 & h4).
      pose proof (GroupEverReachable_step owns layoutOk execValid sysValid deviceValid G l s s' hinv hg hstep) as hev.
      assert (hgoal : SameOutside s.(mem) s'.(mem) r /\
        forall n t, G (StepOfThread n) = true -> nth_error s'.(threads) n = Some t ->
                    SubsetB (trustedStackRegion t) r).
      { destruct l as [n | d e |].
        - pose proof hstep as (pre & t & t' & post & hl & hs & hst & hs').
          assert (hn : nth_error s.(threads) n = Some t) by (rewrite hs, <- hl; apply nth_error_here).
          destruct (nth_ok owns s n t hinv hn) as (opre & o & opost & hsplit & _ & _ & hok).
          assert (hC : ContainsEverWritable r s.(mem) t).
          { split; [| exact (h2 n t hg hn)]. intros cu i hr.
            exact (h1 cu i (thread_in_group G s n t _ hg hn hr)). }
          destruct (ContainsEverWritable_step opre o opost r _ _ t _ _ t' (proj1 hinv)
                      (proj1 (proj2 hinv)) hsplit hok hst hC) as (hso & _ & hC').
          split; [exact hso |]. intros k tk hgk hnk. destruct (Nat.eq_dec k n) as [-> | hk].
          + rewrite hs', <- hl, nth_error_here in hnk. injection hnk as <-. exact hC'.
          + destruct (other_view owns layoutOk execValid sysValid n s s' k tk hinv hstep hk hnk)
              as [hnk0 _]. exact (h2 k tk hgk hnk0).
        - destruct hstep as (hthr & hext).
          assert (hd : HasDevice G d) by (exists e; exact hg).
          split.
          + destruct (deviceValid _ _ _ _ _ _ hext) as ((m1 & hupd & (hdev & _)) & _).
            apply (SameOutside_trans r _ m1).
            { apply (update_writes r _ _ _ hupd). intros cu i hr. apply (h1 cu i).
              revert hr. apply Reach_EverReachable. intros c hc. apply ERefl. right.
              exists d. auto. }
            exact (SameOutside_weaken _ _ _ _ hdev (h3 d hd)).
          + intros k tk hgk hnk. rewrite hthr in hnk. exact (h2 k tk hgk hnk).
        - destruct hstep as (hthr & _ & hso).
          split; [exact (SameOutside_weaken _ _ _ _ hso (h4 hg)) |].
          intros k tk hgk hnk. rewrite hthr in hnk. exact (h2 k tk hgk hnk). }
      destruct hgoal as (hso & hthr).
      split; [exact hso |]. split; [| split; [exact hthr | split; [exact h3 | exact h4]]].
      intros cu i hr. exact (h1 cu i (hev _ hr)).
    Qed.

    (* What it is. Take a state s that satisfies ThreadInvariant, and a set
       of addresses r that contains what the group may ever write,
       starting in s (ContainsGroupWritable r s). Take a run from s to s'
       in which every step is in the group. Then the memories of s and s'
       are the same outside r (SameOutside).

       What it is for. It says what a group of threads and external events
       cannot change, for as long as nothing else happens:
       - the stacks and trusted stacks of the threads that are not in the
         group;
       - shared memory that nothing in the group can ever get a cap with
         the Store permission to, such as the globals of a compartment
         that no thread of the group can ever call, or the memory of a
         device that is not in the group.

       With group_noninterference (GroupEverReach.v), the group
       neither depends on memory it can never read, nor changes memory it
       can never write.

       What it does not say. Steps that are not in the group are not
       allowed in the run. A thread that is not in the group may change
       any memory it can write, and may pass the group a cap. Isolate.v
       says when such steps do not matter. *)
    Theorem group_writes r ls s s' :
      ThreadInvariant owns s -> ContainsGroupWritable r s ->
      (forall l, In l ls -> G l = true) -> Run ls s s' ->
      SameOutside s.(mem) s'.(mem) r.
    Proof.
      intros hinv hC hls hrun. revert hinv hC hls.
      induction hrun as [s | l ls s s1 s' hstep hrun ih]; intros hinv hC hls.
      - apply SameOutside_refl.
      - destruct (ContainsGroupWritable_step r l s s1 hinv (hls l (or_introl eq_refl)) hstep hC)
          as (hso & hC1).
        apply (SameOutside_trans r _ s1.(mem) _ hso). apply ih; [| exact hC1 |].
        + exact (thread_invariant_preserved owns layoutOk execValid sysValid deviceValid _ _ hinv
                   (StepLabelled_Step _ _ _ hstep)).
        + intros l' hl'. apply hls. right. exact hl'.
    Qed.

    (* Take a set of addresses r that has all of shared memory, for every
       thread in the group its stack and its trusted stack, and spill
       memory if the group has steps of it. In a state that satisfies
       ThreadInvariant, r contains what the group may ever write. So
       group_writes can always be applied with such an r. Smaller
       sets, if they satisfy ContainsGroupWritable, say more. *)
    Lemma visible_ContainsGroupWritable r s :
      ThreadInvariant owns s ->
      (forall a, SharedAddr owns a -> r a = true) ->
      (forall n o, G (StepOfThread n) = true -> nth_error owns n = Some o -> SubsetB (threadMemOf o) r) ->
      (G StepOfSpillMem = true -> SubsetB spillMem r) ->
      ContainsGroupWritable r s.
    Proof.
      intros hinv hsh hown hsp. split; [| split; [| split; [| exact hsp]]].
      - intros cu i hr _ a ha.
        destruct (GroupEverReachable_addr owns layoutOk G s _ a hinv hr eq_refl ha) as [(n & o & hg & hn & h) | h].
        + apply (hown n o hg hn). unfold threadMemOf. rewrite h. reflexivity.
        + exact (hsh a h).
      - intros n t hg hn. destruct (nth_ok owns s n t hinv hn) as (pre & o & post & _ & _ & hno & hok).
        rewrite (trustedStackRegion_owns owns o t _ hok). intros a ha.
        apply (hown n o hg hno). apply trustedStack_sub. exact ha.
      - intros d _ a ha. exact (hsh a (deviceShared _ layoutOk d a ha)).
    Qed.
  End Group.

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
          { destruct (label_cases l) as [(k & ->) | hl].
            - assert (hk : n <> k) by (intros ->; apply hnot; left; reflexivity).
              destruct hstep as (pre & t & t' & post & hl & hs & hst & hs').
              split; [rewrite hs, hs'; apply nth_error_other; lia |].
              assert (hn : nth_error s.(threads) k = Some t) by (rewrite hs, <- hl; apply nth_error_here).
              destruct (nth_ok owns s k t hinv hn) as (opre & o' & opost & hsplit & hlen & _ & hok).
              refine (thread_step_same_on owns layoutOk execValid sysValid opre o' opost o _ _ t _ _ t'
                        (proj1 hinv) (proj1 (proj2 hinv)) hsplit hok _ hst).
              apply (nth_other_In opre o' opost n); [rewrite <- hsplit; exact hno | lia].
            - pose proof (external_label l s s1 hl hstep) as hsx.
              split; [rewrite (external_threads s s1 hsx); reflexivity |].
              exact (external_same_on owns layoutOk deviceValid s s1 o (proj1 hinv) (proj1 (proj2 hinv))
                       (nth_error_In _ _ hno) hsx). }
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
     (Isolate.v) is about runs in which it does. *)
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
    - apply (group_writes (fun l => negb (G l)) r ls s s' hinv hC); [| exact hrun].
      intros l hin. rewrite (hnot l hin). reflexivity.
  Qed.
End EverWrites.
