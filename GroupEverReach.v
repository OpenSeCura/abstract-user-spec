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
  ThreadInvariantPreserved ThreadConfidentiality EverReach.

(* Confidentiality for any number of steps of a group of threads and
   external events, which are steps of devices and of spill memory
   (StepExternal in Machine.v).

   thread_run_confidentiality (EverReach.v) is about one thread running
   alone. It cannot allow other threads or external events in between:
   another thread may store a cap in shared memory, and this thread may
   then load it. So what one thread can ever reach may become bigger when
   another thread steps.

   This file takes all the steps that may happen together: a group G of
   threads and external events. The caps the group can ever reach
   (GroupEverReachable) are those that can ever be reached from the caps
   of all its threads, and the caps in the memory of all its devices,
   together. Steps of spill memory bring in none: they change only spill
   memory, and nothing in the group can load from there. A cap that one
   member of the group passes to another is already in this set. So no
   step of the group makes the set bigger.

   The theorems, in the order they appear, after the helper lemmas:
   - GroupEverReachable_step: whatever a group can ever reach after a
     step of the group, it could already ever reach before the step;
   - group_run_confidentiality: any number of steps of a group depend
     only on the memory the group can ever depend on
     (DependsOnEverGroup), and on the registers of the threads in the
     group;
   - visible_DependsOnEverGroup: shared memory, and the stacks and
     trusted stacks of the group's threads, contain the memory the group
     can ever depend on;
   - thread_noninterference_from_group: thread_noninterference
     (ThreadConfidentiality.v), proved from group_run_confidentiality;
   - group_noninterference: what a group has does not affect anything
     outside it, for as long as nothing in the group steps. *)

Section GroupEverReach.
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

  (* The group: the steps that may happen. StepOfThread n is in G if the
     n-th thread (counting from 0) is in the group, StepOfDevice d e if
     the device d may step with the event e, and StepOfSpillMem if spill
     memory may step. *)
  Variable G : Label -> bool.

  (* The device d is in the group: it may step with some event *)
  Definition HasDevice (d : Device) : Prop := exists e, G (StepOfDevice d e) = true.

  (* ---------------------------------------------------------------- *)
  (* The caps a group can ever reach                                   *)
  (* ---------------------------------------------------------------- *)

  (* What it is. The caps the group starts from in the state s:
     1. for every thread in the group, the caps that thread starts from
        (StartOfEverReachable in EverReach.v): those in its registers, its program
        counter and its frames, and the system's return addresses;
     2. for every device in the group, the caps stored in its memory
        (deviceHeld), which is what a step of the device starts from.

     What it is for. The caps of all the members are taken together, not
     one member at a time. This matters: a cap that can unseal, in one
     thread, and a sealed cap, in another, reach together what neither
     reaches alone. *)
  Definition GroupStart (s : State) (c : Cap) : Prop :=
    (exists n t, G (StepOfThread n) = true /\ nth_error s.(threads) n = Some t /\
                   StartOfEverReachable (viewThread s.(mem) t) c) \/
      (exists d, HasDevice d /\ deviceHeld d s.(mem) c).

  (* The caps the group can ever reach in the state s, by its own steps *)
  Definition GroupEverReachable (s : State) : Cap -> Prop := EverReachable s.(mem) (GroupStart s).

  (* What it is. S is the stack of a thread in the group, or nothing.

     What it is for. In a state that satisfies ThreadInvariant, every cap
     the group can ever reach satisfies CapOk S for such an S
     (GroupEverReachable_ok). There is no one S for all of them, as the
     group may have several threads. *)
  Definition GroupStack (S : Addr -> bool) : Prop :=
    S = noAddrs \/
      exists n o, G (StepOfThread n) = true /\ nth_error owns n = Some o /\ S = stackOf o.

  (* ---------------------------------------------------------------- *)
  (* Helpers                                                           *)
  (* ---------------------------------------------------------------- *)

  Lemma EverReachable_origin m (origSet origSet' : Cap -> Prop) :
    (forall c, origSet c -> origSet' c) ->
    forall c, EverReachable m origSet c -> EverReachable m origSet' c.
  Proof.
    intros h. apply EverReachable_mono.
    - intros c hc. apply ERefl. exact (h c hc).
    - intros c ca d _ _ _ hrd. left. exact hrd.
  Qed.

  (* The n-th thread satisfies its part of ThreadInvariant, with the n-th
     entry in owns *)
  Lemma nth_ok s n t :
    ThreadInvariant owns s -> nth_error s.(threads) n = Some t ->
    exists pre o post, owns = pre ++ o :: post /\ length pre = n /\
                         nth_error owns n = Some o /\ ThreadOk owns o t s.(mem).
  Proof.
    intros (_ & _ & hth) hn. destruct (nth_error_split _ _ hn) as (l1 & l2 & e & hl).
    rewrite e in hth. destruct (Forall2_split _ _ _ _ _ hth) as (pre & o & post & hs & hpre & hok & _).
    assert (hlen : length pre = n) by (rewrite (Forall2_length hpre); exact hl).
    exists pre, o, post. split; [exact hs |]. split; [exact hlen |]. split; [| exact hok].
    rewrite hs, <- hlen. apply nth_error_here.
  Qed.

  Lemma nth_other_In [A] (pre : list A) x post k y :
    nth_error (pre ++ x :: post) k = Some y -> k <> length pre -> In y (pre ++ post).
  Proof.
    revert k. induction pre as [| a pre ih]; intros [| k] h hk; simpl in *.
    - contradiction.
    - exact (nth_error_In _ _ h).
    - injection h as ->. left. reflexivity.
    - right. apply (ih k h). lia.
  Qed.

  (* A cap stored in a cell all of whose addresses are in a CapInfo that
     satisfies InfoOk S and has no address in sysCode, satisfies CapOk S *)
  Lemma group_cell_ok S m i ca c :
    GroupStack S -> MemOk owns m -> InfoOk owns S i ->
    (forall a, i.(addrs) a = true -> sysCode a = false) ->
    coversCapAddr i ca -> readCap m ca = Some c -> CapOk owns S c.
  Proof.
    intros [-> | (n & o & _ & hn & ->)] hmem hi hns hcov hrd.
    - destruct (cell_nonempty ca (capsizePos _ layoutOk)) as (b & hb).
      destruct (okAddrs _ _ _ hi b (hcov b hb)) as [e | e]; [discriminate e |].
      exact (proj1 (hmem ca c b hrd hb) e (hns b (hcov b hb))).
    - exact (MemOk_covered owns o m i ca c (capsizePos _ layoutOk) (nth_error_In _ _ hn)
               hmem hi hns hcov hrd).
  Qed.

  Lemma GroupEverReachable_ok s :
    ThreadInvariant owns s ->
    forall c, GroupEverReachable s c -> exists S, GroupStack S /\ CapOk owns S c.
  Proof.
    intros hinv. pose proof (proj1 (proj2 hinv)) as hmem. apply EverReachable_ind.
    - intros c [(n & t & hg & hn & hst) | (d & _ & hheld)].
      + destruct (nth_ok s n t hinv hn) as (pre & o & post & hs & _ & hno & hok).
        exists (stackOf o). split; [right; exists n, o; auto |].
        exact (ThreadEverReachable_ok owns layoutOk o t _ (this_In _ _ _ _ hs) hmem hok c (ERefl _ _ c hst)).
      + exists noAddrs. split; [left; reflexivity |].
        exact (deviceReachable_ok owns d _ c layoutOk hmem (Refl _ _ c hheld)).
    - intros c r.
      induction r as [c q | y _ IH1 z q | x _ IH1 y z q | x _ IH1 y _ IH2 z q | x _ IH1 y _ IH2 z q | y _ IH1 z q].
      + exact q.
      + destruct IH1 as (S & hS & hy). exists S. split; [exact hS |].
        exact (CapOk_Restrict owns S y z q hy).
      + destruct IH1 as (S & hS & hx). exists S. split; [exact hS |].
        destruct q as (cx & a & ca & -> & _ & _ & hcov & hrd & ->). apply CapOk_attenuateCap.
        destruct (hx eq_refl) as [hi hs].
        apply (group_cell_ok S _ a ca y hS hmem hi); [| exact hcov | exact hrd].
        intros b hb. destruct (sysCode b) eqn:e; [| reflexivity].
        destruct (SysSealed_unsealed _ _ b hs hb e).
      + destruct IH2 as (S & hS & hy). exists S. split; [exact hS |].
        destruct q as (cx & a & k & cy & i & _ & _ & -> & _ & ->). intros _.
        destruct (hy eq_refl) as [hi hs]. split; [exact hi | split].
        * intros b hb e. destruct (SysSealed_unsealed _ _ b hs hb e).
        * intros e. destruct (SysSealed_noSystem_unsealed _ _ hs e).
      + destruct IH1 as (Sx & _ & hx). destruct IH2 as (S & hS & hy). exists S. split; [exact hS |].
        destruct q as (cx & a & k & cy & i & -> & hun & -> & ->). intros _.
        assert (hk : isHandle (Sealed (inr k) cy i) = false).
        { cbn. destruct (systemKey k) eqn:hk; [| reflexivity].
          pose proof (proj1 (okSystemKey _ _ _ (proj1 (hx eq_refl)) k hk)) as e. cbn in e. congruence. }
        destruct (hy hk) as [hi hs]. split; [exact hi | split].
        * intros b hb e. destruct (SysSealed_data _ _ _ b hs hb e).
        * intros e. destruct (SysSealed_noSystem_data _ _ _ hs e).
      + destruct IH1 as (S & hS & hy). exists S. split; [exact hS |].
        destruct q as (cy & i & cu & -> & _ & ->). intros _.
        destruct (hy eq_refl) as [hi hs]. split; [exact hi | split].
        * intros b hb e. destruct (SysSealed_unsealed _ _ b hs hb e).
        * intros e. destruct (SysSealed_noSystem_unsealed _ _ hs e).
    - intros s0 cu i IH1 q. destruct IH1 as (S & hS & hy). exists S. split; [exact hS |].
      exact (proj2 (PcOk_sentry owns S s0 cu i hy) q _ eq_refl).
    - intros cu i ca d IH1 q q2. destruct IH1 as (S & hS & hy). exists S. split; [exact hS |].
      destruct (hy systemKeyNotExport) as [hi hs].
      apply (group_cell_ok S _ i ca d hS hmem hi); [| exact q | exact q2].
      intros b hb. destruct (sysCode b) eqn:e; [| reflexivity].
      destruct (SysSealed_data _ _ _ b hs hb e).
  Qed.

  (* So every address in such a cap, if it is not a handle, is in the
     stack of a thread in the group or is shared *)
  Lemma GroupEverReachable_addr s c a :
    ThreadInvariant owns s -> GroupEverReachable s c -> isHandle c = false ->
    (infoOf c).(addrs) a = true ->
    (exists n o, G (StepOfThread n) = true /\ nth_error owns n = Some o /\ stackOf o a = true) \/
      SharedAddr owns a.
  Proof.
    intros hinv h hh ha. destruct (GroupEverReachable_ok s hinv c h) as (S & hS & hc).
    destruct (okAddrs _ _ _ (proj1 (hc hh)) a ha) as [e | e]; [| right; exact e].
    destruct hS as [-> | (n & o & hg & hn & ->)]; [discriminate e |].
    left. exists n, o. auto.
  Qed.

  (* No address in a stack is in a trusted stack *)
  Lemma stack_not_trusted o o' a :
    OwnsOk owns -> In o owns -> In o' owns ->
    stackOf o a = true -> trustedStackOf o' a = true -> False.
  Proof.
    intros hown hin hin' hs ht.
    destruct (in_split _ _ hin') as (pre & post & hsplit).
    assert (e : o = o').
    { apply (same_owner owns pre o' post o a hown hsplit hin); [| exact hs].
      apply trustedStack_sub. exact ht. }
    subst o'. destruct (proj1 hown o hin) as (_ & _ & hdis). exact (hdis a hs ht).
  Qed.

  (* What one thread of the group can ever reach, the group can *)
  Lemma thread_in_group s n t c :
    G (StepOfThread n) = true -> nth_error s.(threads) n = Some t ->
    ThreadEverReachable s.(mem) t c -> GroupEverReachable s c.
  Proof.
    intros hg hn. apply EverReachable_origin. intros c' hc. left. exists n, t. auto.
  Qed.

  (* A thread that did not step has the same view after the step *)
  Lemma other_view n s s' k tk :
    ThreadInvariant owns s -> StepLabelled (StepOfThread n) s s' -> k <> n ->
    nth_error s'.(threads) k = Some tk ->
    nth_error s.(threads) k = Some tk /\ viewThread s'.(mem) tk = viewThread s.(mem) tk.
  Proof.
    intros hinv (pre & t & t' & post & hl & hs & hstep & hs') hk hn.
    assert (hn0 : nth_error s.(threads) k = Some tk).
    { rewrite hs. rewrite hs' in hn. rewrite (nth_error_other pre t t' post k) by lia. exact hn. }
    split; [exact hn0 |].
    destruct (nth_ok s k tk hinv hn0) as (_ & ok & _ & _ & _ & hno & hokk).
    assert (hnt : nth_error s.(threads) n = Some t) by (rewrite hs, <- hl; apply nth_error_here).
    destruct (nth_ok s n t hinv hnt) as (opre & o & opost & hsplit & hlen & _ & hok).
    apply (viewLocal _ layoutOk).
    apply (SameBytesTags_trustedStackRegion ok tk _ _ (proj1 hokk)).
    refine (thread_step_same_on owns layoutOk execValid sysValid opre o opost ok _ _ t _ _ t'
              (proj1 hinv) (proj1 (proj2 hinv)) hsplit hok _ hstep).
    apply (nth_other_In opre o opost k); [rewrite <- hsplit; exact hno | lia].
  Qed.

  (* ---------------------------------------------------------------- *)
  (* A step of the group                                               *)
  (* ---------------------------------------------------------------- *)

  (* What it is. Take a state s that satisfies ThreadInvariant, and a step
     l of the group from s to s': a step of a thread in the group, or an
     external event in the group. Then every cap the group can ever reach
     in s' is one it could already ever reach in s.

     What it is for. It is the induction step of
     group_run_confidentiality. *)
  Theorem GroupEverReachable_step l s s' :
    ThreadInvariant owns s -> G l = true -> StepLabelled l s s' ->
    forall c, GroupEverReachable s' c -> GroupEverReachable s c.
  Proof.
    intros hinv hg hstep. pose proof hinv as (hown & hmem & _).
    destruct (label_cases l) as [(n & ->) | hl].
    - pose proof hstep as (pre & t & t' & post & hl & hs & hst & hs').
      assert (hn : nth_error s.(threads) n = Some t) by (rewrite hs, <- hl; apply nth_error_here).
      destruct (nth_ok s n t hinv hn) as (opre & o & opost & hsplit & _ & hno & hok).
      pose proof (this_In _ _ _ _ hsplit) as hin.
      destruct (thread_step_from_ever owns layoutOk execValid sysValid opre o opost _ _ t _ _ t'
                  hown hmem hsplit hok hst) as (hstart & hcells & _).
      apply EverReachable_mono.
      + intros c [(k & tk & hgk & hnk & hc) | (d & he & ca & hdc & hrd)].
        * destruct (Nat.eq_dec k n) as [-> | hk].
          -- assert (etk : tk = t').
             { rewrite hs', <- hl, nth_error_here in hnk. injection hnk as ->. reflexivity. }
             subst tk. exact (thread_in_group s n t c hg hn (hstart c hc)).
          -- destruct (other_view n s s' k tk hinv hstep hk hnk) as [hnk0 hv].
             apply ERefl. left. exists k, tk. rewrite <- hv. auto.
        * destruct (hcells ca c hrd) as [e | [e | (a & ha & hts)]].
          -- apply ERefl. right. exists d. split; [exact he |]. exists ca. auto.
          -- exact (thread_in_group s n t c hg hn e).
          -- exfalso. exact (proj2 (trustedStack_not_stack owns o a hown hin hts)
                               (deviceShared _ layoutOk d a (hdc a ha))).
      + intros x ca d hx hshape hcov hrd.
        destruct (hcells ca d hrd) as [e | [e | (a & ha & hts)]];
          [left; exact e | right; exact (thread_in_group s n t d hg hn e) |].
        exfalso.
        assert (hh : isHandle x = false)
          by (destruct hshape as [(cu & i & ->) | (cu & i & ->)]; [reflexivity | exact systemKeyNotExport]).
        destruct (GroupEverReachable_addr s x a hinv hx hh (hcov a ha)) as [(k & ok & _ & hk & e) | e].
        * exact (stack_not_trusted ok o a hown (nth_error_In _ _ hk) hin e hts).
        * exact (proj2 (trustedStack_not_stack owns o a hown hin hts) e).
    - pose proof (external_label l s s' hl hstep) as hsx. pose proof (external_threads s s' hsx) as hthr.
      (* a cap in a cell that has an address outside spill memory *)
      assert (hcells : forall ca d b, readCap s'.(mem) ca = Some d -> In b (capAddrBytes ca) ->
                         spillMem b = false -> readCap s.(mem) ca = Some d \/ GroupEverReachable s d).
      { intros ca d b hrd hb hsb.
        destruct l as [n | dv e |].
        - destruct (hl n eq_refl).
        - destruct (device_caps owns layoutOk deviceValid dv e _ _ _ _ ca d b (proj2 hstep) hrd hb) as [h | [h _]].
          + left. rewrite (readCap_same _ _ _ h). exact hrd.
          + right. revert h. apply Reach_EverReachable. intros c hc. apply ERefl. right.
            exists dv. split; [exists e; exact hg | exact hc].
        - left. rewrite (readCap_same _ _ _ (spill_mem_cell owns layoutOk s s' ca b hstep hb hsb)). exact hrd. }
      apply EverReachable_mono.
      + intros c [(k & tk & hgk & hnk & hc) | (d & hd & ca & hdc & hrd)].
        * rewrite hthr in hnk. destruct (nth_ok s k tk hinv hnk) as (_ & ok & _ & _ & _ & hno & hokk).
          assert (hv : viewThread s'.(mem) tk = viewThread s.(mem) tk).
          { apply (viewLocal _ layoutOk). apply (SameBytesTags_trustedStackRegion ok tk _ _ (proj1 hokk)).
            exact (external_same_on owns layoutOk deviceValid s s' ok hown hmem (nth_error_In _ _ hno) hsx). }
          apply ERefl. left. exists k, tk. rewrite <- hv. auto.
        * destruct (cell_nonempty ca (capsizePos _ layoutOk)) as (b & hb).
          destruct (hcells ca c b hrd hb (proj1 (deviceShared _ layoutOk d b (hdc b hb)))) as [h | h].
          -- apply ERefl. right. exists d. split; [exact hd |]. exists ca. auto.
          -- exact h.
      + intros x ca d hx hshape hcov hrd.
        destruct (cell_nonempty ca (capsizePos _ layoutOk)) as (b & hb).
        apply (hcells ca d b hrd hb).
        assert (hh : isHandle x = false)
          by (destruct hshape as [(cu & i & ->) | (cu & i & ->)]; [reflexivity | exact systemKeyNotExport]).
        destruct (GroupEverReachable_addr s x b hinv hx hh (hcov b hb)) as [(k & ok & _ & hk & h) | h].
        * destruct (spillMem b) eqn:hsb; [| reflexivity].
          destruct (spillNotStack _ layoutOk b ok hsb (nth_error_In _ _ hk) h).
        * exact (proj1 h).
  Qed.

  (* ---------------------------------------------------------------- *)
  (* Any number of steps                                               *)
  (* ---------------------------------------------------------------- *)

  (* What it is. DependsOnEver (EverReach.v) for all the threads and
     external events in the group taken together. The sets of addresses
     rb and rt contain what the group may ever depend on in its own steps,
     starting in the state s: rb the bytes, rt the tags.
     - For the threads, the conditions are those of DependsOnEver, with
       GroupEverReachable in place of ThreadEverReachable. Those on the
       program counter and the trusted stack are for every thread in the
       group.
     - For every device in the group, rb and rt have every address of the
       device's memory. A device can always read its own memory, even if
       the group has no cap to it.
     rb and rt may have more addresses than these. *)
  Definition DependsOnEverGroup (rb rt : Addr -> bool) (s : State) : Prop :=
    (forall cu i, GroupEverReachable s (Unsealed cu i) ->
       hasPerm i Perm.Load -> SubsetB i.(addrs) rb) /\
    (forall cu i, GroupEverReachable s (Unsealed cu i) ->
       hasPerm i Perm.Load -> hasPerm i Perm.LoadCap -> SubsetB i.(addrs) rt) /\
    (forall cu i, GroupEverReachable s (Sealed (inr exportKey) cu i) ->
       SubsetB i.(addrs) rb /\ SubsetB i.(addrs) rt) /\
    (forall n t, G (StepOfThread n) = true -> nth_error s.(threads) n = Some t ->
       (Fetchable (viewThread s.(mem) t).(pcc) ->
        SubsetB (region (viewThread s.(mem) t).(pcc)) rb) /\
       SubsetB (trustedStackRegion t) rb /\ SubsetB (trustedStackRegion t) rt) /\
    (forall cu i, ReachableExec s.(mem) (GroupEverReachable s) (Unsealed cu i) ->
       SubsetB i.(addrs) rb) /\
    (forall d, HasDevice d -> SubsetB (deviceMem d) rb /\ SubsetB (deviceMem d) rt).

  (* What the group may ever depend on has what each of its threads may
     ever depend on *)
  Lemma DependsOnEverGroup_thread rb rt s n t :
    DependsOnEverGroup rb rt s -> G (StepOfThread n) = true -> nth_error s.(threads) n = Some t ->
    DependsOnEver rb rt s.(mem) t.
  Proof.
    intros (h1 & h2 & h3 & h4 & h5 & _) hg hn.
    pose proof (fun c => thread_in_group s n t c hg hn) as h.
    destruct (h4 n t hg hn) as (hpc & hts).
    split; [intros cu i hr; exact (h1 cu i (h _ hr)) |].
    split; [exact hpc |].
    split; [intros cu i hr; exact (h2 cu i (h _ hr)) |].
    split; [intros cu i hr; exact (h3 cu i (h _ hr)) |].
    split; [exact hts |].
    intros cu i hr. exact (h5 cu i (EverReachable_Exec _ _ _ _ h _ hr)).
  Qed.

  (* After a step of the group, rb and rt still contain what it may ever
     depend on *)
  Lemma DependsOnEverGroup_step rb rt l s s' :
    ThreadInvariant owns s -> G l = true -> StepLabelled l s s' ->
    DependsOnEverGroup rb rt s -> DependsOnEverGroup rb rt s'.
  Proof.
    intros hinv hg hstep hC.
    pose proof (GroupEverReachable_step l s s' hinv hg hstep) as h.
    pose proof hC as (h1 & h2 & h3 & h4 & h5 & h6).
    split; [intros cu i hr; exact (h1 cu i (h _ hr)) |].
    split; [intros cu i hr; exact (h2 cu i (h _ hr)) |].
    split; [intros cu i hr; exact (h3 cu i (h _ hr)) |].
    split; [| split; [intros cu i hr; exact (h5 cu i (EverReachable_Exec _ _ _ _ h _ hr)) | exact h6]].
    intros k tk hgk hnk. destruct (label_cases l) as [(n & ->) | hl].
    - destruct (Nat.eq_dec k n) as [-> | hk].
      + pose proof hstep as (pre & t & t' & post & hl & hs & hst & hs').
        assert (hn : nth_error s.(threads) n = Some t) by (rewrite hs, <- hl; apply nth_error_here).
        destruct (nth_ok s n t hinv hn) as (opre & o & opost & hsplit & _ & _ & hok).
        assert (etk : tk = t').
        { rewrite hs', <- hl, nth_error_here in hnk. injection hnk as ->. reflexivity. }
        subst tk.
        destruct (DependsOnEver_step owns layoutOk execValid sysValid opre o opost
                    rb rt _ _ t _ _ t' (proj1 hinv) (proj1 (proj2 hinv)) hsplit hok hst
                    (DependsOnEverGroup_thread rb rt s n t hC hg hn)) as (_ & hpc & _ & _ & hts & _).
        split; [exact hpc | exact hts].
      + destruct (other_view n s s' k tk hinv hstep hk hnk) as [hnk0 hv].
        rewrite hv. exact (h4 k tk hgk hnk0).
    - pose proof (external_label l s s' hl hstep) as hsx.
      rewrite (external_threads s s' hsx) in hnk.
      destruct (nth_ok s k tk hinv hnk) as (_ & ok & _ & _ & _ & hno & hokk).
      assert (hv : viewThread s'.(mem) tk = viewThread s.(mem) tk).
      { apply (viewLocal _ layoutOk). apply (SameBytesTags_trustedStackRegion ok tk _ _ (proj1 hokk)).
        exact (external_same_on owns layoutOk deviceValid s s' ok (proj1 hinv) (proj1 (proj2 hinv))
                 (nth_error_In _ _ hno) hsx). }
      rewrite hv. exact (h4 k tk hgk hnk).
  Qed.

  (* The states sA and sB are the same as far as the group can tell:
     - they have the same globalRegs;
     - their memories agree on the bytes at rb and the tags at rt;
     - every thread in the group is the same in both (its registers and
       its program counter). *)
  Definition SameForGroup (rb rt : Addr -> bool) (sA sB : State) : Prop :=
    sB.(globalRegs) = sA.(globalRegs) /\
      SameBytesTags rb rt sA.(mem) sB.(mem) /\
      forall n, G (StepOfThread n) = true -> nth_error sB.(threads) n = nth_error sA.(threads) n.

  (* One step of the group *)
  Lemma group_step_confidentiality rb rt l sA sB sA' :
    ThreadInvariant owns sA -> DependsOnEverGroup rb rt sA -> SameForGroup rb rt sA sB ->
    G l = true -> StepLabelled l sA sA' ->
    exists sB', StepLabelled l sB sB' /\ SameForGroup rb rt sA' sB'.
  Proof.
    intros hinv hC (hgr & hsame & hthr) hg hstep. destruct l as [n | d e |].
    - destruct hstep as (pre & t & t' & post & hl & hs & hst & hs').
      assert (hn : nth_error sA.(threads) n = Some t) by (rewrite hs, <- hl; apply nth_error_here).
      destruct (nth_ok sA n t hinv hn) as (opre & o & opost & _ & _ & _ & hok).
      pose proof (DependsOnEver_now _ _ _ _ (DependsOnEverGroup_thread rb rt sA n t hC hg hn)) as hread.
      destruct (thread_confidentiality_reachable owns layoutOk execValid sysValid rb rt t _ _ sB.(mem) _ _ t'
                  (PcOk_noSystem owns _ _ (proj2 (proj1 (proj2 hok)))) hread hsame hst)
        as (mB' & hstB & hsameB).
      assert (hB : nth_error sB.(threads) n = Some t) by (rewrite (hthr n hg); exact hn).
      destruct (nth_error_split _ _ hB) as (preB & postB & hsB & hlB).
      exists {| mem := mB'; globalRegs := sA'.(globalRegs); threads := preB ++ t' :: postB |}.
      split.
      + exists preB, t, t', postB. simpl. rewrite hgr. auto.
      + split; [reflexivity |]. split; [exact hsameB |].
        intros k hgk. simpl. rewrite hs'. destruct (Nat.eq_dec k n) as [-> | hk].
        * rewrite <- hlB at 1. rewrite <- hl. rewrite !nth_error_here. reflexivity.
        * rewrite (nth_error_other preB t' t postB k) by lia.
          rewrite (nth_error_other pre t' t post k) by lia.
          rewrite <- hsB, <- hs. exact (hthr k hgk).
    - destruct hstep as (hthrA & hext).
      destruct hC as (h1 & h2 & _ & _ & _ & h6).
      assert (hd : HasDevice d) by (exists e; exact hg).
      destruct (h6 d hd) as (hdb & hdt).
      assert (hrg : forall c, ReachableCap sA.(mem) (deviceHeld d sA.(mem)) c -> GroupEverReachable sA c).
      { apply Reach_EverReachable. intros c hc. apply ERefl. right. exists d. auto. }
      destruct (deviceValid _ _ _ _ _ _ hext) as (_ & hread).
      destruct (hread rb rt sB.(mem) hdb hdt) as (mB' & hextB & hsameB).
      + intros a (cu & i & hr & hp & ha). exact (h1 cu i (hrg _ hr) hp a ha).
      + intros cu i hr hp hq. exact (h2 cu i (hrg _ hr) hp hq).
      + exact hsame.
      + exists {| mem := mB'; globalRegs := sA'.(globalRegs); threads := sB.(threads) |}.
        split; [split; [reflexivity | simpl; rewrite hgr; exact hextB] |].
        split; [reflexivity |]. split; [exact hsameB |].
        intros k hgk. simpl. rewrite hthrA. exact (hthr k hgk).
    - destruct hstep as (hthrA & hgA & hso).
      destruct (spill_mem_transfer _ _ _ _ _ hso hsame) as (mB' & hsoB & hsameB).
      exists {| mem := mB'; globalRegs := sB.(globalRegs); threads := sB.(threads) |}.
      split; [split; [reflexivity | split; [reflexivity | exact hsoB]] |].
      split; [exact (eq_trans hgr (eq_sym hgA)) |]. split; [exact hsameB |].
      intros k hgk. simpl. rewrite hthrA. exact (hthr k hgk).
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
       as in thread_run_confidentiality (EverReach.v);
     - G has everything but one thread: the case of
       thread_noninterference (ThreadConfidentiality.v). There rb and rt
       are everything outside that thread's stack and trusted stack and
       spill memory. Here they may be smaller.
       thread_noninterference_from_group below proves that theorem from
       this one. *)
  Theorem group_run_confidentiality rb rt ls sA sB sA' :
    ThreadInvariant owns sA ->
    DependsOnEverGroup rb rt sA ->
    SameForGroup rb rt sA sB ->
    (forall l, In l ls -> G l = true) ->
    Run ls sA sA' ->
    exists sB', Run ls sB sB' /\ SameForGroup rb rt sA' sB'.
  Proof.
    intros hinv hC hsame hls hrun. revert sB hinv hC hsame hls.
    induction hrun as [s | l ls s s1 s' hstep hrun ih]; intros sB hinv hC hsame hls.
    - exists sB. split; [apply RunDone | exact hsame].
    - assert (hg : G l = true) by (apply hls; left; reflexivity).
      destruct (group_step_confidentiality rb rt l s sB s1 hinv hC hsame hg hstep) as (sB1 & hB & hsame1).
      destruct (ih sB1) as (sB' & hrunB & hsame').
      + exact (thread_invariant_preserved owns layoutOk execValid sysValid deviceValid _ _ hinv
                 (StepLabelled_Step _ _ _ hstep)).
      + exact (DependsOnEverGroup_step rb rt l s s1 hinv hg hstep hC).
      + exact hsame1.
      + intros l' hl'. apply hls. right. exact hl'.
      + exists sB'. split; [exact (RunStep _ _ _ _ _ hB hrunB) | exact hsame'].
  Qed.

  (* Take a set of addresses r that has all of shared memory and, for
     every thread in the group, its stack and its trusted stack. In a
     state that satisfies ThreadInvariant, r contains what the group may
     ever depend on. So group_run_confidentiality can always be applied
     with rb and rt both being such an r. Smaller sets, if they satisfy
     DependsOnEverGroup, say more. *)
  Lemma visible_DependsOnEverGroup r s :
    ThreadInvariant owns s ->
    (forall a, SharedAddr owns a -> r a = true) ->
    (forall n o, G (StepOfThread n) = true -> nth_error owns n = Some o -> SubsetB (threadMemOf o) r) ->
    DependsOnEverGroup r r s.
  Proof.
    intros hinv hsh hown.
    assert (hvis : forall c, GroupEverReachable s c -> isHandle c = false -> SubsetB (infoOf c).(addrs) r).
    { intros c hr hh a ha. destruct (GroupEverReachable_addr s c a hinv hr hh ha) as [(n & o & hg & hn & h) | h].
      - apply (hown n o hg hn). unfold threadMemOf. rewrite h. reflexivity.
      - exact (hsh a h). }
    split; [| split; [| split; [| split; [| split]]]].
    - intros cu i hr _. exact (hvis _ hr eq_refl).
    - intros cu i hr _ _. exact (hvis _ hr eq_refl).
    - intros cu i hr. split; exact (hvis _ hr systemKeyNotExport).
    - intros n t hg hn. destruct (nth_ok s n t hinv hn) as (pre & o & post & hsplit & _ & hno & hok).
      assert (hvr : SubsetB (visibleTo owns o) r).
      { intros a ha. unfold visibleTo in ha. apply orb_true_iff in ha. destruct ha as [ha | ha].
        - exact (hown n o hg hno a ha).
        - apply hsh. apply sharedBool_spec. exact ha. }
      destruct (DependsOn_sub _ _ _ _ _ _ hvr hvr
                  (visibleTo_readable owns layoutOk o t _ (proj1 hinv) (this_In _ _ _ _ hsplit)
                     (proj1 (proj2 hinv)) hok)) as (_ & hpc & _ & _ & hts).
      split; [exact hpc | exact hts].
    - intros cu i [(cu' & i' & e & _ & hr) | (y & hr & (k & cu' & i' & -> & e))]; injection e as -> ->.
      + exact (hvis _ (EReach _ _ _ hr) eq_refl).
      + exact (hvis _ (EReach _ _ _ hr) eq_refl).
    - intros d _. split; intros a ha; exact (hsh a (deviceShared _ layoutOk d a ha)).
  Qed.
End GroupEverReach.

(* ------------------------------------------------------------------ *)
(* Noninterference, from the group theorem                             *)
(* ------------------------------------------------------------------ *)

Section NoninterferenceFromGroup.
  Context `{layout : Layout}.

  (* The same as in the section above *)
  Variable owns : list ThreadOwns.
  Hypothesis layoutOk : LayoutOk owns.
  Hypothesis execValid : ExecValid.
  Hypothesis sysValid : SysValid.
  Hypothesis deviceValid : DeviceValid.

  (* A run does not change how many threads there are *)
  Lemma run_length ls s s' : Run ls s s' -> length s'.(threads) = length s.(threads).
  Proof.
    induction 1 as [| l ls s s1 s' h _ ih]; [reflexivity |]. rewrite ih. destruct l as [n | d e |].
    - destruct h as (pre & t & t' & post & _ & -> & _ & ->). rewrite !length_app. reflexivity.
    - destruct h as [-> _]. reflexivity.
    - destruct h as [-> _]. reflexivity.
  Qed.

  (* What it is. Exactly the statement of thread_noninterference
     (ThreadConfidentiality.v), where it is explained. Here it is proved
     from group_run_confidentiality, with
     - the group G being every step except those of the thread with entry
       oj: the steps of all the other threads, and all external events;
     - rb and rt both being every address outside that thread's stack
       and trusted stack and outside spill memory (outsideThread oj). By
       visible_DependsOnEverGroup, that contains what the group may ever
       depend on.

     What it is for. It shows that thread_noninterference is one case of
     group_run_confidentiality. The group theorem says more: rb and rt
     may be smaller than outsideThread oj. They can leave out shared
     memory that the group can never load or fetch from, such as the
     globals of a compartment that no thread of the group can ever call.
     So the run does not depend on that memory either. *)
  Theorem thread_noninterference_from_group opre oj opost ls sA sB sA' :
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
    destruct (group_run_confidentiality owns layoutOk execValid sysValid deviceValid G
                (outsideThread oj) (outsideThread oj) ls sA sB sA' hinv)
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

     What it is for. It is thread_noninterference for a group. It is
     group_run_confidentiality for the group of everything outside G, and
     is stated here because it is read the other way: as what the others
     can learn of G. *)
  Theorem group_noninterference G rb rt ls sA sB sA' :
    ThreadInvariant owns sA ->
    DependsOnEverGroup (fun l => negb (G l)) rb rt sA ->
    SameForGroup (fun l => negb (G l)) rb rt sA sB ->
    (forall l, In l ls -> G l = false) ->
    Run ls sA sA' ->
    exists sB', Run ls sB sB' /\ SameForGroup (fun l => negb (G l)) rb rt sA' sB'.
  Proof.
    intros hinv hC hsame hnot hrun.
    apply (group_run_confidentiality owns layoutOk execValid sysValid deviceValid
             (fun l => negb (G l)) rb rt ls sA sB sA' hinv hC hsame); [| exact hrun].
    intros l hin. rewrite (hnot l hin). reflexivity.
  Qed.
End NoninterferenceFromGroup.
