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

(* The main theorems, in one list: MainProperties. main_theorem says that
   every run from a state that satisfies ThreadInvariant has all of them.
   Each is explained at the theorem named next to its definition. *)

Section MainTheorems.
  Context `{layout : Layout}.
  Variable owns : list ThreadOwns.

  (* ---------------------------------------------------------------- *)
  (* Isolation: what the others do does not affect it                  *)
  (* ---------------------------------------------------------------- *)

  (* The n-th thread, with entry o in owns, is the same in s and s' *)
  Definition ThreadKept (n : nat) (o : ThreadOwns) (s s' : State) : Prop :=
    exists t,
      nth_error s.(threads) n = Some t /\ nth_error s'.(threads) n = Some t /\
        SameBytesTags (threadMemOf o) (threadMemOf o) s.(mem) s'.(mem) /\
        viewThread s'.(mem) t = viewThread s.(mem) t.

  (* thread_isolation (EverWrites.v) *)
  Definition ThreadIsolated (s : State) (ls : list Label) (s' : State) : Prop :=
    forall n o,
      nth_error owns n = Some o ->
      ~ In (StepOfThread n) ls ->
      ThreadKept n o s s'.

  (* group_isolation (EverWrites.v) *)
  Definition GroupIsolated (s : State) (ls : list Label) (s' : State) : Prop :=
    forall G r,
      ContainsGroupWritable (fun l => negb (G l)) r s ->
      (forall l, In l ls -> G l = false) ->
      (forall n o, G (StepOfThread n) = true -> nth_error owns n = Some o -> ThreadKept n o s s') /\
        SameOutside s.(mem) s'.(mem) r.

  (* isolate_isolation (Isolate.v): s2 is the end of any other run from s *)
  Definition IsolateIsolated (s s' : State) : Prop :=
    forall I rb rt steps steps2 s2,
      Isolate I rb rt s ->
      IsolateRun I steps s s' -> IsolateRun I steps2 s s2 ->
      map (fun x => (x.(stepLabel), x.(globalsBefore))) steps =
        map (fun x => (x.(stepLabel), x.(globalsBefore))) steps2 ->
      steps = steps2 /\ SameForIsolate I rb rt s' s2.

  (* ---------------------------------------------------------------- *)
  (* Noninterference: what it can never read does not affect it        *)
  (* ---------------------------------------------------------------- *)

  (* group_noninterference (GroupEverReach.v) *)
  Definition GroupNoninterferent (s : State) (ls : list Label) (s' : State) : Prop :=
    forall G rb rt sB,
      DependsOnEverGroup G rb rt s ->
      SameForGroup G rb rt s sB ->
      (forall l, In l ls -> G l = true) ->
      exists sB', Run ls sB sB' /\ SameForGroup G rb rt s' sB'.

  (* The n-th thread and all external events *)
  Definition ThreadAndExternal (n : nat) (l : Label) : bool :=
    match l with StepOfThread k => k =? n | _ => true end.

  (* group_noninterference for ThreadAndExternal n *)
  Definition ThreadNoninterferent (s : State) (ls : list Label) (s' : State) : Prop :=
    forall n rb rt sB,
      DependsOnEverGroup (ThreadAndExternal n) rb rt s ->
      SameForGroup (ThreadAndExternal n) rb rt s sB ->
      (forall k, In (StepOfThread k) ls -> k = n) ->
      exists sB', Run ls sB sB' /\ SameForGroup (ThreadAndExternal n) rb rt s' sB'.

  (* isolate_noninterference (Isolate.v): any other run, from sB to sB' *)
  Definition IsolateNoninterferent (s s' : State) : Prop :=
    forall I rb rt steps stepsB sB sB',
      Isolate I rb rt s ->
      ThreadInvariant owns sB -> Isolate I rb rt sB ->
      SameForIsolate I rb rt s sB ->
      IsolateRun I steps s s' -> IsolateRun I stepsB sB sB' ->
      map (fun x => (x.(stepLabel), x.(globalsBefore))) steps =
        map (fun x => (x.(stepLabel), x.(globalsBefore))) stepsB ->
      steps = stepsB /\ SameForIsolate I rb rt s' sB'.

  (* ---------------------------------------------------------------- *)
  (* Confidentiality: what it has does not affect the others           *)
  (* ---------------------------------------------------------------- *)

  (* thread_confidentiality (ThreadConfidentiality.v) *)
  Definition ThreadConfidential (s : State) (ls : list Label) (s' : State) : Prop :=
    forall n o sB,
      nth_error owns n = Some o ->
      SameExceptThread n o s sB ->
      ~ In (StepOfThread n) ls ->
      exists sB', Run ls sB sB' /\ SameExceptThread n o s' sB'.

  (* group_confidentiality (GroupEverReach.v) *)
  Definition GroupConfidential (s : State) (ls : list Label) (s' : State) : Prop :=
    forall G rb rt sB,
      DependsOnEverGroup (fun l => negb (G l)) rb rt s ->
      SameForGroup (fun l => negb (G l)) rb rt s sB ->
      (forall l, In l ls -> G l = false) ->
      exists sB', Run ls sB sB' /\ SameForGroup (fun l => negb (G l)) rb rt s' sB'.

  (* ---------------------------------------------------------------- *)
  (* Compartments                                                      *)
  (* ---------------------------------------------------------------- *)

  (* The run has the step l, from s1 to s2 *)
  Definition StepIn (s : State) (ls : list Label) (s' : State) (l : Label) (s1 s2 : State) : Prop :=
    exists ls1 ls2, ls = ls1 ++ l :: ls2 /\ Run ls1 s s1 /\ StepLabelled l s1 s2 /\ Run ls2 s2 s'.

  (* The run has a step of the n-th thread, from s1 to s2, that enters the
     system with the outcome o: with memory m and thread t. Afterwards the
     thread is t'. *)
  Definition SystemStepIn (s : State) (ls : list Label) (s' : State)
    (n : nat) (o : SysOutcome) (s1 s2 : State) (m : Memory) (t t' : Thread) : Prop :=
    StepIn s ls s' (StepOfThread n) s1 s2 /\ nth_error s2.(threads) n = Some t' /\
      exists t0 g,
        nth_error s1.(threads) n = Some t0 /\
          exec s1.(globalRegs) s1.(mem) t0 = (g, m, t, inr o) /\
          sys g m t o = Some (s2.(globalRegs), s2.(mem), t').

  (* callee_reaches_only (CompartmentCall.v), for every successful call *)
  Definition CalleeReachesOnly (s : State) (ls : list Label) (s' : State) : Prop :=
    forall n entryRef s1 s2 m t t' comp e c,
      let v := viewThread m t in
      let v' := viewThread s2.(mem) t' in
      SystemStepIn s ls s' n (Machine.CompartmentCall entryRef) s1 s2 m t t' ->
      SysCall (trustedStackRegion t) m v s2.(mem) v' entryRef ->
      readEntry m entryRef = Some (comp, e) ->
      NoKeys v.(regContext).(crossCompartmentSaves).(stackPtr) ->
      ReachableCap s2.(mem) (heldAllRegs v') c ->
      ReachableCap s2.(mem) (CalleeGiven comp e v v') c \/
        OnlyStack v'.(regContext).(crossCompartmentSaves).(stackPtr) c \/
        SysRetSentry c.

  (* caller_reaches_only (CompartmentCall.v), for every return *)
  Definition CallerReachesOnly (s : State) (ls : list Label) (s' : State) : Prop :=
    forall n o s1 s2 m t t' forced f rest c,
      let v := viewThread m t in
      let v' := viewThread s2.(mem) t' in
      SystemStepIn s ls s' n o s1 s2 m t t' ->
      SysReturn (trustedStackRegion t) m v s2.(mem) v' forced ->
      v.(trustedStack) = f :: rest ->
      ReachableCap s2.(mem) (heldAllRegs v') c ->
      ReachableCap s2.(mem) (CallerGets f v v') c.

  (* ---------------------------------------------------------------- *)
  (* Read-only memory and the system's code                            *)
  (* ---------------------------------------------------------------- *)

  (* read_only_unchanged (ReadOnly.v) *)
  Definition ReadOnlyUnchanged (s s' : State) : Prop :=
    SameBytesTags readOnlyMem readOnlyMem s.(mem) s'.(mem).

  (* system_code_unchanged (SystemCode.v) *)
  Definition SystemCodeUnchanged (s s' : State) : Prop :=
    SameBytesTags sysCode sysCode s.(mem) s'.(mem).

  (* system_code_step_confidentiality (SystemCode.v), for every step of a
     thread that is running its own code *)
  Definition SystemCodeConfidential (s : State) (ls : list Label) (s' : State) : Prop :=
    forall n o s1 s2 t sB,
      StepIn s ls s' (StepOfThread n) s1 s2 ->
      nth_error owns n = Some o -> nth_error s1.(threads) n = Some t ->
      pcInSysCode (viewThread s1.(mem) t).(pcc) = false ->
      nth_error sB.(threads) n = Some t -> sB.(globalRegs) = s1.(globalRegs) ->
      SameBytesTags (visibleExceptSysCode owns o) (visibleExceptSysCode owns o) s1.(mem) sB.(mem) ->
      exists sB',
        StepLabelled (StepOfThread n) sB sB' /\
          nth_error sB'.(threads) n = nth_error s2.(threads) n /\
          sB'.(globalRegs) = s2.(globalRegs) /\
          SameBytesTags (visibleExceptSysCode owns o) (visibleExceptSysCode owns o) s2.(mem) sB'.(mem).

  (* ---------------------------------------------------------------- *)
  (* The list                                                          *)
  (* ---------------------------------------------------------------- *)

  (* A run from s to s' with the steps ls *)
  Record MainProperties (s : State) (ls : list Label) (s' : State) : Prop := {
      main_thread_isolation : ThreadIsolated s ls s';
      main_group_isolation : GroupIsolated s ls s';
      main_isolate_isolation : IsolateIsolated s s';
      main_thread_noninterference : ThreadNoninterferent s ls s';
      main_group_noninterference : GroupNoninterferent s ls s';
      main_isolate_noninterference : IsolateNoninterferent s s';
      main_thread_confidentiality : ThreadConfidential s ls s';
      main_group_confidentiality : GroupConfidential s ls s';
      main_callee_reaches_only : CalleeReachesOnly s ls s';
      main_caller_reaches_only : CallerReachesOnly s ls s';
      main_read_only_unchanged : ReadOnlyUnchanged s s';
      main_system_code_unchanged : SystemCodeUnchanged s s';
      main_system_code_confidentiality : SystemCodeConfidential s ls s'
    }.

  Hypothesis layoutOk : LayoutOk owns.
  Hypothesis execValid : ExecValid.
  Hypothesis sysValid : SysValid.
  Hypothesis deviceValid : DeviceValid.

  Lemma run_invariant ls s s' : Run ls s s' -> ThreadInvariant owns s -> ThreadInvariant owns s'.
  Proof.
    induction 1 as [s | l ls s s1 s' h _ ih]; intros hinv; [exact hinv |].
    exact (ih (thread_invariant_preserved owns layoutOk execValid sysValid deviceValid _ _ hinv (StepLabelled_Step _ _ _ h))).
  Qed.

  (* If no step changes the memory at r, no run does *)
  Lemma run_same_on r :
    (forall s s', ThreadInvariant owns s -> Step s s' -> SameBytesTags r r s.(mem) s'.(mem)) ->
    forall ls s s', ThreadInvariant owns s -> Run ls s s' -> SameBytesTags r r s.(mem) s'.(mem).
  Proof.
    intros hstep ls s s' hinv hrun. induction hrun as [s | l ls s s1 s' h _ ih]; [split; reflexivity |].
    apply (SameBytesTags_trans r _ s1.(mem)); [exact (hstep s s1 hinv (StepLabelled_Step _ _ _ h)) |].
    exact (ih (thread_invariant_preserved owns layoutOk execValid sysValid deviceValid _ _ hinv (StepLabelled_Step _ _ _ h))).
  Qed.

  Lemma system_code_confidential ls s s' : ThreadInvariant owns s -> SystemCodeConfidential s ls s'.
  Proof.
    intros hinv0 n o s1 s2 t sB (ls1 & _ & _ & hrun1 & hstep & _) hno hnt hpc hB hg hsame.
    pose proof (run_invariant _ _ _ hrun1 hinv0) as hinv.
    destruct hstep as (pre & t0 & t' & post & hl & hs & hst & hs').
    assert (heq : t0 = t) by (rewrite hs, <- hl, nth_error_here in hnt; injection hnt as ->; reflexivity). subst t0.
    destruct (nth_ok owns s1 n t hinv hnt) as (_ & o' & _ & _ & _ & hno' & hok).
    assert (heq : o' = o) by congruence. subst o'.
    destruct (system_code_step_confidentiality owns layoutOk execValid sysValid o t _ _ sB.(mem) _ _ t'
                (proj1 hinv) (nth_error_In _ _ hno) (proj1 (proj2 hinv)) hok hpc hsame hst) as (mB' & hstB & hsameB).
    destruct (nth_error_split _ _ hB) as (preB & postB & hsB & hlB).
    exists {| mem := mB'; globalRegs := s2.(globalRegs); threads := preB ++ t' :: postB |}. cbn.
    split; [exists preB, t, t', postB; rewrite hg; auto |].
    split; [| split; [reflexivity | exact hsameB]].
    transitivity (Some t'); [rewrite <- hlB; apply nth_error_here | rewrite hs', <- hl; symmetry; apply nth_error_here].
  Qed.

  Theorem main_theorem ls s s' :
    ThreadInvariant owns s -> Run ls s s' -> MainProperties s ls s'.
  Proof.
    intros hinv hrun.
    assert (hgroup : GroupNoninterferent s ls s').
    { intros G rb rt sB hC hsame hls.
      exact (group_noninterference owns layoutOk execValid sysValid deviceValid G rb rt ls s sB s' hinv hC hsame hls hrun). }
    constructor.
    - intros n o hno hnot.
      exact (thread_isolation owns layoutOk execValid sysValid deviceValid n o ls s s' hinv hno hnot hrun).
    - intros G r hC hnot.
      exact (group_isolation owns layoutOk execValid sysValid deviceValid G r ls s s' hinv hC hnot hrun).
    - intros I rb rt steps steps2 s2 hisl h1 h2 he.
      exact (isolate_isolation owns layoutOk execValid sysValid deviceValid I rb rt steps steps2 s s' s2 hinv hisl h1 h2 he).
    - intros n rb rt sB hC hsame hk. apply (hgroup _ _ _ _ hC hsame).
      intros [k | d e |] hin; [apply Nat.eqb_eq; exact (hk k hin) | reflexivity | reflexivity].
    - exact hgroup.
    - intros I rb rt steps stepsB sB sB' hisl hinvB hislB hsame h1 h2 he.
      exact (isolate_noninterference owns layoutOk execValid sysValid deviceValid I rb rt steps stepsB s sB s' sB'
               hinv hisl hinvB hislB hsame h1 h2 he).
    - intros n o sB hno hsame hnot. destruct (nth_error_split _ _ hno) as (pre & post & hs & <-).
      exact (thread_confidentiality owns layoutOk execValid sysValid deviceValid pre o post ls s sB s' hs hinv hsame hnot hrun).
    - intros G rb rt sB hC hsame hnot.
      exact (group_confidentiality owns layoutOk execValid sysValid deviceValid G rb rt ls s sB s' hinv hC hsame hnot hrun).
    - intros n entryRef s1 s2 m t t' comp e c v v' _ hcall hentry hnk hr.
      exact (callee_reaches_only owns layoutOk _ m v s2.(mem) v' entryRef comp e c hcall hentry hnk hr).
    - intros n o s1 s2 m t t' forced f rest c v v' _ hret hts hr.
      exact (caller_reaches_only _ m v s2.(mem) v' forced f rest c hret hts hr).
    - exact (run_same_on readOnlyMem (read_only_unchanged owns layoutOk execValid sysValid deviceValid) ls s s' hinv hrun).
    - exact (run_same_on sysCode (system_code_unchanged owns layoutOk execValid sysValid deviceValid) ls s s' hinv hrun).
    - exact (system_code_confidential ls s s' hinv).
  Qed.
End MainTheorems.
