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
From AbstractUserSpec Require Import Caps Machine ThreadInvariant ThreadIsolation ThreadConfidentiality.
Set Primitive Projections.

(* The system's code: no step changes it, and no thread reads it.

   The theorems, in the order they appear:
   - system_code_unchanged: no step changes the system's code;
   - system_code_step_confidentiality: a step of a thread that has not
     entered the system does not depend on what the system's code is, so
     the thread cannot learn it;
   - system_code_step_confidentiality_based_on_ThreadInvariant: the same as
     system_code_step_confidentiality, stated on whole state invariants. *)

Section SystemCode.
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

  Lemma SameBytesTags_refl r m : SameBytesTags r r m m.
  Proof. split; reflexivity. Qed.

  (* An instruction does not change the system's code *)
  Lemma exec_sysCode o g m t g1 m1 t1 out :
    In o owns -> MemOk owns m -> ThreadOk owns o t m -> exec g m t = (g1, m1, t1, out) ->
    SameBytesTags sysCode sysCode m m1.
  Proof.
    intros hin hmem (_ & hregs & _) hex.
    destruct (pcInSysCode (viewThread m t).(pcc)) eqn:epc.
    - (* the thread had entered the system: the instruction changes
         nothing *)
      destruct (execValid _ _ _ _ _ _ _ (PcOk_noSystem owns _ _ (proj2 hregs)) hex)
        as (_ & _ & _ & _ & _ & _ & _ & hsys & _).
      destruct (hsys epc) as (-> & _). apply SameBytesTags_refl.
    - (* otherwise every cap the thread can reach satisfies condition 6,
         so no unsealed one has an address in the system's code *)
      apply (exec_same_on_unreachable execValid sysCode g m t g1 m1 t1 _
               (PcOk_noSystem owns _ _ (proj2 hregs)) hex
               (sysCodeWhole _ layoutOk)).
      intros a ha (cu & i & hr & _ & hia).
      pose proof (ReachableCap_ok owns o m _ (capsizePos _ layoutOk) hin hmem
                    (RegsOk_user owns _ _ hregs epc) _ hr eq_refl) as [_ hsealed].
      exact (SysSealed_unsealed cu i a hsealed hia ha).
  Qed.

  (* A step of one thread does not change the system's code *)
  Lemma thread_step_sysCode o g m t g' m' t' :
    OwnsOk owns -> In o owns -> MemOk owns m -> ThreadOk owns o t m ->
    ThreadStep g m t g' m' t' ->
    SameBytesTags sysCode sysCode m m'.
  Proof.
    intros hown hin hmem hok hstep.
    destruct hstep as [g' m' t' out hex | g1 m1 t1 out g' m' t' hex hsysf].
    2: destruct (sysValid _ _ _ _ _ _ _ hsysf) as (hsr & hsys & hsysread).
    - exact (exec_sysCode o g m t g' m' t' _ hin hmem hok hex).
    - apply (SameBytesTags_trans sysCode m m1 m').
      + exact (exec_sysCode o g m t g1 m1 t1 _ hin hmem hok hex).
      + (* the system transition changes only the thread's own memory,
           and the system's code is shared *)
        pose proof (exec_ThreadOk owns layoutOk execValid o g m t g1 m1 t1 _ hown hin hmem hok hex)
          as hok1.
        apply (SameOutside_SameOn (threadMemOf o) sysCode m1 m'
                 (sys_same_outside owns o t1 m1 m' _ out hok1 hsys) (sysCodeWhole _ layoutOk)).
        intros a ha. exact (proj2 (sysCodeShared _ layoutOk a ha) o hin).
  Qed.

  (* No step changes the system's code. *)
  Theorem system_code_unchanged s s' :
    ThreadInvariant owns s -> Step s s' -> SameBytesTags sysCode sysCode s.(mem) s'.(mem).
  Proof.
    intros (hown & hmem & hthreads) [(pre & t & t' & post & hs & hstep & hs') | hext].
    - rewrite hs in hthreads.
      destruct (Forall2_split _ _ _ _ _ hthreads) as (opre & o & opost & hsplit & hpre & hok & hpost).
      exact (thread_step_sysCode o _ _ t _ _ t' hown (this_In _ _ _ _ hsplit) hmem hok hstep).
    - apply (external_same_region owns layoutOk deviceValid s s' sysCode hmem hext (sysCodeWhole _ layoutOk)).
      + intros a ha. exact (proj1 (sysCodeShared _ layoutOk a ha)).
      + intros a ha _ hn. rewrite ha in hn. discriminate.
  Qed.

  (* The addresses visible to the thread with entry o in owns (visibleTo,
     in ThreadConfidentiality.v), except those of the system's code *)
  Definition visibleExceptSysCode (o : ThreadOwns) : Addr -> bool :=
    fun a => visibleTo owns o a && negb (sysCode a).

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
    SameBytesTags (visibleExceptSysCode o) (visibleExceptSysCode o) mA mB ->
    ThreadStep g mA t g' mA' t' ->
    exists mB', ThreadStep g mB t g' mB' t' /\
                  SameBytesTags (visibleExceptSysCode o) (visibleExceptSysCode o) mA' mB'.
  Proof.
    intros hown hin hmem hok hpc.
    apply (thread_step_noninterference_reachable owns layoutOk execValid sysValid
             (visibleExceptSysCode o) (visibleExceptSysCode o)).
    { exact (PcOk_noSystem owns _ _ (proj2 (proj1 (proj2 hok)))). }
    unfold DependsOn, heldForExec. rewrite hpc.
    pose proof (RegsOk_user owns _ _ (proj1 (proj2 hok)) hpc) as hall.
    assert (hvis : forall c a, ReachableCap mA (heldAllRegs (viewThread mA t)) c -> isHandle c = false ->
                               (infoOf c).(addrs) a = true -> visibleTo owns o a = true).
    { intros c a hr hh ha.
      pose proof (ReachableCap_ok owns o mA _ (capsizePos _ layoutOk) hin hmem hall c hr hh)
        as [hcok _].
      destruct (okAddrs _ _ _ hcok a ha) as [h | h].
      - apply threadMemOf_visible. unfold threadMemOf. rewrite h. reflexivity.
      - unfold visibleTo. rewrite (proj2 (sharedBool_spec owns a) h). apply orb_true_r. }
    assert (hun : forall cu i, ReachableCap mA (heldAllRegs (viewThread mA t)) (Unsealed cu i) ->
                               SubsetB i.(addrs) (visibleExceptSysCode o)).
    { intros cu i hr a ha. unfold visibleExceptSysCode. rewrite (hvis _ a hr eq_refl ha). cbn.
      destruct (sysCode a) eqn:es; [| reflexivity]. exfalso.
      exact (SysSealed_unsealed cu i a
               (proj2 (ReachableCap_ok owns o mA _ (capsizePos _ layoutOk) hin hmem hall _ hr eq_refl)) ha es). }
    assert (hent : forall cu i,
               ReachableCap mA (heldAllRegs (viewThread mA t)) (Sealed (inr exportKey) cu i) ->
               SubsetB i.(addrs) (visibleExceptSysCode o)).
    { intros cu i hr a ha. unfold visibleExceptSysCode. rewrite (hvis _ a hr systemKeyNotExport ha). cbn.
      destruct (sysCode a) eqn:es; [| reflexivity]. exfalso.
      exact (SysSealed_data exportKey cu i a
               (proj2 (ReachableCap_ok owns o mA _ (capsizePos _ layoutOk) hin hmem hall _ hr systemKeyNotExport)) ha es). }
    assert (hts : SubsetB (trustedStackRegion t) (visibleExceptSysCode o)).
    { rewrite (trustedStackRegion_owns owns o t mA hok). intros a ha. unfold visibleExceptSysCode.
      pose proof (trustedStack_sub o a ha) as hoa.
      rewrite (threadMemOf_visible owns o a hoa). cbn.
      destruct (sysCode a) eqn:es; [| reflexivity]. exfalso.
      rewrite (proj2 (sysCodeShared _ layoutOk a es) o hin) in hoa. discriminate. }
    split; [| split; [| split; [| split]]].
    - intros cu i hr _. exact (hun cu i hr).
    - intros (cu & i & e & _). rewrite e. apply (hun cu i). apply Refl. left. exact e.
    - intros cu i hr _ _. exact (hun cu i hr).
    - intros cu i hr. split; exact (hent cu i hr).
    - split; exact hts.
  Qed.

  (* The same theorem as system_code_step_confidentiality, stated on whole
     states: it assumes ThreadInvariant, the invariant of the full system,
     of the state sA, and has the same structure as
     thread_step_isolation. *)
  Theorem system_code_step_confidentiality_based_on_ThreadInvariant sA sA' :
    ThreadInvariant owns sA -> StepThread sA sA' ->
    exists opre o opost pre t t' post,
      owns = opre ++ o :: opost /\ length opre = length pre /\
        sA.(threads) = pre ++ t :: post /\
        sA'.(threads) = pre ++ t' :: post /\
        (pcInSysCode (viewThread sA.(mem) t).(pcc) = false ->
         forall sB preB postB,
           sB.(threads) = preB ++ t :: postB ->
           sB.(globalRegs) = sA.(globalRegs) ->
           SameBytesTags (visibleExceptSysCode o) (visibleExceptSysCode o) sA.(mem) sB.(mem) ->
           exists sB',
             StepThread sB sB' /\
               sB'.(threads) = preB ++ t' :: postB /\
               sB'.(globalRegs) = sA'.(globalRegs) /\
               SameBytesTags (visibleExceptSysCode o) (visibleExceptSysCode o) sA'.(mem) sB'.(mem)).
  Proof.
    intros (hown & hmem & hthreads) (pre & t & t' & post & hs & hstep & hs').
    pose proof hthreads as hth. rewrite hs in hth.
    destruct (Forall2_split _ _ _ _ _ hth) as (opre & o & opost & hsplit & hpre & hok & hpost).
    exists opre, o, opost, pre, t, t', post.
    split; [exact hsplit |]. split; [exact (Forall2_length hpre) |].
    split; [exact hs |]. split; [exact hs' |].
    intros hpc sB preB postB hsB hg hsame.
    pose proof (this_In _ _ _ _ hsplit) as hin.
    rewrite <- hg in hstep.
    destruct (system_code_step_confidentiality o t _ _ _ _ _ t' hown hin hmem hok hpc hsame hstep)
      as (mB' & hstepB & hsameB).
    exists {| mem := mB'; globalRegs := sA'.(globalRegs);
              threads := preB ++ t' :: postB |}.
    split; [| split; [reflexivity | split; [reflexivity | exact hsameB]]].
    exists preB, t, t', postB. split; [exact hsB | split; [exact hstepB | reflexivity]].
  Qed.
End SystemCode.
