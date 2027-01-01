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

(* No step changes read-only memory (readOnlyMem) *)
Section ReadOnly.
  Context `{layout : Layout}.
  Variable owns : list ThreadOwns.
  Hypothesis layoutOk : LayoutOk owns.
  Hypothesis execValid : ExecValid.
  Hypothesis sysValid : SysValid.
  Hypothesis deviceValid : DeviceValid.

  (* An instruction does not change it *)
  Lemma exec_readOnly o g m t g1 m1 t1 out :
    In o owns -> MemOk owns m -> ThreadOk owns o t m -> exec g m t = (g1, m1, t1, out) ->
    SameBytesTags readOnlyMem readOnlyMem m m1.
  Proof.
    intros hin hmem (_ & hregs & _) hex.
    destruct (pcInSysCode (viewThread m t).(pcc)) eqn:epc.
    - destruct (execValid _ _ _ _ _ _ _ (PcOk_noSystem owns _ _ (proj2 hregs)) hex)
        as (_ & _ & _ & _ & _ & _ & _ & hsys & _).
      destruct (hsys epc) as (-> & _). split; reflexivity.
    - apply (exec_same_on_unreachable execValid readOnlyMem g m t g1 m1 t1 _
               (PcOk_noSystem owns _ _ (proj2 hregs)) hex (readOnlyWhole _ layoutOk)).
      intros a ha (cu & i & hr & hs & hia).
      exact (okReadOnly _ _ _
               (proj1 (ReachableCap_ok owns o m _ (capsizePos _ layoutOk) hin hmem
                         (RegsOk_user owns _ _ hregs epc) _ hr eq_refl)) a hia ha hs).
  Qed.

  (* Neither does any step: a step of a thread, or an external event *)
  Theorem read_only_unchanged s s' :
    ThreadInvariant owns s -> Step s s' ->
    SameBytesTags readOnlyMem readOnlyMem s.(mem) s'.(mem).
  Proof.
    intros (hown & hmem & hthreads) [(pre & t & t' & post & hs & hstep & hs') | hext].
    - rewrite hs in hthreads.
      destruct (Forall2_split _ _ _ _ _ hthreads) as (opre & o & opost & hsplit & hpre & hok & hpost).
      pose proof (this_In _ _ _ _ hsplit) as hin.
      destruct hstep as [g' m' t' out hex | g1 m1 t1 out g' m' t' hex hsysf].
      + exact (exec_readOnly o _ _ t _ _ t' _ hin hmem hok hex).
      + destruct (sysValid _ _ _ _ _ _ _ hsysf) as (hsr & hsys & hsysread).
        apply (SameBytesTags_trans readOnlyMem s.(mem) m1 m').
        * exact (exec_readOnly o _ _ t _ m1 t1 _ hin hmem hok hex).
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
End ReadOnly.
