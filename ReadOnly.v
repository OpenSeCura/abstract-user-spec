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

(* A lemma for read_only_unchanged (MainTheorems.v): no step changes
   read-only memory (readOnlyMem) *)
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
End ReadOnly.
