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
From AbstractUserSpec Require Import Caps Machine ThreadInvariant.
Set Primitive Projections.

(* What a compartment call and a return give the code that runs next.

   callee_reaches_only and caller_reaches_only (MainTheorems.v) say what the
   callee and the caller can reach. This file has the definitions that they
   use, and the lemmas for their proofs. *)

Section CompartmentCall.
  Context `{layout : Layout}.

  (* One ThreadOwns per thread, as in ThreadInvariant.v *)
  Variable owns : list ThreadOwns.
  (* What is assumed of the parameters (ThreadInvariant.v). Used only
     for: a cap is at least one byte long. *)
  Hypothesis layoutOk : LayoutOk owns.

  (* ---------------------------------------------------------------- *)
  (* Helpers                                                           *)
  (* ---------------------------------------------------------------- *)

  Lemma not_in_zeros c n : In (inl c) (repeat zeroVal n) -> False.
  Proof. intros h. apply repeat_spec in h. discriminate. Qed.

  Lemma in_keepFirst c n l :
    In (inl c) (keepFirstZeroRest n l) -> In (inl c) (firstn n l).
  Proof.
    unfold keepFirstZeroRest. intros h. apply in_app_or in h.
    destruct h as [h | h]; [exact h | destruct (not_in_zeros _ _ h)].
  Qed.

  (* Reachability from a bigger set of held caps *)
  Lemma ReachableCap_origin m (O O' : Cap -> Prop) :
    (forall c, O c -> O' c) ->
    forall c, ReachableCap m O c -> ReachableCap m O' c.
  Proof.
    intros hsub c h.
    induction h as [c inPf | y _ IHy z yz | x _ IHx y z xyz
                   | x _ IHx y _ IHy z xyz | x _ IHx y _ IHy z xyz
                   | y _ IHy z yz].
    - apply Refl. exact (hsub c inPf).
    - exact (StepRestrict _ _ y IHy z yz).
    - exact (StepLoadCap _ _ x IHx y z xyz).
    - exact (StepSeal _ _ x IHx y IHy z xyz).
    - exact (StepUnseal _ _ x IHx y IHy z xyz).
    - exact (StepLink _ _ y IHy z yz).
  Qed.

  (* ---------------------------------------------------------------- *)
  (* A compartment call                                                *)
  (* ---------------------------------------------------------------- *)

  (* x, if it is an unsealed cap, can seal with no key and unseal with
     no key *)
  Definition NoKeys (x : CapOrBytes) : Prop :=
    forall cu i, x = inl (Unsealed cu i) ->
                 (forall k, i.(sealK) k = false) /\ (forall k, i.(unsealK) k = false).

  (* What the callee is given: its program counter (the callee
     compartment's code, at the entry point), the callee compartment's
     globals, and the first numArgs argument registers of the caller *)
  Definition CalleeGiven (comp : CompartmentHeader) (e : EntryPoint)
    (v v' : ThreadView) (c : Cap) : Prop :=
    v'.(pcc) = inl c \/ c = comp.(globals) \/
      In (inl c) (firstn e.(numArgs) v.(regContext).(argsRets)).

  (* c is a cap to the stack sp only: every address in c is in sp, and
     c has no key to seal or unseal with *)
  Definition OnlyStack (sp : CapOrBytes) (c : Cap) : Prop :=
    SubsetB (infoOf c).(addrs) (region sp) /\
      (forall k, (infoOf c).(sealK) k = false) /\
      (forall k, (infoOf c).(unsealK) k = false).

  (* c is a return sentry into the system's code *)
  Definition SysRetSentry (c : Cap) : Prop :=
    exists cu i, c = Sealed (inl RetSentry) cu i /\ SubsetB i.(addrs) sysCode.

  Lemma OnlyStack_le sp c c' :
    CapInfo_le (infoOf c') (infoOf c) -> OnlyStack sp c -> OnlyStack sp c'.
  Proof.
    intros hle (ha & hs & hu). split; [| split].
    - intros a h. exact (ha a (addrsLe _ _ hle a h)).
    - intros k. destruct (sealK (infoOf c') k) eqn:e; [| reflexivity].
      rewrite <- (hs k). symmetry. exact (sealKLe _ _ hle k e).
    - intros k. destruct (unsealK (infoOf c') k) eqn:e; [| reflexivity].
      rewrite <- (hu k). symmetry. exact (unsealKLe _ _ hle k e).
  Qed.

  (* ---------------------------------------------------------------- *)
  (* A return                                                          *)
  (* ---------------------------------------------------------------- *)

  (* What the caller gets back: its program counter (where its saved
     return address leads), the registers it had saved in the frame f
     (stack pointer, globals pointer, return address, callee-saved
     registers), and the first maxRetVals return registers of the
     callee *)
  Definition CallerGets (f : Frame) (v v' : ThreadView) (c : Cap) : Prop :=
    v'.(pcc) = inl c \/ In (inl c) (savedList f.(saved)) \/
      In (inl c) (firstn maxRetVals v.(regContext).(argsRets)).
End CompartmentCall.
