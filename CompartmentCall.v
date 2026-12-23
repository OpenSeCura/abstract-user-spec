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

   The theorems:
   - callee_reaches_only: after a compartment call, the callee reaches
     only what the caller passed, its own code and globals, its own
     fresh stack, and the system's return address;
   - caller_reaches_only: after a return, the caller reaches only what
     it had saved and the return values. *)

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
End CompartmentCall.
