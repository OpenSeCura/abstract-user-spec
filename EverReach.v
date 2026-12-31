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
From AbstractUserSpec Require Import Caps Machine ThreadInvariant ThreadIsolation
  ThreadInvariantPreserved ThreadConfidentiality.

(* Thread confidentiality for any number of steps of one thread.

   thread_confidentiality_reachable (ThreadConfidentiality.v) is about
   one step. Its sets rb and rt contain what this step may depend on,
   and the next step may depend on more: in this step, the thread may
   jump to a sentry, call a compartment, or return from one. So the
   theorem cannot be applied to the next step with the same rb and rt.

   This file defines a bigger set of caps, those the thread can ever
   reach (ThreadEverReachable), which also has the caps those three can
   bring in. No step of the thread makes this set bigger. So if rb and
   rt contain what can be loaded or fetched through these caps, they
   still do after the step, and the one-step theorem can be applied
   again, with the same rb and rt, any number of times.

   The theorems, in the order they appear, after the helper lemmas:
   - ThreadEverReachable_step: whatever a thread can ever reach after a
     step of its own, it could already ever reach before the step;
   - thread_run_confidentiality: any number of steps of a thread depend
     only on the memory the thread can ever depend on (DependsOnEver);
   - visibleTo_DependsOnEver: everything visible to the thread
     (visibleTo) contains the memory the thread can ever depend on. *)

Section EverReach.
  Context `{layout : Layout}.
  (* One ThreadOwns per thread, as in ThreadInvariant.v *)
  Variable owns : list ThreadOwns.
  (* What is assumed of the parameters (ThreadInvariant.v) *)
  Hypothesis layoutOk : LayoutOk owns.
  (* What is assumed of every instruction (Machine.v) *)
  Hypothesis execValid : ExecValid.
  (* What is assumed of every system transition (Machine.v) *)
  Hypothesis sysValid : SysValid.

  (* ---------------------------------------------------------------- *)
  (* The caps a thread can ever reach                                  *)
  (* ---------------------------------------------------------------- *)

  (* What it is. The caps that can ever be reached in memory m, starting
     from the caps in origSet:
     - ERefl: the caps in origSet;
     - EReach: every cap that is reachable (ReachableCap in Caps.v) from
       caps that can ever be reached;
     - EJump: jumping to a sentry makes what the sentry seals the program
       counter, so what it seals is reached. If the sentry leads to an
       address in the system's code, the rule does not apply: the thread
       has then entered the system, and it never loads through that
       program counter or copies it to a register;
     - EEntry: a compartment call makes the callee's code and globals
       caps reachable. The system loads them from the export table, from
       cells all of whose addresses are in the export reference
       (entryLocal in ThreadInvariant.v). So every cap stored in such a
       cell is reached.

     What it is for. ReachableCap says what the running code can get
     into a register without jumping to a sentry or entering the system.
     EverReachable also has what it can get by doing those, any number of
     times and in any order. *)
  Unset Elimination Schemes.
  Inductive EverReachable (m : Memory) (origSet : Cap -> Prop) : Cap -> Prop :=
  | ERefl c (q : origSet c) : EverReachable m origSet c
  | EReach c (q : ReachableCap m (EverReachable m origSet) c) : EverReachable m origSet c
  | EJump s cu i (h1 : EverReachable m origSet (Sealed (inl s) cu i)) (q : sysCode cu = false) :
      EverReachable m origSet (Unsealed cu i)
  | EEntry cu i ca d (h1 : EverReachable m origSet (Sealed (inr exportKey) cu i))
      (q : coversCapAddr i ca) (q2 : readCap m ca = Some d) : EverReachable m origSet d.
  Set Elimination Schemes.

  (* The induction principle for EverReachable. The one that Rocq would
     generate says nothing about the caps that a cap was reached from in
     EReach. In this one, they all satisfy P. *)
  Lemma EverReachable_ind m origSet (P : Cap -> Prop) :
    (forall c, origSet c -> P c) ->
    (forall c, ReachableCap m P c -> P c) ->
    (forall s cu i, P (Sealed (inl s) cu i) -> sysCode cu = false -> P (Unsealed cu i)) ->
    (forall cu i ca d, P (Sealed (inr exportKey) cu i) ->
       coversCapAddr i ca -> readCap m ca = Some d -> P d) ->
    forall c, EverReachable m origSet c -> P c.
  Proof.
    intros hrefl hreach hjump hentry. fix IH 2. intros c h.
    destruct h as [c q | c q | s cu i h1 q | cu i ca d h1 q q2].
    - exact (hrefl c q).
    - apply hreach.
      induction q as [c q | y _ ih z q | x _ ih y z q | x _ ih1 y _ ih2 z q | x _ ih1 y _ ih2 z q | y _ ih z q].
      + apply Refl. exact (IH c q).
      + exact (StepRestrict _ _ _ ih _ q).
      + exact (StepLoadCap _ _ _ ih _ _ q).
      + exact (StepSeal _ _ _ ih1 _ ih2 _ q).
      + exact (StepUnseal _ _ _ ih1 _ ih2 _ q).
      + exact (StepLink _ _ _ ih _ q).
    - exact (hjump s cu i (IH _ h1) q).
    - exact (hentry cu i ca d (IH _ h1) q q2).
  Qed.

  (* Everything reachable from caps that can ever be reached can ever be
     reached *)
  Lemma Reach_EverReachable m origSet origSet' :
    (forall c, origSet' c -> EverReachable m origSet c) ->
    forall c, ReachableCap m origSet' c -> EverReachable m origSet c.
  Proof.
    intros h c r. apply EReach.
    induction r as [c q | y _ ih z q | x _ ih y z q | x _ ih1 y _ ih2 z q | x _ ih1 y _ ih2 z q | y _ ih z q].
    - apply Refl. exact (h c q).
    - exact (StepRestrict _ _ _ ih _ q).
    - exact (StepLoadCap _ _ _ ih _ _ q).
    - exact (StepSeal _ _ _ ih1 _ ih2 _ q).
    - exact (StepUnseal _ _ _ ih1 _ ih2 _ q).
    - exact (StepLink _ _ _ ih _ q).
  Qed.

  Lemma EverReachable_Restrict m origSet y z :
    EverReachable m origSet y -> Restrict y z -> EverReachable m origSet z.
  Proof. intros h q. exact (EReach _ _ _ (StepRestrict _ _ _ (Refl _ _ _ h) _ q)). Qed.

  Lemma EverReachable_LoadCap m origSet x y z :
    EverReachable m origSet x -> LoadCap m x y z -> EverReachable m origSet z.
  Proof. intros h q. exact (EReach _ _ _ (StepLoadCap _ _ _ (Refl _ _ _ h) _ _ q)). Qed.

  (* What it is for. It is the condition on memory in EverReachable_mono:
     changing the memory from m to m' brings in no new caps. P is always
     EverReachable m origSet, the caps that can ever be reached before
     the change: those of one thread (ThreadEverReachable) or of a group
     (GroupEverReachable).

     Only these two kinds of c matter, because only they let a cap be
     taken out of memory: an unsealed cap by a load (LoadCap), and an
     export reference by a compartment call (EEntry). *)
  Definition CellsFrom (m : Memory) (P : Cap -> Prop) (m' : Memory) : Prop :=
    forall c ca d, P c -> ((exists cu i, c = Unsealed cu i) \/ (exists cu i, c = Sealed (inr exportKey) cu i)) ->
      coversCapAddr (infoOf c) ca -> readCap m' ca = Some d ->
      readCap m ca = Some d \/ P d.

  (* If the caps started from, and the caps in the cells that can be
     loaded from, could all ever be reached before, then so could
     everything that can ever be reached after *)
  Lemma EverReachable_mono m origSet m' origSet' :
    (forall c, origSet' c -> EverReachable m origSet c) ->
    CellsFrom m (EverReachable m origSet) m' ->
    forall c, EverReachable m' origSet' c -> EverReachable m origSet c.
  Proof.
    intros hO hC. apply EverReachable_ind.
    - exact hO.
    - intros c r. apply EReach.
      induction r as [c q | y _ ih z q | x _ ih y z q | x _ ih1 y _ ih2 z q | x _ ih1 y _ ih2 z q | y _ ih z q].
      + exact (Refl _ _ _ q).
      + exact (StepRestrict _ _ _ ih _ q).
      + destruct q as (cx & a & ca & -> & hl & hlc & hcov & hrd & ->).
        destruct (hC _ ca y (EReach _ _ _ ih) (or_introl (ex_intro _ _ (ex_intro _ _ eq_refl))) hcov hrd) as [e | e].
        * apply (StepLoadCap _ _ _ ih y). exists cx, a, ca. auto 10.
        * exact (StepRestrict _ _ _ (Refl _ _ _ e) _ (attenuateCap_Restrict a y)).
      + exact (StepSeal _ _ _ ih1 _ ih2 _ q).
      + exact (StepUnseal _ _ _ ih1 _ ih2 _ q).
      + exact (StepLink _ _ _ ih _ q).
    - intros s cu i h q. exact (EJump _ _ s cu i h q).
    - intros cu i ca d h q q2.
      destruct (hC _ ca d h (or_intror (ex_intro _ _ (ex_intro _ _ eq_refl))) q q2) as [e | e]; [| exact e].
      exact (EEntry _ _ cu i ca d h q e).
  Qed.

  (* What it is. The caps a thread with view v starts from:
     1. the caps in its registers and its program counter (heldForExec:
        when the program counter is in sysCode, only the registers);
     2. for every frame on its trusted stack, the caller's saved
        registers and the callee's code and globals. The system puts the
        saved registers back on a return, and uses the callee's code and
        globals to start or resume code after a fault;
     3. the return addresses the system gives to a callee or to a fault
        handler (IsRetToken). The thread need not have these before the
        call or the fault, so they are not in 1 or 2.

     What it is for. The thread has no cap to its trusted stack, so what
     is in 2 is not reachable from its registers. But the thread can get
     those caps, by returning or by faulting. *)
  Definition StartOfEverReachable (v : ThreadView) (c : Cap) : Prop :=
    heldForExec v c \/
    (exists f, In f v.(trustedStack) /\
       (In (inl c) (savedList f.(saved)) \/ c = f.(callee).(code) \/ c = f.(callee).(globals))) \/
    IsRetToken (inl c).

  (* The caps the thread t can ever reach in memory m, by its own steps.

     This is about the thread running alone. Another thread, or an
     external event, may store a cap in shared memory that this thread
     then loads, and that cap need not be in this set. GroupEverReachable
     (GroupEverReach.v) is the set for several threads and external
     events together. *)
  Definition ThreadEverReachable (m : Memory) (t : Thread) : Cap -> Prop :=
    EverReachable m (StartOfEverReachable (viewThread m t)).

  (* If the invariant holds for the thread, every cap it can ever reach
     satisfies CapOk S, S being its stack. So none of them that is not a
     handle has an address in a trusted stack. *)
  Lemma ThreadEverReachable_ok o t m :
    In o owns -> MemOk owns m -> ThreadOk owns o t m ->
    forall c, ThreadEverReachable m t c -> CapOk owns (stackOf o) c.
  Proof.
    intros hin hmem (_ & hregs & hfr). apply EverReachable_ind.
    - intros c [h | [(f & hf & h) | h]].
      + exact (RegsOk_forExec owns _ _ hregs c h).
      + destruct (proj1 (Forall_forall _ _) hfr f hf) as (h1 & h2 & h3 & _).
        destruct h as [h | [-> | ->]]; auto.
      + exact (IsRetToken_ok owns layoutOk o _ hin h c eq_refl).
    - exact (ReachableCap_ok owns o m _ (capsizePos _ layoutOk) hin hmem (fun c hc => hc)).
    - intros s cu i h q. exact (proj2 (PcOk_sentry owns _ s cu i h) q _ eq_refl).
    - intros cu i ca d h q q2. destruct (h systemKeyNotExport) as [hi hs].
      apply (MemOk_covered owns o m i ca d (capsizePos _ layoutOk) hin hmem hi); [| exact q | exact q2].
      intros a ha. destruct (sysCode a) eqn:e; [| reflexivity].
      destruct (SysSealed_data _ _ _ a hs ha e).
  Qed.

  (* ---------------------------------------------------------------- *)
  (* A system transition                                               *)
  (* ---------------------------------------------------------------- *)

  (* P is a set of caps that has everything the system can derive from
     it. It is used with P being ThreadEverReachable, before the step.
     The lemmas say: if the thread's registers and frames have only caps
     in P, then after a system transition they still do. *)
  Section Sys.
    Variable P : Cap -> Prop.
    Variables (ts : Addr -> bool) (m m' : Memory) (v v' : ThreadView).
    Hypothesis Prestr : forall y z, P y -> Restrict y z -> P z.
    Hypothesis Pload : forall cu i ca d, P (Unsealed cu i) -> hasPerm i Perm.Load -> hasPerm i Perm.LoadCap ->
      coversCapAddr i ca -> readCap m ca = Some d -> P (attenuateCap i d).
    Hypothesis Pentry : forall cu i ca d, P (Sealed (inr exportKey) cu i) ->
      coversCapAddr i ca -> readCap m ca = Some d -> P d.
    Hypothesis Ptok : forall c, IsRetToken (inl c) -> P c.

    (* Every cap in the list is in P *)
    Definition CapsIn (l : list CapOrBytes) := forall c, In (inl c) l -> P c.
    (* If the program counter is a cap, it is in P or it is what a sentry
       in P seals *)
    Definition PccIn (x : CapOrBytes) := forall c, x = inl c ->
      P c \/ exists s cu i, P (Sealed (inl s) cu i) /\ c = Unsealed cu i.
    (* Every cap in every frame is in P *)
    Definition FramesIn (l : list Frame) := forall f, In f l ->
      CapsIn (savedList f.(saved)) /\ P f.(callee).(code) /\ P f.(callee).(globals).
    (* Every cap in the registers is in P *)
    Definition RegsIn (r : RegContext) :=
      CapsIn (savedList r.(crossCompartmentSaves)) /\ CapsIn r.(argsRets) /\ CapsIn r.(scratch).

    Hypothesis hr : RegsIn v.(regContext).
    Hypothesis hf : FramesIn v.(trustedStack).

    Let Good := PccIn v'.(pcc) /\ RegsIn v'.(regContext) /\ FramesIn v'.(trustedStack).

    Lemma CapsIn_nil : CapsIn []. Proof. intros c []. Qed.
    Lemma CapsIn_cons x l : (forall c, x = inl c -> P c) -> CapsIn l -> CapsIn (x :: l).
    Proof. intros h1 h2 c [e | e]; auto. Qed.
    Lemma CapsIn_zeros n : CapsIn (repeat zeroVal n).
    Proof. intros c h. apply repeat_spec in h. discriminate. Qed.
    Lemma CapsIn_app a b : CapsIn a -> CapsIn b -> CapsIn (a ++ b).
    Proof. intros h1 h2 c h. apply in_app_or in h. destruct h; auto. Qed.
    Lemma CapsIn_keep n l : CapsIn l -> CapsIn (keepFirstZeroRest n l).
    Proof.
      intros h. apply CapsIn_app; [| apply CapsIn_zeros]. intros c hc. apply h.
      rewrite <- (firstn_skipn n l). apply in_or_app. left. exact hc.
    Qed.
    Lemma CapsIn_with p l : CapsIn p -> CapsIn (withPrefix p l).
    Proof. intros h. apply CapsIn_app; [exact h | apply CapsIn_zeros]. Qed.
    Lemma CapsIn_tl l : CapsIn l -> CapsIn (tl l).
    Proof. intros h c hc. apply h. destruct l; [destruct hc | right; exact hc]. Qed.
    Lemma CapsIn_koc l l' : KeptOrCleared l l' -> CapsIn l -> CapsIn l'.
    Proof.
      intros h. induction h as [| x x' l l' hx _ ih]; intros hl; [exact hl |].
      apply CapsIn_cons.
      - intros c ->. destruct hx as [e | e]; [| discriminate]. apply hl. left. auto.
      - apply ih. intros c hc. apply hl. right. exact hc.
    Qed.

    Local Lemma sp_P s : CapsIn (savedList s) -> forall c, s.(stackPtr) = inl c -> P c.
    Proof. intros h c e. apply h. left. exact e. Qed.
    Local Lemma ra_P s : CapsIn (savedList s) -> forall c, s.(retAddr) = inl c -> P c.
    Proof. intros h c e. apply h. right. right. left. exact e. Qed.

    Local Lemma le_P cu i cu' i' : CapInfo_le i' i -> P (Unsealed cu i) -> P (Unsealed cu' i').
    Proof. intros hle h. apply (Prestr _ _ h). exists cu', i'. auto. Qed.

    Local Lemma resume_P ret x : (forall c, ret = inl c -> P c) -> ResumeAt ret x -> PccIn x.
    Proof.
      unfold ResumeAt. intros h hx c ->.
      destruct ret as [[cu i | [[|] | k] cu i] | b]; try discriminate.
      injection hx as ->. right. exists RetSentry, cu, i. auto.
    Qed.

    Local Lemma callee_P sp sp' : (forall c, sp = inl c -> P c) -> CalleeStack sp sp' ->
      forall c, sp' = inl c -> P c.
    Proof.
      intros h (cu & i & cu' & i' & (e & _) & -> & hle & _) c e'. injection e' as <-.
      exact (le_P _ _ _ _ hle (h _ e)).
    Qed.

    Local Lemma enter_P comp a args :
      Enter v v' comp a args -> P comp.(code) -> P comp.(globals) -> CapsIn args ->
      (forall c, v'.(regContext).(crossCompartmentSaves).(stackPtr) = inl c -> P c) ->
      PccIn v'.(pcc) /\ RegsIn v'.(regContext).
    Proof.
      intros (hpc & hg & hra & hcs & ha & hs) hc hgl hargs hsp. split.
      - destruct hpc as (cu & i & i' & e & -> & hle & _). intros c e'. injection e' as <-.
        left. rewrite e in hc. exact (le_P _ _ _ _ hle hc).
      - split; [| split].
        + apply CapsIn_cons; [exact hsp |]. apply CapsIn_cons; [rewrite hg; intros c e; injection e as <-; exact hgl |].
          apply CapsIn_cons; [intros c e; rewrite e in hra; exact (Ptok c hra) |]. rewrite hcs. apply CapsIn_zeros.
        + rewrite ha. exact hargs.
        + rewrite hs. apply CapsIn_zeros.
    Qed.

    Lemma FramesIn_top f rest : v.(trustedStack) = f :: rest ->
      CapsIn (savedList f.(saved)) /\ P f.(callee).(code) /\ P f.(callee).(globals) /\ FramesIn rest.
    Proof.
      intros e. pose proof (hf f) as h. rewrite e in h. destruct (h (or_introl eq_refl)) as (a & b & c).
      repeat split; auto; intros; apply hf; rewrite e; right; assumption.
    Qed.

    Lemma FramesIn_cons f rest : CapsIn (savedList f.(saved)) -> P f.(callee).(code) -> P f.(callee).(globals) ->
      FramesIn rest -> FramesIn (f :: rest).
    Proof. intros a b c h f' [<- | e]; auto. Qed.

    Local Lemma return_P b : SysReturn ts m v m' v' b -> Good.
    Proof.
      intros (f & rest & e & e' & hs & hpc & ha & hsc & _).
      destruct (FramesIn_top f rest e) as (h1 & h2 & h3 & h4). destruct hr as (r1 & r2 & r3).
      split; [exact (resume_P _ _ (ra_P _ h1) hpc) |]. split; [| rewrite e'; exact h4].
      split; [rewrite hs; exact h1 |]. split; [| rewrite hsc; apply CapsIn_zeros].
      rewrite ha. destruct b; [apply CapsIn_with; apply CapsIn_cons; [discriminate | apply CapsIn_nil] | apply CapsIn_keep; exact r2].
    Qed.

    Local Lemma helper_P : HelperReturn ts m v m' v' ->
      PccIn v'.(pcc) /\ CapsIn (savedList v'.(regContext).(crossCompartmentSaves)) /\ CapsIn v'.(regContext).(scratch).
    Proof.
      intros (hpc & hs & hsc & _). destruct hr as (r1 & r2 & r3). rewrite hs, hsc.
      split; [exact (resume_P _ _ (ra_P _ r1) hpc) | auto].
    Qed.

    Local Lemma answer_P x : (forall c, x = inl c -> P c) -> Answer v v' x -> CapsIn v'.(regContext).(argsRets).
    Proof.
      intros hx (others & -> & h). apply CapsIn_cons; [exact hx |].
      apply (CapsIn_koc _ _ h). apply CapsIn_tl. exact (proj1 (proj2 hr)).
    Qed.

    Local Lemma ValLe_P l l' : Forall2 ValLe l' l -> CapsIn l -> CapsIn l'.
    Proof.
      intros h. induction h as [| x x' l1 l2 hx _ ih]; intros hl; [exact hl |].
      apply CapsIn_cons.
      - intros c ->. destruct x' as [c' | b]; cbn in hx; [| discriminate].
        apply (Prestr c' c); [apply hl; left; reflexivity | exact hx].
      - apply ih. intros c hc. apply hl. right. exact hc.
    Qed.

    Local Lemma map_att_P cu i l : P (Unsealed cu i) -> hasPerm i Perm.Load -> hasPerm i Perm.LoadCap ->
      (forall x, In (inl x) l -> exists ca, coversCapAddr i ca /\ readCap m ca = Some x) ->
      CapsIn (map (attVal i) l).
    Proof.
      intros hp hl hlc h c hc. apply in_map_iff in hc. destruct hc as ([x | b] & e & hx); [| discriminate].
      injection e as <-. destruct (h x hx) as (ca & h1 & h2). eapply Pload; eauto.
    Qed.

    Local Lemma sys_P out :
      (forall r, out = CompartmentCall r -> P r) ->
      SysStep ts m v m' v' out -> Good.
    Proof.
      intros href (_ & _ & h). destruct hr as (r1 & r2 & r3).
      destruct out as [r | | cause value | | n | | |]; cbn in h.
      - destruct h as [h | [(e & h) | h]]; [| | exact (return_P _ h)].
        + destruct h as (rcu & ri & comp & e & -> & hre & hcs & _ & _ & _ & hen & hts).
          destruct (entryLocal _ layoutOk _ _ _ _ hre) as ((ca & c1 & c2) & (cb & g1 & g2)).
          pose proof (Pentry _ _ _ _ (href _ eq_refl) c1 c2) as hcode.
          pose proof (Pentry _ _ _ _ (href _ eq_refl) g1 g2) as hglob.
          destruct (enter_P _ _ _ hen hcode hglob (CapsIn_keep _ _ r2) (callee_P _ _ (sp_P _ r1) hcs)) as [a b].
          split; [exact a |]. split; [exact b |]. rewrite hts. apply FramesIn_cons; assumption.
        + destruct h as (hpc & hs & ha & hsc & hts & _).
          split; [exact (resume_P _ _ (ra_P _ r1) hpc) |]. split; [| rewrite hts; exact hf].
          split; [rewrite hs; exact r1 |]. split; [| rewrite hsc; apply CapsIn_zeros].
          rewrite ha. apply CapsIn_with. apply CapsIn_cons; [discriminate | apply CapsIn_nil].
      - destruct h as (f & rest & e & h). destruct (handling f); [| exact (return_P _ h)].
        destruct h as [h | (_ & h)]; [| exact (return_P _ h)].
        destruct (FramesIn_top f rest e) as (h1 & h2 & h3 & h4).
        destruct h as (cu & i & ctx & (_ & hsc & hrd) & (hle1 & hle2 & hle3) & hpc & hts & _).
        pose proof (contextLocal _ layoutOk _ _ _ _ hrd) as hctx.
        destruct hsc as (hsp & _ & hl & hlc & _).
        pose proof (map_att_P cu i _ (sp_P _ r1 _ hsp) hl hlc hctx) as hall.
        unfold regList in hall. rewrite !map_app in hall.
        assert (ha : CapsIn (map (attVal i) (savedList (crossCompartmentSaves (faultRegs ctx)))) /\
                     CapsIn (map (attVal i) (argsRets (faultRegs ctx))) /\ CapsIn (map (attVal i) (scratch (faultRegs ctx)))).
        { repeat split; intros c hc; apply hall; apply in_or_app; auto; right; apply in_or_app; auto. }
        destruct ha as (a1 & a2 & a3).
        split; [| split].
        + destruct hpc as (_ & _ & _ & [(_ & cu' & i0 & i' & ec & -> & hle & _) | (_ & b & ->)]); [| discriminate].
          intros c e'. injection e' as <-. left. rewrite ec in h2. exact (le_P _ _ _ _ hle h2).
        + split; [exact (ValLe_P _ _ (SavedLe_savedList _ _ hle1) a1) |].
          split; [exact (ValLe_P _ _ hle2 a2) | exact (ValLe_P _ _ hle3 a3)].
        + rewrite hts. apply FramesIn_cons; assumption.
      - destruct h as [h | [h | h]].
        + destruct h as (f & rest & hh & cu & i & cu' & i' & ctx & e & _ & _ & hsc & hsp' & (hle & _) & _ & _ & _ & _ & hen & hts & _).
          destruct (FramesIn_top f rest e) as (h1 & h2 & h3 & h4).
          assert (hsp : forall c, v'.(regContext).(crossCompartmentSaves).(stackPtr) = inl c -> P c).
          { intros c ec. rewrite hsp' in ec. injection ec as <-.
            exact (le_P _ _ _ _ hle (sp_P _ r1 _ (proj1 hsc))). }
          destruct (enter_P _ _ _ hen h2 h3) as [a b]; [| exact hsp |].
          { apply CapsIn_with. apply CapsIn_cons; [exact hsp |].
            apply CapsIn_cons; [discriminate |]. apply CapsIn_cons; [discriminate | apply CapsIn_nil]. }
          split; [exact a |]. split; [exact b |]. rewrite hts. apply FramesIn_cons; assumption.
        + destruct h as (f & rest & hh & e & _ & _ & _ & hcs & hen & hts & _).
          destruct (FramesIn_top f rest e) as (h1 & h2 & h3 & h4).
          destruct (enter_P _ _ _ hen h2 h3) as [a b]; [| exact (callee_P _ _ (sp_P _ h1) hcs) |].
          { apply CapsIn_with. apply CapsIn_cons; [discriminate |]. apply CapsIn_cons; [discriminate | apply CapsIn_nil]. }
          split; [exact a |]. split; [exact b |]. rewrite hts. apply FramesIn_cons; assumption.
        + destruct h as (f & rest & _ & _ & h). exact (return_P _ h).
      - destruct h as (h & hts & ha). destruct (helper_P h) as (a & b & c). apply answer_P in ha; [| discriminate].
        split; [exact a |]. split; [repeat split; assumption |]. rewrite hts. exact hf.
      - destruct h as (h & hts & ha). destruct (helper_P h) as (a & b & c). apply answer_P in ha; [| discriminate].
        split; [exact a |]. split; [repeat split; assumption |]. rewrite hts. exact hf.
      - destruct h as (h & hts & f & rest & sp & e & hcs & ha). destruct (helper_P h) as (a & b & c).
        destruct (FramesIn_top f rest e) as (h1 & _).
        apply answer_P in ha; [| exact (callee_P _ _ (sp_P _ h1) hcs)].
        split; [exact a |]. split; [repeat split; assumption |]. rewrite hts. exact hf.
      - destruct h as (h & hk & f & rest & e & hts). destruct (helper_P h) as (a & b & c).
        destruct (FramesIn_top f rest e) as (h1 & h2 & h3 & h4).
        split; [exact a |]. split; [repeat split; [exact b | exact (CapsIn_koc _ _ hk r2) | exact c] |].
        rewrite hts. apply FramesIn_cons; assumption.
      - destruct h as (h & f & rest & e & ha & hts). destruct (helper_P h) as (a & b & c).
        destruct (FramesIn_top f rest e) as (h1 & h2 & h3 & h4). apply answer_P in ha; [| discriminate].
        split; [exact a |]. split; [repeat split; assumption |]. rewrite hts. apply FramesIn_cons; assumption.
    Qed.
  End Sys.

  Lemma RegsIn_regs P r : RegsIn P r <-> CapsIn P (regList r).
  Proof.
    unfold RegsIn, CapsIn, regList. split.
    - intros (a & b & c) x h. apply in_app_or in h. destruct h as [h | h]; [auto |].
      apply in_app_or in h. destruct h; auto.
    - intros h. repeat split; intros c hc; apply h; apply in_or_app; auto; right; apply in_or_app; auto.
  Qed.

  (* ---------------------------------------------------------------- *)
  (* A step of the thread                                              *)
  (* ---------------------------------------------------------------- *)

  (* If the program counter, the registers and the frames have only caps
     in P, then everything the thread starts from is in P *)
  Lemma start_in P v :
    (forall s cu i, P (Sealed (inl s) cu i) -> sysCode cu = false -> P (Unsealed cu i)) ->
    (forall c, IsRetToken (inl c) -> P c) ->
    (pcInSysCode v.(pcc) = false -> PccIn P v.(pcc)) -> RegsIn P v.(regContext) -> FramesIn P v.(trustedStack) ->
    forall c, StartOfEverReachable v c -> P c.
  Proof.
    intros hj ht hpc hr hf c [h | [(f & hin & h) | h]]; [| | auto].
    - apply RegsIn_regs in hr. unfold heldForExec in h. destruct (pcInSysCode (pcc v)) eqn:e; [exact (hr c h) |].
      destruct h as [h | h]; [| exact (hr c h)].
      destruct (hpc eq_refl c h) as [h' | (s & cu & i & h' & ->)]; [exact h' |].
      apply (hj s cu i h'). rewrite h in e. exact e.
    - destruct (hf f hin) as (a & b & d). destruct h as [h | [-> | ->]]; auto.
  Qed.

  (* What a step of the thread t does, P being what t can ever reach
     before it (ThreadEverReachable m t):
     - everything the thread starts from after the step is in P;
     - every cap in memory after the step was at the same place before,
       or is in P, or is in a cell of the thread's trusted stack;
     - the new program counter, if it is a cap, is in P or is what a
       sentry in P seals, unless the step changes neither memory nor the
       thread. *)
  Lemma thread_step_from_ever pre o post g m t g' m' t' :
    OwnsOk owns -> MemOk owns m -> owns = pre ++ o :: post -> ThreadOk owns o t m ->
    ThreadStep g m t g' m' t' ->
    (forall c, StartOfEverReachable (viewThread m' t') c -> ThreadEverReachable m t c) /\
    (forall ca d, readCap m' ca = Some d ->
       readCap m ca = Some d \/ ThreadEverReachable m t d \/
         exists a, In a (capAddrBytes ca) /\ trustedStackOf o a = true) /\
    (PccIn (ThreadEverReachable m t) (viewThread m' t').(pcc) \/ (m' = m /\ t' = t)).
  Proof.
    intros hown hmem hsplit hok hstep.
    pose proof (this_In _ _ _ _ hsplit) as hin.
    set (P := ThreadEverReachable m t).
    assert (hj : forall s cu i, P (Sealed (inl s) cu i) -> sysCode cu = false -> P (Unsealed cu i))
      by (intros; eapply EJump; eauto).
    assert (ht : forall c, IsRetToken (inl c) -> P c) by (intros; apply ERefl; right; right; assumption).
    assert (hrs : forall y z, P y -> Restrict y z -> P z) by (apply EverReachable_Restrict).
    assert (hR0 : RegsIn P (viewThread m t).(regContext)).
    { apply RegsIn_regs. intros c hc. apply ERefl. left. unfold heldForExec.
      destruct (pcInSysCode _); [exact hc | right; exact hc]. }
    assert (hF0 : FramesIn P (viewThread m t).(trustedStack)).
    { intros f hf. repeat split; [intros c hc | |]; apply ERefl; right; left; exists f; auto. }
    assert (hex : forall g1 m1 t1 out, exec g m t = (g1, m1, t1, out) ->
      (PccIn P (viewThread m1 t1).(pcc) \/ (m1 = m /\ t1 = t)) /\
      RegsIn P (viewThread m1 t1).(regContext) /\ FramesIn P (viewThread m1 t1).(trustedStack) /\
      (forall ca d, readCap m1 ca = Some d -> readCap m ca = Some d \/ P d) /\
      (forall r, out = inr (CompartmentCall r) -> P r)).
    { intros g1 m1 t1 out he.
      destruct (execValid _ _ _ _ _ _ _ (PcOk_noSystem owns _ _ (proj2 (proj1 (proj2 hok)))) he)
        as (hsr & _ & (hcap & _) & hregs & hpc & hcall & _ & hsysE & hnf).
      destruct (pcInSysCode (viewThread m t).(pcc)) eqn:epc.
      - destruct (hsysE eq_refl) as (-> & -> & _ & hcallE).
        split; [right; auto |]. split; [exact hR0 |]. split; [exact hF0 |].
        split; [intros ca d h; left; exact h |].
        intros r e. apply (Reach_EverReachable m _ (heldNonPccRegs (viewThread m t))); [| exact (hcallE r e)].
        intros c hc. apply ERefl. left. unfold heldForExec. rewrite epc. exact hc.
      - assert (hall : forall c, ReachableCap m (heldAllRegs (viewThread m t)) c -> P c).
        { apply Reach_EverReachable. intros c hc. apply ERefl. left. unfold heldForExec. rewrite epc. exact hc. }
        assert (hfr : (viewThread m1 t1).(trustedStack) = (viewThread m t).(trustedStack)).
        { apply (tsLocal _ layoutOk t t1 m m1 hsr).
          rewrite (trustedStackRegion_owns owns o t m hok).
          apply (exec_same_on owns layoutOk execValid o _ g m t g1 m1 t1 _ hin hmem hok he).
          - destruct hown as [hown _]. apply (hown o hin).
          - intros a ha. exact (trustedStack_not_stack owns o a hown hin ha). }
        split; [| split; [apply RegsIn_regs; intros c hc; exact (hall c (hregs c hc)) |
                  split; [rewrite hfr; exact hF0 | split]]].
        + assert (hdec : Fetchable (viewThread m t).(pcc) \/ ~ Fetchable (viewThread m t).(pcc)).
          { unfold Fetchable, hasPerm. destruct (viewThread m t).(pcc) as [[cu i | k cu i] | b];
              try (right; intros (? & ? & heq & _); discriminate heq).
            destruct (i.(rights).(perms) Perm.Exec) eqn:h1; destruct (i.(addrs) cu) eqn:h2;
              try (left; exists cu, i; auto; fail);
              right; intros (? & ? & heq & h3 & h4); inversion heq; subst; congruence. }
          destruct hdec as [hfe | hfe]; [left | right; destruct (hnf hfe) as (-> & -> & _); auto].
          intros c hc. destruct (hpc hfe c hc) as [(cu & i & -> & _ & h) | (y & h & (s & cy & i & -> & ->))].
          * left. exact (hall _ h).
          * right. exists s, cy, i. split; [exact (hall _ h) | reflexivity].
        + intros ca d h. destruct (hcap ca d h) as [hs | (h' & _)].
          * left. rewrite (readCap_same _ _ _ hs). exact h.
          * right. exact (hall d h').
        + intros r e. exact (hall r (hcall r e)). }
    destruct hstep as [g' m' t' out he | g1 m1 t1 out g' m' t' he hs].
    - destruct (hex _ _ _ _ he) as (h1 & h2 & h3 & h4 & _).
      split; [| split; [intros ca d h; destruct (h4 ca d h); auto | exact h1]].
      destruct h1 as [h1 | [-> ->]]; [apply (start_in P); auto | intros c hc; apply ERefl; exact hc].
    - destruct (hex _ _ _ _ he) as (_ & h2 & h3 & h4 & h5).
      destruct (sysValid _ _ _ _ _ _ _ hs) as (_ & hsys & _).
      pose proof (exec_ThreadOk owns layoutOk execValid o g m t g1 m1 t1 _ hown hin hmem hok he) as hok1.
      assert (hL : forall cu i ca d, P (Unsealed cu i) -> hasPerm i Perm.Load -> hasPerm i Perm.LoadCap ->
        coversCapAddr i ca -> readCap m1 ca = Some d -> P (attenuateCap i d)).
      { intros cu i ca d hp hl hlc hcov hrd.
        destruct (h4 ca d hrd) as [e | e].
        * apply (EverReachable_LoadCap _ _ _ d _ hp). exists cu, i, ca. auto 10.
        * exact (hrs _ _ e (attenuateCap_Restrict i d)). }
      assert (hE : forall cu i ca d, P (Sealed (inr exportKey) cu i) ->
        coversCapAddr i ca -> readCap m1 ca = Some d -> P d).
      { intros cu i ca d hp hcov hrd.
        destruct (h4 ca d hrd) as [e | e]; [| exact e].
        eapply EEntry; eauto. }
      assert (hcr : forall r, out = CompartmentCall r -> P r) by (intros r ->; exact (h5 r eq_refl)).
      assert (hG : PccIn P (viewThread m' t').(pcc) /\ RegsIn P (viewThread m' t').(regContext) /\
                   FramesIn P (viewThread m' t').(trustedStack)) by (eapply sys_P; eauto).
      destruct hG as (a & b & c).
      split; [apply (start_in P); auto | split; [| left; exact a]].
      intros ca d hrd.
      destruct (proj1 hsys ca d hrd) as [hsame | [(ad & had & hts) | (hheld & _)]].
      + rewrite <- (readCap_same _ _ _ hsame) in hrd. destruct (h4 ca d hrd); auto.
      + right. right. exists ad. split; [exact had |].
        rewrite (trustedStackRegion_owns owns o t1 m1 hok1) in hts. exact hts.
      + right. left. apply RegsIn_regs in h2. exact (h2 d hheld).
  Qed.

  (* What it is. Take a thread t, with entry o in owns, in a memory m
     that satisfies the invariant for this thread (MemOk m and
     ThreadOk o t m). Suppose the thread takes a step: the memory becomes
     m' and the thread t'. Then every cap that t' can ever reach in m' is
     one that t could already ever reach in m.

     What it is for. It is the induction step of
     thread_run_confidentiality.

     Why it needs ThreadInvariant (of which it assumes OwnsOk, MemOk, and
     ThreadOk for this thread only). The theorem has to show that a step
     brings in no new caps. One way to get a new cap is for the step to
     write it into memory where the thread can later load it. A step can
     write caps to memory in three ways:
     1. An instruction stores a cap. It was reachable by the thread, so
        it is already in the set.
     2. The system writes a cap outside the thread's trusted stack. It is
        one the thread held in its registers, so it is already in the
        set.
     3. The system writes a cap into the thread's trusted stack, for
        example when it pushes a frame. The assumptions about the system
        (SysValid) don't say which caps it may write there, so such a cap
        might not be in the set.
     Case 3 is harmless because the thread can never load from its
     trusted stack: by ThreadInvariant, no cap it can ever reach, other
     than a thread handle (for instance that given to the scheduler), has
     an address there, and it cannot load through a thread handle as it
     is sealed.

     What it does not say. It is about a step of this thread only. After
     a step of another thread, or an external event, this thread may be
     able to reach caps it could not reach before, through shared
     memory. *)
  Theorem ThreadEverReachable_step pre o post g m t g' m' t' :
    OwnsOk owns -> MemOk owns m -> owns = pre ++ o :: post -> ThreadOk owns o t m ->
    ThreadStep g m t g' m' t' ->
    forall c, ThreadEverReachable m' t' c -> ThreadEverReachable m t c.
  Proof.
    intros hown hmem hsplit hok hstep.
    pose proof (this_In _ _ _ _ hsplit) as hin.
    destruct (thread_step_from_ever pre o post _ _ _ _ _ _ hown hmem hsplit hok hstep)
      as (hstart & hcells & _).
    apply EverReachable_mono; [exact hstart |].
    intros x ca d hx hshape hcov hrd.
    destruct (hcells ca d hrd) as [e | [e | (a & ha & hts)]]; [left; exact e | right; exact e |].
    exfalso. destruct (trustedStack_not_stack owns o a hown hin hts) as [n1 n2].
    assert (hh : isHandle x = false)
      by (destruct hshape as [(cu & i & ->) | (cu & i & ->)]; [reflexivity | exact systemKeyNotExport]).
    destruct (okAddrs _ _ _ (proj1 (ThreadEverReachable_ok o t m hin hmem hok x hx hh)) a (hcov a ha))
      as [e | e]; [congruence | contradiction].
  Qed.

  (* ---------------------------------------------------------------- *)
  (* Any number of steps                                               *)
  (* ---------------------------------------------------------------- *)

  (* What it is. The sets of addresses rb and rt contain what the thread
     t, starting in memory m, may ever depend on in its own steps: rb
     the bytes, rt the tags. These are what the steps may load, what
     they may fetch as instructions, and what the system reads for them.
     "Can ever reach" below is ThreadEverReachable.
     1. rb has every address in every unsealed cap the thread can ever
        reach that has the Load permission. An instruction loads bytes
        there.
     2. rb has every address in the program counter, if it can be
        fetched through (Fetchable).
     3. rt has every address in every unsealed cap the thread can ever
        reach that has the Load and LoadCap permissions. An instruction
        loads tags there.
     4. rb and rt have every address in every cap the thread can ever
        reach that is sealed with the export key. On a compartment call
        the system reads the export table there.
     5. rb and rt have every address of the thread's trusted stack. The
        system reads the frames there.
     6. rb has every address in every cap that can ever become the
        program counter (ReachableExec in Caps.v). In later steps,
        instructions are fetched from there. This includes some of the
        system's code: a callee returns by jumping to the return address
        the system gave it, and the next instruction is then fetched
        from the system's code. The thread still cannot load from there.
     rb and rt may have more addresses than these.

     What it is for. 1 to 5 are the conditions of DependsOn
     (ThreadConfidentiality.v), in the same order, with
     ThreadEverReachable in place of ReachableCap. 6 is new. DependsOn
     does not need it, because one step fetches only through the current
     program counter. DependsOn may stop holding after a step. This one
     keeps holding (DependsOnEver_step). *)
  Definition DependsOnEver (rb rt : Addr -> bool) (m : Memory) (t : Thread) : Prop :=
    (forall cu i, ThreadEverReachable m t (Unsealed cu i) ->
                  hasPerm i Perm.Load -> SubsetB i.(addrs) rb) /\
      (Fetchable (viewThread m t).(pcc) ->
       SubsetB (region (viewThread m t).(pcc)) rb) /\
      (forall cu i, ThreadEverReachable m t (Unsealed cu i) ->
                    hasPerm i Perm.Load -> hasPerm i Perm.LoadCap -> SubsetB i.(addrs) rt) /\
      (forall cu i, ThreadEverReachable m t (Sealed (inr exportKey) cu i) ->
                    SubsetB i.(addrs) rb /\ SubsetB i.(addrs) rt) /\
      (SubsetB (trustedStackRegion t) rb /\ SubsetB (trustedStackRegion t) rt) /\
      (forall cu i, ReachableExec m (ThreadEverReachable m t) (Unsealed cu i) ->
                    SubsetB i.(addrs) rb).

  (* If every cap that can ever be reached from origSet in m can ever be
     reached from origSet' in m', then so can every cap that can ever
     become the program counter *)
  Lemma EverReachable_Exec m origSet m' origSet' :
    (forall c, EverReachable m origSet c -> EverReachable m' origSet' c) ->
    forall c, ReachableExec m (EverReachable m origSet) c ->
              ReachableExec m' (EverReachable m' origSet') c.
  Proof.
    intros h c [(cu & i & e & hx & hr) | (y & hr & hj)].
    - left. exists cu, i. split; [exact e |]. split; [exact hx |]. apply Refl, h, EReach, hr.
    - right. exists y. split; [apply Refl, h, EReach, hr | exact hj].
  Qed.

  (* What the thread may ever depend on includes what this step may
     depend on *)
  Lemma DependsOnEver_now rb rt m t : DependsOnEver rb rt m t -> DependsOn rb rt m t.
  Proof.
    intros (h1 & h2 & h3 & h4 & h5 & _).
    assert (h : forall c, ReachableCap m (heldForExec (viewThread m t)) c -> ThreadEverReachable m t c)
      by (apply Reach_EverReachable; intros c hc; apply ERefl; left; exact hc).
    split; [intros cu i hr; exact (h1 cu i (h _ hr)) |].
    split; [exact h2 |].
    split; [intros cu i hr; exact (h3 cu i (h _ hr)) |].
    split; [intros cu i hr; exact (h4 cu i (h _ hr)) | exact h5].
  Qed.

  (* A step does not change the trusted-stack register *)
  Lemma step_tsreg o g m t g' m' t' : ThreadOk owns o t m -> ThreadStep g m t g' m' t' ->
    trustedStackCapReg t' = trustedStackCapReg t.
  Proof.
    intros hok h.
    pose proof (PcOk_noSystem owns _ _ (proj2 (proj1 (proj2 hok)))) as hn.
    destruct h as [? ? ? ? he | ? ? ? ? ? ? ? he hs].
    - exact (proj1 (execValid _ _ _ _ _ _ _ hn he)).
    - rewrite (proj1 (sysValid _ _ _ _ _ _ _ hs)). exact (proj1 (execValid _ _ _ _ _ _ _ hn he)).
  Qed.

  (* After a step of the thread, rb and rt still contain what it may
     ever depend on *)
  Lemma DependsOnEver_step pre o post rb rt g m t g' m' t' :
    OwnsOk owns -> MemOk owns m -> owns = pre ++ o :: post -> ThreadOk owns o t m ->
    ThreadStep g m t g' m' t' -> DependsOnEver rb rt m t -> DependsOnEver rb rt m' t'.
  Proof.
    intros hown hmem hsplit hok hstep hC.
    pose proof (step_tsreg o _ _ _ _ _ _ hok hstep) as hts.
    pose proof (ThreadEverReachable_step pre o post _ _ _ _ _ _ hown hmem hsplit hok hstep) as h.
    destruct (thread_step_from_ever pre o post _ _ _ _ _ _ hown hmem hsplit hok hstep)
      as (_ & _ & [hpc | [-> ->]]); [| exact hC].
    destruct hC as (h1 & _ & h3 & h4 & h5 & h6).
    split; [intros cu i hr; exact (h1 cu i (h _ hr)) |].
    split; [| split; [intros cu i hr; exact (h3 cu i (h _ hr)) |
              split; [intros cu i hr; exact (h4 cu i (h _ hr)) |
              split; [unfold trustedStackRegion in *; rewrite hts; exact h5 |
                      intros cu i hr; exact (h6 cu i (EverReachable_Exec _ _ _ _ h _ hr))]]]].
    intros (cu & i & e & hx & _). rewrite e. cbn. apply (h6 cu i).
    destruct (hpc _ e) as [hp | (s & cu' & i' & hp & e')].
    - left. exists cu, i. split; [reflexivity |]. split; [exact hx | exact (Refl _ _ _ hp)].
    - right. exists (Sealed (inl s) cu' i'). split; [exact (Refl _ _ _ hp) |].
      exists s, cu', i'. split; [reflexivity | exact e'].
  Qed.

  (* Any number of steps of one thread, with nothing else happening in
     between: from global registers g, memory m and thread t to g', m'
     and t' *)
  Inductive ThreadRun : Bytes -> Memory -> Thread -> Bytes -> Memory -> Thread -> Prop :=
  | TRDone g m t : ThreadRun g m t g m t
  | TRStep g m t g1 m1 t1 g' m' t' :
      ThreadStep g m t g1 m1 t1 -> ThreadRun g1 m1 t1 g' m' t' -> ThreadRun g m t g' m' t'.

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

     What it is for. It is thread_confidentiality_reachable for any
     number of steps. In particular, what the thread does, for as long as
     it runs alone, does not depend on:
     - memory that it can only ever reach through caps with neither the
       Load nor the Exec permission (for example a write-only cap);
     - shared memory that it can never get a cap to, such as the globals
       of a compartment that no chain of calls from this thread reaches.

     What it does not say:
     - It is about one thread running alone. If another thread or an
       external event runs in between, it may store a cap in shared
       memory that this thread then loads, and the thread may then
       depend on addresses that are not in rb or rt.
       group_run_confidentiality (GroupEverReach.v) is about several
       threads and external events together.
     - It does not separate the compartments the thread does call. Once
       the thread can ever reach a compartment, that compartment's code
       and globals are in rb for all the steps. For what one step
       depends on, thread_confidentiality_reachable says more. *)
  Theorem thread_run_confidentiality pre o post rb rt g mA t g' mA' t' :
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
    - destruct (thread_confidentiality_reachable owns layoutOk execValid sysValid rb rt t g m mB g1 m1 t1
                  (PcOk_noSystem owns _ _ (proj2 (proj1 (proj2 hok)))) (DependsOnEver_now _ _ _ _ hC) hs hstep)
        as (n1 & hB & hs1).
      destruct (thread_step_preserved owns layoutOk execValid sysValid pre o post _ _ t _ _ t1 hown hmem hsplit hok hstep)
        as [hmem1 hok1].
      destruct (ih hmem1 hok1 (DependsOnEver_step pre o post _ _ _ _ _ _ _ _ hown hmem hsplit hok hstep hC) n1 hs1)
        as (mB' & hr & hs').
      exists mB'. split; [econstructor; eauto | exact hs'].
  Qed.

  (* Everything visible to the thread (its stack, its trusted stack and
     shared memory) contains what the thread may ever depend on. So
     thread_run_confidentiality can always be applied with rb and rt
     both being visibleTo o, and smaller sets, if they satisfy
     DependsOnEver, say more. *)
  Lemma visibleTo_DependsOnEver o t m :
    OwnsOk owns -> In o owns -> MemOk owns m -> ThreadOk owns o t m ->
    DependsOnEver (visibleTo owns o) (visibleTo owns o) m t.
  Proof.
    intros hown hin hmem hok.
    assert (hvis : forall c, ThreadEverReachable m t c -> isHandle c = false ->
                             SubsetB (infoOf c).(addrs) (visibleTo owns o)).
    { intros c hr hh a ha. unfold visibleTo.
      destruct (okAddrs _ _ _ (proj1 (ThreadEverReachable_ok o t m hin hmem hok c hr hh)) a ha) as [h | h].
      - unfold threadMemOf. rewrite h. reflexivity.
      - rewrite (proj2 (sharedBool_spec owns a) h). apply orb_true_r. }
    destruct (visibleTo_readable owns layoutOk o t m hown hin hmem hok) as (_ & hpc & _ & _ & hts).
    split; [intros cu i hr _; exact (hvis _ hr eq_refl) |].
    split; [exact hpc |].
    split; [intros cu i hr _ _; exact (hvis _ hr eq_refl) |].
    split; [intros cu i hr; split; exact (hvis _ hr systemKeyNotExport) |].
    split; [exact hts |].
    intros cu i [(cu' & i' & e & _ & hr) | (y & hr & (s & cu' & i' & -> & e))]; injection e as -> ->.
    - exact (hvis _ (EReach _ _ _ hr) eq_refl).
    - exact (hvis _ (EReach _ _ _ hr) eq_refl).
  Qed.
End EverReach.
