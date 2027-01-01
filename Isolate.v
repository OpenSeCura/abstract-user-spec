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
  ThreadInvariantPreserved ThreadConfidentiality EverReach GroupEverReach EverWrites.

(* An isolate: a group of threads and devices that nothing outside it can
   affect, except through globalRegs, the order of the isolate's own steps,
   and the events of its devices. Everything else runs at the same time.

   group_noninterference (GroupEverReach.v) and group_writes
   (EverWrites.v) are about runs in which only the group steps. Here the
   steps of the group are interleaved with any steps of the other threads
   and devices, and of spill memory.

   The theorems, in the order they appear, after the helper lemmas:
   - Isolate_step: a group that is an isolate is still one after any step,
     its own or not;
   - isolate_noninterference: take two runs from two states that are the
     same for the isolate, in which the isolate takes the same steps, and
     sees the same globalRegs before each of them. Whatever the others do
     in each run, the two states at the end are also the same for the
     isolate;
   - isolate_isolation is a special case of isolate_noninterference where
     the initial state is the same. *)

Section Isolate.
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
  (* Where a group can store caps, and where it can load them from     *)
  (* ---------------------------------------------------------------- *)

  Section Group.
    (* A group of threads and external events, as in GroupEverReach.v. It
       is used below with the isolate, and with everything outside it. *)
    Variable G : Label -> bool.

    (* What it is. The set of addresses r contains every address where the
       group may ever store a cap by its own steps, starting in the state
       s. "Can ever reach" below is GroupEverReachable (GroupEverReach.v).
       r has:
       1. every address in every unsealed cap the group can ever reach
          that has the Store and StoreCap permissions;
       2. for every thread in the group, every address of its trusted
          stack. The system stores caps in the frames there;
       3. for every device in the group, every address of its memory;
       4. if the group has steps of spill memory, every address of
          spill memory.
       r may have more addresses than these.

       What it is for. It is ContainsGroupWritable (EverWrites.v), for
       storing caps only: 1 asks for StoreCap too. *)
    Definition ContainsCapStores (r : Addr -> bool) (s : State) : Prop :=
      (forall cu i, GroupEverReachable G s (Unsealed cu i) ->
         hasPerm i Perm.Store -> hasPerm i Perm.StoreCap -> SubsetB i.(addrs) r) /\
      (forall n t, G (StepOfThread n) = true -> nth_error s.(threads) n = Some t ->
         SubsetB (trustedStackRegion t) r) /\
      (forall d, HasDevice G d -> SubsetB (deviceMem d) r) /\
      (G StepOfSpillMem = true -> SubsetB spillMem r).

    (* What it is. The set of addresses r contains every address from which
       the group may ever load a cap by its own steps, starting in the
       state s, except the trusted stacks of its threads. r has:
       1. every address in every unsealed cap the group can ever reach
          that has the Load and LoadCap permissions;
       2. every address in every cap the group can ever reach that is
          sealed with the export key. On a compartment call the system
          loads the callee's code and globals caps from there;
       3. for every device in the group, every address of its memory.
       r may have more addresses than these.

       What it is for. Isolate below uses it to say that the isolate never
       stores a cap where the others may load it, so they never get a new
       cap from the isolate. The trusted stacks are left out because only a
       thread's own steps change its trusted stack. *)
    Definition ContainsCapLoads (r : Addr -> bool) (s : State) : Prop :=
      (forall cu i, GroupEverReachable G s (Unsealed cu i) ->
         hasPerm i Perm.Load -> hasPerm i Perm.LoadCap -> SubsetB i.(addrs) r) /\
      (forall cu i, GroupEverReachable G s (Sealed (inr exportKey) cu i) -> SubsetB i.(addrs) r) /\
      (forall d, HasDevice G d -> SubsetB (deviceMem d) r).

    (* The system may write through the stack pointer that an instruction
       leaves. The thread could already ever reach that cap before the
       instruction. *)
    Lemma exec_stack_cap o g m t g1 m1 t1 out cu i :
      ThreadOk owns o t m -> exec g m t = (g1, m1, t1, out) ->
      StackCap (viewThread m1 t1).(regContext).(crossCompartmentSaves).(stackPtr) cu i ->
      ThreadEverReachable m t (Unsealed cu i).
    Proof.
      intros hok hex (e & _).
      pose proof (PcOk_noSystem owns _ _ (proj2 (proj1 (proj2 hok)))) as hnosys.
      destruct (execValid _ _ _ _ _ _ _ hnosys hex) as (_ & _ & _ & hregs & _ & _ & _ & hsys & _).
      assert (hsp : heldNonPccRegs (viewThread m1 t1) (Unsealed cu i)).
      { unfold heldNonPccRegs, regList, savedList. rewrite e. left. reflexivity. }
      destruct (pcInSysCode (viewThread m t).(pcc)) eqn:epc.
      - destruct (hsys eq_refl) as (-> & -> & _). apply ERefl. left. unfold heldForExec. rewrite epc. exact hsp.
      - generalize (hregs _ hsp). apply Reach_EverReachable. intros c hc. apply ERefl. left.
        unfold heldForExec. rewrite epc. exact hc.
    Qed.

    (* A step of the group stores caps only at addresses in r: a cap that
       is, after the step, in a cell with no address in r, was there
       before *)
    Lemma step_cap_cells r l s s' ca c :
      ThreadInvariant owns s -> G l = true -> StepLabelled l s s' -> ContainsCapStores r s ->
      (forall a, In a (capAddrBytes ca) -> r a = false) ->
      readCap s'.(mem) ca = Some c -> readCap s.(mem) ca = Some c.
    Proof.
      intros hinv hg hstep (h1 & h2 & h3 & h4) hout hrd.
      destruct (cell_nonempty ca (capsizePos _ layoutOk)) as (b & hb).
      assert (hno : forall i, SubsetB i.(addrs) r -> coversCapAddr i ca -> False).
      { intros i hi hcov. pose proof (hi b (hcov b hb)) as e. rewrite (hout b hb) in e. discriminate. }
      destruct l as [n | d e |].
      - destruct hstep as (pre & t & t' & post & hl & hs & hst & hs').
        assert (hn : nth_error s.(threads) n = Some t) by (rewrite hs, <- hl; apply nth_error_here).
        destruct (nth_ok owns s n t hinv hn) as (opre & o & opost & hsplit & _ & _ & hok).
        pose proof (this_In _ _ _ _ hsplit) as hin.
        pose proof (fun c => thread_in_group G s n t c hg hn) as hreach.
        (* an instruction *)
        assert (hexec : forall g1 m1 t1 out, exec s.(globalRegs) s.(mem) t = (g1, m1, t1, out) ->
                          readCap m1 ca = Some c -> readCap s.(mem) ca = Some c).
        { intros g1 m1 t1 out hex hrd1.
          pose proof (PcOk_noSystem owns _ _ (proj2 (proj1 (proj2 hok)))) as hnosys.
          destruct (execValid _ _ _ _ _ _ _ hnosys hex) as (_ & _ & (hcap & _) & _ & _ & _ & _ & hsys & _).
          destruct (pcInSysCode (viewThread s.(mem) t).(pcc)) eqn:epc.
          { destruct (hsys eq_refl) as (-> & _). exact hrd1. }
          destruct (hcap ca c hrd1) as [h | (_ & cu & i & hr & (hp & hq & hcov & _))].
          - rewrite (readCap_same _ _ _ h). exact hrd1.
          - exfalso. apply (hno i); [| exact hcov]. apply (h1 cu i); [| exact hp | exact hq].
            apply hreach. revert hr. apply Reach_EverReachable. intros c' hc. apply ERefl. left.
            unfold heldForExec. rewrite epc. exact hc. }
        destruct hst as [g' m' t' out hex | g1 m1 t1 out g' m' t' hex hsysf].
        + exact (hexec _ _ _ _ hex hrd).
        + apply (hexec _ _ _ _ hex).
          assert (hall : ContainsEverWritable (fun _ => true) s.(mem) t) by (split; [intros ? ? _ _ ? _ | intros ? _]; reflexivity).
          destruct (exec_ever owns layoutOk execValid _ o _ _ _ _ _ _ _ (proj1 hinv) hin (proj1 (proj2 hinv)) hok hall hex)
            as (_ & hfr & hsr & _).
          destruct (sysValid _ _ _ _ _ _ _ hsysf) as (_ & hsys & _).
          assert (hts : SubsetB (trustedStackRegion t1) r)
            by (unfold trustedStackRegion; rewrite hsr; exact (h2 n t hg hn)).
          assert (hsp : forall cu i,
            StackCap (viewThread m1 t1).(regContext).(crossCompartmentSaves).(stackPtr) cu i -> SubsetB i.(addrs) r).
          { intros cu i hst. pose proof hst as (_ & _ & _ & _ & hp & hq).
            exact (h1 cu i (hreach _ (exec_stack_cap o _ _ _ _ _ _ _ cu i hok hex hst)) hp hq). }
          pose proof (sys_writes r _ m1 _ _ _ hts hsp out hsys) as hso.
          assert (hsame : SameOutside m1 m' r).
          { apply (SameOutside_weaken _ _ _ _ hso).
            intros a ha. apply orb_true_iff in ha. destruct ha as [ha | ha]; [exact ha |].
            unfold topFrameStack in ha. rewrite hfr in ha.
            destruct (viewThread s.(mem) t).(trustedStack) as [| f rest] eqn:ets; [discriminate ha |].
            apply stackExtendRegionSp_region in ha.
            assert (hf : In f (viewThread s.(mem) t).(trustedStack)) by (rewrite ets; left; reflexivity).
            destruct (proj1 (Forall_forall _ _) (proj2 (proj2 hok)) f hf) as (_ & _ & _ & _ & cu & i & hst).
            pose proof hst as (e & _ & _ & _ & hp & hq). rewrite e in ha. cbn in ha.
            apply (h1 cu i); [| exact hp | exact hq | exact ha].
            apply hreach. apply ERefl. right. left. exists f. split; [exact hf |]. left.
            unfold savedList. rewrite e. left. reflexivity. }
          rewrite (readCap_same m1 m' ca); [exact hrd |].
          split; [exact (proj2 hsame ca hout) | intros a ha; exact (proj1 hsame a (hout a ha))].
      - destruct hstep as (_ & hstep).
        assert (hd : HasDevice G d) by (exists e; exact hg).
        destruct (deviceValid _ _ _ _ _ _ hstep) as ((m1 & (hcap & _) & (_ & hdev)) & _).
        destruct (hdev ca c hrd) as [h | (hcell & _)].
        + rewrite <- (readCap_same _ _ _ h) in hrd.
          destruct (hcap ca c hrd) as [h' | (_ & cu & i & hr & (hp & hq & hcov & _))].
          * rewrite (readCap_same _ _ _ h'). exact hrd.
          * exfalso. apply (hno i); [| exact hcov]. apply (h1 cu i); [| exact hp | exact hq].
            revert hr. apply Reach_EverReachable. intros c' hc. apply ERefl. right. exists d. auto.
        + exfalso. pose proof (h3 d hd b (hcell b hb)) as h. rewrite (hout b hb) in h. discriminate.
      - destruct hstep as (_ & _ & hso).
        assert (hns : forall a, In a (capAddrBytes ca) -> spillMem a = false).
        { intros a ha. destruct (spillMem a) eqn:e; [| reflexivity].
          pose proof (h4 hg a e) as h. rewrite (hout a ha) in h. discriminate. }
        rewrite (readCap_same s.(mem) s'.(mem) ca); [exact hrd |].
        split; [exact (proj2 hso ca hns) | intros a ha; exact (proj1 hso a (hns a ha))].
    Qed.

    (* Suppose that from s to s' every thread in the group stays the same,
       and so does its view. Suppose also that every cap that is in s' in
       a cell the group may load from was already there in s. Then
       whatever the group can ever reach in s', it could already ever
       reach in s. *)
    Lemma reach_kept r s s' :
      ContainsCapLoads r s ->
      (forall n t, G (StepOfThread n) = true -> nth_error s'.(threads) n = Some t ->
         nth_error s.(threads) n = Some t /\ viewThread s'.(mem) t = viewThread s.(mem) t) ->
      (forall ca a c, In a (capAddrBytes ca) -> r a = true ->
         readCap s'.(mem) ca = Some c -> readCap s.(mem) ca = Some c) ->
      forall c, GroupEverReachable G s' c -> GroupEverReachable G s c.
    Proof.
      intros (h1 & h2 & h3) hthr hcells.
      assert (hcell : forall ca c (i : CapInfo), SubsetB i.(addrs) r -> coversCapAddr i ca ->
                        readCap s'.(mem) ca = Some c -> readCap s.(mem) ca = Some c).
      { intros ca c i hi hcov. destruct (cell_nonempty ca (capsizePos _ layoutOk)) as (b & hb).
        exact (hcells ca b c hb (hi b (hcov b hb))). }
      apply EverReachable_ind.
      - intros c [(n & t & hg & hn & hst) | (d & hd & ca & hdc & hrd)].
        + destruct (hthr n t hg hn) as [hn0 hv]. apply ERefl. left. exists n, t. rewrite <- hv. auto.
        + destruct (cell_nonempty ca (capsizePos _ layoutOk)) as (b & hb).
          apply ERefl. right. exists d. split; [exact hd |]. exists ca. split; [exact hdc |].
          exact (hcells ca b c hb (h3 d hd b (hdc b hb)) hrd).
      - intros c hr. apply EReach.
        induction hr as [c q | y _ ih z q | x _ ih y z q | x _ ih1 y _ ih2 z q | x _ ih1 y _ ih2 z q | y _ ih z q].
        + exact (Refl _ _ _ q).
        + exact (StepRestrict _ _ _ ih _ q).
        + destruct q as (cx & a & ca & -> & hl & hlc & hcov & hrd & ->).
          apply (StepLoadCap _ _ _ ih y). exists cx, a, ca.
          pose proof (hcell ca y a (h1 cx a (EReach _ _ _ ih) hl hlc) hcov hrd). auto 10.
        + exact (StepSeal _ _ _ ih1 _ ih2 _ q).
        + exact (StepUnseal _ _ _ ih1 _ ih2 _ q).
        + exact (StepLink _ _ _ ih _ q).
      - intros k cu i h q. exact (EJump _ _ k cu i h q).
      - intros cu i ca c h q q2. exact (EEntry _ _ cu i ca c h q (hcell ca c i (h2 cu i h) q q2)).
    Qed.

    (* Suppose the group can ever reach nothing new in s', and every
       trusted stack is where it was. Then any set that satisfies
       ContainsGroupWritable, ContainsCapStores or ContainsCapLoads in s
       also satisfies it in s'. *)
    Lemma sets_kept s s' :
      (forall c, GroupEverReachable G s' c -> GroupEverReachable G s c) ->
      (forall n t', nth_error s'.(threads) n = Some t' ->
         exists t, nth_error s.(threads) n = Some t /\ trustedStackRegion t' = trustedStackRegion t) ->
      (forall r, ContainsGroupWritable G r s -> ContainsGroupWritable G r s') /\
        (forall r, ContainsCapStores r s -> ContainsCapStores r s') /\
        (forall r, ContainsCapLoads r s -> ContainsCapLoads r s').
    Proof.
      intros hr hts.
      assert (hts' : forall r, (forall n t, G (StepOfThread n) = true -> nth_error s.(threads) n = Some t ->
                                  SubsetB (trustedStackRegion t) r) ->
                       forall n t, G (StepOfThread n) = true -> nth_error s'.(threads) n = Some t ->
                         SubsetB (trustedStackRegion t) r).
      { intros r h n t' hg hn. destruct (hts n t' hn) as (t & hn0 & ->). exact (h n t hg hn0). }
      split; [| split]; intros r.
      - intros (h1 & h2 & h3 & h4). split; [| split; [exact (hts' r h2) | split; [exact h3 | exact h4]]].
        intros cu i h. exact (h1 cu i (hr _ h)).
      - intros (h1 & h2 & h3 & h4). split; [| split; [exact (hts' r h2) | split; [exact h3 | exact h4]]].
        intros cu i h. exact (h1 cu i (hr _ h)).
      - intros (h1 & h2 & h3). split; [| split; [| exact h3]].
        + intros cu i h. exact (h1 cu i (hr _ h)).
        + intros cu i h. exact (h2 cu i (hr _ h)).
    Qed.
  End Group.

  (* Two ways to split a list at the same position are the same *)
  Lemma app_inj_pre [A] (p1 p2 q1 q2 : list A) :
    length p1 = length p2 -> p1 ++ q1 = p2 ++ q2 -> p1 = p2 /\ q1 = q2.
  Proof.
    revert p2. induction p1 as [| a p1 ih]; intros [| b p2] hl he; try discriminate hl; [auto |].
    injection hl as hl. injection he as -> he. destruct (ih p2 hl he) as [-> ->]. auto.
  Qed.

  (* ---------------------------------------------------------------- *)
  (* What a step leaves the same                                       *)
  (* ---------------------------------------------------------------- *)

  (* A thread that did not step is the same after the step, and so is its
     view *)
  Lemma not_stepped l s s' n :
    ThreadInvariant owns s -> StepLabelled l s s' -> l <> StepOfThread n ->
    nth_error s'.(threads) n = nth_error s.(threads) n /\
      forall t, nth_error s.(threads) n = Some t -> viewThread s'.(mem) t = viewThread s.(mem) t.
  Proof.
    intros hinv hstep hne.
    assert (hrun : Run [l] s s') by exact (RunStep _ _ _ _ _ hstep (RunDone _)).
    pose proof (Forall2_length (proj2 (proj2 hinv))) as hlen.
    destruct (nth_error owns n) as [o |] eqn:hno.
    - destruct (thread_isolation owns layoutOk execValid sysValid deviceValid n o [l] s s' hinv hno) as (t & h1 & h2 & _ & h3);
        [intros [h | []]; exact (hne h) | exact hrun |].
      split; [rewrite h1; exact h2 |]. intros t' ht. rewrite h1 in ht. injection ht as <-. exact h3.
    - apply nth_error_None in hno.
      assert (h1 : nth_error s.(threads) n = None) by (apply nth_error_None; lia).
      assert (h2 : nth_error s'.(threads) n = None)
        by (apply nth_error_None; rewrite (run_length _ _ _ hrun); lia).
      split; [congruence |]. intros t ht. rewrite h1 in ht. discriminate.
  Qed.

  (* No step changes where a thread's trusted stack is *)
  Lemma step_trusted_stacks l s s' :
    ThreadInvariant owns s -> StepLabelled l s s' ->
    forall n t', nth_error s'.(threads) n = Some t' ->
      exists t, nth_error s.(threads) n = Some t /\ trustedStackRegion t' = trustedStackRegion t.
  Proof.
    intros hinv hstep n t' hn'.
    assert (hother : l <> StepOfThread n ->
              exists t, nth_error s.(threads) n = Some t /\ trustedStackRegion t' = trustedStackRegion t).
    { intros hne. exists t'. rewrite <- (proj1 (not_stepped l s s' n hinv hstep hne)). auto. }
    destruct l as [k | d e |]; [| apply hother; intros h; discriminate h | apply hother; intros h; discriminate h].
    destruct (Nat.eq_dec k n) as [-> | hk]; [| apply hother; congruence].
    destruct hstep as (pre & t & t1 & post & hl & hs & hst & hs').
    rewrite hs', <- hl, nth_error_here in hn'. injection hn' as <-.
    assert (hn : nth_error s.(threads) n = Some t) by (rewrite hs, <- hl; apply nth_error_here).
    destruct (nth_ok owns s n t hinv hn) as (_ & o & _ & _ & _ & _ & hok).
    exists t. split; [exact hn |]. unfold trustedStackRegion.
    rewrite (step_tsreg owns execValid sysValid o _ _ _ _ _ _ hok hst). reflexivity.
  Qed.

  (* ---------------------------------------------------------------- *)
  (* The isolate                                                       *)
  (* ---------------------------------------------------------------- *)

  (* The isolate: the threads and devices whose steps are in I, as in
     GroupEverReach.v *)
  Variable I : Label -> bool.

  (* Everything else: the other threads, the other devices, and spill
     memory *)
  Definition Outside (l : Label) : bool := negb (I l).

  Lemma Outside_true l : Outside l = true <-> I l = false.
  Proof. apply negb_true_iff. Qed.

  (* No cell has both an address in r and an address in r' *)
  Definition CellsApart (r r' : Addr -> bool) : Prop :=
    forall ca a a', In a (capAddrBytes ca) -> In a' (capAddrBytes ca) ->
                    r a = true -> r' a' = true -> False.

  (* What it is. In the state s, the threads and devices in I are an
     isolate, and rb and rt contain what it may ever depend on:
     1. steps of spill memory are not in the isolate;
     2. rb (the bytes) and rt (the tags) contain what the isolate may ever
        depend on in its own steps, starting in s (DependsOnEverGroup in
        GroupEverReach.v);
     3. nothing outside the isolate can ever write there: there is a set w
        that contains what everything outside may ever write
        (ContainsGroupWritable in EverWrites.v), and it has no address in
        rb and no cell in common with rt;
     4. the isolate never stores a cap where anything outside can load it:
        there is a set st that contains where the isolate may ever store a
        cap, and a set ld that contains where everything outside may ever
        load a cap from, and they have no cell in common.

     What it is for. By 3, a step from outside changes nothing that the
     isolate depends on. By 4, a step of the isolate gives nothing outside
     it a new cap, so 3 still holds afterwards.

     It is about s only, but it holds after any step (Isolate_step).

     What it allows:
     - The isolate and the others may both read memory that neither can
       ever write, such as code, or that only the isolate can write.
     - The isolate may store data where others can load it. That does not
       change what the isolate does, but the others see it. A group that is
       not to see it must be an isolate too.
     - A device whose memory the isolate and the others both load from,
       such as a timer, may be taken as part of the isolate. Then nothing
       outside may ever write its memory, by 3. A device may store caps in
       its own memory, so nothing outside may ever load a cap from it, by
       4: the others' caps to it have no LoadCap permission.
     - A thread that writes data which the isolate and the others both
       load may be taken as part of the isolate too. Then nothing outside
       may ever write the data, by 3. For 4, either the others' caps to
       the data have no LoadCap permission, or the isolate's own caps to
       it have no StoreCap permission. *)
  Definition Isolate (rb rt : Addr -> bool) (s : State) : Prop :=
    I StepOfSpillMem = false /\
    DependsOnEverGroup I rb rt s /\
    (exists w, ContainsGroupWritable Outside w s /\
       (forall a, w a = true -> rb a = true -> False) /\ CellsApart w rt) /\
    (exists st ld, ContainsCapStores I st s /\ ContainsCapLoads Outside ld s /\ CellsApart st ld).

  (* The states sA and sB are the same as far as the isolate can tell,
     except perhaps for globalRegs:
     - their memories agree on the bytes at rb and the tags at rt;
     - every thread in the isolate is the same in both (its registers and
       its program counter). *)
  Definition SameForIsolate (rb rt : Addr -> bool) (sA sB : State) : Prop :=
    SameBytesTags rb rt sA.(mem) sB.(mem) /\
      forall n, I (StepOfThread n) = true -> nth_error sB.(threads) n = nth_error sA.(threads) n.

  Lemma SameForIsolate_refl rb rt s : SameForIsolate rb rt s s.
  Proof. split; [split |]; reflexivity. Qed.

  Lemma SameForIsolate_sym rb rt s1 s2 : SameForIsolate rb rt s1 s2 -> SameForIsolate rb rt s2 s1.
  Proof.
    intros [[h1 h2] h3]. split; [split |].
    - intros a ha. symmetry. exact (h1 a ha).
    - intros ca ha. symmetry. exact (h2 ca ha).
    - intros n hn. symmetry. exact (h3 n hn).
  Qed.

  Lemma SameForIsolate_trans rb rt s1 s2 s3 :
    SameForIsolate rb rt s1 s2 -> SameForIsolate rb rt s2 s3 -> SameForIsolate rb rt s1 s3.
  Proof.
    intros [[h1 h2] h3] [[k1 k2] k3]. split; [split |].
    - intros a ha. rewrite (h1 a ha). exact (k1 a ha).
    - intros ca ha. rewrite (h2 ca ha). exact (k2 ca ha).
    - intros n hn. rewrite (k3 n hn). exact (h3 n hn).
  Qed.

  (* A step from outside changes nothing that the isolate depends on *)
  Lemma outside_step_same rb rt l s s' :
    ThreadInvariant owns s -> Isolate rb rt s -> I l = false -> StepLabelled l s s' ->
    SameForIsolate rb rt s s'.
  Proof.
    intros hinv (_ & _ & (w & hw & hb & ht) & _) hl hstep.
    destruct (ContainsGroupWritable_step owns layoutOk execValid sysValid deviceValid Outside w l s s' hinv (proj2 (Outside_true l) hl) hstep hw)
      as [[so1 so2] _].
    split; [split |].
    - intros a ha. apply so1. destruct (w a) eqn:e; [destruct (hb a e ha) | reflexivity].
    - intros ca (b & hin & hrt). apply so2. intros a ha.
      destruct (w a) eqn:e; [destruct (ht ca a b ha hin e hrt) | reflexivity].
    - intros n hn. apply (not_stepped l s s' n hinv hstep). congruence.
  Qed.

  (* What it is. Take a state s that satisfies ThreadInvariant and in
     which I is an isolate, and any step from s to s'. Then I is an
     isolate in s' too, with the same rb and rt.

     What it is for. It is the induction step of
     isolate_noninterference. *)
  Theorem Isolate_step rb rt l s s' :
    ThreadInvariant owns s -> StepLabelled l s s' ->
    Isolate rb rt s -> Isolate rb rt s'.
  Proof.
    intros hinv hstep hisl. pose proof hisl as (hcs & hdep & (w & hw & hb & ht) & (st & ld & hst & hld & hap)).
    pose proof (step_trusted_stacks l s s' hinv hstep) as hts.
    (* the group that did not take the step reaches no more than before *)
    assert (hkeep : (forall c, GroupEverReachable I s' c -> GroupEverReachable I s c) /\
                    (forall c, GroupEverReachable Outside s' c -> GroupEverReachable Outside s c)).
    { destruct (I l) eqn:hl.
      - split; [exact (GroupEverReachable_step owns layoutOk execValid sysValid deviceValid I l s s' hinv hl hstep) |].
        apply (reach_kept Outside ld s s' hld).
        + intros n t hn hnth.
          destruct (not_stepped l s s' n hinv hstep) as [h1 h2]; [intros ->; apply Outside_true in hn; congruence |].
          rewrite h1 in hnth. split; [exact hnth | exact (h2 t hnth)].
        + intros ca a c ha hr. apply (step_cap_cells I st l s s' ca c hinv hl hstep hst).
          intros b hb'. destruct (st b) eqn:e; [destruct (hap ca b a hb' ha e hr) | reflexivity].
      - split; [| exact (GroupEverReachable_step owns layoutOk execValid sysValid deviceValid Outside l s s' hinv (proj2 (Outside_true l) hl) hstep)].
        pose proof hdep as (_ & d2 & d3 & _ & _ & d6).
        apply (reach_kept I rt s s').
        + split; [exact d2 |]. split; [intros cu i h; exact (proj2 (d3 cu i h)) | intros d h; exact (proj2 (d6 d h))].
        + intros n t hn hnth.
          destruct (not_stepped l s s' n hinv hstep) as [h1 h2]; [congruence |].
          rewrite h1 in hnth. split; [exact hnth | exact (h2 t hnth)].
        + intros ca a c ha hr hrd.
          destruct (ContainsGroupWritable_step owns layoutOk execValid sysValid deviceValid Outside w l s s' hinv (proj2 (Outside_true l) hl) hstep hw)
            as [[so1 so2] _].
          assert (hno : forall b, In b (capAddrBytes ca) -> w b = false).
          { intros b hb'. destruct (w b) eqn:e; [destruct (ht ca b a hb' ha e hr) | reflexivity]. }
          rewrite (readCap_same s.(mem) s'.(mem) ca); [exact hrd |].
          split; [exact (so2 ca hno) | intros b hb'; exact (so1 b (hno b hb'))]. }
    destruct hkeep as [hkI hkO].
    destruct (sets_kept I s s' hkI hts) as (_ & kst & _).
    destruct (sets_kept Outside s s' hkO hts) as (kw & _ & kld).
    split; [exact hcs |]. split; [| split].
    - destruct (I l) eqn:hl.
      + exact (DependsOnEverGroup_step owns layoutOk execValid sysValid deviceValid I rb rt l s s' hinv hl hstep hdep).
      + destruct hdep as (d1 & d2 & d3 & d4 & d5 & d6).
        split; [intros cu i h; exact (d1 cu i (hkI _ h)) |].
        split; [intros cu i h; exact (d2 cu i (hkI _ h)) |].
        split; [intros cu i h; exact (d3 cu i (hkI _ h)) |].
        split; [| split; [intros cu i h; exact (d5 cu i (EverReachable_Exec _ _ _ _ hkI _ h)) | exact d6]].
        intros n t hn hnth.
        destruct (not_stepped l s s' n hinv hstep) as [h1 h2]; [congruence |].
        rewrite h1 in hnth. rewrite (h2 t hnth). exact (d4 n t hn hnth).
    - exists w. split; [exact (kw w hw) | split; [exact hb | exact ht]].
    - exists st, ld. split; [exact (kst st hst) | split; [exact (kld ld hld) | exact hap]].
  Qed.

  (* ---------------------------------------------------------------- *)
  (* Interleaved runs                                                  *)
  (* ---------------------------------------------------------------- *)

  (* A step of the isolate in a run: what it was (stepLabel), the
     globalRegs it started with (globalsBefore), and those it left
     (globalsAfter) *)
  Record IsolateStep := {
      stepLabel : Label;
      globalsBefore : Bytes;
      globalsAfter : Bytes
    }.

  (* What it is. IsolateRun steps s s': a run from s to s' in which the
     isolate and everything else step in any order. The list steps has the
     steps of the isolate, in order. It says nothing of the others' steps.

     What it is for. It is Run (ThreadConfidentiality.v), but its list has
     only the isolate's steps, with the globalRegs before and after each.
     Every Run is one of these (Run_IsolateRun). *)
  Inductive IsolateRun : list IsolateStep -> State -> State -> Prop :=
  | IRDone s : IsolateRun [] s s
  | IRIsolate l steps s s1 s' :
      I l = true -> StepLabelled l s s1 -> IsolateRun steps s1 s' ->
      IsolateRun ({| stepLabel := l; globalsBefore := s.(globalRegs); globalsAfter := s1.(globalRegs) |} :: steps) s s'
  | IROutside l steps s s1 s' :
      I l = false -> StepLabelled l s s1 -> IsolateRun steps s1 s' -> IsolateRun steps s s'.

  Lemma Run_IsolateRun ls s s' :
    Run ls s s' -> exists steps, IsolateRun steps s s'.
  Proof.
    intros h. induction h as [s | l ls s s1 s' hstep _ (steps & ih)].
    - exists []. apply IRDone.
    - destruct (I l) eqn:hl; eexists; [exact (IRIsolate _ _ _ _ _ hl hstep ih) | exact (IROutside _ _ _ _ _ hl hstep ih)].
  Qed.

  (* A step of a thread or a device has one result *)
  Lemma StepLabelled_functional l s s1 s2 :
    l <> StepOfSpillMem -> StepLabelled l s s1 -> StepLabelled l s s2 -> s1 = s2.
  Proof.
    destruct s1 as [m1 g1 ts1], s2 as [m2 g2 ts2]. intros hne h1 h2. destruct l as [n | d e |].
    - destruct h1 as (pre1 & t1 & t1' & post1 & l1 & e1 & st1 & e1').
      destruct h2 as (pre2 & t2 & t2' & post2 & l2 & e2 & st2 & e2'). cbn in *.
      assert (hsplit : pre1 = pre2 /\ t1 :: post1 = t2 :: post2).
      { apply app_inj_pre; [congruence | rewrite <- e1; exact e2]. }
      destruct hsplit as [-> hsplit]. injection hsplit as -> ->.
      assert (hst : g1 = g2 /\ m1 = m2 /\ t1' = t2').
      { inversion st1; subst; inversion st2; subst;
          match goal with a : exec _ _ _ = _, b : exec _ _ _ = _ |- _ => rewrite a in b end;
          try discriminate.
        - match goal with b : _ = _ |- _ => injection b; intros; subst; auto end.
        - match goal with b : (_, _, _, _) = _ |- _ => injection b; intros; subst end.
          match goal with a : sys _ _ _ _ = _, b : sys _ _ _ _ = _ |- _ => rewrite a in b; injection b; intros; subst; auto end. }
      destruct hst as (-> & -> & ->). rewrite e1', e2'. reflexivity.
    - destruct h1 as [e1 d1], h2 as [e2 d2]. cbn in *. rewrite d1 in d2. injection d2 as -> ->. congruence.
    - destruct (hne eq_refl).
  Qed.

  (* From a state sB, a run goes through steps from outside until the
     isolate's next step, or until the end. Those change nothing that the
     isolate depends on. *)
  Lemma IsolateRun_next rb rt steps sB sB' :
    IsolateRun steps sB sB' -> ThreadInvariant owns sB -> Isolate rb rt sB ->
    exists s1, SameForIsolate rb rt sB s1 /\ ThreadInvariant owns s1 /\ Isolate rb rt s1 /\
      match steps with
      | [] => s1 = sB'
      | x :: rest => I x.(stepLabel) = true /\ x.(globalsBefore) = s1.(globalRegs) /\
          exists s2, StepLabelled x.(stepLabel) s1 s2 /\ x.(globalsAfter) = s2.(globalRegs) /\ IsolateRun rest s2 sB'
      end.
  Proof.
    induction 1 as [s | l steps s s1 s' hl hstep hrun _ | l steps s s1 s' hl hstep hrun ih]; intros hinv hisl.
    - exists s. split; [apply SameForIsolate_refl | auto].
    - exists s. split; [apply SameForIsolate_refl |]. split; [exact hinv |]. split; [exact hisl |].
      split; [exact hl |]. split; [reflexivity |]. exists s1. auto.
    - destruct ih as (s2 & h1 & h2).
      + exact (thread_invariant_preserved owns layoutOk execValid sysValid deviceValid _ _ hinv (StepLabelled_Step _ _ _ hstep)).
      + exact (Isolate_step rb rt l s s1 hinv hstep hisl).
      + exists s2. split; [| exact h2].
        exact (SameForIsolate_trans _ _ _ _ _ (outside_step_same rb rt l s s1 hinv hisl hl hstep) h1).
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
  Theorem isolate_noninterference rb rt stepsA stepsB sA sB sA' sB' :
    ThreadInvariant owns sA -> Isolate rb rt sA ->
    ThreadInvariant owns sB -> Isolate rb rt sB ->
    SameForIsolate rb rt sA sB ->
    IsolateRun stepsA sA sA' -> IsolateRun stepsB sB sB' ->
    map (fun x => (x.(stepLabel), x.(globalsBefore))) stepsA =
      map (fun x => (x.(stepLabel), x.(globalsBefore))) stepsB ->
    stepsA = stepsB /\ SameForIsolate rb rt sA' sB'.
  Proof.
    revert stepsB sA sB. induction stepsA as [| x stepsA ih]; intros [| y stepsB] sA sB hiA hA hiB hB hsame hrA hrB he;
      try discriminate he;
      destruct (IsolateRun_next rb rt _ _ _ hrA hiA hA) as (a1 & sa & hiA1 & hA1 & hnA);
      destruct (IsolateRun_next rb rt _ _ _ hrB hiB hB) as (b1 & sb & hiB1 & hB1 & hnB);
      pose proof (SameForIsolate_trans _ _ _ _ _ (SameForIsolate_trans _ _ _ _ _ (SameForIsolate_sym _ _ _ _ sa) hsame) sb) as hs1.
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
      + exact (Isolate_step rb rt l a1 a2 hiA1 hstA hA1).
      + exact (thread_invariant_preserved owns layoutOk execValid sysValid deviceValid _ _ hiB1 (StepLabelled_Step _ _ _ hstB)).
      + exact (Isolate_step rb rt l b1 b2 hiB1 hstB hB1).
      + split; assumption.
      + split; [| exact hs2]. subst. rewrite hg2. reflexivity.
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
     group_isolation (EverWrites.v) say that a thread or a group that does
     not step stays the same, whatever the others do. An isolate does step,
     so it changes. But it changes in the same way, whatever the others
     do. *)
  Theorem isolate_isolation rb rt stepsA stepsB s sA sB :
    ThreadInvariant owns s -> Isolate rb rt s ->
    IsolateRun stepsA s sA -> IsolateRun stepsB s sB ->
    map (fun x => (x.(stepLabel), x.(globalsBefore))) stepsA =
      map (fun x => (x.(stepLabel), x.(globalsBefore))) stepsB ->
    stepsA = stepsB /\ SameForIsolate rb rt sA sB.
  Proof.
    intros hinv hisl hA hB. apply (isolate_noninterference rb rt stepsA stepsB s s); try assumption. apply SameForIsolate_refl.
  Qed.
End Isolate.
