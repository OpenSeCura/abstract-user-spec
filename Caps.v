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

From Stdlib Require Import List Bool.
Set Primitive Projections.

Abbreviation EqDecider f := (forall x y, BoolSpec (x = y) (x <> y) (f x y)).

(* Basic permissions. Sealing and unsealing are not permissions: they are
   the (non-empty) sets of keys a cap holds. *)
Module Perm.
  Inductive t :=
  | Exec
  | System
  | Load       (* load bytes *)
  | Store      (* store bytes *)
  | LoadCap    (* useful only with Load: to read a cap (i.e., the tag) *)
  | StoreCap.  (* useful only with Store: to write a cap (i.e., the tag) *)
  Scheme Equality for t.
End Perm.

(* A cap X can be stored through a cap Y only if some label is both in
   X's canBeStored and in Y's canStore. *)
Module Label.
  Inductive t :=
  | Local
  | Global.
  Scheme Equality for t.
End Label.

(* Sentries seal executable caps. They are created by the system or by
   the hardware (a jump-and-link seals its return address with RetSentry),
   and are unsealed only by jumping to them. *)
Inductive Sentry :=
| CallSentry
| RetSentry.

(* The part of a cap that load attenuation masks. *)
Record Rights := {
    perms : Perm.t -> bool;
    canStore : Label.t -> bool;    (* labels of caps that can be stored through this cap *)
    canBeStored : Label.t -> bool  (* labels this cap can be stored under *)
  }.

Definition SubsetB [A] (f g : A -> bool) := forall x, f x = true -> g x = true.
Definition meetB [A] (f g : A -> bool) : A -> bool := fun x => f x && g x.
Definition meetB_masked [A] (mut f g : A -> bool) : A -> bool :=
  fun x => (if mut x then f x else true) && g x.

Record Rights_le (r1 r2 : Rights) : Prop := {
    permsLe : SubsetB r1.(perms) r2.(perms);
    canStoreLe : SubsetB r1.(canStore) r2.(canStore);
    canBeStoredLe : SubsetB r1.(canBeStored) r2.(canBeStored)
  }.

Definition Rights_sealed_le (mut r1 r2 : Rights) : Prop :=
  Rights_le r1 r2 /\
  (forall p, mut.(perms) p = false -> r2.(perms) p = true -> r1.(perms) p = true) /\
  (forall l, mut.(canStore) l = false -> r2.(canStore) l = true -> r1.(canStore) l = true) /\
  (forall l, mut.(canBeStored) l = false -> r2.(canBeStored) l = true -> r1.(canBeStored) l = true).

Definition Rights_meet (r1 r2 : Rights) : Rights :=
  {| perms := meetB r1.(perms) r2.(perms);
     canStore := meetB r1.(canStore) r2.(canStore);
     canBeStored := meetB r1.(canBeStored) r2.(canBeStored) |}.

Definition Rights_meet_masked (mut k r : Rights) : Rights :=
  {| perms := meetB_masked mut.(perms) k.(perms) r.(perms);
     canStore := meetB_masked mut.(canStore) k.(canStore) r.(canStore);
     canBeStored := meetB_masked mut.(canBeStored) k.(canBeStored) r.(canBeStored) |}.

Class MachineParams := {
    CAPSIZE_BYTES : nat;

    Byte : Type;

    (* Keys that seal data caps *)
    DataKey : Type;

    (* A byte address *)
    Addr : Type;
    Addr_eqb : Addr -> Addr -> bool;
    Addr_eq_dec : EqDecider Addr_eqb;

    (* The address of a cap-sized, cap-aligned memory region;
       tags are per CapAddr *)
    CapAddr : Type;
    CapAddr_eqb : CapAddr -> CapAddr -> bool;
    CapAddr_eq_dec : EqDecider CapAddr_eqb;

    (* The cap-aligned memory region a byte lies in *)
    toCapAddr : Addr -> CapAddr;
    (* The byte addresses of that region, in the order in which decode
       (CapDecode below) expects their bytes *)
    capAddrBytes : CapAddr -> list Addr;
    capAddrBytes_spec : forall a ca, In a (capAddrBytes ca) <-> toCapAddr a = ca;
    capAddrBytes_len : forall ca, length (capAddrBytes ca) = CAPSIZE_BYTES;

    (* Which bits of a sealed cap's rights and keep may shrink (via
       Restrict or load attenuation) without unsealing it *)
    sealedMutableRights : Rights;
    sealedMutableKeep : Rights
  }.

Section Machine.
  Context {machineParams : MachineParams}.

  (* What a sealed cap is sealed with *)
  Definition Key := (Sentry + DataKey)%type.

  (* What a cap can seal with. There is no way to seal with RetSentry:
     only a jump-and-link makes a return sentry. *)
  Inductive SealKey :=
  | SealCall
  | SealData (k : DataKey).

  Definition keyOf (k : SealKey) : Key :=
    match k with
    | SealCall => inl CallSentry
    | SealData k => inr k
    end.

  (* The authority of a cap: every field can only shrink. *)
  Record CapInfo := {
      rights : Rights;
      keep : Rights;         (* caps loaded through this cap have their
                                rights and keep masked by this *)
      sealK : SealKey -> bool;   (* keys this cap can seal with *)
      unsealK : DataKey -> bool; (* keys this cap can unseal; a sentry is
                                    unsealed only by jumping to it *)
      addrs : Addr -> bool   (* bounds *)
    }.

  (* The cursor carries no authority and may be outside addrs.
     Only an Unsealed cap confers authority: matching on Unsealed is the
     only way to get at a CapInfo to use it.
     A Sealed cap's seal, cursor, bounds, and keys are immutable; only
     the rights/keep bits allowed by sealedMutableRights/sealedMutableKeep
     may shrink (via Restrict or load attenuation). *)
  Inductive Cap :=
  | Unsealed (cursor : Addr) (info : CapInfo)
  | Sealed (k : Key) (cursor : Addr) (info : CapInfo).

  (* ---------------------------------------------------------------- *)
  (* Order: a cap's authority can only go down                         *)
  (* ---------------------------------------------------------------- *)

  Record CapInfo_le (i1 i2 : CapInfo) : Prop := {
      rightsLe : Rights_le i1.(rights) i2.(rights);
      keepLe : Rights_le i1.(keep) i2.(keep);
      sealKLe : SubsetB i1.(sealK) i2.(sealK);
      unsealKLe : SubsetB i1.(unsealK) i2.(unsealK);
      addrsLe : SubsetB i1.(addrs) i2.(addrs)
    }.

  (* Extensional equality of the sets in info *)
  Definition CapInfo_equiv (i1 i2 : CapInfo) : Prop :=
    CapInfo_le i1 i2 /\ CapInfo_le i2 i1.

  (* Order for sealed caps: sealK, unsealK, addrs, and all non-mutable
     rights/keep bits are unchanged; mutable rights/keep bits may shrink. *)
  Record CapInfo_sealed_le (i1 i2 : CapInfo) : Prop := {
      sealedRightsLe : Rights_sealed_le sealedMutableRights i1.(rights) i2.(rights);
      sealedKeepLe : Rights_sealed_le sealedMutableKeep i1.(keep) i2.(keep);
      sealedSealKEq : SubsetB i1.(sealK) i2.(sealK) /\ SubsetB i2.(sealK) i1.(sealK);
      sealedUnsealKEq : SubsetB i1.(unsealK) i2.(unsealK) /\ SubsetB i2.(unsealK) i1.(unsealK);
      sealedAddrsEq : SubsetB i1.(addrs) i2.(addrs) /\ SubsetB i2.(addrs) i1.(addrs)
    }.

  (* ---------------------------------------------------------------- *)
  (* Helpers                                                           *)
  (* ---------------------------------------------------------------- *)

  Definition hasPerm (i : CapInfo) (p : Perm.t) : Prop := i.(rights).(perms) p = true.

  Definition coversCapAddr (i : CapInfo) (ca : CapAddr) : Prop :=
    forall a, In a (capAddrBytes ca) -> i.(addrs) a = true.

  (* Load attenuation: mask rights and keep (so the masking is deep) *)
  Definition attenuate (k : Rights) (i : CapInfo) : CapInfo :=
    {| rights := Rights_meet k i.(rights);
       keep := Rights_meet k i.(keep);
       sealK := i.(sealK);
       unsealK := i.(unsealK);
       addrs := i.(addrs) |}.

  (* Load attenuation for sealed caps: only mask bits permitted by
     sealedMutableRights / sealedMutableKeep *)
  Definition attenuateSealed (k : Rights) (i : CapInfo) : CapInfo :=
    {| rights := Rights_meet_masked sealedMutableRights k i.(rights);
       keep := Rights_meet_masked sealedMutableKeep k i.(keep);
       sealK := i.(sealK);
       unsealK := i.(unsealK);
       addrs := i.(addrs) |}.

  Definition attenuateCap (auth : CapInfo) (c : Cap) : Cap :=
    match c with
    | Unsealed cu i => Unsealed cu (attenuate auth.(keep) i)
    | Sealed k cu i => Sealed k cu (attenuateSealed auth.(keep) i)
    end.

  (* The labels a cap can be stored under. This is the one property of a
     sealed cap's contents that a rule (the store check) looks at. *)
  Definition capCanBeStored (c : Cap) : Label.t -> bool :=
    match c with
    | Unsealed _ i | Sealed _ _ i => i.(rights).(canBeStored)
    end.
End Machine.

(* The machine state only ever holds bytes and tags. A Cap is a view of
   tagged bytes; there is no encoder. *)
Class CapDecode `{MachineParams} := {
    decode : list Byte -> Cap
  }.

Section Memory.
  Context {machineParams : MachineParams} {capDecode : CapDecode}.

  Definition Bytes := list Byte.

  Record Memory := {
      readByte : Addr -> Byte;
      readTag : CapAddr -> bool
    }.

  Definition readCapBytes (mem : Memory) (ca : CapAddr) : Bytes :=
    map mem.(readByte) (capAddrBytes ca).

  Definition readCap (mem : Memory) (ca : CapAddr) : option Cap :=
    if mem.(readTag) ca then Some (decode (readCapBytes mem ca)) else None.

  Section CurrMemory.
    Variable mem : Memory.

    (* One-step derivations: z is obtained from y (using authority x) *)
    Section CapStep.
      Variable x y z : Cap.

      (* Unsealed: cursor is free, info can only shrink.
         Sealed: cursor and seal are fixed; only mutable rights/keep bits may shrink. *)
      Definition Restrict : Prop :=
        match y with
        | Unsealed _ i => exists cu' i', z = Unsealed cu' i' /\ CapInfo_le i' i
        | Sealed k cu i => exists i', z = Sealed k cu i' /\ CapInfo_sealed_le i' i
        end.

      (* z is y loaded from memory through x *)
      Definition LoadCap : Prop :=
        exists cx a ca, x = Unsealed cx a /\
                       hasPerm a Perm.Load /\ hasPerm a Perm.LoadCap /\
                       coversCapAddr a ca /\
                       readCap mem ca = Some y /\
                       z = attenuateCap a y.

      (* z is y sealed with a key of x. Only executable caps become
         call sentries. *)
      Definition Seal : Prop :=
        exists cx a k cy i, x = Unsealed cx a /\
                              a.(sealK) k = true /\
                              y = Unsealed cy i /\
                              (k = SealCall -> hasPerm i Perm.Exec) /\
                              z = Sealed (keyOf k) cy i.

      (* z is y unsealed with a key of x *)
      Definition Unseal : Prop :=
        exists cx a k cy i, x = Unsealed cx a /\
                              a.(unsealK) k = true /\
                              y = Sealed (inr k) cy i /\
                              z = Unsealed cy i.

      (* z is the return address made by a jump-and-link from code y *)
      Definition Link : Prop :=
        exists cy i cu, y = Unsealed cy i /\
                          hasPerm i Perm.Exec /\
                          z = Sealed (inl RetSentry) cu i.

      (* z is what jumping to the sentry y puts in the program counter *)
      Definition Jump : Prop :=
        exists s cy i, y = Sealed (inl s) cy i /\ z = Unsealed cy i.
    End CapStep.

    Section Reachable.
      (* The caps held directly: the registers and the program counter *)
      Variable origSet : Cap -> Prop.

      (* Data reachability: the caps the running code can get into a
         register *)
      Inductive ReachableCap : Cap -> Prop :=
      | Refl c (inPf : origSet c) : ReachableCap c
      | StepRestrict y (yPf : ReachableCap y) z (yz : Restrict y z) : ReachableCap z
      | StepLoadCap x (xPf : ReachableCap x) y z (xyz : LoadCap x y z) : ReachableCap z
      | StepSeal x (xPf : ReachableCap x) y (yPf : ReachableCap y) z (xyz : Seal x y z)
        : ReachableCap z
      | StepUnseal x (xPf : ReachableCap x) y (yPf : ReachableCap y) z (xyz : Unseal x y z)
        : ReachableCap z
      | StepLink y (yPf : ReachableCap y) z (yz : Link y z) : ReachableCap z.

      (* Executable reachability: the caps that can become the program
         counter. The contents of a sentry are reachable only this way:
         code holding a sentry can run what it seals, but cannot read or
         write through it. *)
      Definition ReachableExec (z : Cap) : Prop :=
        (exists cu i, z = Unsealed cu i /\ hasPerm i Perm.Exec /\ ReachableCap z) \/
          (exists y, ReachableCap y /\ Jump y z).

      (* Address a is accessible with permission p *)
      Definition ReachableAddr (a : Addr) (p : Perm.t) : Prop :=
        exists cu i, ReachableCap (Unsealed cu i) /\
                       hasPerm i p /\ i.(addrs) a = true.

      (* What a step may do to memory *)
      Section UpdMem.
        Variable mem' : Memory.

        (* Denoting an unchanged cap *)
        Definition SameCapAddr (ca : CapAddr) : Prop :=
          mem.(readTag) ca = mem'.(readTag) ca /\
            forall a, In a (capAddrBytes ca) -> mem.(readByte) a = mem'.(readByte) a.

        (* i authorises storing the cap d at ca *)
        Definition StoreCapAuth (i : CapInfo) (ca : CapAddr) (d : Cap) : Prop :=
          hasPerm i Perm.Store /\ hasPerm i Perm.StoreCap /\
            coversCapAddr i ca /\
            exists l, i.(rights).(canStore) l = true /\
                        capCanBeStored d l = true.

        (* A tagged region is either untouched, or holds a reachable cap
           stored through a reachable authority that passes the label
           check. In particular, changing any byte of a cap clears its tag. *)
        Definition ValidMemCapUpdate : Prop :=
          forall ca d, readCap mem' ca = Some d ->
                       SameCapAddr ca \/
                         (ReachableCap d /\
                            exists cu i, ReachableCap (Unsealed cu i) /\
                                           StoreCapAuth i ca d).

        (* A byte changes only through Store *)
        Definition ValidMemDataUpdate : Prop :=
          forall a, mem.(readByte) a = mem'.(readByte) a \/ ReachableAddr a Perm.Store.

        (* A tag is cleared only through Store on some byte of its region *)
        Definition ValidMemTagRemoval : Prop :=
          forall ca, mem.(readTag) ca = true ->
                     mem'.(readTag) ca = true \/
                       exists a, In a (capAddrBytes ca) /\ ReachableAddr a Perm.Store.

        Definition ValidMemUpdate : Prop :=
          ValidMemCapUpdate /\ ValidMemDataUpdate /\ ValidMemTagRemoval.
      End UpdMem.
    End Reachable.
  End CurrMemory.

  (* ---------------------------------------------------------------- *)
  (* Sanity: the definitions are monotone                              *)
  (* ---------------------------------------------------------------- *)

  Lemma SubsetB_refl [A] (f : A -> bool) : SubsetB f f.
  Proof. intros x h; exact h. Qed.

  Lemma meetB_le_r [A] (f g : A -> bool) : SubsetB (meetB f g) g.
  Proof. intros x h; apply andb_true_iff in h; apply h. Qed.

  Lemma meetB_masked_le_r [A] (mut f g : A -> bool) : SubsetB (meetB_masked mut f g) g.
  Proof. intros x h; unfold meetB_masked in h; apply andb_true_iff in h; exact (proj2 h). Qed.

  Lemma Rights_le_refl r : Rights_le r r.
  Proof. constructor; apply SubsetB_refl. Qed.

  Lemma Rights_sealed_le_refl mut r : Rights_sealed_le mut r r.
  Proof. repeat split; try apply Rights_le_refl; auto. Qed.

  Lemma CapInfo_le_refl i : CapInfo_le i i.
  Proof. constructor; try apply Rights_le_refl; apply SubsetB_refl. Qed.

  Lemma CapInfo_sealed_le_le i1 i2 : CapInfo_sealed_le i1 i2 -> CapInfo_le i1 i2.
  Proof.
    intros [hr hk hs hu ha]. constructor;
      [apply hr | apply hk | apply hs | apply hu | apply ha].
  Qed.

  Lemma CapInfo_sealed_le_refl i : CapInfo_sealed_le i i.
  Proof.
    constructor; try apply Rights_sealed_le_refl; split; apply SubsetB_refl.
  Qed.

  Lemma Rights_meet_le_r k r : Rights_le (Rights_meet k r) r.
  Proof. constructor; apply meetB_le_r. Qed.

  Lemma Rights_meet_masked_sealed_le mut k r :
    Rights_sealed_le mut (Rights_meet_masked mut k r) r.
  Proof.
    unfold Rights_sealed_le. split; [constructor; apply meetB_masked_le_r |].
    repeat split.
    - intros p hm hp. unfold Rights_meet_masked, meetB_masked; cbn [perms].
      rewrite hm. exact hp.
    - intros l hm hl. unfold Rights_meet_masked, meetB_masked; cbn [canStore].
      rewrite hm. exact hl.
    - intros l hm hl. unfold Rights_meet_masked, meetB_masked; cbn [canBeStored].
      rewrite hm. exact hl.
  Qed.

  Lemma attenuate_le k i : CapInfo_le (attenuate k i) i.
  Proof. constructor; try apply Rights_meet_le_r; apply SubsetB_refl. Qed.

  Lemma attenuateSealed_le k i : CapInfo_sealed_le (attenuateSealed k i) i.
  Proof.
    constructor; try apply Rights_meet_masked_sealed_le; split; apply SubsetB_refl.
  Qed.

  (* Loading never yields more than restricting what was stored *)
  Lemma attenuateCap_Restrict a y : Restrict y (attenuateCap a y).
  Proof.
    destruct y as [cu i | k cu i]; cbn.
    - exists cu, (attenuate (keep a) i). split; [reflexivity | apply attenuate_le].
    - exists (attenuateSealed (keep a) i). split; [reflexivity | apply attenuateSealed_le].
  Qed.

  Lemma readCap_same mem mem' ca :
    SameCapAddr mem mem' ca -> readCap mem ca = readCap mem' ca.
  Proof.
    intros [ht hb]. unfold readCap, readCapBytes.
    rewrite ht. rewrite (map_ext_in _ _ _ hb). reflexivity.
  Qed.

  (* Capability monotonicity: a valid memory update does not make any new
     cap reachable from the same set of held caps. *)
  Theorem ReachableCap_mono mem origSet mem' :
    ValidMemCapUpdate mem origSet mem' ->
    forall c, ReachableCap mem' origSet c -> ReachableCap mem origSet c.
  Proof.
    intros hv c h.
    induction h as [c inPf | y _ IHy z yz | x _ IHx y z xyz
                   | x _ IHx y _ IHy z xyz | x _ IHx y _ IHy z xyz
                   | y _ IHy z yz].
    - apply Refl; assumption.
    - eapply StepRestrict; eassumption.
    - destruct xyz as (cx & a & ca & hauth & hl & hlc & hcov & hrd & ->).
      destruct (hv ca y hrd) as [hsame | [hreach _]].
      + apply StepLoadCap with (x := x) (y := y); [exact IHx |].
        exists cx, a, ca. rewrite (readCap_same _ _ _ hsame). auto 10.
      + apply StepRestrict with (y := y); [exact hreach | apply attenuateCap_Restrict].
    - exact (StepSeal _ _ x IHx y IHy z xyz).
    - exact (StepUnseal _ _ x IHx y IHy z xyz).
    - exact (StepLink _ _ y IHy z yz).
  Qed.

  Theorem ReachableExec_mono mem origSet mem' :
    ValidMemCapUpdate mem origSet mem' ->
    forall c, ReachableExec mem' origSet c -> ReachableExec mem origSet c.
  Proof.
    intros hv c [(cu & i & -> & hx & hr) | (y & hr & hj)].
    - left. exists cu, i. repeat split; auto. apply (ReachableCap_mono _ _ _ hv _ hr).
    - right. exists y. split; auto. apply (ReachableCap_mono _ _ _ hv _ hr).
  Qed.
End Memory.
