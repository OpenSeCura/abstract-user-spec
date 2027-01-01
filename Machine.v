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
Import ListNotations.
From AbstractUserSpec Require Import Caps.
Set Primitive Projections.

(* ------------------------------------------------------------------ *)
(* Values                                                               *)
(* ------------------------------------------------------------------ *)

Section Values.
  Context {machineParams : MachineParams} {capDecode : CapDecode}.

  (* What a register holds: cap-sized bytes and a tag *)
  Record Val := {
      valBytes : Bytes;
      valTag : bool
    }.

  (* How a Val is viewed: a cap if tagged, plain bytes otherwise *)
  Definition CapOrBytes := (Cap + Bytes)%type.

  Definition viewVal (v : Val) : CapOrBytes :=
    if v.(valTag) then inl (decode v.(valBytes)) else inr v.(valBytes).
End Values.

(* Why a compartment call did not complete normally *)
Inductive CallError :=
| NotEnoughStack          (* the callee needs more stack than is left *)
| NotEnoughTrustedStack   (* no room for another frame *)
| CompartmentFail.        (* forced return: the callee, or a misbehaving
                             caller, was unwound *)

Class SystemParams `{CapDecode} := {
    Reg : Type;

    (* A thread's system registers other than its trusted-stack register
       (for example MEPCC in CHERIoT). These are per thread, and may hold
       caps. The spec never looks inside. *)
    SysRegs : Type;

    (* stackExtend cu a: a is on the side of the stack pointer cu into
       which the stack extends, i.e. the unused side *)
    stackExtend : Addr -> Addr -> bool;

    zeroByte : Byte;

    (* Seals references to export-table entries; only the system unseals it *)
    exportKey : DataKey;

    (* Keys that only the system can seal or unseal with: no thread has a
       cap that can do either (CapOk condition 5 in ThreadInvariant.v). A
       cap sealed with one is a handle, for example to a trusted stack.
       Threads can hold it, store it and pass it on, but not open it. The
       export key is not one of them: the caps sealed with it are the
       references a thread makes compartment calls with, and what is
       inside them must satisfy CapOk. *)
    systemKey : DataKey -> bool;
    systemKeyNotExport : systemKey exportKey = false;

    (* Maximum number of faults handled in one compartment call *)
    maxFaults : nat;

    (* Maximum number of return values (for RISCV, CHERI, CHERIoT, it is 2) *)
    maxRetVals : nat;

    (* How many registers there are of each kind. These are fixed by the
       machine: no step changes them. *)
    numArgRegs : nat;      (* argument/return registers *)
    numCalleeSaved : nat;  (* registers a function must preserve *)
    numScratch : nat;      (* every other ordinary register *)

    (* A stackful handler is passed three values *)
    numArgRegs_min : 3 <= numArgRegs;

    (* Stack space needed to spill a FaultContext for a stackful handler *)
    contextSize : nat;

    (* The value a caller receives for each kind of failure *)
    errorCode : CallError -> Bytes;

    (* Whether a handler's result, an integer code, asks to install a
       context (as opposed to unwinding) *)
    isInstall : Bytes -> bool;

    (* CanPoint i a: a cap with authority i can have its cursor at a and
       still be a program counter. Used when a fault handler chooses the
       address at which to resume (SysInstall).

       This is not "a is in bounds". With compressed bounds, a cap can
       have its cursor somewhat outside its bounds (representability region)
       and still be a cap: then a program counter with that address is one, 
       and the next instruction fetch faults. An address that is too far
       outside, or one that no instruction can be at (in CHERIoT, an odd one),
       is one that it cannot have. *)
    CanPoint : CapInfo -> Addr -> Prop;

    (* The number some bytes stand for, and the bytes for a number and
       for a yes or no answer. Used by the helper functions. *)
    bytesToNat : Bytes -> nat;
    natToBytes : nat -> Bytes;
    boolToBytes : bool -> Bytes;

    (* The addresses of the system's own code.

       When the system starts a callee or a handler, it gives that code a
       return address: a cap sealed with RetSentry. Jumping to it is how
       the code returns to the system. In an implementation that cap
       points into the system's code.

       The system's code is not modelled here (the system is the atomic
       transitions below), so the spec cannot say exactly what the return
       address seals. It cannot leave it open either: a thread can jump
       to a sentry, and what it seals then becomes the program counter,
       so an unconstrained return address could have an address in
       another thread's stack. This region is the constraint: every
       address in the cap the return address seals is in sysCode.

       A thread never has an unsealed cap with an address in sysCode
       (CapOk condition 6 in ThreadInvariant.v). It may have sentries
       into it: the return address above, and in an implementation the
       sentries it jumps to in order to make a compartment call or to
       use one of the helper functions. When the
       program counter is at an address in sysCode, the thread has
       entered the system, and its next step is a system transition and
       nothing else (see ExecValid). *)
    sysCode : Addr -> bool;

    (* The devices, for example a timer, a UART or a network card *)
    Device : Type;

    (* deviceMem d: the addresses of the registers of the device d
       (memory-mapped I/O).

       Threads, and other devices, read and write them through ordinary
       caps, like any other memory. What is special is that d uses them
       without a cap, and at any time, without any thread executing. That
       is the device step below (StepDevice). Caps may be stored here,
       and d may use the caps it finds here (deviceHeld below).

       A device has no other state. *)
    deviceMem : Device -> Addr -> bool;

    (* The addresses of the register spill areas of all threads together.
       On a real machine, when a thread is taken off the core, its
       registers (ordinary and system) are saved in its spill area, and
       loaded back from there when it runs again. In this spec a thread's
       registers are always in its thread record, so nothing here reads
       or writes spill memory. It is named only so that the spec can say:
       - no thread has a cap with an address in it (ThreadInvariant.v);
       - it is not part of any thread's trusted stack, even if the
         trusted-stack register's cap has addresses in it
         (trustedStackRegion below);
       - it may change in any way when no thread executes
         (StepSpillMem below).
       The spec does not say which part is which thread's, nor what is
       stored there. *)
    spillMem : Addr -> bool;

    (* Memory that never changes (ReadOnly.v), for example code that
       threads and the interrupt handler share. Threads may read and
       execute it, but no thread has a cap with Store to it (CapOk
       condition 4 in ThreadInvariant.v). *)
    readOnlyMem : Addr -> bool
  }.

Section Machine.
  Context `{systemParams : SystemParams}.

  (* ---------------------------------------------------------------- *)
  (* State: only memory and registers                                  *)
  (* ---------------------------------------------------------------- *)

  Record Thread := {
      regs : Reg -> Val;       (* ordinary registers *)
      pc : Val;                (* program counter cap *)
      (* The next two are usable only with the System permission, so
         ordinary code cannot read them *)
      trustedStackCapReg : Val;  (* cap to this thread's trusted stack
                                    (MTDC in CHERIoT) *)
      sysRegs : SysRegs          (* the rest; may hold caps; only system
                                    transitions change sysRegs *)
    }.

  (* Every cap in the system is in memory or in a thread's registers (its
     ordinary registers, its program counter, its trusted-stack register
     or its sysRegs). Only system transitions change sysRegs.

     A system register that is shared by all threads and never changes
     (for example MTCC in CHERIoT, which points to the system's code) is
     not part of the state: no rule reads it. *)
  Record State := {
      mem : Memory;
      (* Shared by all threads; plain bytes (for example the cycle
         counter); any instruction may read and change them *)
      globalRegs : Bytes;
      threads : list Thread
    }.

  (* ---------------------------------------------------------------- *)
  (* Views: what we reason with. Each is read out of the state; where  *)
  (* each quantity lives (a register, the stack, the trusted stack)    *)
  (* is the reader's business.                                         *)
  (* ---------------------------------------------------------------- *)

  (* What is saved across a compartment call and restored on return.
     Used for the running code's own (RegContext.crossCompartmentSaves)
     and for each suspended caller's (Frame.saved). *)
  Record CrossCompartmentSaves := {
      stackPtr : CapOrBytes;
      globalsPtr : CapOrBytes;
      retAddr : CapOrBytes;
      calleeSaved : list CapOrBytes  (* the registers a function must preserve *)
    }.

  (* The compartment-level part (header) of an export table *)
  Record CompartmentHeader := {
      code : Cap;
      globals : Cap;
      handler : option Addr;          (* stackful error handler *)
      stacklessHandler : option Addr  (* stackless error handler *)
    }.

  (* One exported function of a compartment *)
  Record EntryPoint := {
      entryAddr : Addr;   (* where execution starts, within the compartment's code *)
      numArgs : nat;      (* argument values used; the call clears the rest *)
      stackNeeded : nat   (* stack size the function needs, in bytes *)
    }.

  (* One per compartment call in progress *)
  Record Frame := {
      saved : CrossCompartmentSaves; (* the caller's, restored on return *)
      callee : CompartmentHeader;    (* the callee compartment header *)
      faults : nat;                  (* faults handled so far in this call *)
      handling : bool                (* true while a handler runs *)
    }.

  (* A thread's ordinary registers, grouped by what a compartment call
     or return does with each *)
  Record RegContext := {
      (* What belongs to the compartment running now: its stack pointer,
         globals pointer, return address and callee-saved registers. A
         compartment call copies these into a new Frame and gives the
         callee fresh ones; a return puts them back. *)
      crossCompartmentSaves : CrossCompartmentSaves;

      (* The argument registers, which also carry return values. A call
         passes the first numArgs to the callee and clears the rest; a
         return passes the first maxRetVals back and clears the rest.
         The callee must itself clear any of those maxRetVals registers
         it does not use for a return value: the system does not. This
         follows CHERIoT's ABI and is subject to change. *)
      argsRets : list CapOrBytes;

      (* Every other ordinary register: temporaries, cleared on a
         compartment call and on a return *)
      scratch : list CapOrBytes
    }.

  (* A thread, as the rules see it: its program counter, its registers
     and its trusted stack. *)
  Record ThreadView := {
      (* The program counter cap *)
      pcc : CapOrBytes;

      regContext : RegContext;

      (* One frame per compartment call in progress, innermost first.
         Read out of the thread's trusted stack. Call pushes a frame,
         Return pops it *)
      trustedStack : list Frame;

      (* The thread's number, and how many frames its trusted stack can
         hold. Also read out of the trusted stack. They never change. *)
      threadId : Bytes;
      maxFrames : nat
    }.

  (* What a stackful handler is given about the faulting code *)
  Record FaultContext := {
      faultPc : Addr;        (* only the address: the handler gets no cap to it *)
      faultRegs : RegContext
    }.

  (* What an instruction did, when it did not enter the system *)
  Inductive UserOutcome :=
  | Normal
  | LibraryCall
  | LibraryReturn.

  (* What an instruction did, when it entered the system. The system
     transition (sys below) is given this. *)
  Inductive SysOutcome :=
  | CompartmentCall (entryRef : Cap)  (* the exportKey-sealed reference supplied *)
  | CompartmentReturn
  | Fault (cause : Bytes) (value : Bytes)
  (* The helper functions. A thread calls one, and it returns to the
     thread. The last two change the innermost frame. *)
  | GetThreadId                      (* the thread's number *)
  | HasTrustedStackSpace (n : Bytes) (* is there room for n more frames? *)
  | RecoverStack                     (* the stack the current call was given *)
  | ClearHandling                    (* the fault handler has finished *)
  | ResetFaults.                     (* read the fault count and reset it *)

  (* What an instruction did: inl if it did not enter the system, inr
     if it did *)
  Definition Outcome := (UserOutcome + SysOutcome)%type.

  (* The readers, and the instruction semantics. None fixes a layout or
     an instruction set. *)
  Class Layout := {
      viewThread : Memory -> Thread -> ThreadView;

      (* Resolve a reference to an export-table entry *)
      readEntry : Memory -> Cap -> option (CompartmentHeader * EntryPoint);

      (* Read a spilled FaultContext from memory through an unsealed cap,
         given as its cursor and authority, so a sealed cap cannot be
         passed. The cap must point to a stack (and that is enforced by
         the later rules). *)
      readFaultContext : Memory -> Addr -> CapInfo -> option FaultContext;

      (* One instruction: from the global registers, the memory and the
         thread, it gives the new global registers, new memory, new
         thread, and the outcome. It is a function, so an instruction
         has one result.

         Every instruction a thread executes is one of these. The
         system's own code is not modelled as instructions: what it does
         is given by sys below, as one atomic step. *)
      exec : Bytes -> Memory -> Thread ->
             Bytes * Memory * Thread * Outcome;

      (* One system transition: from the global registers, the memory
         and the thread as the instruction left them, and the
         instruction's outcome, it gives the new global registers, new
         memory and new thread. It is a function, so a system transition
         has one result: for example, whether a compartment call
         succeeds, fails or unwinds the caller is decided by what sys is
         given. None means the thread cannot continue.

         The spec does not say what sys is. SysValid below says what
         every sys must satisfy. *)
      sys : Bytes -> Memory -> Thread -> SysOutcome ->
            option (Bytes * Memory * Thread);

      (* What makes a device step, and is not in memory or in the global
         registers: for example a byte or a packet that arrives, time
         passing, or a signal from another device. The spec does not say
         what an event is. *)
      Event : Type;

      (* One step of a device: from the device, the event, the global
         registers and the memory, it gives the new global registers and
         the new memory. It is a function, so a device step has one
         result.

         The spec does not say what device is. DeviceValid below says
         what every device must satisfy. *)
      device : Device -> Event -> Bytes -> Memory -> Bytes * Memory
    }.
  Context {layout : Layout}.

  (* ---------------------------------------------------------------- *)
  (* Helpers                                                           *)
  (* ---------------------------------------------------------------- *)

  Definition zeroVal : CapOrBytes := inr (repeat zeroByte CAPSIZE_BYTES).

  Definition cleared (l : list CapOrBytes) : list CapOrBytes :=
    repeat zeroVal (length l).

  (* Keep the first n, clear the rest *)
  Definition keepFirstZeroRest (n : nat) (l : list CapOrBytes) : list CapOrBytes :=
    firstn n l ++ repeat zeroVal (length l - n).

  (* Set the first few, clear the rest *)
  Definition withPrefix (pre l : list CapOrBytes) : list CapOrBytes :=
    pre ++ repeat zeroVal (length l - length pre).

  Definition savedList (s : CrossCompartmentSaves) : list CapOrBytes :=
    s.(stackPtr) :: s.(globalsPtr) :: s.(retAddr) :: s.(calleeSaved).

  Definition regList (r : RegContext) : list CapOrBytes :=
    savedList r.(crossCompartmentSaves) ++ r.(argsRets) ++ r.(scratch).

  (* The caps in a thread's ordinary registers, without the program
     counter *)
  Definition heldNonPccRegs (v : ThreadView) (c : Cap) : Prop :=
    In (inl c) (regList v.(regContext)).

  (* The caps ordinary code holds directly: its ordinary registers and
     its program counter. The system registers are not included. *)
  Definition heldAllRegs (v : ThreadView) (c : Cap) : Prop :=
    v.(pcc) = inl c \/ heldNonPccRegs v c.

  (* x is a cap the system uses as a stack: it is unsealed, it can store
     Local caps (every address in such a cap is in a stack), and it has
     the permissions to load and store bytes and caps. The system uses
     all four: it spills a fault context, which holds caps, through the
     stack pointer, and reads it back. *)
  Definition StackCap (x : CapOrBytes) (cu : Addr) (i : CapInfo) : Prop :=
    x = inl (Unsealed cu i) /\ i.(rights).(canStore) Label.Local = true /\
      hasPerm i Perm.Load /\ hasPerm i Perm.LoadCap /\
      hasPerm i Perm.Store /\ hasPerm i Perm.StoreCap.

  (* The addresses of i on the extendable side of cu *)
  Definition stackExtendRegion (cu : Addr) (i : CapInfo) : Addr -> bool :=
    fun a => i.(addrs) a && stackExtend cu a.

  Definition region (x : CapOrBytes) : Addr -> bool :=
    match x with
    | inl (Unsealed _ i) => i.(addrs)
    | _ => fun _ => false
    end.

  Definition stackExtendRegionSp (x : CapOrBytes) : Addr -> bool :=
    match x with
    | inl (Unsealed sp i) => stackExtendRegion sp i
    | _ => fun _ => false
    end.

  (* HasRoom r n says the region r contains at least n bytes. *)
  Definition HasRoom (r : Addr -> bool) (n : nat) : Prop :=
    exists l, NoDup l /\ length l = n /\ forall a, In a l -> r a = true.

  (* The stack given to a callee: the caller's stack cap, restricted to
     addresses on the extendable side of the caller's stack pointer *)
  Definition CalleeStack (callerSp sp' : CapOrBytes) : Prop :=
    exists cu i cu' i',
      StackCap callerSp cu i /\
        sp' = inl (Unsealed cu' i') /\
        CapInfo_le i' i /\
        Rights_le i.(rights) i'.(rights) /\ Rights_le i.(keep) i'.(keep) /\
        SubsetB i'.(addrs) (stackExtendRegion cu i) /\
        (* The stack pointer is not before the start of the stack *)
        (forall a, stackExtend cu' a = true -> i'.(addrs) a = false ->
                   forall b, i'.(addrs) b = true -> stackExtend b a = true).

  (* Load attenuation of a value read through i *)
  Definition attVal (i : CapInfo) (x : CapOrBytes) : CapOrBytes :=
    match x with
    | inl c => inl (attenuateCap i c)
    | inr b => inr b
    end.

  Definition attSaved (i : CapInfo) (s : CrossCompartmentSaves) : CrossCompartmentSaves :=
    {| stackPtr := attVal i s.(stackPtr);
       globalsPtr := attVal i s.(globalsPtr);
       retAddr := attVal i s.(retAddr);
       calleeSaved := map (attVal i) s.(calleeSaved) |}.

  Definition attRegs (i : CapInfo) (r : RegContext) : RegContext :=
    {| crossCompartmentSaves := attSaved i r.(crossCompartmentSaves);
       argsRets := map (attVal i) r.(argsRets);
       scratch := map (attVal i) r.(scratch) |}.

  (* v1 holds no more authority than v2: if v2 is a cap, v1 is either
     a restriction of it (Restrict) or plain bytes; if v2 is plain
     bytes, v1 is the same bytes. *)
  Definition ValLe (v1 v2 : CapOrBytes) : Prop :=
    match v2 with
    | inl c2 => match v1 with
                | inl c1 => Restrict c2 c1
                | inr _ => True
                end
    | inr b2 => v1 = inr b2
    end.

  Definition SavedLe (s1 s2 : CrossCompartmentSaves) : Prop :=
    ValLe s1.(stackPtr) s2.(stackPtr) /\
      ValLe s1.(globalsPtr) s2.(globalsPtr) /\
      ValLe s1.(retAddr) s2.(retAddr) /\
      Forall2 ValLe s1.(calleeSaved) s2.(calleeSaved).

  Definition RegsLe (r1 r2 : RegContext) : Prop :=
    SavedLe r1.(crossCompartmentSaves) r2.(crossCompartmentSaves) /\
      Forall2 ValLe r1.(argsRets) r2.(argsRets) /\
      Forall2 ValLe r1.(scratch) r2.(scratch).

  Definition Zeroed (m : Memory) (r : Addr -> bool) : Prop :=
    forall a, r a = true ->
              m.(readByte) a = zeroByte /\ m.(readTag) (toCapAddr a) = false.

  (* What it is. m and m' agree on the bytes at rb and on the tags at
     rt:
     - every byte at an address in rb is the same in both;
     - the tag of every cell that has at least one address in rt is the
       same in both.

     What it is for. Bytes and tags are read with different
     permissions: a byte with Load, a tag with Load and LoadCap. So what
     an instruction may read is two sets of addresses, not one.
     ExecValid and SysValid below use it to say: if two memories agree
     on what may be read, then what is read out of them is the same.
     With rb = rt it is also how "this memory was not changed" is said:
     thread_step_isolation concludes it of every other thread's memory. *)
  Definition SameBytesTags (rb rt : Addr -> bool) (m m' : Memory) : Prop :=
    (forall a, rb a = true -> m.(readByte) a = m'.(readByte) a) /\
      (forall ca, (exists b, In b (capAddrBytes ca) /\ rt b = true) ->
                  m.(readTag) ca = m'.(readTag) ca).

  (* What it is. m and m' are the same everywhere except at the
     addresses r:
     - every byte at an address not in r is the same in both;
     - the tag of every cell that has no address in r is the same in
       both.
     Nothing is said of the bytes at the addresses in r, or of the tag
     of a cell that has at least one address in r.

     What it is for. It is how "only this memory was changed" is said.
     The system transitions use it to say which addresses they may
     change (the thread's trusted stack, and on a call, a return, or an
     entry to an error handler, the part of the thread's stack given to
     the callee or the handler). thread_step_writes
     (ThreadConfidentiality.v) concludes it of a step of a thread. *)
  Definition SameOutside (m m' : Memory) (r : Addr -> bool) : Prop :=
    (forall a, r a = false -> m.(readByte) a = m'.(readByte) a) /\
      (forall ca, (forall a, In a (capAddrBytes ca) -> r a = false) ->
                  m.(readTag) ca = m'.(readTag) ca).

  (* pc' is the code cap c with its cursor at a *)
  Definition EnterAt (c : Cap) (a : Addr) (pc' : CapOrBytes) : Prop :=
    exists cu i i', c = Unsealed cu i /\
                      pc' = inl (Unsealed a i') /\ CapInfo_equiv i' i.

  (* pc' is where the return address ret leads *)
  Definition ResumeAt (ret pc' : CapOrBytes) : Prop :=
    match ret with
    | inl (Sealed (inl RetSentry) cu i) => pc' = inl (Unsealed cu i)
    | _ => pc' = zeroVal
    end.

  (* The return address the system gives the callee or a fault handler *)
  Definition IsRetToken (x : CapOrBytes) : Prop :=
    exists cu i,
      x = inl (Sealed (inl RetSentry) cu i) /\
        (* jumping to it puts the program counter at an address in the
           system's code *)
        sysCode cu = true /\
        (* every address in it is in the system's code *)
        SubsetB i.(addrs) sysCode /\
        (* which, not being a stack, cannot hold Local caps *)
        i.(rights).(canStore) Label.Local = false /\
        (* it does not have the Store permission *)
        ~ hasPerm i Perm.Store /\
        (* it has no system key *)
        (forall k, systemKey k = true -> i.(unsealK) k = false /\ i.(sealK) (SealData k) = false).

  (* The program counter x is at an address in the system's code: x is
     an unsealed cap whose cursor is in sysCode. The thread has then
     entered the system (by jumping to one of the system's sentries, or
     because the system resumed it at a saved return address that was
     the system's own). *)
  Definition pcInSysCode (x : CapOrBytes) : bool :=
    match x with
    | inl (Unsealed cu _) => sysCode cu
    | _ => false
    end.

  (* The caps an instruction may read memory through: when the program
     counter is in sysCode, the instruction does nothing but hand over
     to the system and does not load through the program counter. *)
  Definition heldForExec (v : ThreadView) : Cap -> Prop :=
    if pcInSysCode v.(pcc) then heldNonPccRegs v else heldAllRegs v.

  (* Whether the program counter x is an unsealed cap with the System
     permission (ASR). *)
  Definition pcHasSystem (x : CapOrBytes) : bool :=
    match x with
    | inl (Unsealed _ i) => i.(rights).(perms) Perm.System
    | _ => false
    end.

  (* x can be fetched through: it is an unsealed cap with the Exec
     permission, and its address is one of its own addresses *)
  Definition Fetchable (x : CapOrBytes) : Prop :=
    exists cu i, x = inl (Unsealed cu i) /\
                   hasPerm i Perm.Exec /\ i.(addrs) cu = true.

  Definition pcAddr (x : CapOrBytes) (a : Addr) : Prop :=
    forall cu i, x = inl (Unsealed cu i) -> a = cu.

  (* ---------------------------------------------------------------- *)
  (* System transitions, stated on views.                              *)
  (* trustedStackMem is the thread's trusted stack; (m, v) is before,  *)
  (* (m', v') after.                                                   *)
  (* ---------------------------------------------------------------- *)

  Section SysTransitions.
    Variable trustedStackMem : Addr -> bool.
    Variable m : Memory.
    Variable v : ThreadView.
    Variable m' : Memory.
    Variable v' : ThreadView.

    (* What the registers hold once the system has started code in the
       compartment with header comp, at address a, with arguments args':
       the program counter is comp's code at a, the globals pointer is
       comp's globals, the return address is the system's, the arguments
       are args', and the callee-saved and scratch registers are cleared.
       The stack pointer is not set here: each rule that uses this sets
       it. Used by a compartment call and by both fault handlers. *)
    Definition Enter (comp : CompartmentHeader) (a : Addr) (args' : list CapOrBytes) : Prop :=
      EnterAt comp.(code) a v'.(pcc) /\
        v'.(regContext).(crossCompartmentSaves).(globalsPtr) = inl comp.(globals) /\
        IsRetToken v'.(regContext).(crossCompartmentSaves).(retAddr) /\
        v'.(regContext).(crossCompartmentSaves).(calleeSaved) =
          cleared v.(regContext).(crossCompartmentSaves).(calleeSaved) /\
        v'.(regContext).(argsRets) = args' /\
        v'.(regContext).(scratch) = cleared v.(regContext).(scratch).

    (* --- Compartment call ---------------------------------------- *)

    Definition SysCall (entryRef : Cap) : Prop :=
      exists rcu ri comp e,
        entryRef = Sealed (inr exportKey) rcu ri /\
          readEntry m entryRef = Some (comp, e) /\
          (* chop: the callee gets only the stack on the extendable side
             of the caller's pointer *)
          CalleeStack v.(regContext).(crossCompartmentSaves).(stackPtr)
            v'.(regContext).(crossCompartmentSaves).(stackPtr) /\
          HasRoom (stackExtendRegionSp v'.(regContext).(crossCompartmentSaves).(stackPtr)) e.(stackNeeded) /\
          (* and it is zeroed *)
          Zeroed m' (region v'.(regContext).(crossCompartmentSaves).(stackPtr)) /\
          SameOutside m m'
            (fun a => trustedStackMem a ||
                        stackExtendRegionSp v.(regContext).(crossCompartmentSaves).(stackPtr) a) /\
          Enter comp e.(entryAddr) (keepFirstZeroRest e.(numArgs) v.(regContext).(argsRets)) /\
          v'.(trustedStack) =
            {| saved := v.(regContext).(crossCompartmentSaves);
               callee := comp;
               faults := 0;
               handling := false |}
            :: v.(trustedStack).

    (* SysCallFail is the rule for a compartment call that the system
       refuses. The callee never runs, and the caller carries on with an
       error code as its result. *)
    Definition SysCallFail (e : CallError) : Prop :=
      ResumeAt v.(regContext).(crossCompartmentSaves).(retAddr) v'.(pcc) /\
        v'.(regContext).(crossCompartmentSaves) = v.(regContext).(crossCompartmentSaves) /\
        v'.(regContext).(argsRets) = withPrefix [inr (errorCode e)] v.(regContext).(argsRets) /\
        v'.(regContext).(scratch) = cleared v.(regContext).(scratch) /\
        v'.(trustedStack) = v.(trustedStack) /\
        SameOutside m m' trustedStackMem.

    (* --- Return to the caller ------------------------------------ *)

    (* Pop the frame, zero the stack the callee had, restore the caller.
       forced: the caller gets an error instead of the results. *)
    Definition SysReturn (forced : bool) : Prop :=
      exists f rest,
        v.(trustedStack) = f :: rest /\
          v'.(trustedStack) = rest /\
          v'.(regContext).(crossCompartmentSaves) = f.(saved) /\
          ResumeAt f.(saved).(retAddr) v'.(pcc) /\
          v'.(regContext).(argsRets) = (if forced
                       then withPrefix [inr (errorCode CompartmentFail)] v.(regContext).(argsRets)
                       else keepFirstZeroRest maxRetVals v.(regContext).(argsRets)) /\
          v'.(regContext).(scratch) = cleared v.(regContext).(scratch) /\
          Zeroed m' (stackExtendRegionSp f.(saved).(stackPtr)) /\
          SameOutside m m' (fun a => trustedStackMem a || stackExtendRegionSp f.(saved).(stackPtr) a).

    (* --- Faults -------------------------------------------------- *)

    Definition MayHandle (f : Frame) : Prop :=
      f.(handling) = false /\ f.(faults) < maxFaults.

    (* markHandling f is the frame f updated to record that a fault handler
       has just been started for that call. *)
    Definition markHandling (f : Frame) : Frame :=
      {| saved := f.(saved);
         callee := f.(callee);
         faults := f.(faults);
         handling := true |}.

    (* The system can spill a FaultContext at the faulting stack pointer cu:
       cu is a stack cap, and the three conditions below hold.

       Conditions 2 and 3 together say that cu is within the stack. For a
       stack at addresses 0x1000 to 0x1FFF:

         stack extends as     addresses decrease   addresses increase
         stackExtend x y      y < x                y >= x
         condition 2          cu <= 0x2000         cu >= 0x1000
         condition 3          cu > 0x1000          cu <= 0x1FFF *)
    Definition StackOk : Prop :=
      exists cu i, StackCap v.(regContext).(crossCompartmentSaves).(stackPtr) cu i /\
                     (* 1. cu is cap-aligned: no cell has addresses on both
                        sides of cu *)
                     (forall a b, toCapAddr a = toCapAddr b ->
                                  stackExtend cu a = stackExtend cu b) /\
                     (* 2. cu is not beyond the end where the stack starts.
                        If it were, there would be an address a between cu
                        and the stack: on the extendable side of cu, but not
                        of the stack's addresses b *)
                     (forall a, stackExtend cu a = true -> i.(addrs) a = false ->
                                forall b, i.(addrs) b = true -> stackExtend b a = true) /\
                     (* 3. the stack has room for the context on the
                        extendable side of cu. So cu is not beyond the end
                        the stack extends towards *)
                     HasRoom (stackExtendRegion cu i) contextSize.

    (* Why SysFaultStackful does not require CalleeStack, and why
       SysFaultStackless does.

       The stackful handler does not get a new stack. It keeps running on
       the faulting code's own stack, with the stack pointer moved along
       to make room for the saved registers.

       The stackful rule says this about the handler's stack pointer:

         StackCap v.(...).(stackPtr) cu i /\                (* the faulting stack pointer *)
         v'.(...).(stackPtr) = inl (Unsealed cu' i') /\     (* the handler's *)
         CapInfo_equiv i' i /\                              (* same bounds and rights *)
         stackExtend cu cu' = true /\                       (* cursor moved into unused stack *)
         readFaultContext m' cu' i' = Some ctx              (* the saved registers are there *)

       So the cap is the same one, and only the cursor moves. The bounds
       are not chopped.

       CalleeStack exists to hide stack from code that should not see it,
       and here there is nothing to hide:

       - Compartment call: the callee is a different compartment, so it
         must not reach the caller's used stack. The stack is chopped.
       - Stackful handler: it is the same compartment, inside the same
         call, handling its own fault. It is entitled to its own used
         stack, and needs it, both to read the saved registers and to
         clean up the faulting function's local state.

       The stackless handler uses CalleeStack for a different reason. It
       is also the same compartment, but it runs when the faulting stack
       pointer cannot be used. So the system rebuilds the stack this call
       was given at entry from the caller's saved stack pointer, and
       CalleeStack is the relation that describes that. *)

    (* Spill the registers on the extendable side of the stack pointer
       and run the handler with a pointer to them *)
    Definition SysFaultStackful (cause value : Bytes) : Prop :=
      exists f rest h cu i cu' i' ctx,
        v.(trustedStack) = f :: rest /\ MayHandle f /\
          f.(callee).(handler) = Some h /\
          StackCap v.(regContext).(crossCompartmentSaves).(stackPtr) cu i /\
          v'.(regContext).(crossCompartmentSaves).(stackPtr) = inl (Unsealed cu' i') /\
          CapInfo_equiv i' i /\ stackExtend cu cu' = true /\
          readFaultContext m' cu' i' = Some ctx /\
          pcAddr v.(pcc) ctx.(faultPc) /\
          ctx.(faultRegs) = v.(regContext) /\
          Enter f.(callee) h
            (withPrefix [v'.(regContext).(crossCompartmentSaves).(stackPtr); inr cause; inr value]
               v.(regContext).(argsRets)) /\
          v'.(trustedStack) = markHandling f :: rest /\
          SameOutside m m' (fun a => trustedStackMem a || stackExtendRegion cu i a).

    (* No stackful handler, or the stack pointer is unusable: discard the
       registers and run the stackless handler on this call's stack as of
       entry (recomputed from the caller's stack pointer; not zeroed) *)
    Definition SysFaultStackless (cause value : Bytes) : Prop :=
      exists f rest h,
        v.(trustedStack) = f :: rest /\ MayHandle f /\
          f.(callee).(stacklessHandler) = Some h /\
          (f.(callee).(handler) = None \/ ~ StackOk) /\
          CalleeStack f.(saved).(stackPtr) v'.(regContext).(crossCompartmentSaves).(stackPtr) /\
          Enter f.(callee) h (withPrefix [inr cause; inr value] v.(regContext).(argsRets)) /\
          v'.(trustedStack) = markHandling f :: rest /\
          SameOutside m m' trustedStackMem.

    (* Double fault, too many faults, a jump to something that is not a cap
       (the system may then unwind even if there is a handler), or no
       usable handler *)
    Definition SysFaultUnwind : Prop :=
      exists f rest,
        v.(trustedStack) = f :: rest /\
          (~ MayHandle f \/
             (exists b, v.(pcc) = inr b) \/
             ((f.(callee).(handler) = None \/ ~ StackOk) /\
                f.(callee).(stacklessHandler) = None)) /\
          SysReturn true.

    Definition SysFault (cause value : Bytes) : Prop :=
      SysFaultStackful cause value \/ SysFaultStackless cause value \/ SysFaultUnwind.

    (* --- A handler returns --------------------------------------- *)

    (* A fault handler finishes by returning to the system with a result
       code in its first return register. The code asks for one of two
       things: install a fault context, i.e. resume the faulting code with
       the registers that context holds, or unwind to the caller.

       CanInstall says when the install can be carried out. It is checked
       at the moment the fault handler returns to the system, on the
       registers and memory as they are then. Its arguments describe the
       handler at that moment:
       - cu and i are the cursor and authority of its stack pointer;
       - ctx is the fault context found at that stack pointer.

       The conditions, in order:
       1. The first return register holds an integer, not a cap, and that
          integer is the "install" code.
       2. The stack pointer is a stack cap (StackCap): unsealed, able to
          store Local caps, and with Load/LoadCap/Store/StoreCap
          permissions. So the context is taken from this thread's stack
          (not arbitrary memory) and read through the handler's own stack
          cap, obtaining nothing the handler could not have loaded itself.
       3. A fault context can be read there.

       The context need not be the one the handler was given, nor at the
       same place: the handler may have edited it or built a new one. If
       no cu, i and ctx satisfy these conditions, the install is not
       possible and the call is unwound instead (see SysHandlerReturn). *)
    Definition CanInstall (cu : Addr) (i : CapInfo) (ctx : FaultContext) : Prop :=
      (exists b, hd zeroVal v.(regContext).(argsRets) = inr b /\ isInstall b = true) /\
        StackCap v.(regContext).(crossCompartmentSaves).(stackPtr) cu i /\
        readFaultContext m cu i = Some ctx.

    (* Resume with the context, loaded through the handler's own stack
       cap. Each installed register has no more authority than the
       corresponding register of attRegs i ctx.(faultRegs) (RegsLe:
       implementations with compressed permissions may attenuate
       strictly more than attRegs). The program counter is rebuilt from
       the compartment's code (a cap with authority iCode). The handler
       chooses its address:
       - if a cap for the code can have that address (CanPoint), the
         program counter is that cap. The system may not refuse;
       - if not, the program counter is not a cap, and the thread's next
         step is a fault. *)
    Definition SysInstall (f : Frame) (rest : list Frame) : Prop :=
      exists cu i ctx,
        CanInstall cu i ctx /\
          RegsLe v'.(regContext) (attRegs i ctx.(faultRegs)) /\
          (exists cuCode iCode,
              f.(callee).(code) = Unsealed cuCode iCode /\
                ((CanPoint iCode ctx.(faultPc) /\
                    EnterAt f.(callee).(code) ctx.(faultPc) v'.(pcc)) \/
                 (~ CanPoint iCode ctx.(faultPc) /\
                    exists b, v'.(pcc) = inr b))) /\
          v'.(trustedStack) =
            {| saved := f.(saved); callee := f.(callee);
               faults := S f.(faults); handling := false |} :: rest /\
          SameOutside m m' trustedStackMem.

    Definition SysHandlerReturn (f : Frame) (rest : list Frame) : Prop :=
      SysInstall f rest \/
        ((~ exists cu i ctx, CanInstall cu i ctx) /\ SysReturn true).

    (* A jump to the system's return token. Which return it is depends on
       the handling flag of the innermost frame: if set, a fault handler
       running in the current callee is returning; otherwise the callee's
       function is returning from the compartment call. *)
    Definition SysCompartmentReturn : Prop :=
      exists f rest,
        v.(trustedStack) = f :: rest /\
          if f.(handling) then SysHandlerReturn f rest else SysReturn false.

    (* --- The helper functions ------------------------------------ *)

    (* What the five have in common: the thread carries on at its return
       address, with its stack pointer, globals pointer, return address,
       callee-saved and scratch registers as they were. Memory outside
       its trusted stack is unchanged. *)
    Definition HelperReturn : Prop :=
      ResumeAt v.(regContext).(crossCompartmentSaves).(retAddr) v'.(pcc) /\
        v'.(regContext).(crossCompartmentSaves) = v.(regContext).(crossCompartmentSaves) /\
        v'.(regContext).(scratch) = v.(regContext).(scratch) /\
        SameOutside m m' trustedStackMem.

    (* Each register is unchanged or cleared. The spec does not say
       which, so a caller cannot rely on either. *)
    Definition KeptOrCleared (l l' : list CapOrBytes) : Prop :=
      Forall2 (fun x x' => x' = x \/ x' = zeroVal) l l'.

    (* The first return register holds the answer x. Every other argument
       register is unchanged or cleared. *)
    Definition Answer (x : CapOrBytes) : Prop :=
      exists others,
        v'.(regContext).(argsRets) = x :: others /\
          KeptOrCleared (tl v.(regContext).(argsRets)) others.

    Definition SysGetThreadId : Prop :=
      HelperReturn /\ v'.(trustedStack) = v.(trustedStack) /\
        Answer (inr v.(threadId)).

    Definition SysHasTrustedStackSpace (n : Bytes) : Prop :=
      HelperReturn /\ v'.(trustedStack) = v.(trustedStack) /\
        Answer (inr (boolToBytes
          (Nat.leb (length v.(trustedStack) + bytesToNat n) v.(maxFrames)))).

    (* The answer is the stack the current call was given: the caller's
       stack, cut at the caller's saved stack pointer *)
    Definition SysRecoverStack : Prop :=
      HelperReturn /\ v'.(trustedStack) = v.(trustedStack) /\
        exists f rest sp,
          v.(trustedStack) = f :: rest /\
            CalleeStack f.(saved).(stackPtr) sp /\
            Answer sp.

    (* A fault handler usually finishes by returning to the system, which
       then clears the handling flag (SysInstall). A handler may instead
       jump directly to other code of its compartment, for example to a
       catch block. It uses this just before, to say it has finished.
       Otherwise the return from the compartment call would be taken for
       the handler's (SysCompartmentReturn), and the next fault for a
       fault in the handler (MayHandle). *)
    Definition SysClearHandling : Prop :=
      HelperReturn /\
        KeptOrCleared v.(regContext).(argsRets) v'.(regContext).(argsRets) /\
        exists f rest,
          v.(trustedStack) = f :: rest /\
            v'.(trustedStack) =
              {| saved := f.(saved); callee := f.(callee);
                 faults := f.(faults); handling := false |} :: rest.

    (* The answer is the fault count of the innermost frame, which is then
       reset to 0 *)
    Definition SysResetFaults : Prop :=
      HelperReturn /\
        exists f rest,
          v.(trustedStack) = f :: rest /\
            Answer (inr (natToBytes f.(faults))) /\
            v'.(trustedStack) =
              {| saved := f.(saved); callee := f.(callee);
                 faults := 0; handling := f.(handling) |} :: rest.

    (* Outside the thread's trusted stack, the only caps the system stores
       are ones the thread already held in its registers, and it stores
       them only in cells all of whose addresses are in the thread's
       stack pointer. The program counter is never stored (a fault
       context has only its address).
       So every cell that holds a cap afterwards is one of:
       - unchanged (its bytes and its tag);
       - a cell with an address in the trusted stack;
       - a cell all of whose addresses are in the stack pointer, holding
         a cap that was in one of the thread's registers. *)
    Definition SysStores : Prop :=
      forall ca d, readCap m' ca = Some d ->
                   SameCapAddr m m' ca \/
                     (exists a, In a (capAddrBytes ca) /\ trustedStackMem a = true) \/
                     (heldNonPccRegs v d /\
                        forall a, In a (capAddrBytes ca) ->
                                  region v.(regContext).(crossCompartmentSaves).(stackPtr) a = true).

    (* A system transition: what it stores obeys SysStores, the thread's
       number and the size of its trusted stack do not change, and it is
       the transition for the instruction's outcome *)
    Definition SysStep (o : SysOutcome) : Prop :=
      SysStores /\
      (v'.(threadId) = v.(threadId) /\ v'.(maxFrames) = v.(maxFrames)) /\
      match o with
      | CompartmentCall entryRef =>
          SysCall entryRef \/
            (* Callee is never called; caller gets an error *)
            (exists e, SysCallFail e) \/
            (* Callee is never called; the caller itself is unwound, and
               caller's caller gets the error *)
            SysReturn true
      | CompartmentReturn => SysCompartmentReturn
      | Fault cause value => SysFault cause value
      | GetThreadId => SysGetThreadId
      | HasTrustedStackSpace n => SysHasTrustedStackSpace n
      | RecoverStack => SysRecoverStack
      | ClearHandling => SysClearHandling
      | ResetFaults => SysResetFaults
      end.
  End SysTransitions.

  (* ---------------------------------------------------------------- *)
  (* The machine                                                      *)
  (* ---------------------------------------------------------------- *)

  (* A thread's trusted stack: the addresses in the cap its trusted-stack
     register holds, that are not in spill memory. So an implementation
     may put a thread's spill area inside that cap (as CHERIoT does) or
     elsewhere. In both cases the trusted stack is where the frames are,
     and does not include the spill area. *)
  Definition trustedStackRegion (t : Thread) : Addr -> bool :=
    fun a => region (viewVal t.(trustedStackCapReg)) a && negb (spillMem a).

  (* One step of one thread: an instruction, followed by the system
     transition if the instruction entered the system *)
  Inductive ThreadStep (g : Bytes) (m : Memory) (t : Thread)
    : Bytes -> Memory -> Thread -> Prop :=
  | StepUser g' m' t' o
      (execPf : exec g m t = (g', m', t', inl o))
    : ThreadStep g m t g' m' t'
  | StepSystem g1 m1 t1 o g' m' t'
      (execPf : exec g m t = (g1, m1, t1, inr o))
      (sysPf : sys g1 m1 t1 o = Some (g', m', t'))
    : ThreadStep g m t g' m' t'.

  (* One thread steps. Any thread may step at any time. *)
  Definition StepThread (s s' : State) : Prop :=
    exists pre t t' post,
      s.(threads) = pre ++ t :: post /\
        ThreadStep s.(globalRegs) s.(mem) t s'.(globalRegs) s'.(mem) t' /\
        s'.(threads) = pre ++ t' :: post.

  (* A device steps. No thread executes.
     - The threads are the same.
     - For some device d and some event e, device gives the new
       globalRegs and the new memory.
     DeviceValid below says what a device may change and what it may
     read. It may change globalRegs in any way: for example, a step of
     the timer moves the cycle counter. *)
  Definition StepDevice (s s' : State) : Prop :=
    s'.(threads) = s.(threads) /\
      exists d e, device d e s.(globalRegs) s.(mem) = (s'.(globalRegs), s'.(mem)).

  (* A step of spill memory: spill memory changes, in any way. No thread
     executes. On a real machine it changes when the registers of a
     thread that is taken off the core are saved there. In this spec a
     thread's registers are always in its thread record, so all that is
     left is the change of spill memory. *)
  Definition StepSpillMem (s s' : State) : Prop :=
    s'.(threads) = s.(threads) /\ s'.(globalRegs) = s.(globalRegs) /\
      SameOutside s.(mem) s'.(mem) spillMem.

  (* An external event: a step in which no thread executes. It is a step
     of a device or of spill memory. *)
  Definition StepExternal (s s' : State) : Prop :=
    StepDevice s s' \/ StepSpillMem s s'.

  Definition Step (s s' : State) : Prop :=
    StepThread s s' \/ StepExternal s s'.

  (* ---------------------------------------------------------------- *)
  (* What any reader must satisfy                                     *)
  (* ---------------------------------------------------------------- *)

  (* Each group of registers has the machine's fixed number of entries *)
  Definition RegContextWf (r : RegContext) : Prop :=
    length r.(argsRets) = numArgRegs /\
      length r.(crossCompartmentSaves).(calleeSaved) = numCalleeSaved /\
      length r.(scratch) = numScratch.

  (* A thread's view always has well-formed registers. Since every rule
     states its result as a view, this also holds of what the system
     transitions produce. *)
  Definition ViewValid : Prop :=
    forall m t, RegContextWf (viewThread m t).(regContext).

  (* ---------------------------------------------------------------- *)
  (* What any instruction semantics must satisfy                      *)
  (* ---------------------------------------------------------------- *)

  (* For every instruction (every exec where, if the program counter is
     not in sysCode, it is assumed not to have the System permission;
     system transitions are not instructions, see Layout):
     - the trusted-stack register and sysRegs are unchanged. Only system
       transitions change them;
     - memory changes only as the caps held before allow (ValidMemUpdate);
     - every cap in the new registers is data-reachable (ReachableCap)
       from the caps held before;
     - if the program counter before the instruction can be fetched
       through (Fetchable), the new program counter is exec-reachable
       (ReachableExec) from the caps held before;
     - if the outcome is CompartmentCall r, then r is data-reachable from
       the caps held before;
     - the instruction reads memory only as the caps held before allow
       (heldForExec: when the program counter is in sysCode, only the
       registers and not the program counter):
       - a byte, only at an address in a reachable unsealed cap that
         has the Load permission;
       - code bytes (the fetch), only through the program counter, if
         it can be fetched through (Fetchable). The fetch starts at the
         program counter's address; the spec does not say how long the
         instruction is, so every address in the program counter cap
         is in rb;
       - the tag of a cell, only if the cell has an address in a
         reachable unsealed cap that has the Load and LoadCap
         permissions.
       Take any set of addresses rb that has every address of the first
       two kinds, and any set rt that has every address in every cap of
       the third kind. Take another memory m2 that agrees with m on the
       bytes at rb and the tags at rt (SameBytesTags), and in which the
       thread's view is the same. Then the instruction in m2 gives the
       same new global registers, new thread and outcome, and a new
       memory m2' that agrees with m' on the bytes at rb and the tags
       at rt;
     - if the program counter before the instruction is at an address in
       the system's code (pcInSysCode), the thread has entered the
       system, and the instruction does nothing but hand over to it:
       memory and the thread are unchanged, and the outcome is one that
       enters the system. All that the system does is in the system
       transition that follows in the same step. If the outcome is
       CompartmentCall r, then r is data-reachable from the registers
       alone, not from the program counter.
     - if the program counter before the instruction cannot be fetched
       through (it is not Fetchable: it is sealed, or plain bytes, or
       has no Exec permission, or its address is not one of its own
       addresses), the instruction does nothing but fault: memory and
       the thread are unchanged, and the outcome is a Fault.
     "Held before" means in the registers or the program counter before
     the instruction. So a new register may be derived from the program
     counter. *)
  Definition ExecValid : Prop :=
    forall g m t g' m' t' o,
      (pcInSysCode (viewThread m t).(pcc) = false ->
       pcHasSystem (viewThread m t).(pcc) = false) ->
      exec g m t = (g', m', t', o) ->
      t'.(trustedStackCapReg) = t.(trustedStackCapReg) /\
        t'.(sysRegs) = t.(sysRegs) /\
        ValidMemUpdate m (heldAllRegs (viewThread m t)) m' /\
        (forall c, heldNonPccRegs (viewThread m' t') c ->
                   ReachableCap m (heldAllRegs (viewThread m t)) c) /\
        (Fetchable (viewThread m t).(pcc) ->
         forall c, (viewThread m' t').(pcc) = inl c ->
                   ReachableExec m (heldAllRegs (viewThread m t)) c) /\
        (forall r, o = inr (CompartmentCall r) ->
                   ReachableCap m (heldAllRegs (viewThread m t)) r) /\
        (forall (rb rt : Addr -> bool) m2,
            (forall a, ReachableAddr m (heldForExec (viewThread m t)) a Perm.Load ->
                       rb a = true) ->
            (Fetchable (viewThread m t).(pcc) ->
             SubsetB (region (viewThread m t).(pcc)) rb) ->
            (forall cu i, ReachableCap m (heldForExec (viewThread m t)) (Unsealed cu i) ->
                          hasPerm i Perm.Load -> hasPerm i Perm.LoadCap ->
                          SubsetB i.(addrs) rt) ->
            SameBytesTags rb rt m m2 ->
            viewThread m2 t = viewThread m t ->
            exists m2', exec g m2 t = (g', m2', t', o) /\ SameBytesTags rb rt m' m2') /\
        (pcInSysCode (viewThread m t).(pcc) = true ->
         m' = m /\ t' = t /\ (exists so, o = inr so) /\
           forall r, o = inr (CompartmentCall r) ->
                     ReachableCap m (heldNonPccRegs (viewThread m t)) r) /\
        (~ Fetchable (viewThread m t).(pcc) ->
         m' = m /\ t' = t /\ exists c v, o = inr (Fault c v)).

  (* ---------------------------------------------------------------- *)
  (* What any system transition must satisfy                          *)
  (* ---------------------------------------------------------------- *)

  (* For every system transition (every result of sys):
     - the trusted-stack register is unchanged;
     - the result is one that the rules allow (SysStep) for the
       instruction's outcome. Where the rules allow several results (a
       compartment call may succeed, fail or unwind the caller), sys
       gives one of them;
     - the system reads only: the thread's trusted stack; memory at the
       addresses in the stack pointer, if it is a stack cap (StackCap);
       and on a compartment call the export table at the addresses in
       the reference supplied. It reads bytes and tags there. Take any
       sets of addresses rb and rt that each have all of these. Take
       another memory m2 that agrees with m on the bytes at rb and the
       tags at rt (SameBytesTags). Then the system transition in m2
       gives the same new global registers and new thread, and a new
       memory m2' that agrees with m' on the bytes at rb and the tags
       at rt. *)
  Definition SysValid : Prop :=
    forall g m t o g' m' t',
      sys g m t o = Some (g', m', t') ->
      t'.(trustedStackCapReg) = t.(trustedStackCapReg) /\
        SysStep (trustedStackRegion t) m (viewThread m t) m' (viewThread m' t') o /\
        (forall (rb rt : Addr -> bool) m2,
            SubsetB (trustedStackRegion t) rb /\ SubsetB (trustedStackRegion t) rt ->
            (forall cu i,
                StackCap (viewThread m t).(regContext).(crossCompartmentSaves).(stackPtr) cu i ->
                SubsetB i.(addrs) rb /\ SubsetB i.(addrs) rt) ->
            (forall cu i, o = CompartmentCall (Sealed (inr exportKey) cu i) ->
                          SubsetB i.(addrs) rb /\ SubsetB i.(addrs) rt) ->
            SameBytesTags rb rt m m2 ->
            exists m2', sys g m2 t o = Some (g', m2', t') /\ SameBytesTags rb rt m' m2').

  (* ---------------------------------------------------------------- *)
  (* What any device must satisfy                                     *)
  (* ---------------------------------------------------------------- *)

  (* Every address of the cell is in the memory of the device d *)
  Definition DeviceCell (d : Device) (ca : CapAddr) : Prop :=
    forall a, In a (capAddrBytes ca) -> deviceMem d a = true.

  (* The caps the device d starts a step with: those stored in its memory
     at that time. No others: in particular, it cannot make a cap to its
     memory itself, and it has no use of the caps stored in another
     device's memory unless it can load them. *)
  Definition deviceHeld (d : Device) (m : Memory) (c : Cap) : Prop :=
    exists ca, DeviceCell d ca /\ readCap m ca = Some c.

  (* The device also accesses its own memory directly, without a cap.
     From m1 to m' it changes that memory only, and a cap it stores there
     is one it could reach at the start (in m), and is not Local. *)
  Definition DeviceUpdate (d : Device) (m m1 m' : Memory) : Prop :=
    SameOutside m1 m' (deviceMem d) /\
      forall ca c, readCap m' ca = Some c ->
                   SameCapAddr m1 m' ca \/
                     (DeviceCell d ca /\ ReachableCap m (deviceHeld d m) c /\
                        capCanBeStored c Label.Global = true).

  (* What ExecValid says of an instruction's use of memory, with
     deviceHeld in place of the caps in the thread's registers, except
     that the device also reads and writes its own memory directly *)
  Definition DeviceValid : Prop :=
    forall d e g m g' m',
      device d e g m = (g', m') ->
      (exists m1, ValidMemUpdate m (deviceHeld d m) m1 /\ DeviceUpdate d m m1 m') /\
        (forall (rb rt : Addr -> bool) mB,
            SubsetB (deviceMem d) rb -> SubsetB (deviceMem d) rt ->
            (forall a, ReachableAddr m (deviceHeld d m) a Perm.Load -> rb a = true) ->
            (forall cu i, ReachableCap m (deviceHeld d m) (Unsealed cu i) ->
                          hasPerm i Perm.Load -> hasPerm i Perm.LoadCap ->
                          SubsetB i.(addrs) rt) ->
            SameBytesTags rb rt m mB ->
            exists mB', device d e g mB = (g', mB') /\ SameBytesTags rb rt m' mB').
End Machine.
