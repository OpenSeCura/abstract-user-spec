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
From AbstractUserSpec Require Import Caps Machine.
Set Primitive Projections.

(* The thread invariant: what holds of every state the machine can be in,
   and is enough to keep threads isolated from each other.

   In reading order:
   - ThreadOwns, owns: which memory belongs to which thread.
   - InfoOk, SysSealed, CapOk:
                       the condition every cap of a thread must satisfy.
   - MemOk:            the same, for caps stored in memory.
   - FrameOk:          the same, for caps stored in a trusted-stack frame.
   - PcOk, RegsOk:     the same, for the program counter and registers.
   - ThreadOk:         one thread's part of the invariant.
   - OwnsOk:           the threads' memories do not overlap.
   - ThreadInvariant:  all of the above together.
   - LayoutOk:         what is assumed of the parameters.

   Words used throughout:
   - "stack" is a thread's normal stack, never its trusted stack;
   - "an address is in a cap" means the cap's addrs says true for it;
   - "cell" is one cap-sized piece of memory (a CapAddr). *)

Section ThreadInvariant.
  Context `{layout : Layout}.

  (* What it is. The memory that belongs to one thread, given as two caps:
     - wholeStackCap: the thread's entire stack, as it started. Its
       addresses are the thread's stack.
     - trustedStackCap: the cap the thread's trusted-stack register holds.
       Its addresses are the thread's trusted stack.

     What it is for. It lets the invariant say which addresses belong to
     which thread. It is not part of the state: no transition reads it.
     There is one ThreadOwns per thread, in the list owns below, in the
     same order as the state's list of threads. *)
  Record ThreadOwns := {
      wholeStackCap : Cap;
      trustedStackCap : Cap
    }.

  (* The addresses of a thread's stack, of its trusted stack, and of both
     together, which the comments call the thread's memory. (region gives
     the addresses in an unsealed cap, and no addresses for anything
     else.)
     The trusted stack is the addresses in trustedStackCap that are not
     in spill memory, the same as trustedStackRegion in Machine.v. *)
  Definition stackOf (o : ThreadOwns) : Addr -> bool := region (inl o.(wholeStackCap)).
  Definition trustedStackOf (o : ThreadOwns) : Addr -> bool :=
    fun a => region (inl o.(trustedStackCap)) a && negb (spillMem a).
  Definition threadMemOf (o : ThreadOwns) : Addr -> bool :=
    fun a => stackOf o a || trustedStackOf o a.

  (* The CapInfo of a cap, whether it is sealed or not *)
  Definition infoOf (c : Cap) : CapInfo :=
    match c with
    | Unsealed _ i | Sealed _ _ i => i
    end.

  (* No addresses at all. Used as the S of InfoOk when S is nothing. *)
  Definition noAddrs : Addr -> bool := fun _ => false.

  (* What it is. The addresses r are made of whole cells: if two
     addresses are in the same cell, either both are in r or neither is.

     What it is for. OwnsOk requires it of every thread's stack and
     trusted stack. The reason is given there. *)
  Definition WholeCells (r : Addr -> bool) : Prop :=
    forall a b, toCapAddr a = toCapAddr b -> r a = r b.

  Section Owns.
    (* One ThreadOwns per thread, in the same order as the state's list of
       threads *)
    Variable owns : list ThreadOwns.

    (* What it is. The address a is shared: it is not in spill memory,
       it is in no thread's stack, and it is in no thread's trusted
       stack. Code, globals, the heap and export tables are such memory.

       What it is for. Every thread may have caps with addresses in such
       memory, so it is where threads can pass caps to each other. The
       conditions below are about what may be stored there. *)
    Definition SharedAddr (a : Addr) : Prop :=
      spillMem a = false /\ forall o, In o owns -> threadMemOf o a = false.

    (* What it is. S is either one thread's stack or nothing.
       i is a CapInfo such that
       1. if an address is in i, then it is either in S or is shared;
       2. if there exists an address in both i and S, then i cannot be
          canBeStored Global;
       3. if i canStore Local, then i must be a subset of S.
       4. if i has an address in read-only memory, then i does not have
          the Store permission;
       5. i can neither seal nor unseal with a system key.
       Conditions 4 and 5 do not depend on S.

       What it is for. It is the condition every cap of the thread whose
       stack is S must satisfy, chosen so that no cap with an address in
       one thread's stack can ever end up with another thread.

       The reasoning, which is what conditions 1, 2, 3 are for:
       - Condition 1 keeps the thread out of other threads' stacks and
         all trusted stacks directly.
       - The remaining danger is indirect: thread A stores a cap with an
         address in its stack into shared memory, and thread B loads
         it.
       - Condition 2 says a cap with an address in stack S is not
         canBeStored Global, so storing it needs a cap that canStore
         Local.
       - Condition 3 says every address in a cap that canStore Local is
         in stack S.
       - So a cap with an address in stack S can only be stored into
         that same stack, which B cannot reach.

       Condition 4 is why no thread can change read-only memory.
       Condition 5 is why a thread can do nothing with a handle but
       pass it around: it can neither open one nor make one (see
       isHandle).

       S is nothing (noAddrs) when the cap is stored in shared memory
       (see MemOk). The conditions then read:
       1. every address in i is shared;
       2. says nothing;
       3. if i canStore Local, then i has no addresses at all;
       4, 5. are unchanged. *)
    Record InfoOk (S : Addr -> bool) (i : CapInfo) : Prop := {
        okAddrs : forall a, i.(addrs) a = true -> (S a = true \/ SharedAddr a);
        okLocal : forall a, i.(addrs) a = true -> S a = true ->
                            i.(rights).(canBeStored) Label.Global = false;
        okStoreLocal : i.(rights).(canStore) Label.Local = true ->
                       SubsetB i.(addrs) S;
        okReadOnly : forall a, i.(addrs) a = true -> readOnlyMem a = true ->
                               hasPerm i Perm.Store -> False;
        okSystemKey : forall k, systemKey k = true ->
                               i.(unsealK) k = false /\ i.(sealK) (SealData k) = false
      }.

    (* What it is. The cap c is a handle: it is sealed with a system key
       (systemKey in Machine.v).

       What it is for. The system gives out handles to memory that no
       thread may access, for example to a thread's trusted stack. By
       condition 5 no thread can unseal one, so what is inside is never
       reached, and CapOk does not restrict it. *)
    Definition isHandle (c : Cap) : bool :=
      match c with Sealed (inr k) _ _ => systemKey k | _ => false end.

    (* What it is. If the cap c has an address in the system's code, or
       has the System permission (Perm.System), then c is a sentry whose
       cursor is in the system's code.

       What it is for. It is condition 6 of CapOk. A thread then has no
       unsealed cap with an address in the system's code or with the
       System permission, so it cannot read or write the system's code
       or access system registers outside sysCode. All it can do with
       such a cap is jump to it, and that enters the system (see
       ExecValid). *)
    Definition SysSealed (c : Cap) : Prop :=
      (forall a, (infoOf c).(addrs) a = true -> sysCode a = true ->
                 exists s cu i, c = Sealed (inl s) cu i /\ sysCode cu = true) /\
      (hasPerm (infoOf c) Perm.System ->
       exists s cu i, c = Sealed (inl s) cu i /\ sysCode cu = true).

    (* What it is. CapOk S c: either c is a handle (isHandle), or
       - the CapInfo of the cap c satisfies InfoOk S. "Conditions 1 to
         5" of CapOk are those of InfoOk;
       - condition 6: c satisfies SysSealed.

       What it is for. It is a property of the cap itself, judged
       against S; it says nothing about where the cap is. The
       definitions below say which caps must satisfy it: those stored in
       memory (MemOk), those in a frame (FrameOk) and those in a
       thread's registers (ThreadOk).

       For the conditions of InfoOk a sealed cap that is not a handle is
       judged exactly as an unsealed one: it can later be unsealed, so
       what is inside it must already satisfy the conditions. Condition
       6 is the only one that looks at the seal. *)
    Definition CapOk (S : Addr -> bool) (c : Cap) : Prop :=
      isHandle c = false -> InfoOk S (infoOf c) /\ SysSealed c.

    (* CapOk for a value that is either a cap or bytes: if it is a cap,
       the cap satisfies CapOk S. Bytes always satisfy it. *)
    Definition ValOk (S : Addr -> bool) (x : CapOrBytes) : Prop :=
      forall c, x = inl c -> CapOk S c.

    (* What it is. For every cap stored in memory, depending on where it
       is stored:
       - If it is stored in shared memory outside the system's code: it
         satisfies CapOk noAddrs. That is, every address in the cap is
         shared, and if the cap can store Local caps then it has no
         addresses at all.
       - If it is stored in thread o's stack: it satisfies
         CapOk (stackOf o), i.e. CapOk with S being o's stack.
       Caps stored in a trusted stack, spill memory, or the system's code
       are not constrained by it.

       What it is for. ThreadOk says the caps a thread holds now satisfy
       CapOk S, S being its stack. But a thread can also load caps from
       memory, and it can only load from addresses in the unsealed caps
       it holds. By CapOk conditions 1 (okAddrs) and 6 (SysSealed), those
       addresses are in its own stack or are shared addresses outside
       sysCode. MemOk says whatever it loads from there again satisfies
       CapOk S. So CapOk S is preserved by loading, and therefore by
       everything a thread can derive from what it holds (this is the
       lemma ReachableCap_ok).

       The two cases correspond to the two places a thread can load
       from:
       - Shared memory outside sysCode can be loaded from by every
         thread. So a cap stored there must satisfy CapOk S for every
         thread's stack S, which means it has no address in any stack.
         CapOk noAddrs says that.
       - Thread o's stack can be loaded from only by o. So a cap stored
         there need only satisfy CapOk with S being o's stack.

       The trusted stack and spill memory are left out because no cap
       that satisfies CapOk S has an address in them, so no thread loads
       from them. What the system reads from the trusted stack is
       constrained separately by FrameOk. The system's code (sysCode) is
       left out because condition 6 (SysSealed) prevents any thread from
       holding an unsealed cap with an address in sysCode, so no thread
       can load from sysCode either; this allows the system to store
       read-only private kernel caps (e.g. pointing to spill memory or
       trusted stacks) in sysCode. *)
    Definition MemOk (m : Memory) : Prop :=
      forall ca c b,
        readCap m ca = Some c -> In b (capAddrBytes ca) ->
        (SharedAddr b -> sysCode b = false -> CapOk noAddrs c) /\
          (forall o, In o owns -> stackOf o b = true -> CapOk (stackOf o) c).

    (* What it is. FrameOk S f, with S being a thread's stack, says of one
       frame f on that thread's trusted stack:
       1. Every cap among the caller's saved registers (stack pointer,
          globals pointer, return address, callee-saved registers)
          satisfies CapOk S.
       2. The callee compartment's code cap satisfies CapOk S.
       3. The callee compartment's globals cap satisfies CapOk S.
       4. Every address in the caller's saved stack pointer is in S.
       5. The caller's saved stack pointer is a stack cap (StackCap): an
          unsealed cap with the permissions of a stack, among them Store.

       What it is for. A frame is stored in the trusted stack, which
       MemOk does not constrain. No thread can load from the trusted
       stack, but the system reads frames and puts what it finds into
       the thread's registers. FrameOk says whatever the system takes
       out of a frame again satisfies CapOk S. So CapOk S is preserved
       by system transitions, the same way MemOk makes it preserved by
       loading.

       The conditions correspond to what the system takes out of a
       frame:
       - On a return, the system restores the caller's saved registers.
         Condition 1 says they satisfy CapOk S.
       - On a fault, the system enters the callee's handler, with the
         callee's code cap as program counter and the callee's globals
         cap as globals pointer. Conditions 2 and 3 say they satisfy
         CapOk S.
       - On a return, the system also zeroes the stack the callee had,
         and it works out which addresses those are from the caller's
         saved stack pointer. Condition 4 says those addresses are in
         the thread's own stack, so the zeroing touches no other
         thread's memory. This is what thread_step_isolation needs for
         returns.
       - Condition 5 says the caller could itself write that stack. It
         holds because only a compartment call pushes a frame, and a
         call is made only if the caller's stack pointer is a stack cap.
         It is what lets EverWrites.v say that a thread changes only its
         trusted stack and the memory it can ever reach with the Store
         permission.

       Condition 4 is stronger than condition 1 for the stack pointer:
       condition 1 alone would allow the saved stack pointer to have
       addresses in shared memory. *)
    Definition FrameOk (S : Addr -> bool) (f : Frame) : Prop :=
      (forall c, In (inl c) (savedList f.(saved)) -> CapOk S c) /\
        CapOk S f.(callee).(code) /\
        CapOk S f.(callee).(globals) /\
        SubsetB (region f.(saved).(stackPtr)) S /\
        exists cu i, StackCap f.(saved).(stackPtr) cu i.

    (* What it is. PcOk S x says of the program counter x:
       - if x is a cap and not a handle, its CapInfo satisfies InfoOk S
         (conditions 1 to 5 of CapOk);
       - if x is not at an address in the system's code (pcInSysCode),
         then it also satisfies condition 6 of CapOk.

       What it is for. The program counter is the one place where a
       sentry gets unsealed. So when the thread has jumped to one of the
       system's sentries, the program counter is an unsealed cap with
       addresses in the system's code, and condition 6 cannot hold of
       it. PcOk allows exactly that case. ExecValid says the next
       instruction then does nothing but hand over to the system, so the
       cap is never copied to a register. *)
    Definition PcOk (S : Addr -> bool) (x : CapOrBytes) : Prop :=
      (forall c, x = inl c -> isHandle c = false -> InfoOk S (infoOf c)) /\
        (pcInSysCode x = false -> ValOk S x).

    (* Every cap in the registers of the view v satisfies CapOk S, and
       the program counter satisfies PcOk S *)
    Definition RegsOk (S : Addr -> bool) (v : ThreadView) : Prop :=
      (forall c, heldNonPccRegs v c -> CapOk S c) /\ PcOk S v.(pcc).

    (* What it is. ThreadOk o t m relates one thread t to its entry o in
       owns, in memory m. With S being o's stack:
       1. The thread's trusted-stack register holds exactly o's
          trusted-stack cap.
       2. Every cap in the thread's registers satisfies CapOk S, and the
          program counter satisfies PcOk S (RegsOk).
       3. Every frame on the thread's trusted stack satisfies FrameOk S.

       What it is for. It is one thread's part of the invariant. MemOk
       and FrameOk each say CapOk S is preserved by one way of obtaining
       a cap; ThreadOk is the starting point they are applied to.
       - Condition 2 is the starting point for instructions: the caps
         the thread holds satisfy CapOk S. With MemOk, everything the
         thread can derive by instructions then satisfies CapOk S.
       - Condition 3 is the starting point for system transitions: what
         the system will later take out of the trusted stack satisfies
         CapOk S.
       - Condition 1 ties the thread to its entry in owns. owns is not
         part of the state, so nothing else says which memory is this
         thread's trusted stack. It is what lets the assumptions
         (viewLocal, tsLocal) and the system transitions, which are
         stated on the register, be applied to the memory named in
         owns. *)
    Definition ThreadOk (o : ThreadOwns) (t : Thread) (m : Memory) : Prop :=
      viewVal t.(trustedStackCapReg) = inl o.(trustedStackCap) /\
        RegsOk (stackOf o) (viewThread m t) /\
        Forall (FrameOk (stackOf o)) (viewThread m t).(trustedStack).

    (* What it is. It is about owns alone, not the state:
       1. Each thread's stack is made of whole cells, and so is its
          trusted stack (WholeCells).
       2. For each thread, no address is in both its stack and its
          trusted stack.
       3. For two entries at different positions in owns, no address is
          in the memory of both (stack or trusted stack).

       What it is for. The rest of the invariant speaks of "thread o's
       stack" and "shared memory" as if every address had at most one
       owner. OwnsOk is what makes that true.
       - Condition 3 is the starting point of isolation: if the stepping
         thread writes only into its own memory and shared memory, then
         it writes into no other thread's memory.
       - Condition 2 is needed so that a thread never holds a cap with
         an address in its own trusted stack. CapOk S permits caps with
         addresses in the thread's stack S. If the stack and the trusted
         stack shared an address, CapOk S would permit a cap with that
         address, and the thread could read and overwrite its own
         frames.
       - Condition 1 is needed because tags are per cell, not per
         address. Writing one byte clears the tag of its whole cell. If
         a cell were shared between two threads' memory, one thread
         writing its part would clear a tag in the other's.

       Condition 3 is stated by position rather than "for two different
       entries" so that the same entry appearing twice in owns is also
       ruled out (unless it has no addresses). *)
    Definition OwnsOk : Prop :=
      (forall o, In o owns ->
                 WholeCells (stackOf o) /\ WholeCells (trustedStackOf o) /\
                   forall a, stackOf o a = true -> trustedStackOf o a = true -> False) /\
        (forall pre o post,
            owns = pre ++ o :: post ->
            forall o', In o' (pre ++ post) ->
                       forall a, threadMemOf o a = true -> threadMemOf o' a = true -> False).

    (* What it is. The invariant of a state s:
       1. OwnsOk: the threads' memories do not overlap.
       2. MemOk of the state's memory.
       3. ThreadOk of every thread, each with its own entry in owns: the
          first thread with the first entry, the second with the second,
          and so on. This also says owns and the list of threads have
          the same length.

       What it is for. It is what thread_step_isolation assumes of the
       state before a step, and what thread_invariant_preserved shows still
       holds after the step. Together they give isolation at every step of
       a run that starts in a state satisfying it. *)
    Definition ThreadInvariant (s : State) : Prop :=
      OwnsOk /\
        MemOk s.(mem) /\
        Forall2 (fun o t => ThreadOk o t s.(mem)) owns s.(threads).

    (* What it is. What is assumed of the parameters: the size of a cap,
       the system's code, the device registers, spill memory, read-only
       memory, and the readers viewThread, readEntry and
       readFaultContext. It is about the parameters alone, not the
       state.

       What it is for. The machine leaves these parameters open, and
       some choices of them would break isolation (for example a reader
       that makes up a cap). Both theorems assume LayoutOk; whoever
       supplies the parameters must show it. *)
    Record LayoutOk : Prop := {
        (* What it is. A cell has at least one address.

           What it is for. MemOk judges a cap by the addresses of the
           cell it is stored in. With no address, there would be nothing
           to judge it by. *)
        capsizePos : 0 < CAPSIZE_BYTES;

        (* What it is. Every address of the system's code is shared.

           What it is for. The system gives the callee and a fault
           handler, a return address. By its definition (IsRetToken) it
           is a sentry that leads to an address in the system's code,
           all of its addresses are in the system's code, it does not
           canStore Local, it does not have the Store permission, and
           it has no system key. With this assumption, it satisfies
           CapOk S:
           - condition 1 needs its addresses to be shared,
             which is this assumption;
           - condition 2 says nothing, as it has no address in S;
           - condition 3 holds because it does not canStore Local;
           - condition 4 holds because it does not have the Store
             permission;
           - condition 5 holds because it has no system key;
           - condition 6 holds because it is a sentry that leads to an
             address in the system's code. *)
        sysCodeShared : forall a, sysCode a = true -> SharedAddr a;

        (* What it is. The system's code is made of whole cells, and no
           address of it is a device register.

           What it is for. system_code_unchanged (MainTheorems.v) says no
           step changes the system's code. A device step changes the
           device's memory, and what it can reach from the caps stored
           there. With this assumption neither has an address in the
           system's code. Whole cells are also needed
           for a thread's step: writing one byte clears the tag of its
           whole cell, so a cell partly in the system's code could lose
           its tag by a write to its other part. *)
        sysCodeWhole : WholeCells sysCode;
        sysCodeNotDevice : forall d a, sysCode a = true -> deviceMem d a = true -> False;

        (* What it is. Every address of the device registers is shared.

           What it is for. A device step changes the device's memory, and
           what it can reach from the caps stored there, without any
           thread executing. With this assumption device memory is part
           of shared memory, so by MemOk those caps reach only shared
           memory. So a device step changes no thread's stack and no
           thread's trusted stack: it changes nothing of any thread. *)
        deviceShared : forall d a, deviceMem d a = true -> SharedAddr a;

        (* What it is. No address is in the memory of two devices, and the
           memory of each device is made of whole cells.

           What it is for. It makes the memory of a device its own: another
           device can use it only through a cap. Whole cells are needed
           because writing one byte clears the tag of its whole cell. So
           with a cell partly in the memory of each of two devices, one
           could clear a tag in the other's memory without a cap. *)
        deviceDisjoint : forall d d' a, deviceMem d a = true -> deviceMem d' a = true -> d = d';
        deviceWhole : forall d, WholeCells (deviceMem d);

        (* What it is. Spill memory is made of whole cells, and no
           address of it is in any thread's stack. (By the definition of
           the trusted stack, no address of it is in any thread's
           trusted stack either.)

           What it is for. A step of spill memory may change it in any
           way, including storing any cap there. With this assumption:
           - it changes no thread's stack and no thread's trusted stack;
           - by the definition of "shared", and condition 1 of CapOk,
             no thread has a cap with an address in spill memory. So no
             thread can load what was stored there, and MemOk does not
             need to say anything about it. Whole cells are needed
             here: a cell partly in spill memory and partly in shared
             memory could be loaded by a thread. *)
        spillWhole : WholeCells spillMem;
        spillNotStack : forall a o, spillMem a = true -> In o owns -> stackOf o a = true -> False;

        (* What it is. Read-only memory is shared, is made of whole
           cells, and has no address that is a device register.

           What it is for. read_only_unchanged (MainTheorems.v) says no step
           changes read-only memory. No thread has a cap with Store to
           it (condition 4 of CapOk), so no instruction writes it. The
           other things that write memory are system transitions, which
           write only one thread's stack and trusted stack, device steps,
           which also write device memory, and steps of spill memory,
           which write only spill memory. With this assumption none of
           those is read-only. Whole cells are needed as for the system's
           code. *)
        readOnlyShared : forall a, readOnlyMem a = true -> SharedAddr a;
        readOnlyWhole : WholeCells readOnlyMem;
        readOnlyNotDevice : forall d a, readOnlyMem a = true -> deviceMem d a = true -> False;

        (* What it is. If readEntry on reference r returns header comp,
           then
           - there is a cell ca, all of whose addresses are in r, where
             the cap stored in memory is comp's code cap;
           - and likewise a cell for comp's globals cap.

           What it is for. On a call, the system makes comp's code cap
           the thread's program counter. We must show it satisfies
           CapOk S, S being the calling thread's stack. We know nothing
           about readEntry, so without this it could return any cap at
           all. With it, the reasoning is:
           - r is the entry reference the thread supplied with its call
             instruction. In practice it is a sealed cap whose addresses
             are in an export table, which is shared memory; it has no
             addresses in the stack S. (The reasoning does not rely on
             that.)
           - r satisfies CapOk S: ExecValid says r is reachable from
             the caps the thread held before the instruction, those
             satisfy CapOk S (ThreadOk condition 2), and so does
             everything reachable from them (Lemma ReachableCap_ok).
           - By CapOk condition 1, every address in r is in S or is
             shared.
           - By this assumption, the code cap is stored in a cell all
             of whose addresses are in r.
           - MemOk says a cap stored at a shared address satisfies
             CapOk noAddrs, hence CapOk S; and a cap stored at an
             address in S satisfies CapOk S. Either way the code cap
             satisfies CapOk S.
           The same goes for comp's globals cap, which the system makes
           the thread's globals pointer. *)
        entryLocal : forall m r comp e,
          readEntry m r = Some (comp, e) ->
          (exists ca, coversCapAddr (infoOf r) ca /\ readCap m ca = Some comp.(code)) /\
            (exists ca, coversCapAddr (infoOf r) ca /\ readCap m ca = Some comp.(globals));

        (* What it is. If readFaultContext, given a cap pointing at cu
           with CapInfo i, returns context ctx, then for every cap x
           among ctx's registers
           - there is a cell ca, all of whose addresses are in i, where
             the cap stored in memory is x.

           What it is for. When a fault handler returns asking for
           "install", the system reads a context with readFaultContext
           and makes its registers the thread's registers. We must show
           each of those caps satisfies CapOk S, S being the thread's
           stack. We know nothing about readFaultContext, so without
           this it could return any caps at all. With it, the reasoning
           is:
           - The cap passed to readFaultContext is the handler's stack
             pointer, a cap in the thread's registers. So it satisfies
             CapOk S (ThreadOk condition 2).
           - Unlike r in entryLocal, this one really is a cap with
             addresses in the stack: the install rule requires it to
             canStore Local, and by CapOk condition 3 all its addresses
             are then in S.
           - By this assumption, each cap x of the context is stored in
             a cell all of whose addresses are in i, hence in S.
           - MemOk says a cap stored at an address in the thread's
             stack S satisfies CapOk S. So x satisfies CapOk S. *)
        contextLocal : forall m cu i ctx,
          readFaultContext m cu i = Some ctx ->
          forall x, In (inl x) (regList ctx.(faultRegs)) ->
                    exists ca, coversCapAddr i ca /\ readCap m ca = Some x;

        (* The last two assumptions, tsLocal and viewLocal, are both about
           viewThread, the function that reads a thread's view (program
           counter, registers, frames) out of a thread record and a
           memory.

           They are a different kind of statement from entryLocal and
           contextLocal. Those say where the caps a reader returns are
           stored, and one memory is enough to say that. These two say
           what viewThread's result does not depend on. The way to say
           that a function's result depends only on part of its input
           is to take two inputs that agree on that part, and say the
           two results are equal. That is why each of them mentions two
           memories m and m' (and tsLocal two thread records t and t').
           They are any two memories and any two thread records:
           nothing in the statements is a step, and nothing is about
           time. Like the other assumptions they are properties of the
           function, true once and for all.

           They are used by taking m to be the memory before a step and
           m' the memory after it:
           - tsLocal is used for the thread that stepped. Its registers
             changed; its trusted-stack register and its trusted stack
             did not. tsLocal gives that its frames are unchanged.
           - viewLocal is used for every thread that did not step. Its
             thread record is unchanged, and its trusted stack is
             unchanged. viewLocal gives that its whole view is
             unchanged. *)

        (* What it is. t and t' are, in practice, the same thread at two
           times: t in memory m before an ordinary instruction, t' in
           memory m' after it. If
           - first premise: t' has the same trusted-stack register as t
             (its other registers and program counter may differ), and
           - second premise, SameBytesTags (trustedStackRegion t)
             (trustedStackRegion t) m m': m and m' agree on the
             addresses in that register's cap, i.e. on the trusted
             stack (they may differ everywhere else),
           then the list of frames viewThread reads for t' in m' is the
           same as for t in m.

           In short: the list of frames is read only from the
           trusted-stack register and the trusted stack. It does not
           depend on the ordinary registers, the program counter, or
           any other memory.

           What it is for. After an ordinary instruction we must show
           every frame still satisfies FrameOk S (ThreadOk condition 3),
           S being the thread's stack. The reasoning is:
           - Before the instruction the thread is t in memory m, and
             its frames satisfy FrameOk S.
           - The instruction gives a new thread record t' and a new
             memory m'. It may have changed any ordinary register and
             the program counter.
           - ExecValid says it did not change the trusted-stack
             register. That is the first premise.
           - The instruction writes only to addresses in caps the
             thread can reach. Those satisfy CapOk S, so none of their
             addresses is in the trusted stack. So m and m' agree on
             the trusted stack. That is the second premise.
           - By this assumption the list of frames is the same list as
             before, so every frame still satisfies FrameOk S.
           Without it, viewThread could compute the frames from, say,
           an argument register or the normal stack, and an instruction
           could then change the frames to anything by changing that
           register or that memory.

           Difference from CHERIoT. This assumption does not hold of
           CHERIoT's layout. There, on a compartment call, the caller's
           saved registers are spilled onto the caller's normal stack;
           the trusted stack keeps the caller's stack pointer, but not
           those registers. We do not support CHERIoT's layout: ordinary
           code can write to the normal stack, so with part of a frame
           there, it is impossible to ensure the frame is left alone
           without formally proving all ordinary code. For example, a
           caller can pass, as an argument, a cap to the part of its
           stack where its registers are spilled, and the callee can
           then overwrite them. *)
        tsLocal : forall t t' m m',
          t'.(trustedStackCapReg) = t.(trustedStackCapReg) ->
          SameBytesTags (trustedStackRegion t) (trustedStackRegion t) m m' ->
          (viewThread m' t').(trustedStack) = (viewThread m t).(trustedStack) /\
            (viewThread m' t').(threadId) = (viewThread m t).(threadId) /\
            (viewThread m' t').(maxFrames) = (viewThread m t).(maxFrames);

        (* What it is. Of a thread's view, the program counter and the
           registers are in the thread record. The rest (the frames, the
           thread's number and the size of its trusted stack) is in
           memory: in the thread's trusted stack. So for the same thread record t, if two
           memories m and m' agree on t's trusted stack, the view
           viewThread reads for t is the same in both.

           What it is for. In practice t is a thread that did not step,
           m is the memory before another thread's step, and m' the
           memory after it. The step does not change t's own thread
           record, and it does not change t's trusted stack
           (thread_step_isolation, first half). By this assumption t's view
           is then unchanged. *)
        viewLocal : forall t m m',
          SameBytesTags (trustedStackRegion t) (trustedStackRegion t) m m' ->
          viewThread m' t = viewThread m t
      }.

    (* -------------------------------------------------------------- *)
    (* Basic facts                                                     *)
    (* -------------------------------------------------------------- *)

    Lemma InfoOk_le S i i' : CapInfo_le i' i -> InfoOk S i -> InfoOk S i'.
    Proof.
      intros hle hok. constructor.
      - intros a h. apply (okAddrs _ _ hok). apply (addrsLe _ _ hle). exact h.
      - intros a h hS.
        destruct (canBeStored (rights i') Label.Global) eqn:e; [|reflexivity].
        apply (canBeStoredLe _ _ (rightsLe _ _ hle)) in e.
        rewrite (okLocal _ _ hok a (addrsLe _ _ hle a h) hS) in e. discriminate.
      - intros h a ha.
        apply (okStoreLocal _ _ hok (canStoreLe _ _ (rightsLe _ _ hle) _ h)).
        apply (addrsLe _ _ hle). exact ha.
      - intros a h hro hs.
        exact (okReadOnly _ _ hok a (addrsLe _ _ hle a h) hro
                 (permsLe _ _ (rightsLe _ _ hle) Perm.Store hs)).
      - intros k hk. destruct (okSystemKey _ _ hok k hk) as [hu hs]. split.
        + destruct (unsealK i' k) eqn:e; [| reflexivity].
          rewrite <- hu. symmetry. exact (unsealKLe _ _ hle k e).
        + destruct (sealK i' (SealData k)) eqn:e; [| reflexivity].
          rewrite <- hs. symmetry. exact (sealKLe _ _ hle (SealData k) e).
    Qed.

    (* A cap that satisfies CapOk noAddrs satisfies CapOk S for every
       thread's stack S *)
    Lemma InfoOk_noAddrs o i : In o owns -> InfoOk noAddrs i -> InfoOk (stackOf o) i.
    Proof.
      intros hin hok. constructor.
      - intros a h. right. destruct (okAddrs _ _ hok a h) as [e | e]; [discriminate e | exact e].
      - intros a h hS. exfalso.
        destruct (okAddrs _ _ hok a h) as [e | e]; [discriminate e |].
        pose proof (proj2 e o hin) as e'. unfold threadMemOf in e'. rewrite hS in e'. discriminate.
      - intros h a ha. exfalso. pose proof (okStoreLocal _ _ hok h a ha) as e. discriminate e.
      - exact (okReadOnly _ _ hok).
      - exact (okSystemKey _ _ hok).
    Qed.

    Lemma CapOk_noAddrs o c : In o owns -> CapOk noAddrs c -> CapOk (stackOf o) c.
    Proof. intros hin h hh. destruct (h hh) as [h1 h2]. split; [exact (InfoOk_noAddrs o _ hin h1) | exact h2]. Qed.

    (* An unsealed cap, or a cap sealed with a data key, satisfies
       SysSealed only if it has no address in the system's code and does
       not have the System permission *)
    Lemma SysSealed_unsealed cu i a :
      SysSealed (Unsealed cu i) -> i.(addrs) a = true -> sysCode a = true -> False.
    Proof. intros [h _] ha hs. destruct (h a ha hs) as (s & cu' & i' & e & _). discriminate e. Qed.

    Lemma SysSealed_data k cu i a :
      SysSealed (Sealed (inr k) cu i) -> i.(addrs) a = true -> sysCode a = true -> False.
    Proof. intros [h _] ha hs. destruct (h a ha hs) as (s & cu' & i' & e & _). discriminate e. Qed.

    Lemma SysSealed_noSystem_unsealed cu i :
      SysSealed (Unsealed cu i) -> hasPerm i Perm.System -> False.
    Proof. intros [_ h] hs. destruct (h hs) as (s & cu' & i' & e & _). discriminate e. Qed.

    Lemma SysSealed_noSystem_data k cu i :
      SysSealed (Sealed (inr k) cu i) -> hasPerm i Perm.System -> False.
    Proof. intros [_ h] hs. destruct (h hs) as (s & cu' & i' & e & _). discriminate e. Qed.

    (* A cap whose info is bounded by an unsealed cap that satisfies
       SysSealed, satisfies SysSealed *)
    Lemma SysSealed_sub cu i c :
      SysSealed (Unsealed cu i) -> CapInfo_le (infoOf c) i -> SysSealed c.
    Proof.
      intros h hle. split.
      - intros a ha hs. exfalso. exact (SysSealed_unsealed cu i a h (addrsLe _ _ hle a ha) hs).
      - intros hs. exfalso. exact (SysSealed_noSystem_unsealed cu i h (permsLe _ _ (rightsLe _ _ hle) Perm.System hs)).
    Qed.

    Lemma CapOk_Restrict S y z : Restrict y z -> CapOk S y -> CapOk S z.
    Proof.
      unfold Restrict. destruct y as [cu i | k cu i].
      - intros (cu' & i' & -> & hle) h _. destruct (h eq_refl) as [h1 h2]. split.
        + exact (InfoOk_le _ _ _ hle h1).
        + exact (SysSealed_sub cu i (Unsealed cu' i') h2 hle).
      - intros (i' & -> & hsle) h hh. destruct (h hh) as [h1 [h2a h2p]].
        pose proof (CapInfo_sealed_le_le _ _ hsle) as hle. split.
        + exact (InfoOk_le _ _ _ hle h1).
        + split.
          * intros a ha hs. destruct (h2a a (addrsLe _ _ hle a ha) hs) as (s & cu' & i'' & e & hcu).
            injection e as -> -> _. exists s, cu', i'. split; [reflexivity | exact hcu].
          * intros hs. destruct (h2p (permsLe _ _ (rightsLe _ _ hle) Perm.System hs)) as (s & cu' & i'' & e & hcu).
            injection e as -> -> _. exists s, cu', i'. split; [reflexivity | exact hcu].
    Qed.

    Lemma CapOk_attenuateCap S a c : CapOk S c -> CapOk S (attenuateCap a c).
    Proof. apply CapOk_Restrict. apply attenuateCap_Restrict. Qed.

    Lemma cell_nonempty ca : 0 < CAPSIZE_BYTES -> exists b, In b (capAddrBytes ca).
    Proof.
      intros hpos. pose proof (capAddrBytes_len ca) as hl.
      destruct (capAddrBytes ca) as [| b l]; cbn in hl; [lia |].
      exists b. left. reflexivity.
    Qed.

    (* A cap stored in a cell all of whose addresses are in a CapInfo
       that satisfies InfoOk S and lies outside sysCode, satisfies CapOk S *)
    Lemma MemOk_covered o m i ca c :
      0 < CAPSIZE_BYTES -> In o owns -> MemOk m ->
      InfoOk (stackOf o) i ->
      (forall a, i.(addrs) a = true -> sysCode a = false) ->
      coversCapAddr i ca -> readCap m ca = Some c ->
      CapOk (stackOf o) c.
    Proof.
      intros hpos hin hmem hok hnosys hcov hrd.
      destruct (cell_nonempty ca hpos) as (b & hb).
      destruct (hmem ca c b hrd hb) as [hsh hst].
      destruct (okAddrs _ _ hok b (hcov b hb)) as [e | e].
      - exact (hst o hin e).
      - exact (CapOk_noAddrs o c hin (hsh e (hnosys b (hcov b hb)))).
    Qed.

    (* Everything data-reachable from Ok caps is Ok *)
    Lemma ReachableCap_ok o m held0 :
      0 < CAPSIZE_BYTES -> In o owns -> MemOk m ->
      (forall c, held0 c -> CapOk (stackOf o) c) ->
      forall c, ReachableCap m held0 c -> CapOk (stackOf o) c.
    Proof.
      intros hpos hin hmem hH c hr.
      induction hr as [c inPf | y yPf IHy z yz | x xPf IHx y z xyz
                      | x xPf IHx y yPf IHy z xyz | x xPf IHx y yPf IHy z xyz
                      | y yPf IHy z yz].
      - exact (hH c inPf).
      - exact (CapOk_Restrict _ _ _ yz IHy).
      - destruct xyz as (cx & a & ca & -> & _ & _ & hcov & hrd & ->).
        apply CapOk_attenuateCap.
        apply (MemOk_covered o m a ca y hpos hin hmem (proj1 (IHx eq_refl))); [| exact hcov | exact hrd].
        intros b hb. destruct (sysCode b) eqn:hs; [| reflexivity].
        exfalso. exact (SysSealed_unsealed cx a b (proj2 (IHx eq_refl)) hb hs).
      - destruct xyz as (cx & a & k & cy & i & -> & _ & -> & _ & ->).
        intros _. pose proof (IHy eq_refl) as IHy'.
        split; [exact (proj1 IHy') | split].
        + intros b hb hs. exfalso. exact (SysSealed_unsealed cy i b (proj2 IHy') hb hs).
        + intros hs. exfalso. exact (SysSealed_noSystem_unsealed cy i (proj2 IHy') hs).
      - destruct xyz as (cx & a & k & cy & i & -> & hun & -> & ->).
        intros _. assert (IHy' : InfoOk (stackOf o) i /\ SysSealed (Sealed (inr k) cy i)).
        { apply IHy. cbn. destruct (systemKey k) eqn:hk; [| reflexivity].
          pose proof (proj1 (okSystemKey _ _ (proj1 (IHx eq_refl)) k hk)) as e. cbn in e. congruence. }
        split; [exact (proj1 IHy') | split].
        + intros b hb hs. exfalso. exact (SysSealed_data k cy i b (proj2 IHy') hb hs).
        + intros hs. exfalso. exact (SysSealed_noSystem_data k cy i (proj2 IHy') hs).
      - destruct yz as (cy & i & cu & -> & _ & ->).
        intros _. pose proof (IHy eq_refl) as IHy'.
        split; [exact (proj1 IHy') | split].
        + intros b hb hs. exfalso. exact (SysSealed_unsealed cy i b (proj2 IHy') hb hs).
        + intros hs. exfalso. exact (SysSealed_noSystem_unsealed cy i (proj2 IHy') hs).
    Qed.

    (* Everything data-reachable from caps that are Ok in shared memory is
       Ok in shared memory *)
    Lemma ReachableCap_shared_ok m held0 :
      0 < CAPSIZE_BYTES -> MemOk m ->
      (forall c, held0 c -> CapOk noAddrs c) ->
      forall c, ReachableCap m held0 c -> CapOk noAddrs c.
    Proof.
      intros hpos hmem hH c hr.
      induction hr as [c inPf | y yPf IHy z yz | x xPf IHx y z xyz
                      | x xPf IHx y yPf IHy z xyz | x xPf IHx y yPf IHy z xyz
                      | y yPf IHy z yz].
      - exact (hH c inPf).
      - exact (CapOk_Restrict _ _ _ yz IHy).
      - destruct xyz as (cx & a & ca & -> & _ & _ & hcov & hrd & ->).
        apply CapOk_attenuateCap.
        destruct (cell_nonempty ca hpos) as (b & hb).
        destruct (okAddrs _ _ (proj1 (IHx eq_refl)) b (hcov b hb)) as [e | e]; [discriminate e |].
        apply (proj1 (hmem ca y b hrd hb) e).
        destruct (sysCode b) eqn:hs; [| reflexivity].
        exfalso. exact (SysSealed_unsealed cx a b (proj2 (IHx eq_refl)) (hcov b hb) hs).
      - destruct xyz as (cx & a & k & cy & i & -> & _ & -> & _ & ->).
        intros _. pose proof (IHy eq_refl) as IHy'.
        split; [exact (proj1 IHy') | split].
        + intros b hb hs. exfalso. exact (SysSealed_unsealed cy i b (proj2 IHy') hb hs).
        + intros hs. exfalso. exact (SysSealed_noSystem_unsealed cy i (proj2 IHy') hs).
      - destruct xyz as (cx & a & k & cy & i & -> & hun & -> & ->).
        intros _. assert (IHy' : InfoOk noAddrs i /\ SysSealed (Sealed (inr k) cy i)).
        { apply IHy. cbn. destruct (systemKey k) eqn:hk; [| reflexivity].
          pose proof (proj1 (okSystemKey _ _ (proj1 (IHx eq_refl)) k hk)) as e. cbn in e. congruence. }
        split; [exact (proj1 IHy') | split].
        + intros b hb hs. exfalso. exact (SysSealed_data k cy i b (proj2 IHy') hb hs).
        + intros hs. exfalso. exact (SysSealed_noSystem_data k cy i (proj2 IHy') hs).
      - destruct yz as (cy & i & cu & -> & _ & ->).
        intros _. pose proof (IHy eq_refl) as IHy'.
        split; [exact (proj1 IHy') | split].
        + intros b hb hs. exfalso. exact (SysSealed_unsealed cy i b (proj2 IHy') hb hs).
        + intros hs. exfalso. exact (SysSealed_noSystem_unsealed cy i (proj2 IHy') hs).
    Qed.

    (* Everything a device can reach is Ok in shared memory *)
    Lemma deviceReachable_ok d m c :
      LayoutOk -> MemOk m -> ReachableCap m (deviceHeld d m) c -> CapOk noAddrs c.
    Proof.
      intros hl hmem. apply (ReachableCap_shared_ok m (deviceHeld d m) (capsizePos hl) hmem).
      intros c' (ca & hca & hrd). destruct (cell_nonempty ca (capsizePos hl)) as (b & hb).
      apply (proj1 (hmem ca c' b hrd hb) (deviceShared hl d b (hca b hb))).
      destruct (sysCode b) eqn:hs; [| reflexivity].
      destruct (sysCodeNotDevice hl d b hs (hca b hb)).
    Qed.

    Lemma deviceReachable_addr d m cu i a :
      LayoutOk -> MemOk m -> ReachableCap m (deviceHeld d m) (Unsealed cu i) ->
      i.(addrs) a = true -> SharedAddr a /\ sysCode a = false.
    Proof.
      intros hl hmem hr ha. pose proof (deviceReachable_ok d m _ hl hmem hr eq_refl) as [h1 h2]. split.
      - destruct (okAddrs _ _ h1 a ha) as [e | e]; [discriminate e | exact e].
      - destruct (sysCode a) eqn:hs; [| reflexivity].
        exfalso. exact (SysSealed_unsealed cu i a h2 ha hs).
    Qed.

    (* What a sentry that satisfies CapOk S leads to, satisfies PcOk S *)
    Lemma PcOk_sentry S s cu i : CapOk S (Sealed (inl s) cu i) -> PcOk S (inl (Unsealed cu i)).
    Proof.
      intros h. destruct (h eq_refl) as [h1 [h2a h2p]]. split.
      - intros c e _. injection e as <-. exact h1.
      - cbn. intros hcu c e. injection e as <-. intros _. split; [exact h1 | split].
        + intros a ha hs. exfalso.
          destruct (h2a a ha hs) as (s' & cu' & i' & e & hcu'). injection e as _ <- _. congruence.
        + intros hs. exfalso.
          destruct (h2p hs) as (s' & cu' & i' & e & hcu'). injection e as _ <- _. congruence.
    Qed.

    (* A program counter satisfying PcOk S has no System permission outside sysCode *)
    Lemma PcOk_noSystem S x :
      PcOk S x -> pcInSysCode x = false -> pcHasSystem x = false.
    Proof.
      intros [_ hv] hu. destruct x as [[cu i | k cu i] | b]; [| reflexivity | reflexivity].
      cbn. destruct (perms (rights i) Perm.System) eqn:hs; [| reflexivity].
      exfalso. exact (SysSealed_noSystem_unsealed cu i (proj2 (hv hu _ eq_refl eq_refl)) hs).
    Qed.

    (* A value that satisfies ValOk S satisfies PcOk S *)
    Lemma PcOk_ValOk S x : ValOk S x -> PcOk S x.
    Proof. intros h. split; [intros c e hh; exact (proj1 (h c e hh)) | intros _; exact h]. Qed.

    (* So does everything that can become the program counter *)
    Lemma ReachableExec_ok o m held0 :
      0 < CAPSIZE_BYTES -> In o owns -> MemOk m ->
      (forall c, held0 c -> CapOk (stackOf o) c) ->
      forall c, ReachableExec m held0 c -> PcOk (stackOf o) (inl c).
    Proof.
      intros hpos hin hmem hH c [(cu & i & -> & _ & hr) | (y & hr & (s & cy & i & -> & ->))].
      - apply PcOk_ValOk. intros c e. injection e as <-.
        exact (ReachableCap_ok o m held0 hpos hin hmem hH _ hr).
      - apply (PcOk_sentry _ s). exact (ReachableCap_ok o m held0 hpos hin hmem hH _ hr).
    Qed.

    (* Every cap in the registers and the program counter that is not a
       handle satisfies InfoOk (conditions 1 to 5) *)
    Lemma RegsOk_infoOk S v :
      RegsOk S v -> forall c, heldAllRegs v c -> isHandle c = false -> InfoOk S (infoOf c).
    Proof.
      intros [hregs [hpc _]] c [hc | hc] hh; [exact (hpc c hc hh) | exact (proj1 (hregs c hc hh))].
    Qed.

    (* If the program counter is not at an address in the system's code,
       every cap in the registers and the program counter satisfies
       CapOk S *)
    Lemma RegsOk_user S v :
      RegsOk S v -> pcInSysCode v.(pcc) = false -> forall c, heldAllRegs v c -> CapOk S c.
    Proof.
      intros [hregs [_ hpc]] hu c [hc | hc]; [exact (hpc hu c hc) | exact (hregs c hc)].
    Qed.

    (* Every cap in heldForExec satisfies CapOk S (whether or not the
       program counter is in sysCode) *)
    Lemma RegsOk_forExec S v :
      RegsOk S v -> forall c, heldForExec v c -> CapOk S c.
    Proof.
      intros hregs c hc. unfold heldForExec in hc.
      destruct (pcInSysCode v.(pcc)) eqn:epc.
      - exact (proj1 hregs c hc).
      - exact (RegsOk_user S v hregs epc c hc).
    Qed.

    (* An address a thread can reach from Ok caps is in its own stack or
       is shared *)
    Lemma ReachableAddr_ok o m held0 a p :
      0 < CAPSIZE_BYTES -> In o owns -> MemOk m ->
      (forall c, held0 c -> CapOk (stackOf o) c) ->
      ReachableAddr m held0 a p -> stackOf o a = true \/ SharedAddr a.
    Proof.
      intros hpos hin hmem hH (cu & i & hr & _ & ha).
      exact (okAddrs _ _ (proj1 (ReachableCap_ok o m held0 hpos hin hmem hH _ hr eq_refl)) a ha).
    Qed.
  End Owns.
End ThreadInvariant.
