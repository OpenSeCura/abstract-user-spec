From Stdlib Require Import List Bool Lia.
Import ListNotations.
From AbstractUserSpec Require Import Caps Machine.
Set Primitive Projections.

(* The thread invariant: what holds of every state the machine can be in,
   and is enough to keep threads isolated from each other.

   In reading order:
   - ThreadOwns, owns: which memory belongs to which thread.
   - InfoOk, CapOk:    the condition every cap of a thread must satisfy.
   - MemOk:            the same, for caps stored in memory.
   - FrameOk:          the same, for caps stored in a trusted-stack frame.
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
     together. (region gives the addresses in an unsealed cap, and no
     addresses for anything else.)
     The trusted stack is the addresses in trustedStackCap that are not
     in spill memory, the same as trustedStackRegion in Machine.v. *)
  Definition stackOf (o : ThreadOwns) : Addr -> bool := region (inl o.(wholeStackCap)).
  Definition trustedStackOf (o : ThreadOwns) : Addr -> bool :=
    fun a => region (inl o.(trustedStackCap)) a && negb (spillMem a).
  Definition ownB (o : ThreadOwns) : Addr -> bool :=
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
  Definition Aligned (r : Addr -> bool) : Prop :=
    forall a b, toCapAddr a = toCapAddr b -> r a = r b.

  Section Owns.
    (* One ThreadOwns per thread, in the same order as the state's list of
       threads *)
    Variable owns : list ThreadOwns.

    (* What it is. The address a belongs to no thread: it is not in
       spill memory, it is in no thread's stack, and it is in no
       thread's trusted stack. Code, globals, the heap and export tables
       are such memory.

       What it is for. Every thread may have caps with addresses in such
       memory, so it is where threads can pass caps to each other. The
       conditions below are about what may be stored there. *)
    Definition NotThreadAddr (a : Addr) : Prop :=
      spillMem a = false /\ forall o, In o owns -> ownB o a = false.

    (* What it is. S is either one thread's stack or nothing.
       i is a CapInfo such that
       1. if an address is in i, then it is either in S or belongs to no
          thread;
       2. if there exists an address in both i and S, then i cannot be
          canBeStored Global;
       3. if i canStore Local, then i must be a subset of S.

       What it is for. It is the condition every cap of the thread whose
       stack is S must satisfy, chosen so that no cap with an address in
       one thread's stack can ever end up with another thread.

       The reasoning, which is what the three conditions are for:
       - Condition 1 keeps the thread out of other threads' stacks and
         all trusted stacks directly.
       - The remaining danger is indirect: thread A stores a cap with an
         address in its stack into memory that belongs to no thread, and
         thread B loads it.
       - Condition 2 says a cap with an address in stack S is not
         canBeStored Global, so storing it needs a cap that canStore
         Local.
       - Condition 3 says every address in a cap that canStore Local is
         in stack S.
       - So a cap with an address in stack S can only be stored into
         that same stack, which B cannot reach.

       S is nothing (noAddrs) when the cap is stored in memory that
       belongs to no thread (see MemOk). The conditions then read:
       1. every address in i belongs to no thread;
       2. says nothing;
       3. if i canStore Local, then i has no addresses at all. *)
    Record InfoOk (S : Addr -> bool) (i : CapInfo) : Prop := {
        okAddrs : forall a, i.(addrs) a = true -> (S a = true \/ NotThreadAddr a);
        okLocal : forall a, i.(addrs) a = true -> S a = true ->
                            i.(rights).(canBeStored) Label.Global = false;
        okStoreLocal : i.(rights).(canStore) Label.Local = true ->
                       SubsetB i.(addrs) S
      }.

    (* What it is. CapOk S c: the CapInfo of the cap c satisfies InfoOk S.
       "Conditions 1, 2, 3" of CapOk are those of InfoOk.

       What it is for. It is InfoOk said of a cap. It is a property of
       the cap itself, judged against S; it says nothing about where the
       cap is. The definitions below say which caps must satisfy it:
       those stored in memory (MemOk), those in a frame (FrameOk) and
       those in a thread's registers (ThreadOk).

       A sealed cap is judged exactly as an unsealed one: it can later
       be unsealed, so what is inside it must already satisfy the
       conditions. *)
    Definition CapOk (S : Addr -> bool) (c : Cap) : Prop := InfoOk S (infoOf c).

    (* CapOk for a value that is either a cap or bytes: if it is a cap,
       the cap satisfies CapOk S. Bytes always satisfy it. *)
    Definition ValOk (S : Addr -> bool) (x : CapOrBytes) : Prop :=
      forall c, x = inl c -> CapOk S c.

    (* What it is. For every cap stored in memory, depending on where it
       is stored:
       - If it is stored in memory that belongs to no thread: it
         satisfies CapOk noAddrs. That is, every address in the cap
         belongs to no thread, and if the cap can store Local caps then
         it has no addresses at all.
       - If it is stored in thread o's stack: it satisfies
         CapOk (stackOf o), i.e. CapOk with S being o's stack.
       Caps stored in a trusted stack are not constrained by it.

       What it is for. ThreadOk says the caps a thread holds now satisfy
       CapOk S, S being its stack. But a thread can also load caps from
       memory, and it can only load from addresses in the caps it holds.
       By CapOk condition 1, those addresses are in its own stack or
       belong to no thread. MemOk says whatever it loads from there
       again satisfies CapOk S. So CapOk S is preserved by loading, and
       therefore by everything a thread can derive from what it holds
       (this is the lemma ReachableCap_ok).

       The two cases correspond to the two places a thread can load
       from:
       - Memory that belongs to no thread can be loaded from by every
         thread. So a cap stored there must satisfy CapOk S for every
         thread's stack S, which means it has no address in any stack.
         CapOk noAddrs says that.
       - Thread o's stack can be loaded from only by o. So a cap stored
         there need only satisfy CapOk with S being o's stack.

       The trusted stack is left out because no cap that satisfies
       CapOk S has an address in a trusted stack, so no thread loads
       from it. What the system reads from the trusted stack is
       constrained separately by FrameOk. *)
    Definition MemOk (m : Memory) : Prop :=
      forall ca c b,
        readCap m ca = Some c -> In b (capAddrBytes ca) ->
        (NotThreadAddr b -> CapOk noAddrs c) /\
          (forall o, In o owns -> stackOf o b = true -> CapOk (stackOf o) c).

    (* What it is. FrameOk S f, with S being a thread's stack, says of one
       frame f on that thread's trusted stack:
       1. Every cap among the caller's saved registers (stack pointer,
          globals pointer, return address, callee-saved registers)
          satisfies CapOk S.
       2. The callee compartment's code cap satisfies CapOk S.
       3. The callee compartment's globals cap satisfies CapOk S.
       4. Every address in the caller's saved stack pointer is in S. (If
          the saved stack pointer is not an unsealed cap, it has no
          addresses and this says nothing.)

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
         thread's memory. This is what thread_isolation needs for
         returns.

       Condition 4 is stronger than condition 1 for the stack pointer:
       condition 1 alone would allow the saved stack pointer to have
       addresses in memory that belongs to no thread. *)
    Definition FrameOk (S : Addr -> bool) (f : Frame) : Prop :=
      (forall c, In (inl c) (savedList f.(saved)) -> CapOk S c) /\
        CapOk S f.(callee).(code) /\
        CapOk S f.(callee).(globals) /\
        SubsetB (region f.(saved).(stackPtr)) S.

    (* What it is. ThreadOk o t m relates one thread t to its entry o in
       owns, in memory m. With S being o's stack:
       1. The thread's trusted-stack register holds exactly o's
          trusted-stack cap.
       2. Every cap in the thread's registers and program counter
          satisfies CapOk S.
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
        (forall c, heldAllRegs (viewThread m t) c -> CapOk (stackOf o) c) /\
        Forall (FrameOk (stackOf o)) (viewThread m t).(trustedStack).

    (* What it is. It is about owns alone, not the state:
       1. Each thread's stack is made of whole cells, and so is its
          trusted stack (Aligned).
       2. For each thread, no address is in both its stack and its
          trusted stack.
       3. For two entries at different positions in owns, no address is
          in the memory of both (stack or trusted stack).

       What it is for. The rest of the invariant speaks of "thread o's
       stack" and "memory that belongs to no thread" as if every address
       had at most one owner. OwnsOk is what makes that true.
       - Condition 3 is the starting point of isolation: if the stepping
         thread writes only into its own memory and memory that belongs
         to no thread, then it writes into no other thread's memory.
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
                 Aligned (stackOf o) /\ Aligned (trustedStackOf o) /\
                   forall a, stackOf o a = true -> trustedStackOf o a = true -> False) /\
        (forall pre o post,
            owns = pre ++ o :: post ->
            forall o', In o' (pre ++ post) ->
                       forall a, ownB o a = true -> ownB o' a = true -> False).

    (* What it is. The invariant of a state s:
       1. OwnsOk: the threads' memories do not overlap.
       2. MemOk of the state's memory.
       3. ThreadOk of every thread, each with its own entry in owns: the
          first thread with the first entry, the second with the second,
          and so on. This also says owns and the list of threads have
          the same length.

       What it is for. It is what thread_isolation assumes of the state
       before a step, and what thread_invariant_preserved shows still
       holds after the step. Together they give isolation at every step
       of a run that starts in a state satisfying it. *)
    Definition ThreadInvariant (s : State) : Prop :=
      OwnsOk /\
        MemOk s.(mem) /\
        Forall2 (fun o t => ThreadOk o t s.(mem)) owns s.(threads).

    (* What it is. What is assumed of the parameters: the size of a cap,
       the system's code, the device registers, spill memory, and the
       readers viewThread, readEntry and readFaultContext. It is about the
       parameters alone, not the state.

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

        (* What it is. Every address of the system's code belongs to no
           thread.

           What it is for. The system gives the callee and a fault
           handler, a return address. By its definition (IsRetToken) it
           is a sealed cap, all of its addresses are in the system's
           code, and it does not canStore Local. With this assumption,
           it satisfies CapOk S:
           - condition 1 needs its addresses to belong to no thread,
             which is this assumption;
           - condition 2 says nothing, as it has no address in S;
           - condition 3 holds because it does not canStore Local. *)
        sysCodeNotThread : forall a, sysCode a = true -> NotThreadAddr a;

        (* What it is. Every address of the device registers belongs to
           no thread.

           What it is for. An external step changes device memory
           without any thread executing. With this assumption it
           changes no thread's stack and no thread's trusted stack, so
           it changes nothing of any thread. Device memory is then part
           of the memory that belongs to no thread, which all threads
           share. *)
        deviceNotThread : forall a, deviceMem a = true -> NotThreadAddr a;

        (* What it is. Spill memory is made of whole cells, and no
           address of it is in any thread's stack. (By the definition of
           the trusted stack, no address of it is in any thread's
           trusted stack either.)

           What it is for. An external step may change spill memory in
           any way, including storing any cap there. With this
           assumption:
           - it changes no thread's stack and no thread's trusted stack;
           - by the definition of "belongs to no thread", and condition
             1 of CapOk, no thread has a cap with an address in spill
             memory. So no thread can load what was stored there, and
             MemOk does not need to say anything about it. Whole cells
             are needed here: a cell partly in spill memory and partly
             in memory that belongs to no thread could be loaded by a
             thread. *)
        spillWhole : Aligned spillMem;
        spillNotStack : forall a o, spillMem a = true -> In o owns -> stackOf o a = false;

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
             are in an export table, which is memory that belongs to no
             thread; it has no addresses in the stack S. (The reasoning
             does not rely on that.)
           - r satisfies CapOk S: ExecValid says r is reachable from
             the caps the thread held before the instruction, those
             satisfy CapOk S (ThreadOk condition 2), and so does
             everything reachable from them (Lemma ReachableCap_ok).
           - By CapOk condition 1, every address in r is in S or
             belongs to no thread.
           - By this assumption, the code cap is stored in a cell all
             of whose addresses are in r.
           - MemOk says a cap stored at an address that belongs to no
             thread satisfies CapOk noAddrs, hence CapOk S; and a cap
             stored at an address in S satisfies CapOk S. Either way
             the code cap satisfies CapOk S.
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

        (* What it is. readEntry, given reference r, reads only memory at
           addresses in r: if two memories m and m' agree on the
           addresses in r, readEntry returns the same in both.
           readFaultContext, given a cap with CapInfo i, reads only
           memory at addresses in i, in the same sense.

           What it is for. thread_confidentiality (in
           ThreadConfidentiality.v) says a thread's step does not depend
           on memory the thread cannot reach. A system transition reads
           memory with these two readers. The reference r and the cap
           with CapInfo i are caps of the thread, so all their addresses
           are in the thread's stack or belong to no thread. With these
           assumptions the readers return the same whatever other
           threads' memory and spill memory hold. *)
        entryReads : forall m m' r,
          SameOn (infoOf r).(addrs) m m' -> readEntry m' r = readEntry m r;
        contextReads : forall m m' cu i,
          SameOn i.(addrs) m m' -> readFaultContext m' cu i = readFaultContext m cu i;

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
           - second premise, SameOn (trustedStackRegion t) m m': m and
             m' agree on the addresses in that register's cap, i.e. on
             the trusted stack (they may differ everywhere else),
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
          SameOn (trustedStackRegion t) m m' ->
          (viewThread m' t').(trustedStack) = (viewThread m t).(trustedStack);

        (* What it is. A thread's view has three parts. Two of them, the
           program counter and the registers, are in the thread record.
           Only the third, the frames, is in memory: in the thread's
           trusted stack. So for the same thread record t, if two
           memories m and m' agree on t's trusted stack, the view
           viewThread reads for t is the same in both.

           What it is for. In practice t is a thread that did not step,
           m is the memory before another thread's step, and m' the
           memory after it. The step does not change t's own thread
           record, and it does not change t's trusted stack
           (thread_isolation, first half). By this assumption t's view
           is then unchanged. *)
        viewLocal : forall t m m',
          SameOn (trustedStackRegion t) m m' ->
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
    Qed.

    (* A cap that satisfies CapOk noAddrs satisfies CapOk S for every
       thread's stack S *)
    Lemma InfoOk_noAddrs o i : In o owns -> InfoOk noAddrs i -> InfoOk (stackOf o) i.
    Proof.
      intros hin hok. constructor.
      - intros a h. right. destruct (okAddrs _ _ hok a h) as [e | e]; [discriminate e | exact e].
      - intros a h hS. exfalso.
        destruct (okAddrs _ _ hok a h) as [e | e]; [discriminate e |].
        pose proof (proj2 e o hin) as e'. unfold ownB in e'. rewrite hS in e'. discriminate.
      - intros h a ha. exfalso. pose proof (okStoreLocal _ _ hok h a ha) as e. discriminate e.
    Qed.

    Lemma CapOk_noAddrs o c : In o owns -> CapOk noAddrs c -> CapOk (stackOf o) c.
    Proof. apply InfoOk_noAddrs. Qed.

    Lemma CapOk_attenuateCap S a c : CapOk S c -> CapOk S (attenuateCap a c).
    Proof.
      destruct c as [cu i | k cu i]; cbn; intros h; [|exact h].
      apply InfoOk_le with (i := i); [apply attenuate_le | exact h].
    Qed.

    Lemma CapOk_Restrict S y z : Restrict y z -> CapOk S y -> CapOk S z.
    Proof.
      unfold Restrict. destruct y as [cu i | k cu i].
      - intros (cu' & i' & -> & hle) h. exact (InfoOk_le _ _ _ hle h).
      - intros (i' & -> & hle & _) h. exact (InfoOk_le _ _ _ hle h).
    Qed.

    Lemma cell_nonempty ca : 0 < CAPSIZE_BYTES -> exists b, In b (capAddrBytes ca).
    Proof.
      intros hpos. pose proof (capAddrBytes_len ca) as hl.
      destruct (capAddrBytes ca) as [| b l]; cbn in hl; [lia |].
      exists b. left. reflexivity.
    Qed.

    (* A cap stored in a cell all of whose addresses are in a CapInfo
       that satisfies InfoOk S, satisfies CapOk S *)
    Lemma MemOk_covered o m i ca c :
      0 < CAPSIZE_BYTES -> In o owns -> MemOk m ->
      InfoOk (stackOf o) i -> coversCapAddr i ca -> readCap m ca = Some c ->
      CapOk (stackOf o) c.
    Proof.
      intros hpos hin hmem hok hcov hrd.
      destruct (cell_nonempty ca hpos) as (b & hb).
      destruct (hmem ca c b hrd hb) as [hsh hst].
      destruct (okAddrs _ _ hok b (hcov b hb)) as [e | e].
      - exact (hst o hin e).
      - exact (CapOk_noAddrs o c hin (hsh e)).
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
        exact (MemOk_covered o m a ca y hpos hin hmem IHx hcov hrd).
      - destruct xyz as (cx & a & k & cy & i & -> & _ & -> & _ & ->). exact IHy.
      - destruct xyz as (cx & a & k & cy & i & -> & _ & -> & ->). exact IHy.
      - destruct yz as (cy & i & cu & -> & _ & ->). exact IHy.
    Qed.

    (* So is everything that can become the program counter *)
    Lemma ReachableExec_ok o m held0 :
      0 < CAPSIZE_BYTES -> In o owns -> MemOk m ->
      (forall c, held0 c -> CapOk (stackOf o) c) ->
      forall c, ReachableExec m held0 c -> CapOk (stackOf o) c.
    Proof.
      intros hpos hin hmem hH c [(cu & i & -> & _ & hr) | (y & hr & (s & cy & i & -> & ->))].
      - exact (ReachableCap_ok o m held0 hpos hin hmem hH _ hr).
      - exact (ReachableCap_ok o m held0 hpos hin hmem hH _ hr).
    Qed.

    (* An address a thread can reach is in its own stack or belongs to
       no thread *)
    Lemma ReachableAddr_ok o m held0 a p :
      0 < CAPSIZE_BYTES -> In o owns -> MemOk m ->
      (forall c, held0 c -> CapOk (stackOf o) c) ->
      ReachableAddr m held0 a p -> stackOf o a = true \/ NotThreadAddr a.
    Proof.
      intros hpos hin hmem hH (cu & i & hr & _ & ha).
      exact (okAddrs _ _ (ReachableCap_ok o m held0 hpos hin hmem hH _ hr) a ha).
    Qed.
  End Owns.
End ThreadInvariant.
