module

public import ProverAsm.Contract.Prove.ReadyState
import ProverAsm.Heavy

/-!
# The return of a call, with the statics in its frame

`Returns` (`Bridge/ProverAsm/Statement/Prove.lean`) lets a call change the output, the stack, the runtime's memory and
bytes that were unmapped. `ReturnsWarm` is the same text with one more set of bytes, `ReturnW`, and one more conclusion,
`LeftBy`. The trusted text does not have them.

**`ReturnW` is not a parameter that a caller chooses.** The state at the entry fixes it. It has three parts:

- `returnStatics`: sixteen writable statics of the pinned program, whole;
- `returnLocals`: three thread-locals of the calling thread;
- `PoolSt.mem`: the storage of the pool that an earlier call set up, or the calling thread's scratch line.

It is not part of the runtime's memory (`σ.own`). These writable objects are NOT in it, so a return keeps them:
`GLOBAL_PANIC_COUNT` and `LOCAL_PANIC_COUNT` (written only after a panic), the dispatcher's `IN_TASK` and `WORKER_ID`
(`0` at both ends), `TABLES`' buffers once built, and `std`'s lock of `stderr`.

- `frame_rest`: outside `ReturnW` the frame is that of `Returns`.
- `frame_of_returns`: a run with the frame of `Returns` has this one, for each statics' memory.
- `topology_returnW`: `TOPOLOGY`'s bytes are in `ReturnW`. `late_returnW`: so is all that the pool's threads write.
- `returnW_fixed`, `returnW_call`: no byte of the immutable image and none of the call's objects is in it.
- `left_ready`: a return gives `LeftReady`. `next_warm`: so a next legal call has `WarmPre` again.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement (Input InputAt OutputAt EntryPre OutRegion AtAllocFailure)
open ProverAsm.Statement.Commit.X64 (InRegions Scratches PoolReady)
open ProverAsm.Statement.Build.X64 (gPowTablesLabel)

@[expose] public section

/-! ## The bytes -/

/-- **The writable statics that a call may change**, with their sizes. In the order of the list: `TOPOLOGY`, `POOL`,
`g_pow`'s `TABLES`, `bounded_dlog`'s `TABLE`, `MIN` and `DLSYM` of the thread's stack size, `ENV_LOCK`,
`STATX_SAVED_STATE`, `OS_FUNCTIONS`, `getrandom`'s `DEVICE`, `GETRANDOM_AVAILABLE` and `GRND_INSECURE_AVAILABLE`, and
`startStatics`: the counter of thread ids, the key of the destructors, and the two locks of the guard pages' table. -/
def returnStatics : List (Label × Nat) :=
  [(topologyLabel, 24), (poolLabel, 16), (gPowTablesLabel, 56), (dlogTableLabel, 664), (spawnMinLabel, 8),
    (minStackDlsymLabel, 8), (envLockLabel, 12), (statxStateLabel, 1), (hrkOsFunctions, 8), (hrkDevice, 8),
    (hrkAvail, 1), (hrkInsecure, 1)] ++ startStatics

/-- **The calling thread's thread-locals that a call may change**: `SCRATCH`, `KEYS` and `SPAWN_HOOKS`. -/
def returnLocals : List (Label × Nat) :=
  [(scratchDtpoffLabel, scratchCellBytes), (keysDtpoffLabel, 24), (spawnHooksDtpoffLabel, 16)]

/-- Prove's and Execute's images list all of them. -/
theorem returnStatics_execute : ∀ l ∈ returnStatics, l ∈ executeImage.statics := by decide +kernel

theorem returnLocals_execute : ∀ l ∈ returnLocals, l ∈ executeImage.locals := by decide +kernel

/-- The image lists the statics and the thread-locals of the frame. -/
structure HasReturn (I : Image) : Prop where
  statics : ∀ l ∈ returnStatics, l ∈ I.statics
  locals : ∀ l ∈ returnLocals, l ∈ I.locals

/-- **The pool at the entry**: before its first use, with the calling thread's scratch line, or set up by an earlier
call, with `T` threads, the `Pool` at `pool`, the workers' array at `wp` and the threads' scratches `sc`. -/
inductive PoolSt where
  | cold (line : BitVec 64 × Nat)
  | warm (T : Nat) (pool wp : BitVec 64) (sc : Scratches)

section
variable [Kraken.Labels]

/-- `P` is the pool's state in the memory `d`: the statics, the thread-locals and the runtime's state `σ` say so. -/
def PoolSt.At (σ : RtState) (tb cell : BitVec 64) (off : Nat) (d : DataMem) : PoolSt → Prop
  | .cold line => PoolUninit d ∧ TlsScratch σ 1 (fun _ ↦ tb) off (fun _ ↦ line) d
  | .warm T pool wp sc => sc.tbs 0 = tb ∧ sc.off = off ∧ PoolReady σ T pool wp cell sc d

/-- **The storage of the pool**, the byte `p` of it: before the first use the calling thread's scratch line; after it
the `Pool`, the workers' array and the parker words (`PoolMem`), the threads' scratches, the workers' thread-local
words, and the threads' own part of what a worker's late start writes (`LateOwn`). The rest of that, `startStatics`, is
in `returnStatics`. -/
def PoolSt.mem (σ : RtState) (d : DataMem) : PoolSt → BitVec 64 → Prop
  | .cold line, p => InRange (lineBlock line).1 (lineBlock line).2 p
  | .warm T pool wp sc, p => PoolMem pool wp T d p ∨ InRegions (sc.regions T) p ∨
      (∃ i, 0 < i ∧ i < T ∧ ThreadWord sc.tbs i p) ∨ 2 ≤ T ∧ LateOwn σ T sc.tbs p

/-- **The statics' memory in the frame of a return**, at an entry with the memory `d` and the pool at `P`. -/
def ReturnW (σ : RtState) (tb : BitVec 64) (P : PoolSt) (d : DataMem) (p : BitVec 64) : Prop :=
  InRegions (returnStatics.map fun l ↦ (addrOf l.1, l.2)) p ∨
    InRegions (returnLocals.map fun l ↦ (tb + addrOf l.1, l.2)) p ∨ P.mem σ d p

end

section
variable [Host] {I : Image} {rt : Runtime} {σ σ' : RtState} {tb cell : BitVec 64} {off n unit : Nat}
  {R M M' : BitVec 64 → Prop} {buf : BitVec 64} {cap : Nat} {m mr : MachineData} {d d' : DataMem} {P : PoolSt}

/-- **`TOPOLOGY` is in the frame.** -/
theorem topology_returnW {p : BitVec 64} (h : InRange (addrOf topologyLabel) 24 p) : ReturnW σ tb P d p :=
  .inl ⟨(addrOf topologyLabel, 24), List.mem_map.mpr ⟨(topologyLabel, 24), (by decide +kernel), rfl⟩, h⟩

/-- **All that the pool's threads write is in the frame.** -/
theorem late_returnW {T : Nat} {pool wp : BitVec 64} {sc : Scratches} (hT : 2 ≤ T) {p : BitVec 64}
    (h : LateMem σ T sc.tbs p) : ReturnW σ tb (.warm T pool wp sc) d p := by
  rcases lateMem_iff.mp h with h | ⟨l, hl, h⟩
  · exact .inr (.inr (.inr (.inr (.inr ⟨hT, h⟩))))
  · exact .inl ⟨(addrOf l.1, l.2), List.mem_map.mpr ⟨l, List.mem_append_right _ hl, rfl⟩, h⟩

omit [Host] in
/-- **Outside the statics' memory the frame is that of `Returns`**: a byte that is not in `W` and that `Returns` keeps
is kept. The second premise is the frame's text in `Statement/Prove.lean`. -/
theorem frame_rest {own W : BitVec 64 → Prop} (h : SameOutside m.dmem d' (RetFrame n unit own W buf cap m))
    {p : BitVec 64} (hW : ¬ W p) (hp : ¬ (OutRegion (reg m .rsi) buf cap unit p ∨
      InRange (rspOf m - BitVec.ofNat 64 n) n p ∨ own p ∨ (m.dmem.get? p).isNone)) : d'.get? p = m.dmem.get? p :=
  h p fun hx => hp (hx.imp_right fun hx => hx.imp_right fun hx => hx.imp_right fun hx => hx.resolve_left hW)

omit [Host] in
/-- **A run with the frame of `Returns` has the new one.** -/
theorem frame_of_returns {own W : BitVec 64 → Prop} (h : SameOutside m.dmem d' (fun p ↦
      OutRegion (reg m .rsi) buf cap unit p ∨ InRange (rspOf m - BitVec.ofNat 64 n) n p ∨ own p ∨
        (m.dmem.get? p).isNone)) : SameOutside m.dmem d' (RetFrame n unit own W buf cap m) :=
  fun p hp => h p fun hx => hp (hx.imp_right fun hx => hx.imp_right fun hx => hx.imp_right .inr)

/-! ## What is not in it -/

/-- **No byte of the immutable image is in the statics' memory.** -/
theorem returnW_fixed (h : CallImage I σ tb off n unit R buf cap m) (hI : HasReturn I) (hs : MemSafe I σ M)
    (hP : ∀ p, P.mem σ m.dmem p → M p) :
    ∀ r ∈ I.fixed, ∀ q, InRange r.1 r.2 q → ¬ ReturnW σ tb P m.dmem q := by
  intro r hr q hq hw
  rcases hw with ⟨w, hw, hin⟩ | ⟨w, hw, hin⟩ | hw
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hw
    exact h.link.off r hr (addrOf l.1, l.2) (List.mem_map.mpr ⟨l, hI.statics l hl, rfl⟩) q hq hin
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hw
    exact h.held.cellsOff r (List.mem_append_left _ hr) (tb + addrOf l.1, l.2)
      (List.mem_map.mpr ⟨l, hI.locals l hl, rfl⟩) q hq hin
  · exact (hs q (hP q hw)).2.2 ⟨r, List.mem_append_left _ hr, hq⟩

/-- **No byte of the call's objects is in the statics' memory**: the input, the output, its buffer and the stack. -/
theorem returnW_call (h : CallImage I σ tb off n unit R buf cap m) (hI : HasReturn I)
    (hM : ∀ p, CallByte n unit R buf cap m p → ¬ M p) (hP : ∀ p, P.mem σ m.dmem p → M p) {p : BitVec 64}
    (hp : CallByte n unit R buf cap m p) : ¬ ReturnW σ tb P m.dmem p := by
  rintro (⟨w, hw, hin⟩ | ⟨w, hw, hin⟩ | hw)
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hw
    exact ((h.held.held (addrOf l.1, l.2) (List.mem_append_right _
      (List.mem_map.mpr ⟨l, hI.statics l hl, rfl⟩))).2 p hin).2.2 hp
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hw
    exact ((h.held.cells (tb + addrOf l.1, l.2) (List.mem_map.mpr ⟨l, hI.locals l hl, rfl⟩)).2 p hin).2.2 hp
  · exact hM p hp (hP p hw)

/-- **The ready state fixes the pool's state**, and its storage is in the statics' memory. -/
theorem ReadyState.poolSt (h : ReadyState σ tb cell off M d) :
    ∃ P : PoolSt, P.At σ tb cell off d ∧ ∀ p, P.mem σ d p → M p := by
  rcases h.pool with h | ⟨T, pool, wp, sc, h1, h2, h3, -, h4⟩
  · obtain ⟨line, h1, h2⟩ := h.scratch
    exact ⟨.cold line, ⟨h.once, h1⟩, fun p hp => (h2 p hp).1⟩
  · refine ⟨.warm T pool wp sc, ⟨h1, h2, h3⟩, fun p hp => (h4 p ?_).1⟩
    rcases hp with hp | hp | ⟨i, -, hi, hp⟩ | hp
    · exact .inl hp
    · exact .inr (.inl hp)
    · exact .inr (.inr (.inl ⟨i, hi, hp⟩))
    · exact .inr (.inr (.inr hp))

/-! ## What a return leaves -/

/-- **What the run must establish at a return** `mr` of a call from `m`: the runtime's own state `σ'`, the statics ready
with their memory `M'` safe, the image and the thread-locals mapped and off the runtime, the hole unmapped, and growth
only from what the runtime or the statics (`M`) held, or from bytes that were unmapped. -/
structure LeftCore (I : Image) (rt : Runtime) (σ σ' : RtState) (tb cell : BitVec 64) (off : Nat)
    (M M' : BitVec 64 → Prop) (m mr : MachineData) : Prop where
  run : RtAt rt σ' mr.dmem
  ready : ReadyState σ' tb cell off M' mr.dmem
  safe : MemSafe I σ' M'
  image : ∀ r ∈ (I.fixed ++ I.writable) ++ I.cells tb, Mapped mr.dmem r.1 r.2 ∧
    ∀ q, InRange r.1 r.2 q → ¬ σ'.own q ∧ ∀ b ∈ σ'.live, ¬ InRange b.1 b.2 q
  hole : HoleUnmapped mr.dmem
  own : ∀ p, σ'.own p → σ.own p ∨ M p ∨ (m.dmem.get? p).isNone
  mem : ∀ p, M' p → σ.own p ∨ M p ∨ (m.dmem.get? p).isNone
  live : ∀ b ∈ σ'.live, ∀ p, InRange b.1 b.2 p →
    (∃ b ∈ σ.live, InRange b.1 b.2 p) ∨ σ.own p ∨ M p ∨ (m.dmem.get? p).isNone

/-- `LeftCore` for some runtime state and statics' memory. -/
def LeftBy (I : Image) (rt : Runtime) (σ : RtState) (tb cell : BitVec 64) (off : Nat) (M : BitVec 64 → Prop)
    (m mr : MachineData) : Prop := ∃ σ' M', LeftCore I rt σ σ' tb cell off M M' m mr

end

theorem executeImage_return : HasReturn executeImage := ⟨returnStatics_execute, returnLocals_execute⟩

theorem proveImage_return : HasReturn proveImage where
  statics l hl := execute_sub_prove.statics (returnStatics_execute l hl)
  locals l hl := execute_sub_prove.locals (returnLocals_execute l hl)

/-! ## The call -/

section
variable [Host]

/-- **The premise of a legal call, cold or warm**, at given witnesses: `EntryPre`, the runtime's contracts, the
immutable image, the ready state with its memory `M` safe and off the call's objects, and the pool's state `P`. -/
structure WarmPre (I : Image) (S Sw n unit : Nat) (x : Input) (R : BitVec 64 → Prop) (buf : BitVec 64) (cap : Nat)
    (m : MachineData) (retAddr : Int64) (rt : Runtime) (σ : RtState) (tb cell : BitVec 64) (off : Nat)
    (M : BitVec 64 → Prop) (P : PoolSt) : Prop where
  entry : EntryPre S Sw n unit x R σ.own buf cap m retAddr
  contracts : RuntimeContracts rt S Sw tb cell off
  image : CallImage I σ tb off n unit R buf cap m
  ready : ReadyState σ tb cell off M m.dmem
  safe : MemSafe I σ M
  apart : ∀ p, CallByte n unit R buf cap m p → ¬ M p
  pool : P.At σ tb cell off m.dmem
  poolMem : ∀ p, P.mem σ m.dmem p → M p

/-- **The return of a call, with the statics in its frame.** The text of `Returns`, with `ReturnW` in the frame, the
runtime's memory `σ.own`, and `LeftBy`. -/
def ReturnsWarm (I : Image) (rt : Runtime) (σ : RtState) (tb cell : BitVec 64) (off : Nat) (M : BitVec 64 → Prop)
    (P : PoolSt) (entry : Label) (stackSize unit : Nat) (buf : BitVec 64) (cap : Nat) (initState : MachineData)
    (retAddr : Int64) (post : MachineData → Prop) : Prop :=
  Eventually (step1 Host.exe)
    (fun st ↦
      (st.pc = retAddr ∧ rspOf st.data = rspOf initState + 8#64 ∧ post st.data ∧
        Saved initState st.data ∧ st.data.df = false ∧
        SameOutside initState.dmem st.data.dmem (fun p ↦
          OutRegion (reg initState .rsi) buf cap unit p ∨
            InRange (rspOf initState - BitVec.ofNat 64 stackSize) stackSize p ∨ σ.own p ∨
            ReturnW σ tb P initState.dmem p ∨ (initState.dmem.get? p).isNone) ∧
        LeftBy I rt σ tb cell off M initState st.data) ∨
      AtAllocFailure st)
    ⟨initState, Kraken.label! entry⟩

variable {I : Image} {rt : Runtime} {σ : RtState} {tb cell : BitVec 64} {off S Sw n unit n' unit' : Nat}
  {x x' : Input} {R R' M : BitVec 64 → Prop} {buf buf' : BitVec 64} {cap cap' : Nat} {m0 mr m : MachineData}
  {retAddr retAddr' : Int64} {P : PoolSt}

/-- **A return gives the warm state**: with the frame, the static bytes and the loader's words are in place too. -/
theorem left_ready {σ' : RtState} {M' : BitVec 64 → Prop} (h : CallImage I σ tb off n unit R buf cap m0)
    (hI : HasReturn I) (hs : MemSafe I σ M) (hP : ∀ p, P.mem σ m0.dmem p → M p)
    (hf : SameOutside m0.dmem mr.dmem (RetFrame n unit σ.own (ReturnW σ tb P m0.dmem) buf cap m0))
    (hl : LeftCore I rt σ σ' tb cell off M M' m0 mr) : LeftReady I rt σ' tb cell off M' mr := by
  obtain ⟨h1, h2⟩ := h.after hf (returnW_fixed h hI hs hP)
  exact ⟨hl.run, hl.ready, hl.safe, h1, h2, hl.image, hl.hole⟩

/-- **Two calls in a row.** A legal call from `m0` that returned at `mr` with the frame and `LeftBy`, and a next state
`m` that keeps the mapped bytes and what the runtime and the statics hold, with the next call's objects in place and off
all that: the next call is legal again, for the state that the first one left.

`Witness/WarmProve.lean` has a state with two threads that meets the premise, but for `RuntimeContracts`. -/
theorem next_warm (h : WarmPre I S Sw n unit x R buf cap m0 retAddr rt σ tb cell off M P) (hI : HasReturn I)
    (hstat : HasStatics I)
    (hf : SameOutside m0.dmem mr.dmem (RetFrame n unit σ.own (ReturnW σ tb P m0.dmem) buf cap m0))
    (hl : LeftBy I rt σ tb cell off M m0 mr) :
    ∃ σ' M', LeftCore I rt σ σ' tb cell off M M' m0 mr ∧
      (Kept mr.dmem m.dmem → (∀ p, Held I σ' tb M' p → m.dmem.get? p = mr.dmem.get? p) →
        (∀ p, CallByte n' unit' R' buf' cap' m p → ¬ Held I σ' tb M' p) → S ≤ n' →
        InputAt R' m.dmem (reg m .rdi) x' → OutputAt m.dmem (reg m .rsi) buf' cap' unit' → StackOk m n' →
        (rspOf m).toNat % 16 = 8 → m.df = false →
        BytesAt m.dmem (rspOf m)
          (LeanVM.Protocol.KeccakHash.wordBytes (UInt64.ofBitVec retAddr'.toBitVec)) →
        (∀ p, R' p → ¬ InRange (reg m .rsi) 32 p ∧ ¬ InRange buf' (unit' * cap') p ∧ ¬ scratchRet m n' p) →
        (∀ p, InRange (reg m .rsi) 32 p → ¬ InRange buf' (unit' * cap') p ∧ ¬ scratchRet m n' p) →
        (∀ p, InRange buf' (unit' * cap') p → ¬ scratchRet m n' p) → NoNonCanonical m.dmem →
        ∃ P', WarmPre I S Sw n' unit' x' R' buf' cap' m retAddr' rt σ' tb cell off M' P') := by
  obtain ⟨σ', M', hl⟩ := hl
  refine ⟨σ', M', hl, fun hk hag hobj hS hin hout hst halign hdf hret hR hO hB hnc => ?_⟩
  have hr := left_ready h.image hI h.safe h.poolMem hf hl
  have hc := h.image.held
  obtain ⟨h1, h2, h3⟩ := next_call h.contracts hr h.image.link hc.cellsNoWrap hc.cellsGot hc.cellsOff hc.cellsApart
    hstat.statics hk hag hobj hS hin hout hst halign hdf hret hR hO hB hnc
  obtain ⟨P', hP, hm⟩ := h3.poolSt
  exact ⟨P', h1, h.contracts, h2, h3, hl.safe, fun p hp hM => hobj p hp (.inr (.inl hM)), hP, hm⟩

end

end

#guard_axioms frame_rest
#guard_axioms frame_of_returns
#guard_axioms topology_returnW
#guard_axioms late_returnW
#guard_axioms returnW_fixed
#guard_axioms returnW_call
#guard_axioms left_ready
#guard_axioms proveImage_return
#guard_axioms next_warm

end ProverAsm.Contract.Prove.EntryImage
