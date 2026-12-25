module

public import Bridge.ProverAsm.Statement.Commit.X64
public import ProverAsm.Heavy

/-!
# The sink's code realizes its claims' steps, with the frames a trampoline needs (`SinkCodeStepsIn`)

`SinkCodeSteps` (`Statement/Commit/X64.lean`) is the sink's part of `drain`'s `CodeSteps`. A trampoline that calls the
sink needs more of the sink's sets and boundaries than it states: a larger read set, or a boundary that depends on
the runtime's state in another way, still meets it. `SinkCodeStepsIn` is `SinkCodeSteps` with these facts, and with
`start` asked only of the calls whose stack is off the job's `Fresh` (`SinkCodeStepsOff`). It is an
obligation of each caller of `transform`, one clause of its entry's facts: no field is a premise of an end theorem.
It does not give the statement's `SinkStepsRealized`, which nothing in the proof of `transform` reads.

- `rdIn`, `wrIn'`: a call reads only the job's bytes `J`, its stack and return slot, its rows and the runtime's GOT
  slots, and writes only its stack and return slot and the bytes `Wj`: the job's bytes that a call may write, smaller
  than `J`, which may share constant tables with the trampoline. No set holds a byte of the job's heap (the Merkle
  flags are accessed by `xchgb` alone) or of the runtime;
- `setsAt`: the sets depend on the call's entry only through RSP and the rows' address, not on the runtime's state;
- `placed`: a step of the model writes only the job's bytes and its result's heap, keeps the heap's bytes, and puts
  new ones only in `Place`, while the heap is empty;
- `segRt`: `seg` from any runtime state that the call's precondition holds with at the boundary. The segment
  leaves the runtime in a state that keeps the live blocks, owns only what it owned or what was unmapped, has each new
  block live in the job's heap and made of such memory, and changes memory only as `RtLink` says;
- `stableAt`: `stable` with its premise on the runtime given as the call's precondition at the new memory;
- `later`: a claim's steps of a block keep its later blocks ready.
-/

namespace ProverAsm.Contract.Commit.SinkRealized

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

@[expose] public section

variable [Kraken.Labels]

/-- **The call's precondition at memory `M`**: `SinkCallAt` with the entry `m0`'s registers and the runtime at `σ₀`,
which could hand out only `Fresh` memory. -/
def CallAtM (rt : Runtime) (S : Nat) (sink : Sink) (j : SinkJob) (J : BitVec 64 → Prop)
    (H : DataMem → List (BitVec 64 × Nat)) (f : Nat) (xs : List K) (m0 : MachineData) (σ₀ : RtState) (M : DataMem) :
    Prop :=
  SinkCallAt rt S sink J H σ₀ f xs { m0 with dmem := M } ∧ RtFresh j σ₀ M

/-- **No byte of a call's sets is unmapped or the runtime's**, at any memory where the call's precondition holds: the
job's bytes, mapped there (`hJ`), the call's stack and rows, and the GOT slots. With `rdIn` and `wrIn'` it is so of
every read and write of `SinkCodeStepsIn`. -/
theorem CallAtM.sets_off {rt : Runtime} {S : Nat} {sink : Sink} {j : SinkJob} {J : BitVec 64 → Prop}
    {H : DataMem → List (BitVec 64 × Nat)} {f : Nat} {xs : List K} {m0 : MachineData} {σ₀ : RtState} {M : DataMem}
    (h : CallAtM rt S sink j J H f xs m0 σ₀ M) (hJ : ∀ q, J q → (M.get? q).isSome) {q : BitVec 64}
    (hq : J q ∨ scratchRet m0 S q ∨ InRange (reg m0 .rdx) (8 * xs.length) q ∨
      ∃ l ∈ runtimeSyms, InRange (gotAddr l) 8 q) : (M.get? q).isSome ∧ ¬ σ₀.own q := by
  obtain ⟨⟨⟨hs, -, -, ho, hg, -⟩, -, -, -, hx, -, -, -, hJo, -, -, hro, -⟩, -⟩ := h
  have base : ∀ {a : BitVec 64} {n : Nat}, InRange a n q → ∃ i < n, q = a + BitVec.ofNat 64 i := fun {a n} hq ↦
    ⟨_, hq, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega⟩
  rcases hq with hq | hq | hq | ⟨l, hl, hq⟩
  · exact ⟨hJ q hq, (hJo q hq).1⟩
  · refine ⟨?_, ho q hq⟩
    obtain ⟨i, hi, rfl⟩ := base hq
    exact hs.2.2 i hi
  · obtain ⟨i, hi, rfl⟩ := base hq
    have hlen : (xs.flatMap K.toBytes).length = 8 * xs.length := by
      clear hx hro hq hi
      induction xs with
      | nil => rfl
      | cons x xs ih =>
        rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
        simp only [K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes, List.length_map, List.length_range]
        omega
    refine ⟨?_, hro i hi⟩
    rw [hx.2 i (by rw [hlen]; exact hi)]
    rfl
  · obtain ⟨i, hi, rfl⟩ := base hq
    exact ⟨(hg.1 l hl).1.1 i hi, (hg.1 l hl).2.2 i hi⟩

/-- **What a segment does to the runtime and to memory**, from the runtime at `σ₀` and the memory `M` to `σ₁` and
`M'`, in a call entered at `m0` with `S` bytes of stack: the runtime holds at `σ₁` with the heap live, mapped memory
stays mapped, live blocks stay live, the runtime owns only what it owned or what was unmapped, each new live block is
in the heap and made of that memory, each heap block was in the heap or was not live, the heap keeps its blocks, and
memory changes only in the job's bytes, the call's stack, the heap's blocks and that memory. -/
structure RtLink (rt : Runtime) (S : Nat) (J : BitVec 64 → Prop) (H : DataMem → List (BitVec 64 × Nat))
    (m0 : MachineData) (σ₀ σ₁ : RtState) (M M' : DataMem) : Prop where
  rtAt : RtAt rt σ₁ M'
  live : ∀ b ∈ H M', b ∈ σ₁.live
  kept : Kept M M'
  keeps : KeepsLive σ₀ σ₁
  own : ∀ p, σ₁.own p → σ₀.own p ∨ (M.get? p).isNone
  born : ∀ b ∈ σ₁.live, b ∉ σ₀.live → b ∈ H M' ∧ ∀ p, InRange b.1 b.2 p → σ₀.own p ∨ (M.get? p).isNone
  old : ∀ b ∈ H M', b ∈ H M ∨ b ∉ σ₀.live
  mono : ∀ b ∈ H M, b ∈ H M'
  same : SameOutside M M' fun p ↦ J p ∨ scratchRet m0 S p ∨ HeapAt H M' p ∨ σ₀.own p ∨ (M.get? p).isNone

/-- The block of `2^k` rows from `f` is not done, fits and has its `Pre` for its rows `xs`. -/
def BlockReady (j : SinkJob) (k f : Nat) (xs : List K) (d : DataMem) : Prop :=
  ¬ j.Done d f ∧ j.Fits k f xs.length d ∧ j.Pre f xs d

/-- **`SinkCodeSteps` at the calls whose stack is off the job's `Fresh`**: the statement's `SinkCodeSteps`
(`Statement/Commit/X64.lean`, which documents the fields), but `start` also takes that no byte of the call's stack or
return slot is in `j.Fresh`, where the model places the blocks that a call allocates. Without it no sink that allocates
inside a claim meets `start` (`sinkCodeSteps_stack_conflict`, `Commit/X64/Keep/SinkConflict.lean`). `transform`'s proof
gives it at each call of the sink (`Call.hoOwn_own`), from its entry's facts (`TransformEntryAt.fresh`). -/
structure SinkCodeStepsOff (exe : Executable) (rt : Runtime) (S : Nat) (sink : Sink) (j : SinkJob)
    (J : BitVec 64 → Prop) (H : DataMem → List (BitVec 64 × Nat)) (T n first k : Nat) (blk : Nat → List K)
    (L : DataMem → List (BitVec 64 × Nat)) (O : List (BitVec 64 × Nat)) {Loc : Type}
    (steps : Claim → List (DataMem × Loc → DataMem × Loc))
    (bsteps : Claim → Nat → List (DataMem × Loc → DataMem × Loc)) (l0 : Claim → Loc)
    (Pre : DataMem → Prop) (Same : DataMem → DataMem → Prop)
    (Rep : DataMem → DataMem × (Claim → Loc) → Prop) (Bl : Claim → Nat → Loc → Prop)
    (Rd Wr : Claim → Nat → RtState → MachineData → Nat → DataMem × (Claim → Loc) → BitVec 64 → Prop)
    (segs : Claim → Nat → List (List (DataMem × Loc → DataMem × Loc)))
    (At : Claim → Nat → RtState → MachineData → Nat → MachineState → DataMem × (Claim → Loc) → Prop) :
    Prop where
  init : ∀ d, Pre d → Rep d (d, l0)
  reads : ∀ M M' s, Rep M s → Kept M M' → (∀ q, JobByte J H M q → M'.get? q = M.get? q) → Rep M' s
  final : ∀ M s, Rep M s → ∃ d, Same d s.1 ∧ ∀ q, JobByte J H M q → M.get? q = d.get? q
  split : ∀ c, steps c = (List.range' c.start (c.stop - c.start)).flatMap (bsteps c)
  bl0 : ∀ c, Bl c c.start (l0 c)
  flat : ∀ c i, (segs c i).flatten = bsteps c i
  start : ∀ c i σ m0 s, ClaimOf T n c → c.start ≤ i → i < c.stop →
    SinkCallAt rt S sink J H σ (first + i * 2 ^ k) (blk (first + i * 2 ^ k)) m0 →
    RtFresh j σ m0.dmem → (∀ q, scratchRet m0 S q → ¬ j.Fresh q) →
    Rep m0.dmem s → Bl c i (s.2 c) → j.Inv s.1 → j.Pre (first + i * 2 ^ k) (blk (first + i * 2 ^ k)) s.1 →
    ¬ j.Done s.1 (first + i * 2 ^ k) → j.Fits k (first + i * 2 ^ k) (blk (first + i * 2 ^ k)).length s.1 →
    At c i σ m0 0 ⟨m0, sink.entry⟩ s
  rep : ∀ c i σ m0 b st s, At c i σ m0 b st s → Rep st.data.dmem s
  seg : ∀ c i σ m0 b st s, b < (segs c i).length → At c i σ m0 b st s →
    let s' := runSteps (((segs c i).getD b []).map (liftStep c)) s
    Eventually (SegStepIn exe rt (Rd c i σ m0 b s) (Wr c i σ m0 b s))
      (fun st₁ ↦ AtStop st₁ ∨
        (b + 1 < (segs c i).length ∧ AtomicAt exe (L st₁.data.dmem) st₁ ∧ step1 exe st₁ (At c i σ m0 (b + 1) · s')) ∨
        At c i σ m0 (b + 1) st₁ s') st
  wrIn : ∀ c i σ m0 b s q, Wr c i σ m0 b s q →
    JobByte J H s.1 q ∨ scratchRet m0 S q ∨ (j.Fresh q ∧ ¬ HeapAt H s.1 q)
  excl : ∀ c c' i i' σ σ' m0 m0' b b' st st' s q, Concurrent c c' →
    At c i σ m0 b st s → At c' i' σ' m0' b' st' s → Wr c i σ m0 b s q → JobByte J H s.1 q →
    ¬ InWords O q → ¬ Rd c' i' σ' m0' b' s q ∧ ¬ Wr c' i' σ' m0' b' s q
  atomicOnly : ∀ c i σ m0 b st s q, At c i σ m0 b st s → Rd c i σ m0 b s q ∨ Wr c i σ m0 b s q →
    ¬ InWords (L st.data.dmem) q
  keep : ∀ c i σ m0 b st s s' q, At c i σ m0 b st s → OtherStep T n steps c s s' →
    (Rd c i σ m0 b s q → Rd c i σ m0 b s' q) ∧ (Wr c i σ m0 b s q → Wr c i σ m0 b s' q)
  stable : ∀ c i σ m0 b st s s' M', At c i σ m0 b st s → OtherStep T n steps c s s' → Rep M' s' →
    Kept st.data.dmem M' →
    (∀ q, scratchRet m0 S q ∨ InRange (reg m0 .rdx) (8 * (blk (first + i * 2 ^ k)).length) q →
      M'.get? q = st.data.dmem.get? q) →
    (∀ σ₀, RtAt rt σ₀ st.data.dmem → (∀ b ∈ H st.data.dmem, b ∈ σ₀.live) →
      ∃ σ₁, RtAt rt σ₁ M' ∧ (∀ b ∈ H M', b ∈ σ₁.live) ∧
        (∀ q, σ₁.own q → σ₀.own q ∨ ¬ (scratchRet m0 S q ∨
          InRange (reg m0 .rdx) (8 * (blk (first + i * 2 ^ k)).length) q ∨ JobByte J H st.data.dmem q)) ∧
        RtFresh j σ₁ M' ∧
        ∀ b ∈ H M', b ∈ H st.data.dmem ∨ ∀ q, InRange b.1 b.2 q → ¬ (scratchRet m0 S q ∨
          InRange (reg m0 .rdx) (8 * (blk (first + i * 2 ^ k)).length) q)) →
    At c i σ m0 b ⟨{ st.data with dmem := M' }, st.pc⟩ s'
  done : ∀ c i σ m0 st s, At c i σ m0 (segs c i).length st s →
    st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ Saved m0 st.data ∧ st.data.df = false ∧
    Bl c (i + 1) (s.2 c) ∧ ∃ σ', RtAt rt σ' st.data.dmem ∧ ∀ b ∈ H st.data.dmem, b ∈ σ'.live

/-- **The statement's `SinkCodeSteps` gives `SinkCodeStepsOff`**, which only asks `start` of fewer calls: every field of
the copy is the statement's, so a change of the statement that the copy does not follow stops this proof. -/
theorem _root_.ProverAsm.Statement.Commit.X64.SinkCodeSteps.toOff {exe : Executable} {rt : Runtime} {S : Nat}
    {sink : Sink} {j : SinkJob} {J : BitVec 64 → Prop} {H : DataMem → List (BitVec 64 × Nat)} {T n first k : Nat}
    {blk : Nat → List K} {L : DataMem → List (BitVec 64 × Nat)} {O : List (BitVec 64 × Nat)} {Loc : Type}
    {steps : Claim → List (DataMem × Loc → DataMem × Loc)}
    {bsteps : Claim → Nat → List (DataMem × Loc → DataMem × Loc)} {l0 : Claim → Loc} {Pre : DataMem → Prop}
    {Same : DataMem → DataMem → Prop} {Rep : DataMem → DataMem × (Claim → Loc) → Prop} {Bl : Claim → Nat → Loc → Prop}
    {Rd Wr : Claim → Nat → RtState → MachineData → Nat → DataMem × (Claim → Loc) → BitVec 64 → Prop}
    {segs : Claim → Nat → List (List (DataMem × Loc → DataMem × Loc))}
    {At : Claim → Nat → RtState → MachineData → Nat → MachineState → DataMem × (Claim → Loc) → Prop}
    (h : SinkCodeSteps exe rt S sink j J H T n first k blk L O steps bsteps l0 Pre Same Rep Bl Rd Wr segs At) :
    SinkCodeStepsOff exe rt S sink j J H T n first k blk L O steps bsteps l0 Pre Same Rep Bl Rd Wr segs At where
  init := h.init
  reads := h.reads
  final := h.final
  split := h.split
  bl0 := h.bl0
  flat := h.flat
  start c i σ m0 s hc h1 h2 hcall hf _ := h.start c i σ m0 s hc h1 h2 hcall hf
  rep := h.rep
  seg := h.seg
  wrIn := h.wrIn
  excl := h.excl
  atomicOnly := h.atomicOnly
  keep := h.keep
  stable := h.stable
  done := h.done

/-- **`SinkCodeStepsOff` with the frames that a trampoline needs** (see the module doc), the model's new heap blocks
in `Place`, the job's bytes that a call may write `Wj`. -/
structure SinkCodeStepsIn (exe : Executable) (rt : Runtime) (S : Nat) (sink : Sink) (j : SinkJob)
    (J : BitVec 64 → Prop) (H : DataMem → List (BitVec 64 × Nat)) (T n first k : Nat) (blk : Nat → List K)
    (L : DataMem → List (BitVec 64 × Nat)) (O : List (BitVec 64 × Nat)) (Place Wj : BitVec 64 → Prop) {Loc : Type}
    (steps : Claim → List (DataMem × Loc → DataMem × Loc))
    (bsteps : Claim → Nat → List (DataMem × Loc → DataMem × Loc)) (l0 : Claim → Loc)
    (Pre : DataMem → Prop) (Same : DataMem → DataMem → Prop)
    (Rep : DataMem → DataMem × (Claim → Loc) → Prop) (Bl : Claim → Nat → Loc → Prop)
    (Rd Wr : Claim → Nat → RtState → MachineData → Nat → DataMem × (Claim → Loc) → BitVec 64 → Prop)
    (segs : Claim → Nat → List (List (DataMem × Loc → DataMem × Loc)))
    (At : Claim → Nat → RtState → MachineData → Nat → MachineState → DataMem × (Claim → Loc) → Prop) :
    Prop extends SinkCodeStepsOff exe rt S sink j J H T n first k blk L O steps bsteps l0 Pre Same Rep Bl Rd Wr segs
      At where
  rdIn : ∀ c i σ m0 b s q, Rd c i σ m0 b s q → J q ∨ scratchRet m0 S q ∨
    InRange (reg m0 .rdx) (8 * (blk (first + i * 2 ^ k)).length) q ∨ ∃ l ∈ runtimeSyms, InRange (gotAddr l) 8 q
  wrIn' : ∀ c i σ m0 b s q, Wr c i σ m0 b s q → Wj q ∨ scratchRet m0 S q
  setsAt : ∀ c i σ σ' m0 m0', rspOf m0 = rspOf m0' → reg m0 .rdx = reg m0' .rdx → ∀ b s q,
    (Rd c i σ m0 b s q → Rd c i σ' m0' b s q) ∧ (Wr c i σ m0 b s q → Wr c i σ' m0' b s q)
  placed : ∀ c, ∀ f ∈ steps c, ∀ s : DataMem × Loc,
    SameOutside s.1 (f s).1 (fun p ↦ J p ∨ HeapAt H (f s).1 p) ∧ (∀ p, HeapAt H s.1 p → HeapAt H (f s).1 p) ∧
      ∀ p, HeapAt H (f s).1 p → HeapAt H s.1 p ∨ (Place p ∧ ∀ p', ¬ HeapAt H s.1 p')
  segRt : ∀ c i σ m0 b st s σ₀, ClaimOf T n c → c.start ≤ i → i < c.stop → b < (segs c i).length →
    At c i σ m0 b st s →
    CallAtM rt S sink j J H (first + i * 2 ^ k) (blk (first + i * 2 ^ k)) m0 σ₀ st.data.dmem →
    let s' := runSteps (((segs c i).getD b []).map (liftStep c)) s
    let Q := fun st₂ : MachineState ↦ At c i σ m0 (b + 1) st₂ s' ∧
      ∃ σ₁, RtLink rt S J H m0 σ₀ σ₁ st.data.dmem st₂.data.dmem
    Eventually (SegStepIn exe rt (Rd c i σ m0 b s) (Wr c i σ m0 b s))
      (fun st₁ ↦ AtStop st₁ ∨
        (b + 1 < (segs c i).length ∧ AtomicAt exe (L st₁.data.dmem) st₁ ∧ step1 exe st₁ Q) ∨ Q st₁) st
  stableAt : ∀ c i σ m0 b st s s' M' σ₁, At c i σ m0 b st s → OtherStep T n steps c s s' → Rep M' s' →
    Kept st.data.dmem M' →
    (∀ q, scratchRet m0 S q ∨ InRange (reg m0 .rdx) (8 * (blk (first + i * 2 ^ k)).length) q →
      M'.get? q = st.data.dmem.get? q) →
    CallAtM rt S sink j J H (first + i * 2 ^ k) (blk (first + i * 2 ^ k)) m0 σ₁ M' →
    At c i σ m0 b ⟨{ st.data with dmem := M' }, st.pc⟩ s'
  later : ∃ Q : DataMem × (Claim → Loc) → Prop, (∀ d, Pre d → Q (d, l0)) ∧
    (∀ c, c.stop ≤ n → ∀ f ∈ steps c, ∀ s, Q s → Q (liftStep c f s)) ∧
    ∀ c i i', c.stop ≤ n → c.start ≤ i → i < i' → i' < c.stop → ∀ f ∈ bsteps c i, ∀ s, Q s →
      BlockReady j k (first + i' * 2 ^ k) (blk (first + i' * 2 ^ k)) s.1 →
        BlockReady j k (first + i' * 2 ^ k) (blk (first + i' * 2 ^ k)) (liftStep c f s).1

/-- **The sink's code realizes its claims' steps, with the frames a trampoline needs**: `SinkCodeStepsIn` for some
representation, block starts, access sets, segments and boundaries. -/
def SinkStepsRealizedIn (exe : Executable) (rt : Runtime) (S : Nat) (sink : Sink) (j : SinkJob)
    (J : BitVec 64 → Prop) (H : DataMem → List (BitVec 64 × Nat)) (T n first k : Nat) (blk : Nat → List K)
    (L : DataMem → List (BitVec 64 × Nat)) (O : List (BitVec 64 × Nat)) (Place Wj : BitVec 64 → Prop) {Loc : Type}
    (steps : Claim → List (DataMem × Loc → DataMem × Loc)) (l0 : Claim → Loc) (Pre : DataMem → Prop)
    (Same : DataMem → DataMem → Prop) : Prop :=
  ∃ bsteps Rep Bl Rd Wr segs At, SinkCodeStepsIn exe rt S sink j J H T n first k blk L O Place Wj steps bsteps l0 Pre
    Same Rep Bl Rd Wr segs At

end

#guard_axioms CallAtM.sets_off
#guard_axioms ProverAsm.Statement.Commit.X64.SinkCodeSteps.toOff

end ProverAsm.Contract.Commit.SinkRealized
