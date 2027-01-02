module

public import ProverAsm.Runtime.X64.DrainCause
public import Bridge.ProverAsm.Statement.Commit.X64
public import Bridge.ProverAsm.Statement.Runtime.Machine
public import ProverAsm.Runtime.X64.CallRule
public import ProverAsm.Runtime.Realize
import ProverAsm.Heavy

/-!
# The sink's step contract with the initializer's call split

`SinkCodeSteps` takes a call of `Once::call` as one step. The step writes the `OnceLock`, and two calls of the sink
can each be at the point where it can start. So `excl` is false there for two calls that could both allocate. The pool's
machine (`Safe`, `SegEnd`) has the call in parts: a begin, the closure's own code, `calloc`, and an end, with other
claims' moves between them. `SinkCodeStepsOnce` is the sink's contract for these parts.

What changes against `SinkCodeSteps`:

- **The runtime is the pool's ghost state** `γ` (`Ghost`), not a state that the call's entry fixes. `Rep` and `At` read
  it, because the block of an open call is live before the model has it.
- **`At` has the open call** (`Option OnceRun`). `Op l` says that a claim with the local state `l` has a call open, and
  `link` says that this is the same fact.
- **`seg`**: each step is one of the machine's (`RunStepIn`: an instruction, or `memcpy` and its kind). So `calloc` and
  `Once::call` are not steps inside a segment. A segment ends in the trusted ways, or in one of `SegEnd`'s: a shared
  load, `calloc`, the begin, the end, the return at once, or the wait. The field is told which words other claims hold.
- **`excl` has no exception.** The list `O` of `Once` words is gone. A call has the `OnceLock`'s bytes in its write set
  only while its own call is open.
- **`stable` and `keep` are for a whole segment of the other claim** (`OtherSinkSeg`), not for one step. The pool has no
  state between two steps of a segment, so it cannot give the premises for one step (`CodeSteps.stable`, `OtherSeg`).
- **`held`**: no set has a byte of a word on which a call is open.
- **The sets have bounds**, for the claim's own code around the call: `rdIn`, `wrIn`, and `words` for the atomic words.
  `sets`: they read only the RSP and the RDX of the call's entry.
- **An atomic end names its word** in the memory at the segment's start, and what the segment wrote. The words of `L`
  are apart from the `Once` words (`wordsOff`).
- **`later`**: a segment keeps the claim's later blocks ready, so the claim can call the sink on them.
- **`heap`**: a block of the job's heap is there in each memory, or it is a held block that lies in `Fresh`.
- **`Priv`**: the bytes that a call needs unchanged but are no job bytes: the block that `calloc` gave, before the end
  of the call puts it in the job's heap.
- **The live blocks are counted** (`known`), from a set `Base` of blocks that `init` starts with. While no call is open,
  each held block is in `Base` or in the job's heap. Only a segment of a claim with its call open makes a held block,
  and `stable` is told so. The job's heap keeps the blocks `H0` that it starts with (`old`).
- **`final` also speaks of `Fresh`**: the model's memory can hold any bytes there, so it can hold the machine's.
- **A call starts only if its stack is off a set `Bad`** of bytes (`start`). For the Merkle sink this is the hole.

`sinkStepsRealizedOnce_read` (`Commit/X64/Keep/RunSink.lean`) proves it for the Merkle sink. `codeSteps_of_sink`
(`SinkPool.lean`) gives the pool's steps from it.
-/

namespace ProverAsm.Contract.Commit

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

@[expose] public section

/-- A live block in no worker's own list: no claim can free it. -/
def HeldBlock (T : Nat) (γ : Ghost) (b : BitVec 64 × Nat) : Prop := b ∈ γ.rt.live ∧ ∀ v < T, b ∉ γ.tok v

/-- The byte `q` is in the GOT slot of a function that the sink's code calls: one that ends no segment, or `calloc`. The
slot of `__tls_get_addr` is not here, because the pool bars it to the claims. -/
def SinkGot [Host] (q : BitVec 64) : Prop :=
  ∃ l ∈ ["memcpy", "memmove", "memset", "bcmp", "calloc"], InRange (gotAddr l) 8 q

/-- **What a segment of a call does to memory and to the ghost state**, from `d` to `d'`: it is a step of worker `wk`
(`GhostStep`), no worker's own blocks change, it frees no byte, it maps no byte of the hole, and memory changes only in
the call's write set `W`, in the runtime's memory, in unmapped memory, and in the `Once` words `O`. -/
def SinkMove (wk : Nat) (O W : BitVec 64 → Prop) (γ γ' : Ghost) (d d' : DataMem) : Prop :=
  GhostStep wk γ γ' d d' ∧ γ'.tok = γ.tok ∧ (∀ q, γ'.gone q → γ.gone q) ∧
    (∀ p, InHole p → (d.get? p).isNone → (d'.get? p).isNone) ∧
    SameOutside d d' fun q ↦ W q ∨ γ.rt.own q ∨ (d.get? q).isNone ∨ ∃ a, O a ∧ InRange a 4 q

/-- **Another claim's segment**: `s'` is `s`, or the state after the steps of one segment of a call of a claim that is
concurrent with `c`. -/
def OtherSinkSeg {Loc : Type} (T n : Nat) (segs : Claim → Nat → List (List (DataMem × Loc → DataMem × Loc))) (c : Claim)
    (s s' : DataMem × (Claim → Loc)) : Prop :=
  s' = s ∨ ∃ c' i b, ClaimOf T n c' ∧ Concurrent c c' ∧ c'.start ≤ i ∧ i < c'.stop ∧
    s' = runSteps (((segs c' i).getD b []).map (liftStep c')) s

/-- Block `i` can be handed to the sink in the memory `d` of the model: the clauses of `start` on the model. -/
def BlockReady (j : SinkJob) (first k : Nat) (blk : Nat → List K) (i : Nat) (d : DataMem) : Prop :=
  j.Pre (first + i * 2 ^ k) (blk (first + i * 2 ^ k)) d ∧ ¬ j.Done d (first + i * 2 ^ k) ∧
    j.Fits k (first + i * 2 ^ k) (blk (first + i * 2 ^ k)).length d

/-- **The sink's code realizes its claims' steps, the initializer's call split.** The arguments are those of
`SinkCodeSteps`, but:

- `Base`: the held blocks at the start; `H0`: the job's heap there;
- `W`: the `Once` words whose calls are split, in place of `O`;
- `Op`: a claim with this local state has a call of `Once::call` open;
- `Priv`: the bytes that a call at a boundary needs unchanged besides its stack, its rows and the job's bytes. They are
  in a held block that is not the job's, so no other claim writes them (`priv`).

The sets `Rd` and `Wr` do not read the ghost state. `held` in `seg` is the set of the words that other claims hold, `Sh`
the bytes that a claim may share, `oR` and `oW` the others' sets: on the job's bytes they are the sets of calls at some
boundary. -/
structure SinkCodeStepsOnceTo [Host] (StpS : MachineState → Prop) (Bad : BitVec 64 → Prop) (Base : BitVec 64 × Nat → Prop)
    (H0 : List (BitVec 64 × Nat)) (exe : Executable) (rt : Runtime) (S : Nat) (sink : Sink) (j : SinkJob)
    (J : BitVec 64 → Prop) (H : DataMem → List (BitVec 64 × Nat)) (T n first k : Nat) (blk : Nat → List K)
    (L : DataMem → List (BitVec 64 × Nat)) (W : BitVec 64 → Prop) {Loc : Type}
    (steps : Claim → List (DataMem × Loc → DataMem × Loc))
    (bsteps : Claim → Nat → List (DataMem × Loc → DataMem × Loc)) (l0 : Claim → Loc) (Op : Loc → Prop)
    (Pre : DataMem → Prop) (Same : DataMem → DataMem → Prop)
    (Rep : DataMem → Ghost → DataMem × (Claim → Loc) → Prop) (Bl : Claim → Nat → Loc → Prop)
    (Rd Wr : Claim → Nat → MachineData → Nat → DataMem × (Claim → Loc) → BitVec 64 → Prop)
    (Priv : Claim → Nat → Nat → Option OnceRun → MachineState → BitVec 64 → Prop)
    (segs : Claim → Nat → List (List (DataMem × Loc → DataMem × Loc)))
    (At : Claim → Nat → MachineData → Nat → Ghost → Option OnceRun → MachineState → DataMem × (Claim → Loc) → Prop) :
    Prop where
  init : ∀ d γ, Pre d → GhostOk rt T γ d → (∀ b ∈ H d, HeldBlock T γ b) → (∀ b, HeldBlock T γ b → Base b) →
    H d = H0 → Rep d γ (d, l0)
  ghost : ∀ M γ s, Rep M γ s → GhostOk rt T γ M
  reads : ∀ M M' γ γ' s, Rep M γ s → GhostOk rt T γ' M' → (∀ b, HeldBlock T γ b → HeldBlock T γ' b) →
    (∀ b, HeldBlock T γ' b → HeldBlock T γ b) → (∀ q, JobByte J H M q → M'.get? q = M.get? q) → Rep M' γ' s
  final : ∀ M γ s, Rep M γ s → (∀ c, ¬ Op (s.2 c)) →
    ∃ d, Same d s.1 ∧ ∀ q, JobByte J H M q ∨ j.Fresh q → M.get? q = d.get? q
  known : ∀ M γ s, Rep M γ s → (∀ c, ¬ Op (s.2 c)) → ∀ b, HeldBlock T γ b → Base b ∨ b ∈ H M
  old : ∀ M γ s, Rep M γ s → ∀ b ∈ H0, b ∈ H M
  split : ∀ c, steps c = (List.range' c.start (c.stop - c.start)).flatMap (bsteps c)
  bl0 : ∀ c, Bl c c.start (l0 c)
  idle0 : ∀ c, ¬ Op (l0 c)
  flat : ∀ c i, (segs c i).flatten = bsteps c i
  start : ∀ c i γ m0 s, ClaimOf T n c → c.start ≤ i → i < c.stop →
    SinkCallAt rt S sink J H γ.rt (first + i * 2 ^ k) (blk (first + i * 2 ^ k)) m0 →
    RtFresh j γ.rt m0.dmem → (∀ q, scratchRet m0 S q → ¬ Bad q) →
    Rep m0.dmem γ s → Bl c i (s.2 c) → ¬ Op (s.2 c) → j.Inv s.1 →
    j.Pre (first + i * 2 ^ k) (blk (first + i * 2 ^ k)) s.1 →
    ¬ j.Done s.1 (first + i * 2 ^ k) → j.Fits k (first + i * 2 ^ k) (blk (first + i * 2 ^ k)).length s.1 →
    At c i m0 0 γ none ⟨m0, sink.entry⟩ s
  rep : ∀ c i m0 b γ on st s, At c i m0 b γ on st s → Rep st.data.dmem γ s
  link : ∀ c i m0 b γ on st s, At c i m0 b γ on st s →
    (Op (s.2 c) ↔ on ≠ none) ∧ ∀ o, on = some o → W (reg o.m .rdi)
  seg : ∀ c i m0 b γ on st s (tb : BitVec 64) (held Sh oR oW : BitVec 64 → Prop), b < (segs c i).length →
    At c i m0 b γ on st s →
    SinkSees rt S j J H (blk (first + i * 2 ^ k)) γ.rt m0 st.data.dmem →
    (∀ a, held a → ∃ c' i' m0' b' o st', Concurrent c c' ∧ At c' i' m0' b' γ (some o) st' s ∧ reg o.m .rdi = a) →
    (∀ c', Op (s.2 c') → c' = c ∨ ∃ i' m0' b' o st', Concurrent c c' ∧ At c' i' m0' b' γ (some o) st' s ∧
      held (reg o.m .rdi)) →
    (∀ a q, W a → InRange a 4 q → Sh q) →
    (∀ q, J q → oR q → ∃ c' i' m0' b' on' st', Concurrent c c' ∧ At c' i' m0' b' γ on' st' s ∧ Rd c' i' m0' b' s q) →
    (∀ q, J q → oW q → ∃ c' i' m0' b' on' st', Concurrent c c' ∧ At c' i' m0' b' γ on' st' s ∧ Wr c' i' m0' b' s q) →
    let s' := runSteps (((segs c i).getD b []).map (liftStep c)) s
    Eventually (RunStepIn exe rt.loose (Rd c i m0 b s) (Wr c i m0 b s))
      (fun st₁ ↦ StpS st₁ ∨
        (b + 1 < (segs c i).length ∧ ∃ x ∈ L st.data.dmem, AtomicAt exe [x] st₁ ∧
          _root_.step1 exe st₁ fun st' ↦ At c i m0 (b + 1) γ on st' s' ∧ GhostStep c.worker γ γ st.data.dmem st'.data.dmem ∧
            SameOutside st.data.dmem st'.data.dmem fun q ↦ Wr c i m0 b s q ∨ InRange x.1 x.2 q) ∨
        SegEnd exe (rt.at γ.rt) tb on (Rd c i m0 b s) (Wr c i m0 b s) oR oW held Sh StpS st₁ fun fr on' st' ↦
          (∀ q, ¬ fr q) ∧ ∃ γ', At c i m0 (b + 1) γ' on' st' s' ∧
            SinkMove c.worker W (Wr c i m0 b s) γ γ' st.data.dmem st'.data.dmem ∧
            (Op (s.2 c) ∨ ∀ b, HeldBlock T γ' b → HeldBlock T γ b)) st
  rdIn : ∀ c i m0 b s q, Rd c i m0 b s q → J q ∨ scratchRet m0 S q ∨
    InRange (reg m0 .rdx) (8 * (blk (first + i * 2 ^ k)).length) q ∨ SinkGot q
  wrIn : ∀ c i m0 b s q, Wr c i m0 b s q → J q ∨ scratchRet m0 S q
  sets : ∀ c i m0 m1 b s q, rspOf m0 = rspOf m1 → reg m0 .rdx = reg m1 .rdx →
    (Rd c i m0 b s q → Rd c i m1 b s q) ∧ (Wr c i m0 b s q → Wr c i m1 b s q)
  heap : ∀ M M0 γ s, Rep M γ s → ∀ x ∈ H M, x ∈ H M0 ∨
    (HeldBlock T γ x ∧ ∀ q, InRange x.1 x.2 q → j.Fresh q)
  words : ∀ M q, InWords (L M) q → JobByte J H M q
  wordsOff : ∀ M γ s q w, Rep M γ s → InWords (L M) q → W w → ¬ InRange w 4 q
  wordsRead : ∀ M M', (∀ q, JobByte J H M q → M'.get? q = M.get? q) → L M' = L M
  later : ∀ c i m0 b γ on st s i', ClaimOf T n c → c.start ≤ i → i < i' → i' < c.stop → At c i m0 b γ on st s →
    BlockReady j first k blk i' s.1 →
    BlockReady j first k blk i' (runSteps (((segs c i).getD b []).map (liftStep c)) s).1
  excl : ∀ c c' i i' m0 m0' b b' γ on on' st st' s q, Concurrent c c' →
    At c i m0 b γ on st s → At c' i' m0' b' γ on' st' s → Wr c i m0 b s q → JobByte J H s.1 q →
    ¬ Rd c' i' m0' b' s q ∧ ¬ Wr c' i' m0' b' s q
  held : ∀ c c' i i' m0 m0' b b' γ o on st st' s q, c' = c ∨ Concurrent c c' →
    At c i m0 b γ (some o) st s → At c' i' m0' b' γ on st' s → InRange (reg o.m .rdi) 4 q →
    ¬ Rd c' i' m0' b' s q ∧ ¬ Wr c' i' m0' b' s q
  priv : ∀ c i m0 b γ on st s q, At c i m0 b γ on st s → Priv c i b on st q →
    ¬ JobByte J H st.data.dmem q ∧ j.Fresh q ∧ ∃ x, HeldBlock T γ x ∧ InRange x.1 x.2 q
  atomicOnly : ∀ c i m0 b γ on st s q, At c i m0 b γ on st s → Rd c i m0 b s q ∨ Wr c i m0 b s q →
    ¬ InWords (L st.data.dmem) q
  keep : ∀ c i m0 b γ on st s s' q, At c i m0 b γ on st s → OtherSinkSeg T n segs c s s' →
    (Rd c i m0 b s q → Rd c i m0 b s' q) ∧ (Wr c i m0 b s q → Wr c i m0 b s' q)
  stable : ∀ c i m0 b γ γ' on st s s' M', At c i m0 b γ on st s → OtherSinkSeg T n segs c s s' → Rep M' γ' s' →
    (∀ b, HeldBlock T γ b → HeldBlock T γ' b) →
    ((∃ c', c' ≠ c ∧ Op (s.2 c')) ∨ ∀ b, HeldBlock T γ' b → HeldBlock T γ b) → KeptOff j.Fresh st.data.dmem M' →
    (∀ q, scratchRet m0 S q ∨ InRange (reg m0 .rdx) (8 * (blk (first + i * 2 ^ k)).length) q ∨
      Priv c i b on st q → M'.get? q = st.data.dmem.get? q) →
    (∀ b ∈ H M', b ∈ γ'.rt.live) →
    (∀ q, γ'.rt.own q → γ.rt.own q ∨ ¬ (scratchRet m0 S q ∨
      InRange (reg m0 .rdx) (8 * (blk (first + i * 2 ^ k)).length) q ∨ JobByte J H st.data.dmem q)) →
    RtFresh j γ'.rt M' →
    (∀ b ∈ H M', b ∈ H st.data.dmem ∨ ∀ q, InRange b.1 b.2 q → ¬ (scratchRet m0 S q ∨
      InRange (reg m0 .rdx) (8 * (blk (first + i * 2 ^ k)).length) q)) →
    At c i m0 b γ' on ⟨{ st.data with dmem := M' }, st.pc⟩ s'
  done : ∀ c i m0 γ on st s, At c i m0 (segs c i).length γ on st s →
    on = none ∧ st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
    SavedOff (fun q ↦ j.Fresh q ∧ ¬ InRange (reg m0 .rdx) (8 * (blk (first + i * 2 ^ k)).length) q) m0 st.data ∧
    st.data.df = false ∧ Bl c (i + 1) (s.2 c) ∧ ∀ b ∈ H st.data.dmem, b ∈ γ.rt.live

/-- `SinkCodeStepsOnceTo` with each stop entry as a stop. -/
abbrev SinkCodeStepsOnce [Host] := @SinkCodeStepsOnceTo _ AtStop

/-- **What the sink writes of the job's bytes is off `Ro`**, a set of bytes that other code reads: the segments' writes,
the words of the atomic instructions, and the `Once` words, which are the job's. The job's bytes also hold read-only
memory, such as a GOT slot, and that memory can be in `Ro`. -/
structure SinkWrites (S : Nat) (J Ro : BitVec 64 → Prop) (L : DataMem → List (BitVec 64 × Nat)) (W : BitVec 64 → Prop)
    {Loc : Type} (Rep : DataMem → Ghost → DataMem × (Claim → Loc) → Prop)
    (Wr : Claim → Nat → MachineData → Nat → DataMem × (Claim → Loc) → BitVec 64 → Prop) : Prop where
  wr : ∀ c i m0 b s q, Wr c i m0 b s q → (J q ∧ ¬ Ro q) ∨ scratchRet m0 S q
  words : ∀ M γ s q, Rep M γ s → InWords (L M) q → J q → ¬ Ro q
  once : ∀ a q, W a → InRange a 4 q → J q ∧ ¬ Ro q

/-- **The sink's code realizes its claims' steps with the initializer's call split**, for some representation, block
starts, access sets, segments and boundaries, for each set `Base` of blocks held at the start and each heap `H0`
there. Two more facts go with it, because the choice is hidden from the function that dispatches: each block has a
segment, and what the sink writes of the job's bytes is off `Ro` (`SinkWrites`). -/
def SinkStepsRealizedAt [Host] (StpS : MachineState → Prop) (Bad Ro : BitVec 64 → Prop) (exe : Executable) (rt : Runtime) (S : Nat)
    (sink : Sink) (j : SinkJob) (J : BitVec 64 → Prop) (H : DataMem → List (BitVec 64 × Nat)) (T n first k : Nat)
    (blk : Nat → List K) (L : DataMem → List (BitVec 64 × Nat)) (W : BitVec 64 → Prop) {Loc : Type}
    (steps : Claim → List (DataMem × Loc → DataMem × Loc)) (l0 : Claim → Loc) (Pre : DataMem → Prop)
    (Same : DataMem → DataMem → Prop) : Prop :=
  ∀ Base H0, ∃ bsteps Op Rep Bl Rd Wr Priv segs At, (∀ c i, 0 < (segs c i).length) ∧ SinkWrites S J Ro L W Rep Wr ∧
    SinkCodeStepsOnceTo StpS Bad Base H0 exe rt S sink j J H T n first k blk L W steps bsteps l0 Op Pre Same Rep Bl Rd Wr
      Priv segs At

/-- **`SinkStepsRealizedAt` for each cause of a refused request**, as the contract of the pool takes it (`EachCause`). The code stops only in `StpS`. -/
def SinkStepsRealizedOnceTo [Host] (StpS : MachineState → Prop) (Bad Ro : BitVec 64 → Prop) (exe : Executable) (rt : Runtime) (S : Nat)
    (sink : Sink) (j : SinkJob) (J : BitVec 64 → Prop) (H : DataMem → List (BitVec 64 × Nat)) (T n first k : Nat)
    (blk : Nat → List K) (L : DataMem → List (BitVec 64 × Nat)) (W : BitVec 64 → Prop) {Loc : Type}
    (steps : Claim → List (DataMem × Loc → DataMem × Loc)) (l0 : Claim → Loc) (Pre : DataMem → Prop)
    (Same : DataMem → DataMem → Prop) : Prop :=
  EachCause (fun h stop ↦ @SinkStepsRealizedAt h stop Bad Ro exe rt S sink j J H T n first k blk L W Loc steps l0 Pre Same) StpS

/-- `SinkStepsRealizedOnceTo` with each stop entry as a stop. -/
abbrev SinkStepsRealizedOnce [Host] := SinkStepsRealizedOnceTo AtStop

section
variable [Host] {Stp : MachineState → Prop} {Bad : BitVec 64 → Prop} {Base : BitVec 64 × Nat → Prop}
  {H0 : List (BitVec 64 × Nat)} {exe : Executable} {rt : Runtime} {S : Nat} {sink : Sink}
  {j : SinkJob} {J : BitVec 64 → Prop} {H : DataMem → List (BitVec 64 × Nat)} {T n first k : Nat}
  {blk : Nat → List K} {L : DataMem → List (BitVec 64 × Nat)} {W : BitVec 64 → Prop} {Loc : Type}
  {steps : Claim → List (DataMem × Loc → DataMem × Loc)}
  {bsteps : Claim → Nat → List (DataMem × Loc → DataMem × Loc)} {l0 : Claim → Loc} {Op : Loc → Prop}
  {Pre : DataMem → Prop} {Same : DataMem → DataMem → Prop} {Rep : DataMem → Ghost → DataMem × (Claim → Loc) → Prop}
  {Bl : Claim → Nat → Loc → Prop} {Rd Wr : Claim → Nat → MachineData → Nat → DataMem × (Claim → Loc) → BitVec 64 → Prop}
  {Priv : Claim → Nat → Nat → Option OnceRun → MachineState → BitVec 64 → Prop}
  {segs : Claim → Nat → List (List (DataMem × Loc → DataMem × Loc))}
  {At : Claim → Nat → MachineData → Nat → Ghost → Option OnceRun → MachineState → DataMem × (Claim → Loc) → Prop}

/-- The contract with a larger set of stops. -/
theorem SinkCodeStepsOnceTo.mono {Stp' : MachineState → Prop} (hs : ∀ st, Stp st → Stp' st)
    (h : SinkCodeStepsOnceTo Stp Bad Base H0 exe rt S sink j J H T n first k blk L W steps bsteps l0 Op Pre Same Rep Bl Rd Wr
      Priv segs At) :
    SinkCodeStepsOnceTo Stp' Bad Base H0 exe rt S sink j J H T n first k blk L W steps bsteps l0 Op Pre Same Rep Bl Rd Wr
      Priv segs At :=
  { h with
    seg := fun c i m b γ on st s tb held Sh oR oW h1 h2 h3 h4 h5 h6 h7 h8 ↦
      eventually_weaken _ _ _ _ (fun _ h ↦ h.imp (hs _) (.imp_right (SegEnd.mono_stop hs))) (h.seg c i m b γ on st s tb held Sh oR oW h1 h2 h3 h4 h5 h6 h7 h8) }

theorem SinkStepsRealizedOnceTo.mono {Stp' : MachineState → Prop} (hs : ∀ st, Stp st → Stp' st) {Ro : BitVec 64 → Prop}
    (h : SinkStepsRealizedOnceTo Stp Bad Ro exe rt S sink j J H T n first k blk L W steps l0 Pre Same) :
    SinkStepsRealizedOnceTo Stp' Bad Ro exe rt S sink j J H T n first k blk L W steps l0 Pre Same := EachCause.mono h hs

/-- **A call that has returned has none open**: `transform` can go on to the claim's next block, whose `start` asks for
this. -/
theorem SinkCodeStepsOnceTo.idle_done
    (h : SinkCodeStepsOnceTo Stp Bad Base H0 exe rt S sink j J H T n first k blk L W steps bsteps l0 Op Pre Same Rep Bl Rd Wr
      Priv segs At) {c : Claim} {i : Nat} {m0 : MachineData} {γ : Ghost} {on : Option OnceRun} {st : MachineState}
    {s : DataMem × (Claim → Loc)} (ha : At c i m0 (segs c i).length γ on st s) : ¬ Op (s.2 c) := fun ho ↦
  (h.link _ _ _ _ _ _ _ _ ha).1.mp ho (h.done _ _ _ _ _ _ _ ha).1

end

end

#guard_axioms SinkCodeStepsOnceTo.idle_done
#guard_axioms SinkStepsRealizedOnceTo.mono

end ProverAsm.Contract.Commit
