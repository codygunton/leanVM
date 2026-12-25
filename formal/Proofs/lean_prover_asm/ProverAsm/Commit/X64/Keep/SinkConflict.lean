module

public import Bridge.ProverAsm.Statement.Commit.X64
public import ProverAsm.Heavy

/-!
# Two conflicts of `SinkCodeSteps` for a sink that allocates inside a claim

## The atomic words that a claim allocates (Decision 21)

`SinkCodeSteps` asks of the access sets `Rd`, `Wr` and of the atomic words `L`:

- `seg`: every step of a segment before its last atomic access is a `SegStepIn` step within the sets. A step at
  `calloc` (`LeafCallIn`) has every byte that the runtime owns or that is unmapped in `Wr`; a step at `Once::call`
  (`OnceCallIn`) has the closure's writes in `Wr`, `calloc`'s among them;
- `keep`: another claim's step keeps the sets;
- `stable`: another claim's step keeps the boundary, at the memory it leaves;
- `atomicOnly`: no set holds a byte of a word of `L`, in the boundary's memory.

If another claim's step makes one of those bytes a byte of a word of `L`, these four fields contradict each other
(`sinkCodeSteps_conflict`). For the Merkle sink the byte is one of the claim flags: the first claim to complete the
`OnceLock` allocates them with `calloc`, and every claim then accesses them by `xchgb`, so they are words of `L`.

The theorem is for every realization: every `Rep`, `Bl`, `Rd`, `Wr`, `segs` (so every cut of the claim's steps),
`At`, `L` and `O`. Its premises on the run are about the program only: `RunsTo` is a run that every step of the
trusted relation follows, and `Grants` is a state from which every step of the relation has the byte in `Wr`.
`grants_calloc` and `grants_once` prove `Grants` at `calloc`'s entry and at `Once::call`'s from the text of
`LeafCallIn` and `OnceCallIn`. They take the program to hold no code at these entries (`hno`): the C library and std
are not of the prover's assembly. The premise `Interferes` is the other claim's step.

## The stack and the model's heap

`SinkCodeSteps.start` puts the call's stack off the job's heap in the machine's memory (`SinkCallAt`), and does not say
that it is off `j.Fresh`, where the model places the blocks a call allocates. So it admits two concurrent calls whose
stacks both hold a byte `q` where the model will place a block. Both calls write their stacks, so `q` is in both write
sets (`grants_once_stack`); `keep` and `stable` keep both boundaries and sets across a third claim's step that puts `q`
in the model's heap; then `excl` forbids them (`sinkCodeSteps_stack_conflict`). The premise `∀ q, scratchRet m0 S q →
¬ j.Fresh q` in `start` removes the case: `SinkCodeStepsIn.start`, the sink condition of `transform`'s proof, has it.

This module is evidence for the two decisions. No other module imports it.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

@[expose] public section

/-- A confined step relation: a step's reads, its writes, the state, the post. -/
abbrev StepIn : Type :=
  (BitVec 64 → Prop) → (BitVec 64 → Prop) → MachineState → (MachineState → Prop) → Prop

section
variable [Kraken.Labels] {exe : Executable} {tr : StepIn} {ra : Int64}

/-- **`s'` is an outcome of every step from `s`**: of the relation `tr`, whatever its sets, and of the plain step
`step1`. -/
def StepsTo (exe : Executable) (tr : StepIn) (s s' : MachineState) : Prop :=
  (∀ Rd Wr P, tr Rd Wr s P → P s') ∧ ∀ P, step1 exe s P → P s'

/-- **A run from `s` to `t` that every step follows** (`StepsTo`), none of its states a stop entry or at the return
address `ra`. -/
inductive RunsTo (exe : Executable) (tr : StepIn) (ra : Int64) : MachineState → MachineState → Prop
  | refl (s : MachineState) : ¬ AtStop s → s.pc ≠ ra → RunsTo exe tr ra s s
  | head {s s' t : MachineState} : ¬ AtStop s → s.pc ≠ ra → StepsTo exe tr s s' → RunsTo exe tr ra s' t →
      RunsTo exe tr ra s t

/-- **Every step from `s` may write `q`**: the byte `q` is in the write set of each step of `tr` from `s`. -/
def Grants (tr : StepIn) (q : BitVec 64) (s : MachineState) : Prop := ∀ Rd Wr P, tr Rd Wr s P → Wr q

theorem RunsTo.start {s t : MachineState} (h : RunsTo exe tr ra s t) : ¬ AtStop s ∧ s.pc ≠ ra := by
  cases h with
  | refl _ h1 h2 => exact ⟨h1, h2⟩
  | head h1 h2 => exact ⟨h1, h2⟩

theorem RunsTo.trans {s t u : MachineState} (h : RunsTo exe tr ra s t) (h' : RunsTo exe tr ra t u) :
    RunsTo exe tr ra s u := by
  induction h with
  | refl => exact h'
  | head h1 h2 h3 _ ih => exact .head h1 h2 h3 (ih h')

/-- **A confined run along `RunsTo`** either has the granted byte in its write set or ends on the way. -/
theorem eventually_run {Rd Wr : BitVec 64 → Prop} {Q : MachineState → Prop} {st sc : MachineState}
    {q : BitVec 64} (h : Eventually (tr Rd Wr) Q st) (hr : RunsTo exe tr ra st sc) (hg : Grants tr q sc) :
    Wr q ∨ ∃ st₁, RunsTo exe tr ra st st₁ ∧ RunsTo exe tr ra st₁ sc ∧ Q st₁ := by
  induction h with
  | done s hq => exact .inr ⟨s, .refl s hr.start.1 hr.start.2, hr, hq⟩
  | step s mid hm _ ih =>
    cases hr with
    | refl => exact .inl (hg _ _ _ hm)
    | @head _ s' _ h1 h2 h3 h4 =>
      exact (ih s' (h3.1 _ _ _ hm) h4).imp_right fun ⟨st₁, h5, h6, h7⟩ ↦ ⟨st₁, .head h1 h2 h3 h5, h6, h7⟩

end

/-! ## `Grants` at the allocator's entry -/

section
variable [Kraken.Labels] {exe : Executable} {rt : Runtime} {q : BitVec 64} {m : MachineData}

/-- **At `calloc`'s entry, a byte that the runtime owns or that is unmapped is in the write set of every step**
(`LeafCallIn`'s `calloc` clause), the program holding no code there. -/
theorem grants_calloc (hq : ∀ S σ, RtPre rt S σ m → σ.own q ∨ (m.dmem.get? q).isNone)
    (hno : ∀ Rd Wr P, ¬ step1In exe Rd Wr ⟨m, Kraken.label! "calloc"⟩ P)
    (h1 : (Kraken.label! "calloc" : Int64) ≠ Kraken.label! "memcpy")
    (h2 : (Kraken.label! "calloc" : Int64) ≠ Kraken.label! "memset") :
    Grants (step0In exe rt) q ⟨m, Kraken.label! "calloc"⟩ := by
  rintro Rd Wr P (h | ⟨S, h, -⟩ | ⟨S, h, -⟩ | ⟨S, σ, -, hp, -, -, hW, -⟩)
  · exact (hno _ _ _ h).elim
  · exact (h1 h).elim
  · exact (h2 h).elim
  · exact (hW q ((hq S σ hp).elim .inl (.inr ∘ .inl))).2

/-- **At `Once::call`'s entry on a new `Once`, a byte that the closure's `calloc` grants is in the write set of every
step** (`OnceCallIn`): for each stack and runtime state that the step may take, the closure runs from some callback
to a state that grants the byte. -/
theorem grants_once (hw : WordAt m.dmem (reg m .rdi) 4 3)
    (hclos : ∀ S σ f, OncePre rt S σ f m → ∃ m1 sc, OnceCallback rt S σ m m1 ∧
      RunsTo exe (step0In exe rt) (retOf m1) ⟨m1, f⟩ sc ∧ Grants (step0In exe rt) q sc)
    (hno : ∀ Rd Wr P, ¬ step1In exe Rd Wr ⟨m, Kraken.label! onceCallLabel⟩ P)
    (h1 : (Kraken.label! onceCallLabel : Int64) ≠ Kraken.label! "memcpy")
    (h2 : (Kraken.label! onceCallLabel : Int64) ≠ Kraken.label! "memset")
    (h3 : (Kraken.label! onceCallLabel : Int64) ≠ Kraken.label! "calloc") :
    Grants (SegStepIn exe rt) q ⟨m, Kraken.label! onceCallLabel⟩ := by
  rintro Rd Wr P ((h | ⟨S, h, -⟩ | ⟨S, h, -⟩ | ⟨S, σ, h, -⟩) | ⟨S, σ, f, Rc, Wc, Q, -, hp, -, hW, hcl, -⟩)
  · exact (hno _ _ _ h).elim
  · exact (h1 h).elim
  · exact (h2 h).elim
  · exact (h3 h).elim
  · obtain ⟨m1, sc, hcb, hr, hg⟩ := hclos S σ f hp
    rcases eventually_run (hcl hw m1 hcb) hr hg with h | ⟨st₁, -, h, hret | hstop⟩
    · exact hW q (.inr (.inr h))
    · exact (h.start.2 hret.1).elim
    · exact (h.start.1 hstop).elim

/-- **At `Once::call`'s entry, a byte of the `onceFrame` bytes below RSP is in the write set of every step**: they are
of `Once::call`'s own stack, whatever stack the step gives the closure. -/
theorem grants_once_stack (hq : scratch m onceFrame q)
    (hno : ∀ Rd Wr P, ¬ step1In exe Rd Wr ⟨m, Kraken.label! onceCallLabel⟩ P)
    (h1 : (Kraken.label! onceCallLabel : Int64) ≠ Kraken.label! "memcpy")
    (h2 : (Kraken.label! onceCallLabel : Int64) ≠ Kraken.label! "memset")
    (h3 : (Kraken.label! onceCallLabel : Int64) ≠ Kraken.label! "calloc") :
    Grants (SegStepIn exe rt) q ⟨m, Kraken.label! onceCallLabel⟩ := by
  rintro Rd Wr P ((h | ⟨S, h, -⟩ | ⟨S, h, -⟩ | ⟨S, σ, h, -⟩) | ⟨S, σ, f, Rc, Wc, Q, -, hp, -, hW, -⟩)
  · exact (hno _ _ _ h).elim
  · exact (h1 h).elim
  · exact (h2 h).elim
  · exact (h3 h).elim
  · refine hW q (.inr (.inl ?_))
    have hS : S + onceFrame ≤ (rspOf m).toNat := hp.1.1.1
    have hlt := (rspOf m).isLt
    have hsub : ∀ n ≤ (rspOf m).toNat, (rspOf m - BitVec.ofNat 64 n).toNat = (rspOf m).toNat - n := fun n hn ↦ by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    have hk : (q - (rspOf m - BitVec.ofNat 64 onceFrame)).toNat < onceFrame := hq
    show (q - (rspOf m - BitVec.ofNat 64 (S + onceFrame))).toNat < S + onceFrame
    have hq64 := q.isLt
    rw [BitVec.toNat_sub, hsub _ (by omega)] at hk
    rw [BitVec.toNat_sub, hsub _ hS]
    generalize (rspOf m).toNat = r at *
    generalize q.toNat = q' at *
    unfold onceFrame at *
    omega

end

/-! ## The conflict -/

section
variable [Kraken.Labels] {exe : Executable} {rt : Runtime} {S : Nat} {sink : Sink} {j : SinkJob}
  {J : BitVec 64 → Prop} {H : DataMem → List (BitVec 64 × Nat)} {T n first k : Nat} {blk : Nat → List K}
  {L : DataMem → List (BitVec 64 × Nat)} {O : List (BitVec 64 × Nat)} {Loc : Type}
  {steps : Claim → List (DataMem × Loc → DataMem × Loc)}
  {bsteps : Claim → Nat → List (DataMem × Loc → DataMem × Loc)} {l0 : Claim → Loc} {Pre : DataMem → Prop}
  {Same : DataMem → DataMem → Prop} {Rep : DataMem → DataMem × (Claim → Loc) → Prop}
  {Bl : Claim → Nat → Loc → Prop}
  {Rd Wr : Claim → Nat → RtState → MachineData → Nat → DataMem × (Claim → Loc) → BitVec 64 → Prop}
  {segs : Claim → Nat → List (List (DataMem × Loc → DataMem × Loc))}
  {At : Claim → Nat → RtState → MachineData → Nat → MachineState → DataMem × (Claim → Loc) → Prop}

/-- **A run to a state that grants the byte `q` has a boundary whose write set holds `q`**: from a boundary of a
call, along a run that every step follows, to a state with no plain step (the entry of a function outside the
program) from which every step may write `q`, some boundary on the way has `q` in `Wr`. -/
theorem wr_of_run (h : SinkCodeSteps exe rt S sink j J H T n first k blk L O steps bsteps l0 Pre Same Rep Bl Rd Wr
      segs At) {c : Claim} {i : Nat} {σ : RtState} {m0 : MachineData} {sc : MachineState} {q : BitVec 64}
    (hg : Grants (SegStepIn exe rt) q sc) (hn : ∀ P, ¬ step1 exe sc P) :
    ∀ (r b : Nat) (st : MachineState) (s : DataMem × (Claim → Loc)), b + r = (segs c i).length →
      At c i σ m0 b st s → RunsTo exe (SegStepIn exe rt) (retOf m0) st sc →
      ∃ b' st' s', At c i σ m0 b' st' s' ∧ Wr c i σ m0 b' s' q ∧
        RunsTo exe (SegStepIn exe rt) (retOf m0) st st' ∧ RunsTo exe (SegStepIn exe rt) (retOf m0) st' sc := by
  intro r
  induction r with
  | zero =>
    intro b st s hb hat hr
    obtain rfl : b = (segs c i).length := by omega
    exact (hr.start.2 (h.done c i σ m0 st s hat).1).elim
  | succ r ih =>
    intro b st s hb hat hr
    have hst : RunsTo exe (SegStepIn exe rt) (retOf m0) st st := .refl st hr.start.1 hr.start.2
    rcases eventually_run (h.seg c i σ m0 b st s (by omega) hat) hr hg with hw | ⟨st₁, h1, h2, hpost⟩
    · exact ⟨b, st, s, hat, hw, hst, hr⟩
    rcases hpost with hstop | ⟨-, -, hstep⟩ | hat'
    · exact (h2.start.1 hstop).elim
    · cases h2 with
      | refl => exact (hn _ hstep).elim
      | @head _ s1 _ h3 h4 h5 h6 =>
        obtain ⟨b', st', s', a1, a2, a3, a4⟩ := ih (b + 1) s1 _ (by omega) (h5.2 _ hstep) h6
        exact ⟨b', st', s', a1, a2,
          h1.trans (.head h3 h4 h5 a3), a4⟩
    · obtain ⟨b', st', s', a1, a2, a3, a4⟩ := ih (b + 1) st₁ _ (by omega) hat' h2
      exact ⟨b', st', s', a1, a2, h1.trans a3, a4⟩

/-- **Another claim's step makes `q` a byte of an atomic word**: from the memory `M` and the model's state `s`, a step
of a claim concurrent with `c` (`OtherStep`) leaves a memory `M'` with the premises of `SinkCodeSteps.stable` for the
call of block `i` from `m0`, and `q` is a byte of a word of `L M'`. -/
def Interferes (rt : Runtime) (S : Nat) (j : SinkJob) (J : BitVec 64 → Prop)
    (H : DataMem → List (BitVec 64 × Nat)) (T n first k : Nat) (blk : Nat → List K)
    (L : DataMem → List (BitVec 64 × Nat)) (steps : Claim → List (DataMem × Loc → DataMem × Loc))
    (Rep : DataMem → DataMem × (Claim → Loc) → Prop) (c : Claim) (i : Nat) (m0 : MachineData) (q : BitVec 64)
    (M : DataMem) (s : DataMem × (Claim → Loc)) : Prop :=
  ∃ s' M', OtherStep T n steps c s s' ∧ Rep M' s' ∧ Kept M M' ∧
    (∀ q, scratchRet m0 S q ∨ InRange (reg m0 .rdx) (8 * (blk (first + i * 2 ^ k)).length) q →
      M'.get? q = M.get? q) ∧
    (∀ σ₀, RtAt rt σ₀ M → (∀ b ∈ H M, b ∈ σ₀.live) →
      ∃ σ₁, RtAt rt σ₁ M' ∧ (∀ b ∈ H M', b ∈ σ₁.live) ∧
        (∀ q, σ₁.own q → σ₀.own q ∨ ¬ (scratchRet m0 S q ∨
          InRange (reg m0 .rdx) (8 * (blk (first + i * 2 ^ k)).length) q ∨ JobByte J H M q)) ∧
        RtFresh j σ₁ M' ∧
        ∀ b ∈ H M', b ∈ H M ∨ ∀ q, InRange b.1 b.2 q → ¬ (scratchRet m0 S q ∨
          InRange (reg m0 .rdx) (8 * (blk (first + i * 2 ^ k)).length) q)) ∧
    InWords (L M') q

/-- **The conflict**: no realization meets `SinkCodeSteps` when, from a boundary `b` of a call of claim `c`, the code
runs to a call that grants the byte `q` (`calloc` or `Once::call`: `grants_calloc`, `grants_once`), and from each
memory on the way another claim's step can make `q` a byte of an atomic word (`Interferes`). `wr_of_run` gives a
boundary with `q` in `Wr`; `keep` keeps it there across the step, `stable` keeps the boundary, and `atomicOnly`
forbids it. -/
theorem sinkCodeSteps_conflict {c : Claim} {i : Nat} {σ : RtState} {m0 : MachineData} {b : Nat}
    {st sc : MachineState} {s : DataMem × (Claim → Loc)} {q : BitVec 64}
    (h : SinkCodeSteps exe rt S sink j J H T n first k blk L O steps bsteps l0 Pre Same Rep Bl Rd Wr segs At)
    (hb : b ≤ (segs c i).length) (hat : At c i σ m0 b st s)
    (hr : RunsTo exe (SegStepIn exe rt) (retOf m0) st sc) (hg : Grants (SegStepIn exe rt) q sc)
    (hn : ∀ P, ¬ step1 exe sc P)
    (hother : ∀ st' s', Rep st'.data.dmem s' → RunsTo exe (SegStepIn exe rt) (retOf m0) st st' →
      RunsTo exe (SegStepIn exe rt) (retOf m0) st' sc →
      Interferes rt S j J H T n first k blk L steps Rep c i m0 q st'.data.dmem s') : False := by
  obtain ⟨b', st', s', hat', hw, h1, h2⟩ :=
    wr_of_run h hg hn ((segs c i).length - b) b st s (by omega) hat hr
  obtain ⟨s'', M', ho, hR, hk, hsame, hrt, hL⟩ := hother st' s' (h.rep _ _ _ _ _ _ _ hat') h1 h2
  exact h.atomicOnly c i σ m0 b' _ s'' q (h.stable c i σ m0 b' st' s' s'' M' hat' ho hR hk hsame hrt)
    (.inr ((h.keep c i σ m0 b' st' s' s'' q hat' ho).2 hw)) hL

/-- **The conflict from a call's entry** (`SinkCodeSteps.start`): a call of the sink for block `i` of claim `c` that
the dispatch can make, whose code runs to a call that grants `q`, while another claim's step can make `q` a byte of
an atomic word. No boundary is a premise. -/
theorem sinkCodeSteps_conflict_start {c : Claim} {i : Nat} {σ : RtState} {m0 : MachineData}
    {sc : MachineState} {s : DataMem × (Claim → Loc)} {q : BitVec 64}
    (h : SinkCodeSteps exe rt S sink j J H T n first k blk L O steps bsteps l0 Pre Same Rep Bl Rd Wr segs At)
    (hc : ClaimOf T n c) (hi : c.start ≤ i) (hi' : i < c.stop)
    (hcall : SinkCallAt rt S sink J H σ (first + i * 2 ^ k) (blk (first + i * 2 ^ k)) m0)
    (hf : RtFresh j σ m0.dmem) (hR : Rep m0.dmem s) (hbl : Bl c i (s.2 c)) (hinv : j.Inv s.1)
    (hpre : j.Pre (first + i * 2 ^ k) (blk (first + i * 2 ^ k)) s.1) (hnd : ¬ j.Done s.1 (first + i * 2 ^ k))
    (hfit : j.Fits k (first + i * 2 ^ k) (blk (first + i * 2 ^ k)).length s.1)
    (hr : RunsTo exe (SegStepIn exe rt) (retOf m0) ⟨m0, sink.entry⟩ sc) (hg : Grants (SegStepIn exe rt) q sc)
    (hn : ∀ P, ¬ step1 exe sc P)
    (hother : ∀ st' s', Rep st'.data.dmem s' → RunsTo exe (SegStepIn exe rt) (retOf m0) ⟨m0, sink.entry⟩ st' →
      RunsTo exe (SegStepIn exe rt) (retOf m0) st' sc →
      Interferes rt S j J H T n first k blk L steps Rep c i m0 q st'.data.dmem s') : False :=
  sinkCodeSteps_conflict h (Nat.zero_le _) (h.start c i σ m0 s hc hi hi' hcall hf hR hbl hinv hpre hnd hfit) hr hg hn
    hother

/-- **A memory with `stable`'s premises**: from the memory `M` at a boundary of the call of block `i` from `m0`, some
memory `M'` represents the model's state `s'`, keeps mapped memory mapped and the call's stack and rows, and holds the
runtime as `SinkCodeSteps.stable` asks. -/
def Moves (rt : Runtime) (S : Nat) (j : SinkJob) (J : BitVec 64 → Prop) (H : DataMem → List (BitVec 64 × Nat))
    (first k : Nat) (blk : Nat → List K) (Rep : DataMem → DataMem × (Claim → Loc) → Prop) (i : Nat)
    (m0 : MachineData) (M : DataMem) (s' : DataMem × (Claim → Loc)) : Prop :=
  ∃ M', Rep M' s' ∧ Kept M M' ∧
    (∀ q, scratchRet m0 S q ∨ InRange (reg m0 .rdx) (8 * (blk (first + i * 2 ^ k)).length) q →
      M'.get? q = M.get? q) ∧
    ∀ σ₀, RtAt rt σ₀ M → (∀ b ∈ H M, b ∈ σ₀.live) →
      ∃ σ₁, RtAt rt σ₁ M' ∧ (∀ b ∈ H M', b ∈ σ₁.live) ∧
        (∀ q, σ₁.own q → σ₀.own q ∨ ¬ (scratchRet m0 S q ∨
          InRange (reg m0 .rdx) (8 * (blk (first + i * 2 ^ k)).length) q ∨ JobByte J H M q)) ∧
        RtFresh j σ₁ M' ∧
        ∀ b ∈ H M', b ∈ H M ∨ ∀ q, InRange b.1 b.2 q → ¬ (scratchRet m0 S q ∨
          InRange (reg m0 .rdx) (8 * (blk (first + i * 2 ^ k)).length) q)

/-- **The conflict of two stacks with the model's heap**: no realization meets `SinkCodeSteps` when two concurrent calls
at boundaries of one model state `s` run to states that grant one byte `q` (each a byte of its call's stack:
`grants_once_stack`), the model taking no step of theirs before (`hs`, `hs'`), and a step concurrent with both leads
to a state `s'` whose heap or job's bytes hold `q`, no byte of a `Once` word, with memories that meet `stable`'s premises
for both calls (`hm`, `hm'`). -/
theorem sinkCodeSteps_stack_conflict {c c' : Claim} {i i' : Nat} {σ σ' : RtState} {m0 m0' : MachineData} {b b' : Nat}
    {st st' sc sc' : MachineState} {s s' : DataMem × (Claim → Loc)} {q : BitVec 64}
    (h : SinkCodeSteps exe rt S sink j J H T n first k blk L O steps bsteps l0 Pre Same Rep Bl Rd Wr segs At)
    (hcc : Concurrent c c') (hb : b ≤ (segs c i).length) (hb' : b' ≤ (segs c' i').length)
    (hat : At c i σ m0 b st s) (hat' : At c' i' σ' m0' b' st' s)
    (hr : RunsTo exe (SegStepIn exe rt) (retOf m0) st sc) (hr' : RunsTo exe (SegStepIn exe rt) (retOf m0') st' sc')
    (hg : Grants (SegStepIn exe rt) q sc) (hg' : Grants (SegStepIn exe rt) q sc') (hn : ∀ P, ¬ step1 exe sc P)
    (hn' : ∀ P, ¬ step1 exe sc' P)
    (hs : ∀ b₁ st₁ s₁, At c i σ m0 b₁ st₁ s₁ → RunsTo exe (SegStepIn exe rt) (retOf m0) st st₁ →
      RunsTo exe (SegStepIn exe rt) (retOf m0) st₁ sc → s₁ = s)
    (hs' : ∀ b₁ st₁ s₁, At c' i' σ' m0' b₁ st₁ s₁ → RunsTo exe (SegStepIn exe rt) (retOf m0') st' st₁ →
      RunsTo exe (SegStepIn exe rt) (retOf m0') st₁ sc' → s₁ = s)
    (ho : OtherStep T n steps c s s') (ho' : OtherStep T n steps c' s s')
    (hm : ∀ st₁, Rep st₁.data.dmem s → RunsTo exe (SegStepIn exe rt) (retOf m0) st st₁ →
      Moves rt S j J H first k blk Rep i m0 st₁.data.dmem s')
    (hm' : ∀ st₁, Rep st₁.data.dmem s → RunsTo exe (SegStepIn exe rt) (retOf m0') st' st₁ →
      Moves rt S j J H first k blk Rep i' m0' st₁.data.dmem s')
    (hj : JobByte J H s'.1 q) (hO : ¬ InWords O q) : False := by
  obtain ⟨b₁, st₁, s₁, a₁, w₁, p₁, p₂⟩ := wr_of_run h hg hn ((segs c i).length - b) b st s (by omega) hat hr
  obtain ⟨b₂, st₂, s₂, a₂, w₂, p₃, p₄⟩ :=
    wr_of_run h hg' hn' ((segs c' i').length - b') b' st' s (by omega) hat' hr'
  obtain rfl := hs _ _ _ a₁ p₁ p₂
  obtain rfl := hs' _ _ _ a₂ p₃ p₄
  obtain ⟨M₁, r1, r2, r3, r4⟩ := hm _ (h.rep _ _ _ _ _ _ _ a₁) p₁
  obtain ⟨M₂, k1, k2, k3, k4⟩ := hm' _ (h.rep _ _ _ _ _ _ _ a₂) p₃
  exact (h.excl c c' i i' σ σ' m0 m0' b₁ b₂ _ _ s' q hcc (h.stable _ _ _ _ _ _ _ _ _ a₁ ho r1 r2 r3 r4)
    (h.stable _ _ _ _ _ _ _ _ _ a₂ ho' k1 k2 k3 k4) ((h.keep _ _ _ _ _ _ _ _ q a₁ ho).2 w₁) hj hO).2
    ((h.keep _ _ _ _ _ _ _ _ q a₂ ho').2 w₂)

end

end

#guard_axioms grants_calloc
#guard_axioms grants_once
#guard_axioms sinkCodeSteps_conflict
#guard_axioms sinkCodeSteps_conflict_start
#guard_axioms grants_once_stack
#guard_axioms sinkCodeSteps_stack_conflict

end ProverAsm.Commit.X64.Keep
