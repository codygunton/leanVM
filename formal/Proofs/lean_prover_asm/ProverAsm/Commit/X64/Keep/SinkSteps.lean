module

public import ProverAsm.Contract.Commit.MerkleSinkSim
public import ProverAsm.Contract.Commit.Room
public import ProverAsm.Heavy

/-!
# The sink's contract by its two sides

`SinkCallPre` and `SinkCallPost` are the precondition and the postcondition of one call of the sink. `sinkSpec_iff`:
`SinkSpec` is the contract with them, or a stop. `SinkSpecTo Stp` is the contract with its stops in `Stp`.
-/

namespace ProverAsm.Commit.X64.Keep.Sink

open NativeRustcX64 LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle

@[expose] public section

section
variable [Host]

/-- `SinkSpec`'s precondition for the sink `sink`, the runtime at `σ`, a block of `2^k` rows `xs` from row
`first`, the job's bytes `J` and heap `H` (definitionally `SinkSpec`'s). -/
def SinkCallPre (rt : Runtime) (S : Nat) (sink : Sink) (j : SinkJob) (J : BitVec 64 → Prop)
    (H : DataMem → List (BitVec 64 × Nat)) (σ : RtState) (k first : Nat) (xs : List K) (m : MachineData) :
    Prop :=
  RtPre rt S σ m ∧ reg m .rdi = sink.data ∧ (reg m .rsi).toNat = first ∧
    (reg m .rcx).toNat = xs.length ∧ KsAt m.dmem (reg m .rdx) xs ∧ j.Inv m.dmem ∧ j.Pre first xs m.dmem ∧
    ¬ j.Done m.dmem first ∧ j.Fits k first xs.length m.dmem ∧ m.df = false ∧ (rspOf m).toNat % 16 = 8 ∧
    (∀ p, scratchRet m S p → ¬ J p) ∧ (∀ p, J p → ¬ σ.own p ∧ GotApart p 1) ∧
    (∀ b ∈ H m.dmem, b ∈ σ.live) ∧
    OffStack m S (reg m .rdx) (8 * xs.length) ∧ (∀ i < 8 * xs.length, ¬ σ.own (off (reg m .rdx) i)) ∧
    GotApart (reg m .rdx) (8 * xs.length) ∧ (∀ i < 8 * xs.length, ¬ J (off (reg m .rdx) i)) ∧
    RowsOffHeap H m xs ∧ (∀ p, RtMem σ 0 noLines m.dmem p → j.Fresh p) ∧ HeapOffStack S H m

/-- `SinkSpec`'s postcondition with the memory `e` the call is to leave up to `Same` (definitionally
`SinkSpec`'s, with `e := j.eff first xs m.dmem`). -/
def SinkCallPost (rt : Runtime) (S : Nat) (σ : RtState) (j : SinkJob) (J : BitVec 64 → Prop)
    (H : DataMem → List (BitVec 64 × Nat)) (e : DataMem) (m m' : MachineData) : Prop :=
  (∃ σ', (∃ d, j.Same d e ∧ SameOutside d m'.dmem (RtFrame S σ σ' 0 noLines noLines m)) ∧
    RtAt rt σ' m'.dmem ∧ KeepsLive σ σ' ∧ (∀ b ∈ H m'.dmem, b ∈ σ'.live) ∧
    (∀ p, σ'.own p → σ.own p ∨ (m.dmem.get? p).isNone) ∧
    (∀ b ∈ σ'.live, b ∉ σ.live → ∀ p, InRange b.1 b.2 p → RtMem σ 0 noLines m.dmem p) ∧
    HeapOld H σ 0 noLines noLines m m' ∧ HeapMono H m m' ∧
    (∀ b ∈ σ'.live, b ∉ σ.live → b ∈ H m'.dmem) ∧
    SameOutside m.dmem m'.dmem (fun p ↦ J p ∨ (∃ b ∈ H m.dmem, InRange b.1 b.2 p) ∨
      (∃ b ∈ H m'.dmem, InRange b.1 b.2 p) ∨ RtFrame S σ σ' 0 noLines noLines m p) ∧ SameThreads σ σ') ∧
    SavedOff (RtMem σ 0 noLines m.dmem) m m' ∧ m'.df = false ∧ HoleKept m m'

/-- **The sink's contract (`SinkSpec`) with its stops in `Stp`.** -/
def SinkSpecTo (Stp : MachineState → Prop) (rt : Runtime) (S : Nat) (sink : Sink) (j : SinkJob) (J : BitVec 64 → Prop)
    (H : DataMem → List (BitVec 64 × Nat)) : Prop :=
  ∀ σ k first xs, ProverAsm.Contract.Commit.Room.SpecVia Stp sink.entry (SinkCallPre rt S sink j J H σ k first xs)
    fun m m' ↦ SinkCallPost rt S σ j J H (j.eff first xs m.dmem) m m'

/-- With each stop entry as a stop it is `SinkSpec`. -/
theorem sinkSpecTo_atStop {rt : Runtime} {S : Nat} {sink : Sink} {j : SinkJob} {J : BitVec 64 → Prop}
    {H : DataMem → List (BitVec 64 × Nat)} : SinkSpecTo AtStop rt S sink j J H ↔ SinkSpec rt S sink j J H :=
  Iff.rfl

theorem SinkSpecTo.mono {Stp Stp' : MachineState → Prop} {rt : Runtime} {S : Nat} {sink : Sink} {j : SinkJob}
    {J : BitVec 64 → Prop} {H : DataMem → List (BitVec 64 × Nat)} (h : SinkSpecTo Stp rt S sink j J H)
    (hs : ∀ st, Stp st → Stp' st) : SinkSpecTo Stp' rt S sink j J H :=
  fun σ k first xs m hm ↦ (h σ k first xs m hm).mono fun _ h ↦ h.imp_right (hs _)

/-- `SinkCallPre` and `SinkCallPost` are `SinkSpec`'s precondition and postcondition, by definition. -/
theorem sinkSpec_iff (rt : Runtime) (S : Nat) (sink : Sink) (j : SinkJob) (J : BitVec 64 → Prop)
    (H : DataMem → List (BitVec 64 × Nat)) :
    SinkSpec rt S sink j J H ↔ ∀ σ k first xs, SpecOrStop sink.entry (SinkCallPre rt S sink j J H σ k first xs)
      (fun m m' ↦ SinkCallPost rt S σ j J H (j.eff first xs m.dmem) m m') :=
  Iff.rfl

end

end

end ProverAsm.Commit.X64.Keep.Sink
