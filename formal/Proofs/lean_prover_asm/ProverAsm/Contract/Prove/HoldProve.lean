module

public import ProverAsm.Contract.Prove.HoldAlloc
public import ProverAsm.Contract.Prove.ExecutionFreed
public import ProverX64V3Clmul.Shim.CpuProveFreed
public import ProverX64V3Clmul.Shim.CpuProve
import ProverAsm.Heavy

/-!
# The entries of `cpu::prove` and `prove_execution` for a call that holds bytes

`CpuProveHeldPre`, `ProveExecutionHeldPre`: the two functions' preconditions for a call that holds `H` (`HeldAt`), with
the held bytes off the call's objects and none of its blocks hidden. `HoldEntry.lean` gives the first,
`WarmRestart.lean` the second. `RtPostW.hold`, `RtPostW.unhold`, `CallerObjs.hold`, `CallerObjs.unhold`: the parts of
these contracts at `rt` and at the runtime `rt.hold H`.
-/

namespace ProverAsm.Contract.Prove

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Model.End ProverAsm.Statement ProverX64V3Clmul.Shim
open ProverX64V3Clmul.KeccakGkr (InBlocks)
open LeanVM LeanVM.Prover ProverAsm.Model.Orch

@[expose] public section

/-- No byte of the objects `L` is one of `F`. -/
def OffObjs (F : BitVec 64 → Prop) (L : List (BitVec 64 × Nat)) : Prop :=
  ∀ q ∈ L, ∀ i < q.2, ¬ F (q.1 + BitVec.ofNat 64 i)

section
variable [Kraken.Labels] {rt : Runtime} {H : HoldSet} {F : BitVec 64 → Prop} {S : Nat} {σ σ' : RtState}
  {m m' : MachineData} {W : BitVec 64 → Prop} {L : List (BitVec 64 × Nat)} {bl : List HeapBlock}

omit [Kraken.Labels] in
theorem OffObjs.range (h : OffObjs F L) {b : BitVec 64 × Nat} (hb : b ∈ L) : ∀ q, F q → ¬ InRange b.1 b.2 q :=
  fun _ hq hin ↦ by
    obtain ⟨i, hi, rfl⟩ := range_offset hin
    exact h b hb i hi hq

theorem _root_.ProverX64V3Clmul.Shim.CallerObjs.hold (h : CallerObjs σ m S L) (hL : OffObjs H.F L) :
    CallerObjs (σ.hold H) m S L := fun q hq ↦
  ⟨(h q hq).1, (h q hq).2.1, fun i hi ↦ ⟨fun ho ↦ ho.elim ((h q hq).2.2 i hi).1 (hL q hq i hi), ((h q hq).2.2 i hi).2⟩⟩

theorem _root_.ProverX64V3Clmul.Shim.CallerObjs.unhold (h : CallerObjs (σ.hold H) m S L) :
    CallerObjs σ m S L ∧ OffObjs H.F L :=
  ⟨fun q hq ↦ ⟨(h q hq).1, (h q hq).2.1, fun i hi ↦ ⟨fun ho ↦ ((h q hq).2.2 i hi).1 (.inl ho), ((h q hq).2.2 i hi).2⟩⟩,
    fun q hq i hi hf ↦ ((h q hq).2.2 i hi).1 (.inr hf)⟩

theorem _root_.ProverX64V3Clmul.Shim.RtPostW.hold (h : RtPostW rt S σ σ' W m m') (hF : HeldAt H S σ m)
    (hW : ∀ q, H.F q → ¬ W q) (hl : HoldEnd H σ' m'.dmem) :
    RtPostW (rt.hold H) S (σ.hold H) (σ'.hold H) W m m' :=
  ⟨RtPostRel.hold h.1 hF hW hl, fun p hp ↦ hp.elim (fun hp ↦ (h.2 p hp).imp_left .inl) fun hp ↦ .inl (.inr hp)⟩

theorem _root_.ProverX64V3Clmul.Shim.RtPostW.unhold (h : RtPostW (rt.hold H) S (σ.hold H) σ' W m m')
    (hF : HeldAt H S σ m) :
    ∃ r : RtState, σ' = r.hold H ∧ RtPostW rt S σ r W m m' ∧ Held H r m'.dmem := by
  obtain ⟨r, rfl, h1, hH⟩ := RtPostRel.unhold h.1 hF
  refine ⟨r, rfl, ⟨h1, fun p hp ↦ ?_⟩, hH⟩
  by_cases hf : H.F p
  · exact .inr (hF.isNone hf (hH.new_hole hf (.inl hp)))
  · exact (h.2 p (.inl hp)).imp_left fun hx ↦ hx.resolve_right hf

end

section
variable [Host] {Trace Block : Type} {PR : ProgramRepr} {C : Callees (EntryTypes Trace Block)}
  {XR : ExecRepr Trace Block} {rt : Runtime} {H : HoldSet} {S Sc : Nat} {x : Input}

/-- **`prove_execution`'s entry for a call that holds `H`**: `ProveExecutionFreedPre`, `HeldAt`, the held bytes off the
call's objects, and no hidden block one of the call's. -/
def ProveExecutionHeldPre (H : HoldSet) (PR : ProgramRepr) (XR : ExecRepr Trace Block) (rt : Runtime) (S : Nat)
    (σ : RtState) (x : Input) (program : ProverAsm.Model.Shim.Program) (bl : List HeapBlock)
    (e : Execution (EntryTypes Trace Block)) (ks : Blocks) (ebl kbl : List HeapBlock) (ρ : Nat) (m : MachineData) :
    Prop :=
  ProveExecutionFreedPre PR XR rt S σ x program bl e ks ebl kbl ρ m ∧ HeldAt H S σ m ∧
    OffObjs H.F [(reg m .rdi, 296), (reg m .rsi, 216), (reg m .rdx, 296), (reg m .rcx, 24), (reg m .r8, 48)] ∧
    ∀ b ∈ bl ++ ebl ++ kbl, b ∉ H.L

/-- `CpuProvePostM` with its state `σ'` named. -/
def CpuProveEnd (C : Callees (EntryTypes Trace Block)) (rt : Runtime) (S : Nat) (σ σ' : RtState) (x : Input)
    (program : ProverAsm.Model.Shim.Program) (ρ : Nat) (m m' : MachineData) : Prop :=
  let res := reg m .rdi
  RtPostW rt S σ σ' (InRange res 296) m m' ∧ m'.df = false ∧ KeepsLivePos σ σ' ∧
    CpuProvePost C x program ρ res σ m σ' m'.dmem

/-- **`cpu::prove`'s entry for a call that holds `H`**: `CpuProvePreGot`, `HeldAt`, the held bytes off the call's objects,
and no hidden block one of the program's or of the witness's. -/
def CpuProveHeldPre (H : HoldSet) (PR : ProgramRepr) (rt : Runtime) (S : Nat) (σ : RtState) (x : Input)
    (program : ProverAsm.Model.Shim.Program) (bl : List HeapBlock) (ρ : Nat) (m : MachineData) : Prop :=
  CpuProvePreGot PR rt S σ x program bl ρ m ∧ HeldAt H S σ m ∧
    OffObjs H.F [(reg m .rdi, 296), (reg m .rsi, 216), (reg m .r8, 48)] ∧ (∀ b ∈ bl, b ∉ H.L) ∧
    ∃ wbl, WitnessIn PR m.dmem (reg m .rdx).toNat program.decoded.witness wbl ∧
      ∀ b ∈ wbl, (b ∈ σ.live ∧ b ∉ H.L) ∧ ∀ i < b.2, ¬ scratchRet m S (b.1 + BitVec.ofNat 64 i)

end

end

#guard_axioms ProverX64V3Clmul.Shim.RtPostW.unhold

end ProverAsm.Contract.Prove
