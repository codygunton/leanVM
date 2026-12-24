module

public import ProverAsm.Model.Orch.Stages
public import ProverX64V3Clmul.Shim.Contracts
public import Bridge.ProverAsm.Statement.Commit.X64
public import Bridge.ProverAsm.Statement.Bus.Layout

/-!
# `leaf::BusForm::scaled`'s contract (x86-64)

`BusForm::scaled(&self, w) -> BusForm` (`crates/prover/lean_vm_core/src/leaf.rs`), pinned assembly lines 122419 to
122710 (`.Lfunc_begin334`), ingested as `ProverX64V3Clmul.Bus.BusFormScaled.code`. Arguments: RDI the 72-byte result
slot (`sret`), RSI the form `f`, RDX the scalar `w` (`F192`, by address). The code allocates the coefficients'
buffer (`malloc(24 · n)`, skipped when `n = 0`, the pointer then `8`), fills it with `c · w` in a loop, allocates the
products' buffer (`malloc(40 · k)`, skipped when `k = 0`), fills it with `(a, b, c · w)` in a loop, computes
`constant · w`, and writes the result's 72 bytes: `(n, cbuf, n)`, `(k, pbuf, k)`, the constant. Each product is
`F192 * F192` inlined, the reduction reading `.LCPI334_0` (the 16 bytes `reduceNibbles`, read by `vmovdqa`, so
16-byte aligned): the table list `Bus.scaledTables` (`Statement/Bus/Layout.lean`), stated by `TablesAt`, its
alignment `tableAlign`'s. The entry `BusForm::scaled` of `rodata-contracts.json` has `rodata-closure.py --check`
check the list and its alignment against the assembly.

The function calls `malloc`, so its return keeps the hole (`HoleKept`, decision 11), proved from `malloc`'s
`HoleKept` and the walks' writes to mapped bytes (`HoleKept.of_sameOutside`).

Its only exits other than the return are `raw_vec::handle_error` after a failed `malloc` (an allocation failure,
`AtAllocFailure`), so the contract is a `SpecOrAlloc`: no panic to refute (decision 14(c)). The landing pad
(`.LBB334_15`, `free`, `_Unwind_Resume`) is reached only by an unwind out of `handle_error`, which the contract does
not follow.

Call sites in `cpu::prove_execution` (`table_inputs`, inlined): lines 105317, 105343, 105487 and 108535; each passes
RDI the stack slot `1344(%rsp)`, RSI a `BusForm` of `bus.forms[s][t]` (`72 · t` into a tree's buffer), RDX a copy of
`pows[s]` on its stack (`848(%rsp)`).

Model: `ProverAsm.Model.Orch.BusForm.scaled` (`Model/Orch/Model.lean`), the one `Orch.tableInputs` calls; the layout
is `BusForm.At` (`Model/Orch/Stages.lean`, the statement's `BusFormAt`), so the result is what `tableInputs` sums.
-/

namespace ProverAsm.Contract.Bus.Scaled

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Orch ProverAsm.Model.End
open ProverX64V3Clmul.Shim hiding frameSize

@[expose] public section

/-- `<leaf::BusForm>::scaled`. -/
def scaledLabel : Label := "_RNvMs1_NtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul4leafNtB5_7BusForm6scaled"

/-- The function's frame: six pushes, `subq $24`, and the return slot of its call to `malloc`. -/
def frameSize : Nat := 80

/-- **The result's bytes**: the 72 bytes at `out`, the coefficients' buffer `cp` of `24 · n` bytes and the
products' buffer `pp` of `40 · k` bytes. -/
def OutBytes (out cp pp : BitVec 64) (n k : Nat) (p : BitVec 64) : Prop :=
  InRange out 72 p ∨ InRange cp (24 * n) p ∨ InRange pp (40 * k) p

/-- `scaled`'s entry state: the runtime at `σ`, with `S` bytes of stack for `malloc` below the function's own frame,
the direction flag clear; the form `f` at RSI and `w` at RDX, their bytes in `R`, neither wrapping around; the 72-byte
result slot at RDI
mapped; the read-only data at its labels (`TablesAt`); the slot and the tables apart from each other, from the stack,
from the runtime's memory and from its GOT slots (`Regions`); `R` none of the runtime's, off the stack and apart from
the result slot. -/
def ScaledPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (R : BitVec 64 → Prop) (f : BusForm) (w : E)
    (m : MachineData) : Prop :=
  let out := reg m .rdi
  RtPre rt (S + frameSize) σ m ∧ m.df = false ∧
    f.At R m.dmem (reg m .rsi) ∧ F192At R m.dmem (reg m .rdx) w ∧
    NoWrap (reg m .rsi) 72 ∧ NoWrap (reg m .rdx) 24 ∧
    Mapped m.dmem out 72 ∧ TablesAt m (S + frameSize) Bus.scaledTables ∧
    Regions σ m (S + frameSize) ((out, 72) :: tableRegions Bus.scaledTables) ∧
    ∀ p, R p → ¬ σ.own p ∧ ¬ scratchRet m (S + frameSize) p ∧ ¬ InRange out 72 p

/-- `scaled`'s return: the runtime from `σ` to some `σ'`, memory changed only at the result slot, the runtime's
memory, the stack and what was unmapped (`RtPostW`: the call gives the runtime nothing); the hole left alone
(`HoleKept`); the direction flag clear;
the result slot holds the model's `f.scaled w` in its own bytes (`OutBytes`); its two buffers, the blocks
`vecBlock` names from the result's words, were handed out by the call (`Owned`), and they are the only blocks
that became live (every block live before stays live). -/
def ScaledPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (f : BusForm) (w : E)
    (m m' : MachineData) : Prop :=
  let out := reg m .rdi
  ∃ σ' cp pp, RtPostW rt (S + frameSize) σ σ' (InRange out 72) m m' ∧ HoleKept m m' ∧ m'.df = false ∧
    (f.scaled w).At (OutBytes out cp pp f.coeffs.length f.prods.length) m'.dmem out ∧
    fieldOf m'.dmem out 1 = cp.toNat ∧ fieldOf m'.dmem out 4 = pp.toNat ∧
    (let bl := vecBlock 24 (fieldOf m'.dmem out 0) cp.toNat ++ vecBlock 40 (fieldOf m'.dmem out 3) pp.toNat
     Owned σ m σ' bl ∧ ∀ b, b ∈ σ'.live ↔ b ∈ bl ∨ b ∈ σ.live)

/-- **`BusForm::scaled`'s contract.** -/
def ScaledSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ R f w, SpecOrAlloc (Kraken.label! scaledLabel) (ScaledPre rt S σ R f w) (ScaledPost rt S σ f w)

/-- **The x86-64 contract of `BusForm::scaled`**, on any host placing the pinned function and its constant
(`placed`) and under the runtime's contracts with `S` bytes of stack. -/
def Theorem (placed : ∀ [Host], Prop) : Prop :=
  ∀ [Host] rt S tb cell off, placed → Contracts rt S tb cell off → ScaledSpec rt S

end

end ProverAsm.Contract.Bus.Scaled
