module

public import ProverAsm.Bus.X64.Balance.Decompose.OEnds
public import ProverAsm.Bus.X64.Balance.Decompose.OSide
public import ProverAsm.Bus.X64.Balance.Decompose.OJobs
public import ProverAsm.Bus.X64.Balance.AtPoint
public import ProverAsm.Bus.X64.Balance.Forms.Ends
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Bus.LeafColumnClaimGrowOne
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafColumnClaimGrowOne
public import Bridge.ProverX64V3Clmul.Code.Std.RawVecGrowOne6
public meta import Bridge.ProverX64V3Clmul.Code.Std.RawVecGrowOne6
public meta import ProverAsm.Runtime.X64.GrowOne
import ProverAsm.Runtime.X64.RustAlloc
import ProverX64V3Clmul.Execute.ExecOnce.LoopGrow
import ProverAsm.Bus.X64.LayoutOf.Tail.End.Callees
import ProverAsm.Heavy

/-!
# What the sides' loop takes from its callees

From the placed code and the library's contracts (`BusCalls`): `__rust_alloc`, `free` and `memcpy`; the growth of the jobs and of the claims, `accumulate_form` and `eq_eval` for the calls of a run from the function's entry. The only stop of each is a refused
allocation of a call that the function's code names (`BalanceRefused`).
-/

namespace ProverAsm.Bus.X64.Balance.CutState

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.RawVec
open ProverAsm.Contract.Bus ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows ProverAsm.Bus.X64.Balance ProverAsm.Bus.X64.Balance.Decompose
open ProverAsm.Contract.Bus.BalanceCallees (pairGrowOneLabel columnClaimGrowOneLabel)
open ProverAsm.Runtime.X64.FinishGrow ProverAsm.Runtime.X64.GrowOne
open ProverX64V3Clmul.Runtime (AllocAbort)

set_option Elab.async false

sym_walk pairWE := run ProverX64V3Clmul.Std.RawVecGrowOne6.code (jumpTable ProverX64V3Clmul.Std.RawVecGrowOne6.code) [] (X64.GrowOne.entry 16).i (X64.GrowOne.entry 16).S
sym_walk pairWP := run ProverX64V3Clmul.Std.RawVecGrowOne6.code (jumpTable ProverX64V3Clmul.Std.RawVecGrowOne6.code) [] (X64.GrowOne.post 16).i (X64.GrowOne.post 16).S
sym_walk claimWE := run ProverX64V3Clmul.Bus.LeafColumnClaimGrowOne.code (jumpTable ProverX64V3Clmul.Bus.LeafColumnClaimGrowOne.code) [] (X64.GrowOne.entry 16).i (X64.GrowOne.entry 16).S
sym_walk claimWP := run ProverX64V3Clmul.Bus.LeafColumnClaimGrowOne.code (jumpTable ProverX64V3Clmul.Bus.LeafColumnClaimGrowOne.code) [] (X64.GrowOne.post 16).i (X64.GrowOne.post 16).S

public section

theorem pair_callee : pairGrowOneLabel ∈ balanceCallees := by decide +kernel

theorem claims_callee : columnClaimGrowOneLabel ∈ balanceCallees := by decide +kernel

theorem form_callee : ProverAsm.Contract.Bus.Callees.accumulateFormLabel ∈ balanceCallees := by decide +kernel

theorem bits_call : (4915, rustAllocLabel) ∈ (callsIn balanceCode 0 balanceCode.length).map fun c ↦ (c.1, c.2.getD "") := by decide +kernel

theorem point_call : (5290, rustAllocLabel) ∈ (callsIn balanceCode 0 balanceCode.length).map fun c ↦ (c.1, c.2.getD "") := by decide +kernel

section
variable [Host] {rt : Runtime} {k S0 Sw : Nat} {tb cell : BitVec 64} {offS : Nat} {s0 st : MachineState}

/-- A callee whose only stop is a refused allocation, in a run from `s0`. -/
theorem callTo_of (hB : BusCalls rt S0 Sw tb cell offS) {l : Label} (hl : l ∈ balanceCallees) {P : MachineData → Prop} {Q : MachineData → MachineData → Prop}
    (h : ∀ m, P m → Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Q m st.data) ∨ AllocAbort st) ⟨m, Kraken.label! l⟩) : CallTo s0 (BalanceRefused k s0) (Kraken.label! l) P Q := fun m hm hr ↦
  (eventually_reaches (h m hm)).mono fun _ ⟨hx, hr'⟩ ↦ hx.imp_right fun ha ↦ refused_sub (leafJob_allocs hB.list) hl hr rfl hr' ha

/-- **The callees of the sides' loop.** `Sr` bytes of stack for all but `accumulate_form`, which has `Sa`. -/
structure LoopCallees (rt : Runtime) (k : Nat) (s0 : MachineState) (Sr Sa : Nat) : Prop where
  alloc : RustAllocSpec rt Sr
  free : FreeSpec rt Sr
  copy : MemcpySpec rt Sr
  pairs : PairGrowTo s0 (BalanceRefused k s0) rt Sr
  claims : ClaimGrowTo s0 (BalanceRefused k s0) rt Sr
  form : AccTo s0 (BalanceRefused k s0) rt Sa
  eq : ∀ r x, Spec (Kraken.label! eqEvalSym) (ProverX64V3Clmul.Mle.EqEval.EqEvalPre r x) (fun m m' ↦ ProverX64V3Clmul.Mle.EqEval.EqEvalPost r x m m' ∧ m'.df = m.df)

theorem loopCallees (hB : BusCalls rt S0 Sw tb cell offS) : LoopCallees rt k s0 (S0 + 128) (S0 + 208) := by
  obtain ⟨-, -, hcp, -, -, -, hmal, -, hre, hpm, hfr, -⟩ := hB.contracts.1
  obtain ⟨_, kr⟩ := hB.list (_, ProverX64V3Clmul.Isa.RustcRustAlloc.code) (List.mem_flatten.mpr ⟨_, List.mem_of_getElem? (i := 4) rfl, List.mem_of_getElem? (i := 42) rfl⟩)
  obtain ⟨_, kf⟩ := hB.list (_, ProverX64V3Clmul.Runtime.FinishGrowCore.code) (List.mem_flatten.mpr ⟨_, List.mem_of_getElem? (i := 10) rfl, List.mem_of_getElem? (i := 13) rfl⟩)
  obtain ⟨_, kp⟩ := hB.list (_, ProverX64V3Clmul.Std.RawVecGrowOne6.code) (List.mem_flatten.mpr ⟨_, List.mem_of_getElem? (i := 11) rfl, List.mem_of_getElem? (i := 29) rfl⟩)
  obtain ⟨_, ke⟩ := hB.list (_, ProverX64V3Clmul.Field.MultilinearEqEval.code) (List.mem_flatten.mpr ⟨_, List.mem_of_getElem? (i := 3) rfl, List.mem_of_getElem? (i := 23) rfl⟩)
  obtain ⟨_, ka⟩ := bus_placed hB.list (b := 41) (F := ProverX64V3Clmul.Bus.LeafAccumulateForm.code) rfl
  obtain ⟨_, kb⟩ := bus_placed hB.list (b := 44) (F := ProverX64V3Clmul.Bus.LeafBlockGrowOne.code) rfl
  obtain ⟨_, kc⟩ := bus_placed hB.list (b := 50) (F := ProverX64V3Clmul.Bus.LeafColumnClaimGrowOne.code) rfl
  have fg := fun {size : Nat} ↦ ProverAsm.Runtime.X64.FinishGrow.fg_spec (size := size) kf hmal hre (S := S0 + 80) le_rfl
  exact {
    alloc := ProverAsm.Runtime.X64.RustAlloc.rust_alloc_spec kr (hmal.up (by omega)) hpm (by omega)
    free := hfr.up (by omega)
    copy := hcp.up (by omega)
    pairs := fun σ h' ↦ callTo_of hB pair_callee fun m hm ↦
      ProverX64V3Clmul.Execute.ExecOnce.grow_one_alloc kp rfl (pairWE.trans (rfl : _ = some [callLeaf fgSym 8 (some 16) 16])) (pairWP.trans rfl) fg (by omega) (by decide) (by decide) rfl σ h' m ⟨hm.1, by rw [Nat.mul_comm]; exact hm.2⟩
    claims := fun σ h' ↦ callTo_of hB claims_callee fun m hm ↦
      ProverX64V3Clmul.Execute.ExecOnce.grow_one_alloc kc rfl (claimWE.trans (rfl : _ = some [callLeaf fgSym 8 (some 56) 16])) (claimWP.trans rfl) fg (by omega) (by decide) (by decide) rfl σ h' m ⟨hm.1, by rw [Nat.mul_comm]; exact hm.2⟩
    form := fun σ cc w base f pp cap inputs ↦ callTo_of hB form_callee fun m hm ↦
      ProverAsm.Bus.X64.LeafFns.Form.form_to ka (ProverAsm.Bus.X64.LayoutOf.Tail.End.growTo (Stp := AllocAbort) (S := S0 + 128) kb kf hmal hre le_rfl fun _ h ↦ h) (by omega) m hm
    eq := eqTo ke }

/-- A refused `__rust_alloc` of the loop's own. -/
theorem AllocRef.refused (hB : BusCalls rt S0 Sw tb cell offS) {i : Nat} (hi : (i, rustAllocLabel) ∈ (callsIn balanceCode 0 balanceCode.length).map fun c ↦ (c.1, c.2.getD "")) (h : AllocRef k (i + 1) s0 st) : BalanceRefused k s0 st :=
  let ⟨he, _, hc, hpc, hr⟩ := h
  balance_lib hi allocOf_rust (leafJob_allocs hB.list) hc rfl hpc hr he

end

#guard_axioms loopCallees
#guard_axioms AllocRef.refused

end

end ProverAsm.Bus.X64.Balance.CutState
