module

public import ProverX64V3Clmul.Execute.ExecOnce.OnceCallees
public import ProverX64V3Clmul.Execute.SegRun.Top.OnceCallees
import ProverAsm.Heavy

/-!
# The placed code of `execute_once`'s callees, from a list of placed functions (x86-64)

`onceCode`: the bodies that `OnceCode` names. `OnceCode.of_codes`: they are in the program, so `OnceCode` holds. The two entry labels of `PlanCode` are at the start of their
functions, because a placed function's labels are the program's (`Placed.label`).
`execCode_of_inventory`: a list of functions, each placed, that has these bodies, those of `segRunCode` and those of `extraCode`, gives the three premises on placed code of
`once_closed_in`.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64
open ProverX64V3Clmul.Execute.SegRun.Top (SegRunPlaced segRunCode)

@[expose] public section

/-- **The bodies that `execute_once` calls**, `segments::run`, `walk::<Mem>` and `execute_once` itself apart, each once. -/
def onceCode : List (List Directive) :=
  [Runtime.FormatInner.code, Runtime.FmtWrite.code, Runtime.StringWriteStr.code, Runtime.ReserveAlloc.code, Isa.RawVecInnerFinishGrow.code, Runtime.FmtPad.code,
    Runtime.FmtPadIntegral.code, Runtime.FmtWritePrefix.code, Runtime.FmtStrVerifier.code, Runtime.FmtStrCore.code, Runtime.FmtString.code, Runtime.FmtUsize.code,
    Runtime.FmtU32.code, ExecErrorNew.code, ExecuteFoldClosure0.code, Std.AllocGlobal.code, Bus.LeafBlockGrowOne.code, Runtime.FinishGrowCore.code,
    Runtime.GrowOneVerifier.code, Isa.RawVecInnerFinishGrow2.code, HintsGPowClosure02.code, GPowNew.code, GPowExtend.code, IndexNew.code, IndexInsert.code,
    Field.Gf264F64GrowOne.code, Std.RawVecInnerFinishGrow.code, Field.F64Inv.code, Field.Gf264Frobenius.code, MemGrow.code, ExecuteCellGrowOne.code,
    ExecutePlanClosure0.code, ExecutePlanNext.code, TraceDrowGrowOne.code]

end

public section

variable [Host]

/-- **`OnceCode` from its bodies' placement.** -/
theorem OnceCode.of_codes (h : ∀ b ∈ onceCode, ∃ k, Placed b k) : OnceCode := by
  simp only [onceCode, List.forall_mem_cons] at h
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, errNew, rehash, allocGlobal, blockGrow, finishGrow, usizeGrow, finishGrow2, g1, g2, g3, g4, g5, g6, g7, g8,
    g9, memGrow, cellGrow, ⟨kc, hc⟩, ⟨kn, hn⟩, ⟨kg, hg⟩, -⟩ := h
  obtain ⟨kf, hf⟩ := id finishGrow
  obtain ⟨kr, hr⟩ := id rehash
  obtain ⟨ka, ha⟩ := id allocGlobal
  exact {
    fmt := ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13⟩
    errNew, rehash, allocGlobal, blockGrow, finishGrow, usizeGrow, finishGrow2
    gpow := ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩
    memGrow, cellGrow
    plan := ⟨kc, kn, kg, kf, kr, ka, {
      clos := hc
      closAt := hc.label (j := 0) rfl
      next := hn
      nextAt := hn.label (j := 0) rfl
      grow := hg
      finish := hf
      rehash := hr
      alloc := ha }⟩ }

/-- **The executor's three premises on placed code from one list of placed functions** that has their bodies. -/
theorem execCode_of_inventory {fns : List (Kraken.Label × List Directive)} (hs : onceCode ++ segRunCode ++ extraCode ⊆ fns.map Prod.snd)
    (h : ∀ f ∈ fns, ∃ k, Placed f.2 k) : OnceCode ∧ SegRunPlaced ∧ ExtraPlaced := by
  have key : ∀ b ∈ onceCode ++ segRunCode ++ extraCode, ∃ k, Placed b k := fun b hb ↦ by
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 (hs hb)
    exact h f hf
  exact ⟨.of_codes fun b hb ↦ key b (List.mem_append_left _ (List.mem_append_left _ hb)), fun b hb ↦ key b (List.mem_append_left _ (List.mem_append_right _ hb)),
    fun b hb ↦ key b (List.mem_append_right _ hb)⟩

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.OnceCode.of_codes
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.execCode_of_inventory
