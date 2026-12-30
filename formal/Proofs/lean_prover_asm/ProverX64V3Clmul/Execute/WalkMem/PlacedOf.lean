module

public import ProverX64V3Clmul.Execute.WalkMem.Placed
public import Bridge.ProverX64V3Clmul.Code.Execute.KeccakPlaceValue
import ProverAsm.Heavy

/-!
# `walk::<Mem>`'s functions are placed, from a list of placed functions

`walkMemCode` names each function that `walk::<Mem>` reaches. A list of placed functions that has them all gives `WalkMemPlaced`
(`WalkMemPlaced.of_codes`), and `isa::keccak::place_value` (`placeValue_of_codes`), which `walkMem_of_contracts` takes on its own.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 Kraken.X64

@[expose] public section

/-- The functions of `HintsPlaced`: the g-power table's and `bounded_dlog`'s. -/
def walkHintsCode : List (List Directive) :=
  [HintsGPowClosure02.code, GPowNew.code, GPowExtend.code, IndexNew.code, IndexInsert.code, Field.Gf264F64GrowOne.code,
   Std.RawVecInnerFinishGrow.code, Field.F64Inv.code, Field.Gf264Frobenius.code, HintsBoundedDlog.code, HintsGPowClosure0.code, GPowFind.code,
   GPowLogMiss.code]

/-- The functions of `FmtPlaced`: `format!`'s. -/
def walkFmtCode : List (List Directive) :=
  [Runtime.FormatInner.code, Runtime.FmtWrite.code, Runtime.StringWriteStr.code, Runtime.ReserveAlloc.code, Isa.RawVecInnerFinishGrow.code,
   Runtime.FmtPad.code, Runtime.FmtPadIntegral.code, Runtime.FmtWritePrefix.code, Runtime.FmtStrVerifier.code, Runtime.FmtStrCore.code,
   Runtime.FmtString.code, Runtime.FmtUsize.code, Runtime.FmtU32.code]

/-- **The functions that `walk::<Mem>` reaches**, itself the first. -/
def walkMemCode : List (List Directive) :=
  [ExecuteMem.code, ExecuteMem2.code, MemGrow.code, MemLink.code, MemConflict.code, MemSpread.code, MemClosure20.code, ExecuteWalkNext.code,
   StreamPop.code, TraceRowSetRowSet.code, ExecuteCellGrowOne.code, TraceDrowGrowOne.code, Std.RawVecGrowOne2.code, Std.RawVecGrowOne7.code,
   Runtime.ReserveCore.code, Runtime.FinishGrowCore.code, KeccakKeccakInput.code, ExecuteFoldClosure02.code, Std.AllocGlobal.code,
   ExecErrorNew.code, KeccakPlaceValue.code] ++
    walkHintsCode ++ walkFmtCode

end

public section

variable [Host] {fns : List (Kraken.Label × List Directive)}

/-- **`walk::<Mem>`'s functions are placed** where a list of placed functions has them. -/
theorem WalkMemPlaced.of_codes (hsub : walkMemCode ⊆ fns.map Prod.snd) (hp : ∀ f ∈ fns, ∃ k, Placed f.2 k) : WalkMemPlaced := by
  have h : ∀ c ∈ walkMemCode, ∃ k, Placed c k := fun c hc ↦ by
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp (hsub hc)
    exact hp f hf
  have hh : ∀ c ∈ walkHintsCode, ∃ k, Placed c k := fun c hc ↦ h c (List.mem_append_left _ (List.mem_append_right _ hc))
  have hf : ∀ c ∈ walkFmtCode, ∃ k, Placed c k := fun c hc ↦ h c (List.mem_append_right _ hc)
  simp only [walkMemCode, walkHintsCode, walkFmtCode, List.cons_append, List.nil_append, List.forall_mem_cons] at h hh hf
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, -⟩ := h
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, -⟩ := hh
  obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, -⟩ := hf
  exact {
    walk := w0
    hints := ⟨⟨⟨g0, g1, g2, g3, g4, g5, g6, g7, g8⟩, g9, g10⟩, g11, g12⟩
    heapBase := w1
    memGrow := w2
    memLink := w3
    conflict := w4
    spread := w5
    keccakFault := w6
    shuntNext := w7
    pop := w8
    rowSetDrop := w9
    cellGrowOne := w10
    drowVecGrowOne := w11
    lanesGrowOne := w12
    u32GrowOne := w13
    u32Reserve := w14
    finishGrow := w15
    keccakInput := w16
    linksRehash := w17
    fallibleCapacity := w18
    execErrorNew := w19
    format := ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12⟩ }

/-- **`isa::keccak::place_value` is placed** there too. -/
theorem placeValue_of_codes (hsub : walkMemCode ⊆ fns.map Prod.snd) (hp : ∀ f ∈ fns, ∃ k, Placed f.2 k) :
    ∃ k, Placed KeccakPlaceValue.code k := by
  obtain ⟨f, hf, he⟩ := List.mem_map.mp (hsub (show KeccakPlaceValue.code ∈ walkMemCode by simp only [walkMemCode, List.cons_append, List.mem_cons, true_or, or_true]))
  exact he ▸ hp f hf

end

#guard_axioms WalkMemPlaced.of_codes
#guard_axioms placeValue_of_codes

end ProverX64V3Clmul.Execute.WalkMem
