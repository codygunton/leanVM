module

public import ProverX64V3Clmul.Shim.StartK.FGElemAt2
public import ProverX64V3Clmul.Shim.StartK.FGElemAt3

/-!
# `start`'s phase G: a witness element from its parts

- `witnessElem_of`: the element `(String, Vec<Vec<F192>>)` at `e` from its name's `String`
  (`NameStr`) and its columns (`VecBody` of `ColAt`), read through `shimRepr`'s restriction.
-/

namespace ProverX64V3Clmul.Shim.StartK

set_option linter.unusedSectionVars false

open ProverX64V3Clmul.Shim.Start
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Model.End ProverAsm.Model.End.Repr ProverAsm.Model.Shim ProverAsm.Model.Execute
open ProverX64V3Clmul.Shim (RtNow TodoOk)
open ProverAsm.Statement.TranscriptTier (Disjoint stackRegion NotOwned InRegions)
open ProverX64V3Clmul.Shim.DecodeOp (u64At)
open ProverX64V3Clmul.Prove.LeanvmProverPinStart (code)
open LeanVM.Parameters (E)

@[expose] public section

/-- **A witness element from its parts**: its 48 bytes data memory, the name's `String` at `0`,
the stream's columns at `24`. -/
theorem witnessElem_of {d : DataMem} {e : BitVec 64} {name : String} {es : List (List E)}
    (hm : Mapped d e 48) (hN : NameStr d (fieldOf d e 0) (fieldOf d e 1) (fieldOf d e 2) name)
    (h5 : fieldOf d e 5 = es.length)
    (hb : VecBody d 24 8 (ProverAsm.Model.End.Repr.ColAt d) (fieldOf d e 3) (fieldOf d e 4) es) :
    shimRepr.witnessElem d e (name, es) := by
  rw [witnessElem_eq]
  have hag : ∀ b ∈ (e, 48) :: elemBlocks d e,
      AgreeAt d (restrict d ((e, 48) :: elemBlocks d e)) b.1 b.2 := fun b hb i hi ↦
    restrict_of_mem' hb hi
  have h48 := hag (e, 48) List.mem_cons_self
  have hmem : ∀ b ∈ elemBlocks d e, b ∈ (e, 48) :: elemBlocks d e := fun b hb ↦
    List.mem_cons_of_mem _ hb
  have hc := hN.1
  unfold ElemAt
  refine ⟨h48.mapped hm, strIn_of h48 hm hN fun i hi ↦ ?_, colsIn_of h48 hm h5 hb fun b hb ↦
    hag b (hmem b (by unfold elemBlocks; rw [List.append_assoc]; exact List.mem_append_right _ hb))⟩
  have hi' : i < fieldOf d e 0 := by rw [hc]; exact hi
  have hc0 : fieldOf d e 0 ≠ 0 := by omega
  have hblk : (BitVec.ofNat 64 (fieldOf d e 1), 1 * fieldOf d e 0) ∈ elemBlocks d e := by
    unfold elemBlocks vecBlock
    simp only [hc0, ↓reduceIte]
    exact List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)
  exact hag _ (hmem _ hblk) i (by show i < 1 * fieldOf d e 0; omega)

end

end ProverX64V3Clmul.Shim.StartK
