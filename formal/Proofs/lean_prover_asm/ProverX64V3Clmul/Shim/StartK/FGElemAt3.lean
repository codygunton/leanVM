module

public import ProverX64V3Clmul.Shim.StartK.FGElemAt1

/-!
# `start`'s phase G: a witness element's columns

- `colsIn_of`: the stream's columns at `e + 24` in memory that agrees on its 48 bytes and their
  blocks.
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

/-- **A stream's columns at `e + 24`** in memory `D` that agrees with `d` on its 48 bytes and the
columns' blocks. -/
theorem colsIn_of {d D : DataMem} {e : BitVec 64} {es : List (List E)} (h48 : AgreeAt d D e 48)
    (hm : Mapped d e 48) (h5 : fieldOf d e 5 = es.length)
    (hb : VecBody d 24 8 (ProverAsm.Model.End.Repr.ColAt d) (fieldOf d e 3) (fieldOf d e 4) es)
    (hag : ∀ b ∈ innerBlocks d (BitVec.ofNat 64 (fieldOf d e 4)) 0 (fieldOf d e 5) ++
      vecBlock 24 (fieldOf d e 3) (fieldOf d e 4), AgreeAt d D b.1 b.2) :
    VecIn D e 24 24 8 (ProverAsm.Model.End.Repr.ColAt D) es := by
  have hmD := h48.mapped hm
  have f : ∀ k, k < 3 → fieldOf D (e + BitVec.ofNat 64 24) k = fieldOf d e (3 + k) := fun k hk ↦ by
    rw [show (24 : Nat) = 8 * 3 from rfl, fieldOf_add, h48.field (by omega)]
  refine vecIn_of (fun i hi ↦ by rw [addr2]; exact hmD _ (by omega)) ?_ ?_
  · rw [f 2 (by decide), h5]
  · rw [f 0 (by decide), f 1 (by decide)]
    have hp : (BitVec.ofNat 64 (fieldOf d e 4)).toNat = fieldOf d e 4 := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (LibcWitness.wordOf_lt _ _)
    have hb' : VecBody d 24 8 (ProverAsm.Model.End.Repr.ColAt d) (fieldOf d e 3)
        (BitVec.ofNat 64 (fieldOf d e 4)).toNat es := by rw [hp]; exact hb
    have := (streamVec_frame (d' := D) (p := BitVec.ofNat 64 (fieldOf d e 4)) hb'
      fun b hb i hi ↦ hag b (by rw [h5]; rw [hp] at hb; exact hb) i hi).1
    rwa [hp] at this

end

end ProverX64V3Clmul.Shim.StartK
