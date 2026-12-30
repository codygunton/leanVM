module

public import ProverX64V3Clmul.Shim.StartK.FGChecks

/-!
# `start`'s phase G: the stream's element's bytes

The element `(String, Vec<Vec<F192>>)` a leaf copies to `16(%rsp)` before the stream's `push_mut`:
- `elemBytes`: its 48 bytes, as ghosts `89` to `91` and `95` to `97` hold them;
- `elemPiece_byte`: byte `t` of a leaf's copy (`elemPiece`).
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

/-! ## The element's bytes -/

/-- The element's 48 bytes, as ghosts `89` to `91` (the name) and `95` to `97` (the stream) hold
them. -/
def elemBytes (g : Nat → BitVec 64) : List UInt8 :=
  (List.range 48).map fun t ↦ byteOf (g ([89, 90, 91, 95, 96, 97].getD (t / 8) 0)) (t % 8)

theorem elemBytes_length (g : Nat → BitVec 64) : (elemBytes g).length = 48 := by
  simp [elemBytes]

theorem elemBytes_get (g : Nat → BitVec 64) {t : Nat} (ht : t < (elemBytes g).length) :
    (elemBytes g)[t] = byteOf (g ([89, 90, 91, 95, 96, 97].getD (t / 8) 0)) (t % 8) := by
  simp [elemBytes]

/-- **A copied element's byte** (`elemPiece`): byte `t` of the element's words. -/
theorem elemPiece_byte [Kraken.Labels] (env : Env) {t : Nat} (ht : t < 48) :
    byteOf ((elemPiece t).1.eval env) (elemPiece t).2 =
      byteOf (env.vars ([89, 90, 91, 95, 96, 97].getD (t / 8) 0)) (t % 8) := by
  unfold elemPiece
  by_cases h4 : t / 8 = 4
  · simp only [h4, ↓reduceIte]
    by_cases hl : t % 8 < 4
    · simp only [hl, ↓reduceIte, eval_bytes]
      rw [byteOf_bytesOf' _ hl (by omega), Nat.zero_add]
      rfl
    · simp only [hl, ↓reduceIte, eval_bytes]
      rw [byteOf_bytesOf' _ (show t % 8 - 4 < 4 by omega) (by omega),
        show 4 + (t % 8 - 4) = t % 8 by omega]
      rfl
  · simp only [h4, ↓reduceIte]
    rfl

end

end ProverX64V3Clmul.Shim.StartK
