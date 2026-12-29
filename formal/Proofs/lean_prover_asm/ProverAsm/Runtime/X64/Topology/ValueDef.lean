module

public import ProverAsm.Runtime.X64.Hrk.KitDef
public import ProverX64V3Clmul.Execute.SegRun.WordMove

/-!
# Part of `Value` (x86-64)

Declarations of `ProverAsm.Runtime.X64.Topology.Value`:
`eq64`, `and64`, `wordAt_ret`.
-/

namespace ProverAsm.Runtime.Topo

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Runtime.Hrk

public section

section
variable [Kraken.Labels] {env : Env} {a b : Sym}

theorem eq64 : (SBool.cmp .eq .W64 a b).eval env = decide (a.eval env = b.eval env) := by
  simp only [SBool.eval, CmpOp.apply, low_W64]
  rw [Bool.eq_iff_iff]
  simp

theorem and64 : (Sym.bin .and .W64 a a).eval env = a.eval env := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
  exact BitVec.and_self

end

/-- The return address's word. -/
theorem wordAt_ret {m : MachineData} (hm : Mapped m.dmem (rspOf m) 8) :
    WordAt m.dmem (rspOf m) 8 (retOf m).toBitVec.toNat := by
  have h := wordAt_self hm
  have hl : wordOf m.dmem (rspOf m) 8 < 2 ^ 64 := Nat.lt_of_lt_of_eq (wordOf_lt_pow m.dmem (rspOf m) 8) (by decide)
  have hr : (retOf m).toBitVec = BitVec.ofNat 64 (wordOf m.dmem (rspOf m) 8) := by
    rw [retOf_eq_word, word_of_wordAt h]
    exact Int64.toBitVec_ofBitVec _
  rw [hr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl]
  exact h

end

end ProverAsm.Runtime.Topo
