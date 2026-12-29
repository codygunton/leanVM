module

public import ProverAsm.Bus.X64.Sort.QsK.SsUU.Table
public import ProverAsm.Bus.X64.Sort.QsK.SsUU.Walks
public import ProverAsm.Bus.X64.Sort.Qs.Tails
public import ProverAsm.Bus.X64.Sort.InsUU.Facts
public import ProverAsm.Bus.X64.Sort.QsK.SsLeaf

/-!
# `quicksort<(usize, usize)>`'s small sort: a leaf in the frame's top

`QsK.Ss`'s leaf (`QsK.SsLeaf`) with the scratch's area `840` bytes below the entry's RSP (`Parts 840`); the frame's
top's RSP (`rs_el`, `ev_spAdd`); the code's compare of two pairs (`InsUU.condH`, `InsUU.condK`) as the key order
(`lexLe_key`).
-/

namespace ProverAsm.Bus.X64.Sort.QsK.SsUU

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort
open ProverAsm.Bus.X64.Sort.Qs ProverAsm.Bus.X64.Sort.QsK.Ss
open ProverAsm.Bus.X64.Sort.SmallP (hl srcL srcR Ins cpB put_elem regions_of)
open ProverAsm.Bus.X64.LayoutTables (rsp_sub)

set_option Elab.async false

@[expose] public section

/-! ## The frame's top's RSP -/

/-- The frame's top's RSP, `16` below the scratch: element `j` of the scratch is `16 (j + 1)` past it. -/
theorem rs_el (m0 : MachineData) (j : Nat) :
    rspOf m0 - BitVec.ofNat 64 48 + BitVec.ofInt 64 (-792) + BitVec.ofNat 64 (16 * (j + 1)) = el (sp m0) j := by
  rw [show 16 * (j + 1) = 16 + 16 * j by omega, ← addr_add, BitVec.add_assoc (rspOf m0 - BitVec.ofNat 64 48),
    show BitVec.ofInt 64 (-792) + BitVec.ofNat 64 16 = BitVec.ofInt 64 (-776) by decide, sp_eq]

section
variable [Kraken.Labels] {E : Env}

theorem ev_spAdd {b : BitVec 64} {n : Nat} (h0 : E.regions[0]? = some (b, n)) (x : Sym) :
    (spAdd x).eval E = b + BitVec.ofInt 64 (-792) + x.eval E := by
  rw [spAdd, ev_add, rspS, ev_ptr h0]

end

/-! ## The compare -/

section
variable [Kraken.Labels]

/-- **The code's compare**, `jne` on the byte against `1`: `y` at most `x` by the key. -/
theorem cmpH {E : Env} {a0 a1 b0 b1 : Sym} {x y : T} (hx : x.1 < 2 ^ 64 ∧ x.2 < 2 ^ 64)
    (hy : y.1 < 2 ^ 64 ∧ y.2 < 2 ^ 64) (ha0 : a0.eval E = BitVec.ofNat 64 x.1) (ha1 : a1.eval E = BitVec.ofNat 64 x.2)
    (hb0 : b0.eval E = BitVec.ofNat 64 y.1) (hb1 : b1.eval E = BitVec.ofNat 64 y.2) :
    (SBool.not (SBool.cmp .eq .W8 (InsUU.lessF a0 a1 b0 b1) (.lit 1))).eval E = decide (keyUU y ≤ keyUU x) := by
  rw [InsUU.condH hx hy ha0 ha1 hb0 hb1]
  exact decide_eq_decide.mpr (lexLe_key hy.2 hx.2)

/-- The code's compare, `jne` on the byte tested: `x` below `y` by the key. -/
theorem cmpK {E : Env} {a0 a1 b0 b1 : Sym} {x y : T} (hx : x.1 < 2 ^ 64 ∧ x.2 < 2 ^ 64)
    (hy : y.1 < 2 ^ 64 ∧ y.2 < 2 ^ 64) (ha0 : a0.eval E = BitVec.ofNat 64 x.1) (ha1 : a1.eval E = BitVec.ofNat 64 x.2)
    (hb0 : b0.eval E = BitVec.ofNat 64 y.1) (hb1 : b1.eval E = BitVec.ofNat 64 y.2) :
    (SBool.not (SBool.cmp .eq .W8 (.bin .and .W8 (InsUU.lessF a0 a1 b0 b1) (InsUU.lessF a0 a1 b0 b1))
        (.lit 0))).eval E =
      decide (keyUU x < keyUU y) := by
  rw [InsUU.condK hx hy ha0 ha1 hb0 hb1]
  have := lexLe_key hy.2 hx.2
  by_cases h : LexLe y x
  · simp [h, Nat.not_lt.mpr (this.mp h)]
  · simp [h, Nat.lt_of_not_le (mt this.mpr h)]

end

end

end ProverAsm.Bus.X64.Sort.QsK.SsUU
