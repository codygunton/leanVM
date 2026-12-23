module

public import ProverAsm.Bus.X64.LeaveGroups.CpRows

/-!
# `leave_groups`: a copy's step

From `cp` (`Inp.cp_step`): copy `j` of group `gi` writes its eight rows (`Inp.cp_after`); then the next copy
(`Inp.cp_more`) or, after the eighth, the group's end (`end_next`, `end_last`). The eight bound checks' panics are
unreachable: the rows `64 gi + j + 8 p` are below `64 n` (`cp_bound`).
-/

namespace ProverAsm.Bus.X64.LeaveGroups

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Callees ProverAsm.Bus.X64.LayoutTables
open ProverX64V3Clmul.Bus.QuaternaryLayerStateLeaveGroups

set_option Elab.async false

public section

/-- A row index the copy checks is below `64 n`. -/
theorem cp_bound [Kraken.Labels] {E : Env} {gi j n c : Nat} (h51 : E.vars 51 = BitVec.ofNat 64 (64 * gi + j))
    (h29 : E.vars 29 = BitVec.ofNat 64 (64 * n)) (hgi : gi < n) (hj : j < 8) (hn : 64 * n < 2 ^ 64) (hc : c ≤ 56) :
    (SBool.cmp .ult .W64 (.bin .add .W64 (.var 51) (.lit c)) (.var 29)).eval E = true := by
  change CmpOp.apply .ult .W64 ((Sym.bin .add .W64 (.var 51) (.lit c)).eval E) (E.vars 29) = true
  rw [add_eval, show (Sym.var 51).eval E = E.vars 51 from rfl, show (Sym.lit c).eval E = BitVec.ofNat 64 c from rfl,
    h51, h29, ← BitVec.ofNat_add, ult_ofNat (by omega) hn]
  simp only [decide_eq_true_eq]
  omega

/-- The copy's last test: `192 + (184 + 192 j)` is `1720` exactly at `j = 7`. -/
theorem cp_test [Kraken.Labels] {E : Env} {j : Nat} (hj : j < 8) (h50 : E.vars 50 = BitVec.ofNat 64 (184 + 192 * j)) :
    (SBool.cmp .eq .W64 (.bin .add .W64 (.lit 192) (.var 50)) (.lit 1720)).eval E = decide (j = 7) := by
  change CmpOp.apply .eq .W64 ((Sym.bin .add .W64 (.lit 192) (.var 50)).eval E) (BitVec.ofNat 64 1720) = _
  rw [add_eval, show (Sym.var 50).eval E = E.vars 50 from rfl, show (Sym.lit 192).eval E = BitVec.ofNat 64 192 from rfl,
    h50, ← BitVec.ofNat_add, eq_ofNat (by omega) (by decide)]
  by_cases h : j = 7 <;> simp [h]
  omega

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {ly : Layer} {b : LayerBufs} {m0 : MachineData}
  {k : Nat} {g : Nat → BitVec 64} {st : MachineState}
variable (I : Inp rt S σ0 ly b m0)
include I

omit [Host] I in
/-- **A byte of a copy's ranges**: the frame's, or a byte of the block. -/
theorem cp_split {E : Env} {p : BitVec 64} (hB : NoWrap p (1536 * nG ly)) {c : Nat}
    (hb6 : E.regions[6]? = some (p + BitVec.ofNat 64 c, 1368)) (hc : c + 1368 ≤ 1536 * nG ly)
    {L : List (Nat × Nat × Nat)} (hL : ∀ q ∈ L, q = (0, 0, 256) ∨ (q.1 = 6 ∧ q.2.2 ≤ 1368)) {a : BitVec 64}
    (ha : InLim E L a) : InLim E [(0, 0, 256)] a ∨ ∃ i < 1536 * nG ly, a = p + BitVec.ofNat 64 i := by
  obtain ⟨q, hq, x, sz, hx, h1, h2⟩ := ha
  rcases hL q hq with rfl | ⟨h6, hhi⟩
  · exact .inl ⟨_, List.mem_singleton_self _, x, sz, hx, h1, h2⟩
  · refine .inr ?_
    obtain ⟨r, lo, hi⟩ := q
    simp only at h6 hhi h1 h2
    subst h6
    rw [hb6, Option.some.injEq, Prod.mk.injEq] at hx
    obtain ⟨rfl, rfl⟩ := hx
    unfold NoWrap at hB
    rw [toNat_add_ofNat _ _ (by omega)] at h1 h2
    obtain ⟨i, hi', rfl⟩ := addr_of_range (b := p) (a := a) (n := 1536 * nG ly) (by omega) (by omega)
    exact ⟨i, hi', rfl⟩

/-- The copy's ranges' bytes: the stack's or the block's. -/
theorem Inp.cp_R (hS : 256 ≤ S) (hA : AtL k S σ0 m0 cp (PCp rt σ0 m0 ly b) g st) {p : BitVec 64}
    (hB : NoWrap p (1536 * nG ly)) {c : Nat}
    (hb6 : (cp.envAt k g st.data).regions[6]? = some (p + BitVec.ofNat 64 c, 1368)) (hc : c + 1368 ≤ 1536 * nG ly)
    {a : BitVec 64} (ha : InLim (cp.envAt k g st.data) cpLim a) :
    scratchRet m0 S a ∨ ∃ i < 1536 * nG ly, a = p + BitVec.ofNat 64 i :=
  (cp_split hB hb6 hc (fun q hq ↦ (cpLim_mem hq).imp id fun ⟨p, hp, he⟩ ↦ by
    subst he; exact ⟨rfl, show 192 * p + 24 ≤ 1368 by omega⟩) ha).imp_left
    (I.frame_lim hS hA (by decide))

end

end

end ProverAsm.Bus.X64.LeaveGroups
