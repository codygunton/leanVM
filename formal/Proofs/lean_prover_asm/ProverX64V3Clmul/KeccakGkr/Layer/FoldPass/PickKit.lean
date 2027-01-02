module

public import ProverX64V3Clmul.KeccakGkr.Layer.FoldPass.Pick
import ProverAsm.Heavy

/-!
# `Round::fold`'s pass closure: what the picks of a row's sources share (x86-64)

After each division the code checks the row's place, computes its address and goes to the next division, or to `fold_row`. `vals` has the registers and the locals as numbers and
the two addresses; `leaf_row` what a leaf of such a walk keeps.
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.FoldPass

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.ProverSumsClosure12
open ProverX64V3Clmul.KeccakGkr.Layer.Pass
open ProverX64V3Clmul.KeccakGkr.SlotSlices (wenv add_off ldW ld ptr0)
open ProverX64V3Clmul.KeccakGkr.Value (Win Win.walk Win.byte)

public section

variable [Host] {k : Nat} {x : Cx} {P : PassModel} {W : FoldModel} {T : FoldEnv} {slots dst : BitVec 64} {bs : List (BitVec 64 × Nat)} {a : BitVec 64} {v : Fin 8 → ℕ → ℕ} {t j : Nat}

/-- The addresses of a row, as the code computes them: a padding row's, and one of the source table. -/
@[expose] def padT : Sym := .bin .add .W64 (.load 0 40 8) (.bin .mul .W64 (.bin .mul .W64 (.reg .rax) (.lit 4800)) (.lit 8))
@[expose] def srcT : Sym := .bin .add .W64 (.load 0 48 8) (.bin .mul .W64 (.bin .mul .W64 (.bin .add .W64 (.reg .rdx) (.bin .mul .W64 (.reg .rax) (.reg .r13))) (.lit 4800)) (.lit 8))

/-- **The numbers after a division** of `rowU b`: the quotient `q`, the remainder `r`. -/
structure Vals (x : Cx) (P : PassModel) (W : FoldModel) (T : FoldEnv) (t j b q r : Nat) (E : Env) : Prop where
  rax : ((Sym.reg .rax).eval E).toNat = q
  rdx : ((Sym.reg .rdx).eval E).toNat = r
  r13 : ((Sym.reg .r13).eval E).toNat = W.fromLive
  rsi : ((Sym.reg .rsi).eval E).toNat = W.nE
  rcx : ((Sym.reg .rcx).eval E).toNat = W.fromM
  pads : ((Sym.load 0 8 8).eval E).toNat = x.E.nPads
  src : ((Sym.load 0 16 8).eval E).toNat = W.nSrc
  lt : x.E.nPads < 18446744073709551616 ∧ W.nSrc < 18446744073709551616 ∧ W.fromLive < 18446744073709551616
  live : r < W.fromLive → (r + q * W.fromLive + 1) * 4800 ≤ W.nSrc ∧ srcT.eval E = rowPtr x W T (rowU W P t j b)
  pad : ¬ r < W.fromLive → (q + 1) * 4800 ≤ x.E.nPads ∧ padT.eval E = rowPtr x W T (rowU W P t j b)

theorem vals (hx : FOk x P W T slots dst) (ht : t < x.c.stop) (hj : j < x.M.n t) {b : Nat} (hb : b < W.nE) {X : MachineData → Prop} {m : MachineData}
    (h : DivSt x P W T a v t j (rowU W P t j b) X m) {rs : List (BitVec 64 × Nat)} {ro : List Nat} :
    ∃ q r, Vals x P W T t j b q r (wenv m ((x.B, x.F) :: rs) ro 0) := by
  obtain ⟨b1, _b2, b3, b4, b5, b6, b7, b8⟩ := hx.bound ht hj hb
  have hE : W.nE < 2 ^ 64 := by have := hx.inv.2.2.2.2.2.2.1; omega
  have n : ∀ {r : Reg64} {y : Nat}, reg m r = BitVec.ofNat 64 y → y < 2 ^ 64 → ((Sym.reg r).eval (wenv m ((x.B, x.F) :: rs) ro 0)).toNat = y := fun h hy ↦
    (congrArg _ h).trans ((BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt hy))
  have q1 : rowU W P t j b / W.fromM < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) b1
  have q2 : rowU W P t j b % W.fromM < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.mod_le _ _) b1
  have e1 := n h.rax q1
  have e2 := n h.rdx q2
  have e3 := n h.row.r13 b4
  refine ⟨_, _, e1, e2, e3, n h.row.rsi hE, n h.row.rcx b3, h.row.body.mem.loadN (by simp [lTask]) b6, h.row.body.mem.loadN (by simp [lTask]) b5, ⟨b6, b5, b4⟩,
    fun hl ↦ ⟨b7 hl, ?_⟩, fun hl ↦ ⟨b8 hl, ?_⟩⟩
  · unfold rowPtr
    rw [ite_eq_left hl]
    refine ptr_eq (h.row.body.mem.load (by simp [lTask])) ?_
    simp only [tn_mul, tn_add, tn_lit, e1, e2, e3]
    have := b7 hl
    omega
  · unfold rowPtr
    rw [ite_eq_right hl]
    refine ptr_eq (h.row.body.mem.load (by simp [lTask])) ?_
    simp only [tn_mul, tn_lit, e1]
    omega

/-- A register that holds the next row's number. -/
theorem next_u {E : Env} {y : Sym} {u c : Nat} (hy : (y.eval E).toNat = u) (_h : u + c < 2 ^ 64) :
    (Sym.bin .add .W64 y (.lit c)).eval E = BitVec.ofNat 64 (u + c) ∧ (Sym.bin .add .W64 (.lit c) y).eval E = BitVec.ofNat 64 (u + c) := by
  constructor <;> refine BitVec.eq_of_toNat_eq ?_ <;> rw [tn_add, hy, tn_lit, BitVec.toNat_ofNat] <;> omega

theorem trunc_u {E : Env} {y : Sym} {u : Nat} (hy : y.eval E = BitVec.ofNat 64 u) (h : u < 2 ^ 32) : (Sym.un .trunc .W32 y).eval E = BitVec.ofNat 64 u := by
  refine BitVec.eq_of_toNat_eq ?_
  rw [tn_trunc, hy, BitVec.toNat_ofNat]
  omega

/-- A leaf that writes nothing and keeps the loop's registers; the registers `l` have the given values. -/
@[expose] def leafB (S : SState) (l : List (Reg64 × Sym)) : Bool :=
  writesWithin S [] && stays S rowRegs && decide (S.reg .rsp = some (.ptr 0 8)) && l.all fun p ↦ decide (S.reg p.1 = some p.2)

theorem leaf_row (hx : FOk x P W T slots dst) (ht : t < x.c.stop) (hj : j < x.M.n t) {m m' : MachineData} {rs : List (BitVec 64 × Nat)} {ro : List Nat} {ret : BitVec 64} {S : SState}
    {l : List (Reg64 × Sym)} (hwf : (wenv m ((x.B, x.F) :: rs) ro ret).WFRo) (hm : Match (wenv m ((x.B, x.F) :: rs) ro ret) S m') (h : RowSt x P W T a v t j m)
    (hS : leafB S l = true) : RowSt x P W T a v t j m' ∧ ∀ p ∈ l, reg m' p.1 = p.2.eval (wenv m ((x.B, x.F) :: rs) ro ret) := by
  obtain ⟨h1, h4⟩ := Bool.and_eq_true_iff.1 hS
  obtain ⟨h1, h3⟩ := Bool.and_eq_true_iff.1 h1
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h1
  exact ⟨h.keep hx.toOk ht (by have := (hx.toOk.task ht).2.2.2.2.1; omega) ((hm.regs .rsp _ (of_decide_eq_true h3)).trans h.rsp.symm) hm.df (quiet hwf hm h1) (stays_at hm h2),
    fun p hp ↦ hm.regs p.1 _ (of_decide_eq_true (List.all_eq_true.1 h4 p hp))⟩

@[expose] def r9p (c : Nat) : Sym := .bin .add .W64 (.reg .r9) (.lit c)
@[expose] def r9q : Sym := .bin .add .W64 (.lit 3) (.reg .r9)
@[expose] def lo32 (y : Sym) : Sym := .un .trunc .W32 y

/-- The write's `Vec` of weights is a region that the claim only reads, and its pointer. -/
theorem FOk.eqV (hx : FOk x P W T slots dst) {p : Option (BitVec 64)} : Rg x p (.fix, T.eqV, 24) ∧
    ∀ {l : List (Nat × BitVec 64)} {d : DataMem}, Mem x p l d → WordAt d (T.eqV + BitVec.ofNat 64 8) 8 T.eqs.toNat := by
  obtain ⟨-, -, -, -, i5, -, -, -, -, -, -, -, i13, -⟩ := hx.inv
  have rd : ∀ i < 24, PassRd x.E x.R x.WRd (T.eqV + BitVec.ofNat 64 i) := fun i hi ↦ hx.wr_rd (.inr (.inr (.inl (LibcWitness.inRange_ofNat hi (by decide)))))
  exact ⟨rdR (by decide) i13 rd, fun hm ↦ hm.rd hx.toOk i5 fun i hi ↦ by rw [add_off]; exact rd _ (by omega)⟩

end

end ProverX64V3Clmul.KeccakGkr.Layer.FoldPass
