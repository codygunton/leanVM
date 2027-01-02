module

public import ProverAsm.Bus.X64.Table.Prove.Form.Best
public import ProverAsm.Bus.X64.Table.Prove.Form.EightWalks
import all ProverAsm.Bus.X64.Table.Prove.Form.EightWalks
import ProverAsm.Bus.X64.Kit
import ProverAsm.Bus.X64.BodyKit.Ev
import ProverAsm.Runtime.X64.Reach
import ProverAsm.Heavy

/-!
# A turn of the groups: the vector search for the left factor (428 to 496 or 505)

`eight_part` is `EightOk`. Lane `j` keeps the best of the columns `8 i + 1 + j` (`laneBest`), starting from column 0. At the end the code takes the greatest count of the eight lanes, and the greatest column among the lanes that have it.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Form

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit ProverAsm.Model.Table
open ProverAsm.Contract.Bus.Rows (tableCode)
open LeanVM.Parameters

set_option Elab.async false
set_option linter.unusedSectionVars false

section

/-! ## The values of the blends -/

variable [Kraken.Labels] {env : Env} {x y : Sym} {c : SBool} {a b : Nat}

theorem num_dec_eq (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : decide (BitVec.ofNat 64 a = BitVec.ofNat 64 b) = decide (a = b) := by simp only [num_eq ha hb]

theorem blS_eval : (blS c x y).eval env = if c.eval env = true then y.eval env else x.eval env := by
  show (if CmpOp.ult.apply .W64 (if c.eval env = true then BitVec.ofNat 64 18446744073709551615 else BitVec.ofNat 64 0) (BitVec.ofNat 64 (2 ^ 63)) = true then _ else _) = _
  rw [ult64]
  by_cases h : c.eval env = true
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_right (by decide)]
  · rw [ite_eq_right h, ite_eq_right h, ite_eq_left (by decide)]

theorem sgS_eval (hx : x.eval env = BitVec.ofNat 64 a) (ha : a < 2 ^ 63) : (sgS x).eval env = BitVec.ofNat 64 a := by
  show BinOp.add.apply .W64 (BinOp.xor.apply .W64 (BitVec.ofNat 64 (2 ^ 63)) (x.eval env)) (BitVec.ofNat 64 (2 ^ 63)) = _
  rw [add64, xor64, hx]
  apply BitVec.eq_of_toNat_eq
  have h : 2 ^ 63 ^^^ a = 2 ^ 63 + a := by
    refine Nat.eq_of_testBit_eq fun i ↦ ?_
    rw [Nat.testBit_xor, Nat.testBit_two_pow]
    by_cases hi : 63 = i
    · subst hi
      rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow ha]; rfl
    · by_cases h2 : i < 63
      · rw [Nat.testBit_two_pow_add_gt h2]; simp [hi]
      · rw [Nat.testBit_lt_two_pow (x := a) (ha.trans_le (Nat.pow_le_pow_right (by decide) (by omega))), Nat.testBit_lt_two_pow (x := 2 ^ 63 + a) ((show 2 ^ 63 + a < 2 ^ 64 by omega).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]
        simp [hi]
  rw [BitVec.toNat_add, BitVec.toNat_xor, ofNat_word (by omega), ofNat_word (show a < 2 ^ 64 by omega), h]
  omega

theorem ltS_eval (hx : x.eval env = BitVec.ofNat 64 a) (hy : y.eval env = BitVec.ofNat 64 b) (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) : (ltS x y).eval env = decide (a < b) := by
  show CmpOp.ult.apply .W64 ((sgS x).eval env) ((sgS y).eval env) = _
  rw [ult64, sgS_eval hx ha, sgS_eval hy hb, ofNat_word (by omega), ofNat_word (by omega)]

theorem mxS_eval (hx : x.eval env = BitVec.ofNat 64 a) (hy : y.eval env = BitVec.ofNat 64 b) (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) : (mxS x y).eval env = BitVec.ofNat 64 (max a b) := by
  unfold mxS
  rw [blS_eval, ltS_eval hy hx hb ha, hx, hy]
  by_cases h : b < a
  · rw [ite_eq_left (by simpa using h), Nat.max_eq_left h.le]
  · rw [ite_eq_right (by simpa using h), Nat.max_eq_right (Nat.le_of_not_lt h)]

theorem mvS_eval (hx : x.eval env = BitVec.ofNat 64 a) (hy : y.eval env = BitVec.ofNat 64 b) (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) : (mvS x y).eval env = BitVec.ofNat 64 (max a b) := by
  show (if (!CmpOp.ult.apply .W64 (x.eval env) (y.eval env) && !CmpOp.eq.apply .W64 (x.eval env) (y.eval env)) = true then x.eval env else y.eval env) = _
  rw [hx, hy, ult64, eq64, ofNat_word (by omega), ofNat_word (by omega), num_dec_eq (by omega) (by omega)]
  by_cases h : b < a
  · rw [ite_eq_left (by simp; omega), Nat.max_eq_left h.le]
  · rw [ite_eq_right (by simp; omega), Nat.max_eq_right (Nat.le_of_not_lt h)]

/-- The greatest of four. -/
def four (f : Nat → Nat) : Nat := max (max (f 0) (f 2)) (max (f 1) (f 3))

theorem fourS_eval {s : Nat → Sym} {f : Nat → Nat} (h : ∀ j < 4, (s j).eval env = BitVec.ofNat 64 (f j) ∧ f j < 2 ^ 63) : (fourS s).eval env = BitVec.ofNat 64 (four f) := by
  obtain ⟨⟨a0, b0⟩, ⟨a1, b1⟩, ⟨a2, b2⟩, a3, b3⟩ := And.intro (h 0 (by decide)) (And.intro (h 1 (by decide)) (And.intro (h 2 (by decide)) (h 3 (by decide))))
  exact mvS_eval (mxS_eval a0 a2 b0 b2) (mxS_eval a1 a3 b1 b3) (by omega) (by omega)

/-- Lane `j`'s column if its count is the greatest, `M`: of the last four, and of all. -/
def hiN (C K : Nat → Nat) (M j : Nat) : Nat := if C (4 + j) = M then K (4 + j) else 0
def loN (C K : Nat → Nat) (M j : Nat) : Nat := if C j = M then max (K j) (hiN C K M j) else hiN C K M j

theorem loS_eval {C K : Nat → Nat} {M j : Nat} (hM : M < 2 ^ 63) (hc : ∀ i < 8, C i < 2 ^ 63) (hk : ∀ i < 8, K i < 2 ^ 63) (h20 : env.vars 20 = BitVec.ofNat 64 M) (hj : j < 4) (h1 : env.vars (30 + j) = BitVec.ofNat 64 (K j))
    (h2 : env.vars (34 + j) = BitVec.ofNat 64 (K (4 + j))) (h3 : env.vars (40 + j) = BitVec.ofNat 64 (C j)) (h4 : env.vars (44 + j) = BitVec.ofNat 64 (C (4 + j))) : (loS j).eval env = BitVec.ofNat 64 (loN C K M j) ∧ loN C K M j < 2 ^ 63 := by
  have c1 := hc j (by omega)
  have c2 := hc (4 + j) (by omega)
  have k1 := hk j (by omega)
  have k2 := hk (4 + j) (by omega)
  have l1 : hiN C K M j < 2 ^ 63 := by unfold hiN; split <;> omega
  have e1 : (hiS j).eval env = BitVec.ofNat 64 (hiN C K M j) := by
    show BinOp.and.apply .W64 (if CmpOp.eq.apply .W64 (env.vars (44 + j)) (env.vars 20) = true then BitVec.ofNat 64 18446744073709551615 else BitVec.ofNat 64 0) (env.vars (34 + j)) = _
    rw [h4, h2, h20, eq64, and64, num_dec_eq (by omega) (by omega)]
    unfold hiN
    by_cases h : C (4 + j) = M
    · rw [ite_eq_left (by simpa using h), ite_eq_left h, show BitVec.ofNat 64 18446744073709551615 = BitVec.allOnes 64 from rfl, BitVec.allOnes_and]
    · rw [ite_eq_right (by simpa using h), ite_eq_right h]; exact BitVec.zero_and
  have e2 : SBool.eval env (.cmp .eq .W64 (.var (40 + j)) (.var 20)) = decide (C j = M) := by
    show CmpOp.eq.apply .W64 (env.vars (40 + j)) (env.vars 20) = _
    rw [h3, h20, eq64, num_dec_eq (by omega) (by omega)]
  refine ⟨?_, by unfold loN; split <;> omega⟩
  unfold loS loN
  rw [blS_eval, e2, mxS_eval (x := .var (30 + j)) (a := K j) h1 e1 k1 l1, e1]
  by_cases h : C j = M
  · rw [ite_eq_left (by simpa using h), ite_eq_left h]
  · rw [ite_eq_right (by simpa using h), ite_eq_right h]

/-! ## The greatest count and its last column -/

/-- **The code's choice** among eight lanes with counts `C` and columns `K`. -/
theorem pick_max {C K : Nat → Nat} {M r : Nat} (hM : M = four fun j ↦ max (C j) (C (4 + j))) (hr : r = four (loN C K M)) :
    (∀ j < 8, C j ≤ M) ∧ (∃ j < 8, C j = M) ∧ (∀ j < 8, C j = M → K j ≤ r) ∧ (r = 0 ∨ ∃ j < 8, C j = M ∧ r = K j) := by
  have lo : ∀ j < 4, loN C K M j ≤ r := fun j hj ↦ by subst hr; unfold four; interval_cases j <;> omega
  have up : ∀ j < 4, (C j = M → K j ≤ loN C K M j) ∧ (C (4 + j) = M → K (4 + j) ≤ loN C K M j) := fun j _ ↦ by
    unfold loN hiN
    constructor <;> intro h <;> simp only [h, ↓reduceIte] <;> split <;> omega
  have mx : ∀ {P : Nat → Prop} {a b : Nat}, P a → P b → P (max a b) := fun {P a b} ha hb ↦ by
    rcases Nat.le_total a b with h | h
    · rwa [Nat.max_eq_right h]
    · rwa [Nat.max_eq_left h]
  have mem : ∀ {P : Nat → Prop} {f : Nat → Nat}, (∀ j < 4, P (f j)) → P (four f) := fun h ↦ mx (mx (h 0 (by decide)) (h 2 (by decide))) (mx (h 1 (by decide)) (h 3 (by decide)))
  refine ⟨fun j hj ↦ ?_, ?_, fun j hj h ↦ ?_, ?_⟩
  · rw [hM]; unfold four; interval_cases j <;> simp only [Nat.reduceAdd] <;> omega
  · rw [hM]
    exact mem (P := fun m ↦ ∃ j < 8, C j = m) fun j hj ↦ mx (P := fun m ↦ ∃ j < 8, C j = m) ⟨j, by omega, rfl⟩ ⟨4 + j, by omega, rfl⟩
  · by_cases h4 : j < 4
    · exact ((up j h4).1 h).trans (lo j h4)
    · obtain ⟨i, rfl⟩ : ∃ i, j = 4 + i := ⟨j - 4, by omega⟩
      exact ((up i (by omega)).2 h).trans (lo i (by omega))
  · rw [hr]
    refine mem (P := fun r ↦ r = 0 ∨ ∃ j < 8, C j = M ∧ r = K j) fun j hj ↦ ?_
    have hh : hiN C K M j = 0 ∨ ∃ i < 8, C i = M ∧ hiN C K M j = K i := by
      unfold hiN
      by_cases h : C (4 + j) = M
      · rw [ite_eq_left h]; exact .inr ⟨4 + j, by omega, h, rfl⟩
      · rw [ite_eq_right h]; exact .inl rfl
    unfold loN
    by_cases h : C j = M
    · rw [ite_eq_left h]; exact mx (P := fun r ↦ r = 0 ∨ ∃ j < 8, C j = M ∧ r = K j) (.inr ⟨j, by omega, h, rfl⟩) hh
    · rw [ite_eq_right h]; exact hh

end

/-! ## Vector registers -/

section

/-- The four words of a 256-bit register. -/
def V4 [Kraken.Labels] (m : MachineData) (r : RegMm) (f : Nat → BitVec 64) : Prop := ∀ j < 8, lane64 (m.zmms.get512 r) j = if j < 4 then f j else 0

variable [Kraken.Labels] {env : Env} {m : MachineData} {r : RegMm} {f : Nat → BitVec 64} {g : Nat → Sym}

theorem V4.ok (h : V4 m r f) (e : ∀ j < 4, (g j).eval env = f j) : VecOk env (lanes4 g) (m.zmms.get512 r) := fun j hj ↦ by
  have hj : j < 8 := by simp only [AvxWidth.bits] at hj; omega
  rw [h j hj]
  by_cases h4 : j < 4
  · rw [ite_eq_left h4, ← e j h4]
    interval_cases j <;> rfl
  · rw [ite_eq_right h4]
    interval_cases j <;> first | omega | rfl

theorem V4.of (h : VecOk env (lanes4 g) (m.zmms.get512 r)) (e : ∀ j < 4, (g j).eval env = f j) : V4 m r f := fun j hj ↦ by
  rw [h j (by simp only [AvxWidth.bits]; omega)]
  by_cases h4 : j < 4
  · rw [ite_eq_left h4, ← e j h4]
    interval_cases j <;> rfl
  · rw [ite_eq_right h4]
    interval_cases j <;> first | omega | rfl

theorem V4.okv (h : V4 m r f) {i : Nat} (e : ∀ j < 4, env.vars (i + j) = f j) : VecOk env (lanes4 fun j ↦ .var (i + j)) (m.zmms.get512 r) := h.ok (g := fun j ↦ .var (i + j)) e

theorem V4.okl {n : Nat} (h : V4 m r fun _ ↦ BitVec.ofNat 64 n) : VecOk env (lanes4 fun _ ↦ .lit n) (m.zmms.get512 r) := h.ok (g := fun _ ↦ .lit n) fun _ _ ↦ rfl

theorem V4.ofl {n : Nat} (h : VecOk env (lanes4 fun _ ↦ .lit n) (m.zmms.get512 r)) : V4 m r fun _ ↦ BitVec.ofNat 64 n := .of (g := fun _ ↦ .lit n) h fun _ _ ↦ rfl

theorem V4.ofv {i : Nat} (h : VecOk env (lanes4 fun j ↦ .var (i + j)) (m.zmms.get512 r)) (e : ∀ j < 4, env.vars (i + j) = f j) : V4 m r f := .of (g := fun j ↦ .var (i + j)) h e

theorem V4.zero (h : VecOk env [.lit 0, .lit 0] (m.zmms.get512 r)) : V4 m r fun _ ↦ 0 := fun j hj ↦ by
  rw [h j (by simp only [AvxWidth.bits]; omega), ite_self]
  interval_cases j <;> rfl

end

/-! ## The loop -/

theorem leaf_vregs [Host] {env : Env} {lf : Leaf} {k : Nat} {st : MachineState} (hl : lf.Holds env k st) {l : List (RegMm × List Sym)} (h : vregsAt lf.S l = true) : AllOf (fun p : RegMm × List Sym ↦ VecOk env p.2 (st.data.zmms.get512 p.1)) l :=
  allOf_of_forall fun p hp ↦ hl.1.vregs _ _ (of_decide_eq_true (List.all_eq_true.mp h p hp))

public theorem back8 {p : BitVec 64} {a : Nat} : off p (a + 8) + BitVec.ofInt 64 (-8) = off p a := by
  unfold off
  rw [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_assoc, show BitVec.ofNat 64 8 + BitVec.ofInt 64 (-8) = 0#64 from by decide, BitVec.add_zero]

/-- **The lanes after `t` rounds**: in each of the eight its best column and that column's count. -/
structure LanesAt [Kraken.Labels] (d : Nat → Nat) (t : Nat) (m : MachineData) : Prop where
  k0 : V4 m .mm0 fun j ↦ BitVec.ofNat 64 (laneBest d t j)
  k1 : V4 m .mm3 fun j ↦ BitVec.ofNat 64 (laneBest d t (4 + j))
  c0 : V4 m .mm1 fun j ↦ BitVec.ofNat 64 (d (laneBest d t j))
  c1 : V4 m .mm2 fun j ↦ BitVec.ofNat 64 (d (laneBest d t (4 + j)))
  sign : V4 m .mm12 fun _ ↦ BitVec.ofNat 64 (2 ^ 63)

/-- The registers that the loop keeps. -/
structure EightRegs [Kraken.Labels] (X : Ctx) (p : BitVec 64) (m : MachineData) : Prop where
  rdx : reg m .rdx = p
  rdi : reg m .rdi = BitVec.ofNat 64 ((X.n - 1) / 8 * 8)
  rsi : reg m .rsi = BitVec.ofNat 64 (X.n - 1)
  rbx : reg m .rbx = BitVec.ofNat 64 X.n

/-- **Before round `t`** (441). -/
structure RoundCut [Host] (X : Ctx) (t : Nat) (σ' : RtState) (p : BitVec 64) (v e gv : VecHdr) (rv : List VecHdr) (gs : List (Nat × Lin)) (es : List (Nat × Nat × E)) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (X.k + 441)
  turn : Turn X σ' p v e gv rv gs es st
  lt : t < (X.n - 1) / 8
  regs : EightRegs X p st.data
  rax : reg st.data .rax = BitVec.ofNat 64 (8 * t)
  lanes : LanesAt (degrees es) t st.data
  cols : V4 st.data .mm4 fun j ↦ BitVec.ofNat 64 (8 * t + 1 + j)
  four : V4 st.data .mm11 fun _ ↦ BitVec.ofNat 64 4
  eight : V4 st.data .mm13 fun _ ↦ BitVec.ofNat 64 8

/-- **After the last round** (459). -/
structure TopCut [Host] (X : Ctx) (σ' : RtState) (p : BitVec 64) (v e gv : VecHdr) (rv : List VecHdr) (gs : List (Nat × Lin)) (es : List (Nat × Nat × E)) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (X.k + 459)
  turn : Turn X σ' p v e gv rv gs es st
  regs : EightRegs X p st.data
  lanes : LanesAt (degrees es) ((X.n - 1) / 8) st.data

theorem lane_lt {d : Nat → Nat} {n t j : Nat} (ht : t ≤ (n - 1) / 8) (hn : 0 < n) (hj : j < 8) : laneBest d t j < n := by
  have := (lanes_cover t (laneBest d t j)).mp ⟨⟨j, hj⟩, (lastMax_lane d t j).1⟩
  omega

section
variable [Host] {X : Ctx} {σ' : RtState} {st : MachineState} {v e gv : VecHdr} {rv : List VecHdr} {gs : List (Nat × Lin)} {es : List (Nat × Nat × E)} {t : Nat} {p : BitVec 64}
variable (G : Good X)
include G

/-- **Eight columns are compared** (441 to 441 or 459). -/
theorem round_turn (C : RoundCut X t σ' p v e gv rv gs es st) : Eventually (step1 Host.exe) (fun st' ↦ RoundCut X (t + 1) σ' p v e gv rv gs es st' ∨ TopCut X σ' p v e gv rv gs es st') st := by
  obtain ⟨hpc, T, hlt, ⟨hdx, hdi, hsi, hbx⟩, hax, hL, hc, h4, h8⟩ := C
  have hk := T.grp.bld.kept G
  obtain ⟨-, hn0, hn, -⟩ := G.sizes
  have hel := T.left.small.1
  have dl := fun c ↦ deg_le es c
  have hpo : (p, 8 * X.n) ∈ [(p, 8 * X.n)] ++ grpBlocks v e gv rv ++ X.P.tabs ++ X.pv.block 1 := .head _
  have hkl := fun {j : Nat} (hj : j < 8) ↦ lane_lt (d := degrees es) (t := t) (by omega) hn0 hj
  generalize hd : degrees es = d at *
  let K := fun j ↦ BitVec.ofNat 64 (laneBest d t j)
  let N := fun j ↦ BitVec.ofNat 64 (d (laneBest d t j))
  let W := fun j ↦ BitVec.ofNat 64 (d (8 * t + 1 + j))
  let U := fun j ↦ BitVec.ofNat 64 (8 * t + 1 + j)
  let vs := [off p (8 * (8 * t) + 8), 0, p, BitVec.ofNat 64 (8 * t), BitVec.ofNat 64 ((X.n - 1) / 8 * 8), BitVec.ofNat 64 (X.n - 1), BitVec.ofNat 64 X.n, 0, 0, 0, 0, K 0, K 1, K 2, K 3, K 4, K 5, K 6, K 7, 0, 0, N 0, N 1, N 2, N 3, N 4, N 5, N 6, N 7, 0, 0, U 0, U 1, U 2, U 3, W 0, W 1, W 2, W 3, W 4, W 5, W 6, W 7]
  let env := eightT.envAt X.k (gh X.c vs) st.data
  have v30 : ∀ j < 4, env.vars (30 + j) = K j := fun j hj ↦ by interval_cases j <;> rfl
  have v34 : ∀ j < 4, env.vars (34 + j) = K (4 + j) := fun j hj ↦ by interval_cases j <;> rfl
  have v40 : ∀ j < 4, env.vars (40 + j) = N j := fun j hj ↦ by interval_cases j <;> rfl
  have v44 : ∀ j < 4, env.vars (44 + j) = N (4 + j) := fun j hj ↦ by interval_cases j <;> rfl
  have v50 : ∀ j < 4, env.vars (50 + j) = U j := fun j hj ↦ by interval_cases j <;> rfl
  have v54 : ∀ j < 4, env.vars (54 + j) = W j := fun j hj ↦ by interval_cases j <;> rfl
  have v58 : ∀ j < 4, env.vars (58 + j) = W (4 + j) := fun j hj ↦ by interval_cases j <;> rfl
  have w54 : ∀ j < 8, env.vars (54 + j) = W j := fun j hj ↦ by interval_cases j <;> rfl
  have hvec : ∀ q ∈ eightT.vregs, VecOk env q.2 (st.data.zmms.get512 q.1) := fun q hq ↦ mem_of_allOf (P := fun q : RegMm × List Sym ↦ VecOk env q.2 (st.data.zmms.get512 q.1)) (l := eightT.vregs)
    ⟨hL.k0.okv v30, hL.k1.okv v34, hL.c0.okv v40, hL.c1.okv v44, hc.okv v50, h4.okl, hL.sign.okl, h8.okl, trivial⟩ hq
  have hwin := win_seen G hk hpo (a := 8 * (8 * t) + 8) (n := 64) (by simp only; omega) (by decide)
  refine form_walk (A := eightT) (vs := vs) (rs := [(off p (8 * (8 * t) + 8), 64)]) (bs := []) G hk T.grp.bld.body.rbp wEight rfl ⟨hwin, trivial⟩ ⟨trivial, trivial⟩ hpc rfl ⟨hdx, hax, hdi, hsi, hbx, trivial⟩
    (allOf_of_forall fun w hw ↦ ?_) trivial ⟨?_, trivial⟩ hvec rfl rfl ⟨trivial, trivial, trivial⟩ T.grp.bld.reach
    ⟨⟨8, [], depth X.c.m0, by omega, .inl ⟨by decide +kernel, fun st1 hl hr1 k1 s1 ↦ ?_⟩⟩, ⟨8, [], depth X.c.m0, by omega, .inl ⟨by decide +kernel, fun st1 hl hr1 k1 s1 ↦ ?_⟩⟩, trivial⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw
    have hj := List.mem_range.mp hj
    show ByteWord st.data.dmem (off p (8 * (8 * t) + 8) + BitVec.ofNat 64 (8 * j)) 8 (env.vars (54 + j))
    rw [w54 j hj, off_add, show 8 * (8 * t) + 8 + 8 * j = 8 * (8 * t + 1 + j) by omega]
    exact .of (T.cnt.ws _ (by omega)) (congrArg (fun f : Nat → Nat ↦ (BitVec.ofNat 64 (f (8 * t + 1 + j))).toNat) hd).symm
  · show BinOp.add.apply .W64 p (BinOp.mul.apply .W64 (BitVec.ofNat 64 (8 * t)) (BitVec.ofNat 64 8)) = off p (8 * (8 * t) + 8) + BitVec.ofInt 64 (-8)
    rw [back8, add64, mul64, ← BitVec.ofNat_mul, Nat.mul_comm (8 * t) 8]
  all_goals
    obtain ⟨r1, r2, r3, r4, r5, -⟩ := leaf_regs hl (l := [(.rdx, .var 21), (.rdi, .var 23), (.rsi, .var 24), (.rbx, .var 25), (.rax, .bin .add .W64 (.lit 8) (.var 22))]) (by decide +kernel)
    obtain ⟨x0, x1, x2, x3, x4, -⟩ := leaf_vregs hl (l := turnV) (by decide +kernel)
    obtain ⟨c1, -⟩ := hl.2.1
    ev at r1 r2 r3 r4 r5 c1
    rw [← BitVec.ofNat_add] at r5 c1
    rw [num_eq (by omega) (by omega)] at c1
    have bl : ∀ {x y : Nat}, x ≤ X.n → y ≤ X.n → (if decide (d x < d y) = true then BitVec.ofNat 64 y else BitVec.ofNat 64 x) = BitVec.ofNat 64 (amStep d y x) := fun {x y} _ _ ↦ by
      unfold amStep
      by_cases h : d x < d y
      · rw [ite_eq_left (by simpa using h), ite_eq_right (by omega)]
      · rw [ite_eq_right (by simpa using h), ite_eq_left (by omega)]
    have mx : ∀ x y : Nat, max (d y) (d x) = d (amStep d y x) := fun x y ↦ by unfold amStep; split <;> omega
    have L1 : LanesAt d (t + 1) st1.data := by
      refine ⟨V4.of (g := fun j ↦ blS (ltS (.var (54 + j)) (.var (40 + j))) (.var (50 + j)) (.var (30 + j))) x0 fun j hj ↦ ?_, V4.of (g := fun j ↦ blS (ltS (.var (58 + j)) (.var (44 + j))) (.bin .add .W64 (.lit 4) (.var (50 + j))) (.var (34 + j))) x1 fun j hj ↦ ?_, V4.of (g := fun j ↦ mxS (.var (40 + j)) (.var (54 + j))) x2 fun j hj ↦ ?_, V4.of (g := fun j ↦ mxS (.var (44 + j)) (.var (58 + j))) x3 fun j hj ↦ ?_, V4.ofl x4⟩
      · rw [blS_eval, ltS_eval (x := .var (54 + j)) (y := .var (40 + j)) (v54 j hj) (v40 j hj) ((dl _).trans_lt (by omega)) ((dl _).trans_lt (by omega)), laneBest_succ, ← bl (by omega) (by have := hkl (j := j) (by omega); omega)]
        exact congrArg₂ _ (v30 j hj) (v50 j hj)
      · rw [blS_eval, ltS_eval (x := .var (58 + j)) (y := .var (44 + j)) (v58 j hj) (v44 j hj) ((dl _).trans_lt (by omega)) ((dl _).trans_lt (by omega)), laneBest_succ, ← bl (by omega) (by have := hkl (j := 4 + j) (by omega); omega)]
        refine congrArg₂ _ (v34 j hj) ?_
        show BinOp.add.apply .W64 (BitVec.ofNat 64 4) (env.vars (50 + j)) = _
        rw [v50 j hj, add64, ← BitVec.ofNat_add]
        exact num_congr (by omega)
      · rw [mxS_eval (x := .var (40 + j)) (y := .var (54 + j)) (v40 j hj) (v54 j hj) ((dl _).trans_lt (by omega)) ((dl _).trans_lt (by omega)), mx, laneBest_succ]
      · rw [mxS_eval (x := .var (44 + j)) (y := .var (58 + j)) (v44 j hj) (v58 j hj) ((dl _).trans_lt (by omega)) ((dl _).trans_lt (by omega)), mx, laneBest_succ]
  · obtain ⟨y0, y1, y2, -⟩ := leaf_vregs hl (l := [(.mm4, lanes4 fun j ↦ .bin .add .W64 (.lit 8) (.var (50 + j))), (.mm11, lanes4 fun _ ↦ .lit 4), (.mm13, lanes4 fun _ ↦ .lit 8)]) (by decide +kernel)
    refine .done _ (.inl ⟨hl.2.2, T.quiet G s1 k1 hr1, by omega, ⟨r1, r2, r3, r4⟩, r5.trans (num_congr (by omega)), hd ▸ L1, V4.of (g := fun j ↦ .bin .add .W64 (.lit 8) (.var (50 + j))) y0 fun j hj ↦ ?_, V4.ofl y1, V4.ofl y2⟩)
    show BinOp.add.apply .W64 (BitVec.ofNat 64 8) (env.vars (50 + j)) = _
    rw [v50 j hj, add64, ← BitVec.ofNat_add]
    exact num_congr (by omega)
  · refine .done _ (.inr ⟨hl.2.2, T.quiet G s1 k1 hr1, ⟨r1, r2, r3, r4⟩, ?_⟩)
    rw [hd, show (X.n - 1) / 8 = t + 1 by omega]
    exact L1

/-- **The best of the lanes** (459 to 496 or 505). -/
theorem top_turn (C : TopCut X σ' p v e gv rv gs es st) : Eventually (step1 Host.exe) (fun st' ↦ (∃ j b, BestCut X j b σ' p v e gv rv gs es st') ∨ Found X σ' p v e gv rv gs es st') st := by
  obtain ⟨hpc, T, ⟨hdx, hdi, hsi, hbx⟩, hL⟩ := C
  have hk := T.grp.bld.kept G
  obtain ⟨-, hn0, hn, -⟩ := G.sizes
  have hel := T.left.small.1
  have dl := fun c ↦ deg_le es c
  have hkl := fun {j : Nat} (hj : j < 8) ↦ lane_lt (d := degrees es) (t := (X.n - 1) / 8) le_rfl hn0 hj
  have h152 := T.grp.n8.2
  generalize hd : degrees es = d at *
  let Cn := fun j ↦ d (laneBest d ((X.n - 1) / 8) j)
  let Kn := fun j ↦ laneBest d ((X.n - 1) / 8) j
  have cl : ∀ i, Cn i < 2 ^ 63 := fun i ↦ (dl _).trans_lt (by omega)
  let K := fun j ↦ BitVec.ofNat 64 (Kn j)
  let N := fun j ↦ BitVec.ofNat 64 (Cn j)
  let M := four fun j ↦ max (Cn j) (Cn (4 + j))
  let vs := fun x : BitVec 64 ↦ [0, x, p, BitVec.ofNat 64 ((X.n - 1) / 8 * 8 + 1), BitVec.ofNat 64 ((X.n - 1) / 8 * 8), BitVec.ofNat 64 (X.n - 1), BitVec.ofNat 64 X.n, 0, 0, 0, 0, K 0, K 1, K 2, K 3, K 4, K 5, K 6, K 7, 0, 0, N 0, N 1, N 2, N 3, N 4, N 5, N 6, N 7]
  have vv : ∀ (x : BitVec 64) (A : Cut2) (m : MachineData) (env : Env), env = A.envAt X.k (gh X.c (vs x)) m →
      (∀ j < 4, env.vars (30 + j) = K j) ∧ (∀ j < 4, env.vars (34 + j) = K (4 + j)) ∧ (∀ j < 4, env.vars (40 + j) = N j) ∧ (∀ j < 4, env.vars (44 + j) = N (4 + j)) := fun x A m env he ↦ by
    subst he
    refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_⟩ <;> interval_cases j <;> rfl
  obtain ⟨v30, v34, v40, v44⟩ := vv 0 topT st.data _ rfl
  have vec : ∀ {env : Env} {m : MachineData}, (∀ j < 4, env.vars (30 + j) = K j) → (∀ j < 4, env.vars (34 + j) = K (4 + j)) → (∀ j < 4, env.vars (40 + j) = N j) → (∀ j < 4, env.vars (44 + j) = N (4 + j)) → LanesAt d ((X.n - 1) / 8) m →
      ∀ q ∈ topT.vregs, VecOk env q.2 (m.zmms.get512 q.1) := fun {env m} a b c e L q hq ↦ mem_of_allOf (P := fun q : RegMm × List Sym ↦ VecOk env q.2 (m.zmms.get512 q.1)) (l := topT.vregs)
    ⟨L.k0.okv a, L.k1.okv b, L.c0.okv c, L.c1.okv e, L.sign.okl, trivial⟩ hq
  refine form_walk (A := topT) (vs := vs 0) (rs := []) (bs := []) G hk T.grp.bld.body.rbp wTop rfl trivial trivial hpc rfl ⟨hdx, hdi, hsi, hbx, trivial⟩ trivial trivial trivial (vec v30 v34 v40 v44 hL) rfl rfl ⟨trivial, trivial⟩ T.grp.bld.reach
    ⟨⟨8, [], depth X.c.m0, by omega, .inl ⟨by decide +kernel, fun st1 hl hr1 k1 s1 ↦ ?_⟩⟩, trivial⟩
  obtain ⟨r1, r2, r3, r4, r5, -⟩ := leaf_regs hl (l := [(.rdx, .var 21), (.rdi, .var 23), (.rsi, .var 24), (.rbx, .var 25), (.rax, fourS fun j ↦ mxS (.var (40 + j)) (.var (44 + j)))]) (by decide +kernel)
  obtain ⟨x0, x1, x2, x3, x4, -⟩ := leaf_vregs hl (l := topT.vregs) (by decide +kernel)
  rw [fourS_eval (f := fun j ↦ max (Cn j) (Cn (4 + j))) fun j hj ↦ ⟨mxS_eval (x := .var (40 + j)) (y := .var (44 + j)) (v40 j hj) (v44 j hj) (cl _) (cl _), by have := cl j; have := cl (4 + j); omega⟩] at r5
  ev at r1 r2 r3 r4
  have L1 : LanesAt d ((X.n - 1) / 8) st1.data := ⟨V4.ofv x0 v30, V4.ofv x1 v34, V4.ofv x2 v40, V4.ofv x3 v44, V4.ofl x4⟩
  have T1 := T.quiet G s1 k1 hr1
  have hk1 := T1.grp.bld.kept G
  obtain ⟨v30, v34, v40, v44⟩ := vv (BitVec.ofNat 64 M) pickT st1.data _ rfl
  obtain ⟨q1, q2, q3, q4⟩ := pick_max (C := Cn) (K := Kn) (M := M) (r := four (loN Cn Kn M)) rfl rfl
  have ml : M < 2 ^ 63 := by obtain ⟨j, -, h⟩ := q2; exact h ▸ cl j
  have hmx := argmax_vector d (t := (X.n - 1) / 8) (n := X.n) (by omega) (M := M) (r := four (loN Cn Kn M)) (fun j ↦ q1 j j.isLt) (let ⟨j, hj, h⟩ := q2; ⟨⟨j, hj⟩, h⟩) (fun j h ↦ q3 j j.isLt h) (q4.imp_right fun ⟨j, hj, h⟩ ↦ ⟨⟨j, hj⟩, h⟩)
  have dr : d (four (loN Cn Kn M)) = M := by
    rcases q4 with h | ⟨j, -, h, hk⟩
    · obtain ⟨j, hj, h1⟩ := q2
      have h2 := q3 j hj h1
      rw [h.trans (Nat.le_zero.mp (h ▸ h2)).symm]
      exact h1
    · rw [hk]; exact h
  refine form_walk (A := pickT) (vs := vs (BitVec.ofNat 64 M)) (rs := []) (bs := []) G hk1 T1.grp.bld.body.rbp wPick rfl trivial trivial hl.2.2 rfl ⟨r5, r1, r2, r3, r4, trivial⟩ ⟨frame_in G.H rfl (.of T1.grp.n8.2 rfl), trivial⟩ trivial trivial (vec v30 v34 v40 v44 L1) rfl rfl
    ⟨trivial, trivial, trivial⟩ T1.grp.bld.reach
    ⟨⟨8, [], depth X.c.m0, by omega, .inl ⟨by decide +kernel, fun st2 hl2 hr2 k2 s2 ↦ ?_⟩⟩, ⟨8, [], depth X.c.m0, by omega, .inl ⟨by decide +kernel, fun st2 hl2 hr2 k2 s2 ↦ ?_⟩⟩, trivial⟩
  all_goals
    obtain ⟨z1, -⟩ := leaf_regs hl2 (l := [(.r8, fourS loS)]) (by decide +kernel)
    rw [fourS_eval (f := loN Cn Kn M) fun j hj ↦ loS_eval ml (fun i _ ↦ cl i) (fun i hi ↦ (hkl hi).trans (by omega)) rfl hj (v30 j hj) (v34 j hj) (v40 j hj) (v44 j hj)] at z1
    obtain ⟨c1, -⟩ := hl2.2.1
    ev at c1
    rw [num_eq (by omega) (by omega)] at c1
  · refine .done _ (.inr ⟨hl2.2.2, T1.quiet G s2 k2 hr2, z1.trans ?_⟩)
    rw [hd, ← hmx, show X.n - (8 * ((X.n - 1) / 8) + 1) = 0 by omega]
    rfl
  · obtain ⟨z2, z3, z4, z5, -⟩ := leaf_regs hl2 (l := [(.rax, .var 20), (.rcx, .var 22), (.rsi, .var 21), (.rbx, .var 25)]) (by decide +kernel)
    ev at z2 z3 z4 z5
    exact .done _ (.inl ⟨8 * ((X.n - 1) / 8) + 1, _, hl2.2.2, T1.quiet G s2 k2 hr2, by omega, hd ▸ hmx, by rw [hd, dr]; exact z2, z1, z3.trans (num_congr (by omega)), z4, z5⟩)

/-- The constant of the first four columns. -/
theorem lanes_const {f : Nat} {own : List (BitVec 64 × Nat)} {m : MachineData} (hk : KeptC X.c f σ' X.lines own m) :
    Seen X.c.S X.c.m0 m.dmem (addrOf ".LCPI336_0", 32) ∧ (∀ j < 4, ByteWord m.dmem (addrOf ".LCPI336_0" + BitVec.ofNat 64 (8 * j)) 8 (BitVec.ofNat 64 (j + 1))) ∧ ((addrOf ".LCPI336_0" + BitVec.ofInt 64 0) &&& 31#64).toNat < 1 := by
  have w := fun (o j : Nat) (h : constWord ".LCPI336_0" o (BitVec.ofNat 64 (j + 1)) = true) ↦ G.he.const G.H hk h
  obtain ⟨n, hn, hm⟩ := (w 24 3 (by decide +kernel)).2
  refine ⟨G.he.const_seen G.H hk hm hn (by decide), fun j hj ↦ ?_, ?_⟩
  · interval_cases j
    exacts [(w 0 0 (by decide +kernel)).1, (w 8 1 (by decide +kernel)).1, (w 16 2 (by decide +kernel)).1, (w 24 3 (by decide +kernel)).1]
  · obtain ⟨bs, hb⟩ := Option.isSome_iff_exists.mp (show (tableRodata.lookup ".LCPI336_0").isSome = true by decide +kernel)
    have ha := (G.he.pre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1 _ (lookup_mem hb)).1.2
    rw [show tableAlign (".LCPI336_0", bs).1 = 32 from (by decide +kernel : tableAlign ".LCPI336_0" = 32)] at ha
    rw [show addrOf ".LCPI336_0" + BitVec.ofInt 64 0 = addrOf ".LCPI336_0" from BitVec.add_zero _, BitVec.toNat_and, show (31#64 : BitVec 64).toNat = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.lt_one_iff.mpr ha

/-- **The vector search** (428 to 496 or 505). -/
public theorem eight_part : EightOk X := fun {σ' p v e gv rv gs es st} C ↦ by
  obtain ⟨hpc, T, h9, hax, hbx, hsi, hdi⟩ := C
  have hk := T.grp.bld.kept G
  obtain ⟨-, hn0, hn, -⟩ := G.sizes
  have hpo : (p, 8 * X.n) ∈ [(p, 8 * X.n)] ++ grpBlocks v e gv rv ++ X.P.tabs ++ X.pv.block 1 := .head _
  obtain ⟨k1, k2, k3⟩ := lanes_const G hk
  have hwin := win_seen G hk hpo (a := 0) (n := 8) (by simp only; omega) (by decide)
  rw [off_zero] at hwin
  have hrs : eight0T.regions (gh X.c [p, BitVec.ofNat 64 (degrees es 0), addrOf ".LCPI336_0", 0, 0, 0, 0, 0, BitVec.ofNat 64 X.n, 0, 0, 0, BitVec.ofNat 64 (X.n - 1), 0, BitVec.ofNat 64 ((X.n - 1) / 8 * 8)]) = frameReg X.c.m0 :: [(p, 8), (addrOf ".LCPI336_0", 32)] := rfl
  refine form_walk_of (A := eight0T) (rs := [(p, 8), (addrOf ".LCPI336_0", 32)]) G hk T.grp.bld.body.rbp wEight0 hrs ⟨hwin, k1, trivial⟩ ⟨⟨.inl (by decide), trivial⟩, trivial, trivial⟩ hpc rfl ⟨hbx, hax, hsi, hdi, trivial⟩
    (allOf_of_forall fun w hw ↦ ?_) ⟨rfl, trivial⟩ trivial (fun _ h ↦ by cases h) (fun q hq ↦ ?_) ⟨trivial, trivial⟩ T.grp.bld.reach
    ⟨⟨8, [], depth X.c.m0, by omega, .inl ⟨by decide +kernel, fun st1 hl hr1 k1 s1 ↦ ?_⟩⟩, trivial⟩
  · simp only [eight0T, lanes4, List.mem_append, List.mem_singleton, List.mem_map, List.mem_range] at hw
    have B := T.grp.bld.base
    rcases hw with (((rfl | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩
    · exact frame_in G.H rfl (.of T.cnt.ptr (congrArg BitVec.toNat (add_ofInt_zero _)))
    · exact k2 j hj
    · interval_cases j
      exacts [frame_in G.H rfl (.ofNat (B.four 0 (by decide))), frame_in G.H rfl (.ofNat (B.four 1 (by decide))), frame_in G.H rfl (.ofNat (B.four 2 (by decide))), frame_in G.H rfl (.ofNat (B.four 3 (by decide)))]
    · interval_cases j
      exacts [frame_in G.H rfl (.ofNat (B.sign 0 (by decide))), frame_in G.H rfl (.ofNat (B.sign 1 (by decide))), frame_in G.H rfl (.ofNat (B.sign 2 (by decide))), frame_in G.H rfl (.ofNat (B.sign 3 (by decide)))]
    · interval_cases j
      exacts [frame_in G.H rfl (.ofNat (B.eight 0 (by decide))), frame_in G.H rfl (.ofNat (B.eight 1 (by decide))), frame_in G.H rfl (.ofNat (B.eight 2 (by decide))), frame_in G.H rfl (.ofNat (B.eight 3 (by decide)))]
  · rcases List.mem_cons.mp hq with rfl | hq
    · show (BinOp.and.apply .W64 (addrOf ".LCPI336_0" + BitVec.ofInt 64 0) 31#64).toNat < 1
      rw [and64]; exact k3
    · exact frame_bounds G.H hrs (bs := [(896, 32), (1024, 32), (1440, 32)]) rfl q hq
  obtain ⟨r1, r2, r3, r4, r5, -⟩ := leaf_regs hl (l := [(.rdx, .ptr 1 0), (.rdi, .var 33), (.rsi, .var 31), (.rbx, .var 27), (.rax, .lit 0)]) (by decide +kernel)
  obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7, -⟩ := leaf_vregs hl (l := [(.mm0, [.lit 0, .lit 0]), (.mm3, [.lit 0, .lit 0]), (.mm1, lanes4 fun _ ↦ .var 20), (.mm2, lanes4 fun _ ↦ .var 20), (.mm12, lanes4 fun _ ↦ .lit (2 ^ 63)), (.mm4, lanes4 fun j ↦ .lit (j + 1)), (.mm11, lanes4 fun _ ↦ .lit 4),
    (.mm13, lanes4 fun _ ↦ .lit 8)]) (by decide +kernel)
  ev at r1 r2 r3 r4
  have C1 : RoundCut X 0 σ' p v e gv rv gs es st1 := ⟨hl.2.2, T.quiet G s1 k1 hr1, by omega, ⟨r1, r2, r3, r4⟩, r5, ⟨V4.zero x0, V4.zero x1, V4.of (g := fun _ ↦ .var 20) x2 fun _ _ ↦ rfl, V4.of (g := fun _ ↦ .var 20) x3 fun _ _ ↦ rfl, V4.ofl x4⟩,
    V4.of (g := fun j ↦ .lit (j + 1)) x5 fun j _ ↦ (num_congr (show j + 1 = 8 * 0 + 1 + j by omega) :), V4.ofl x6, V4.ofl x7⟩
  exact (loop_down (Inv := fun n st ↦ ∃ t, n = X.n - t ∧ RoundCut X t σ' p v e gv rv gs es st) (fun n st ⟨t, hn, C⟩ ↦ (round_turn G C).mono fun _ hx ↦ hx.imp (fun C2 ↦ ⟨X.n - (t + 1), by have := C.lt; omega, t + 1, rfl, C2⟩) id)
    X.n st1 ⟨0, rfl, C1⟩).bind fun _ C2 ↦ top_turn G C2

#guard_axioms eight_part

end

end ProverAsm.Bus.X64.Table.Prove.Form
