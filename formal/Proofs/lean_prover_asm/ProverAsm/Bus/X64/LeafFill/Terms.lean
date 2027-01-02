module

public import ProverAsm.Bus.X64.LeafFill.Lanes
public import ProverAsm.Bus.X64.LeafFill.WalksD

/-!
# `LeafBlock::fill`: a term on the four lanes

`lt_step`: from the head of the loop over the terms to the accumulation, with the term's coefficient and its source's four values:
the powers of `g`, a column's words, or the products of two columns' words. Every index and every row is in the columns (`cover`), so no
bounds check fails.
-/

namespace ProverAsm.Bus.X64.LeafFill

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Field.Lanes
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Callees
open ProverAsm.Model.Bus.Leaves (srcVal colAt Source)
open ProverX64V3Clmul.Bus.LeafBlockFill (code)
open ProverX64V3Clmul.Pool.GPowers (gWord)

set_option Elab.async false

public section

theorem gt_eval {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (!(CmpOp.apply .ult .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b)) && !(CmpOp.apply .eq .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b))) =
      decide (b < a) := by
  rw [ult64, eq64, nat64 ha, nat64 hb, ← decide_not, ← decide_not, ← Bool.decide_and]
  congr 1
  apply propext
  omega

theorem le_eval {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (CmpOp.apply .ult .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) || CmpOp.apply .eq .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b)) =
      decide (a ≤ b) := by
  rw [ult64, eq64, nat64 ha, nat64 hb, ← Bool.decide_or]
  congr 1
  apply propext
  omega

theorem nlt_eval {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (!(CmpOp.apply .ult .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b))) = decide (b ≤ a) := by
  rw [ult64, nat64 ha, nat64 hb, ← decide_not]
  congr 1
  apply propext
  omega

section
variable [Host] {k : Nat} {x : Ctx} {bf : Option (BitVec 64)} {A : Cut2} {Q : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st : MachineState}

theorem env_reg {d : MachineData} {r j n : Nat} (h : A.rs[r]? = some (j, n)) : (A.envAt k g d).regions[r]? = some (g j, n) := by
  show (A.regions g)[r]? = _
  rw [Cut.regions_get, h]; rfl

/-- The rows of a turn are rows that `fill` computes. -/
theorem LG.rows (hx : Ok x) {s : Nat} {d : MachineData} (h : LG x bf s g d) :
    4 * s + 4 ≤ x.n ∧ x.n ≤ x.N ∧ x.z0 + 4 * s + 4 < 2 ^ 64 := by
  have h1 := h.lt
  have h2 : x.n = min (x.lb.rows - x.z0) x.N := rfl
  have h3 : x.lb.rows < 2 ^ 64 := hx.blk.2.2.2.2.1.1
  omega

theorem LG.out4 (hx : Ok x) {s : Nat} {d : MachineData} (h : LG x bf s g d) : InK x .out (g 46) 96 := by
  have := h.rows hx
  rw [h.g46]
  exact inK_out hx (by omega) (by decide)

/-- The regions of a cut with the four slots alone. -/
theorem out_reg (hx : Ok x) {s : Nat} {d d' : MachineData} (hL : LG x bf s g d) {g' : Nat → BitVec 64} (h46 : g' 46 = g 46) :
    ∀ (i : Nat) (q : Nat × Nat), [(46, 96)][i]? = some q → InK x ([Kd.out].getD i .frm) (g' q.1) q.2 ∧
      ([Kd.out].getD i .frm = .heap → HeapIn x bf d'.dmem (g' q.1) q.2) := fun i q hq ↦ by
  rcases i with _ | i
  · cases hq
    exact ⟨by show InK x .out (g' 46) 96; rw [h46]; exact hL.out4 hx, fun h ↦ by cases h⟩
  · cases hq

/-- **A column's four words, loaded.** -/
theorem load_cols (hx : Ok x) {env : Env} {r n i z : Nat} (hr : env.regions[r]? = some (x.cw i z, n)) (h : i < x.cols.length)
    (hz : z + 4 ≤ x.cols[i].length) (hd : ∀ a, x.inputs a → env.mem0.get? a = x.m0.dmem.get? a) {l : Nat} (hl : l < 4) :
    (Sym.load r (8 * l) 8).eval env = (colAt x.colsA i (z + l)).lane.toBitVec :=
  load_bytes hr fun t ht ↦ by
    rw [← col_word hx h (z := z + l) (by omega) hd ht]
    congr 1
    unfold Ctx.cw
    rw [add_ofNat, add_ofNat]
    congr 2
    omega

/-- **A term in the region `r`**, its words loaded: the tag and the columns' numbers. -/
theorem load_term (hx : Ok x) (hA : At k x bf A Q g st) (h : A.rs.take 8 = rs0) (hd : ∀ q ∈ A.dirty, q = (0, 0, 320)) {r n w j : Nat}
    (hr : A.rs[r]? = some (w, n)) (hw : g w = x.tp + BitVec.ofNat 64 (48 * j)) (hj : j < x.T) :
    match (x.tm j).1 with
    | .col i => (Sym.load r 0 8).eval (A.envAt k g st.data) = 0 ∧ (Sym.load r 8 8).eval (A.envAt k g st.data) = BitVec.ofNat 64 i
    | .prod i i' => (Sym.load r 0 8).eval (A.envAt k g st.data) = 1 ∧ (Sym.load r 8 8).eval (A.envAt k g st.data) = BitVec.ofNat 64 i ∧
        (Sym.load r 16 8).eval (A.envAt k g st.data) = BitVec.ofNat 64 i'
    | .index => (Sym.load r 0 8).eval (A.envAt k g st.data) = 2 := by
  have hT := (term_at hx hA h hd hj).1
  have hb : (A.envAt k g st.data).regions[r]? = some (x.tp + BitVec.ofNat 64 (48 * j), n) := by rw [← hw]; exact env_reg hr
  have h0 : x.tp + BitVec.ofNat 64 (48 * j) = x.tp + BitVec.ofNat 64 (48 * j) + BitVec.ofNat 64 0 := (BitVec.add_zero _).symm
  revert hT
  generalize (x.tm j).1 = s
  cases s with
  | col i => exact fun hT ↦ ⟨load_nat hb (h0 ▸ hT.1), load_nat hb hT.2⟩
  | prod i i' => exact fun hT ↦ ⟨load_nat hb (h0 ▸ hT.1), load_nat hb hT.2.1, load_nat hb hT.2.2⟩
  | index => exact fun hT ↦ load_nat hb (h0 ▸ hT)

/-- **A coefficient in the region `r`**, loaded. -/
theorem load_co {s : Nat} (hL : LG x bf s g st.data) {r w n j : Nat} (hr : A.rs[r]? = some (w, n))
    (hw : g w = g 38 + BitVec.ofNat 64 (96 * j)) (hj : j < x.T) {q l : Nat} (hq : q < 3) (hl : l < 4) :
    (Sym.load r (8 * (4 * q + l)) 8).eval (A.envAt k g st.data) = lm (x.tm j).2 q :=
  load_bytes (by rw [env_reg hr, hw]) fun t ht ↦ by
    have := hL.coef j hj q hq l hl t ht
    rw [add_ofNat, show 96 * j + (8 * (4 * q + l) + t) = 96 * j + 32 * q + 8 * l + t by omega]
    exact this

theorem ent_eval {env : Env} {v : Sym} {i : Nat} (h8 : env.vars 8 = reg x.m0 .r8) (h : v.eval env = BitVec.ofNat 64 i) :
    (entS v).eval env = x.ent i := by
  show BinOp.apply .add .W64 (env.vars 8) ((shlL v 4).eval env) = _
  rw [shlL_eval (by decide) h, h8, add64]
  unfold Ctx.ent
  congr 2
  omega

theorem colS_eval {env : Env} {r w i z : Nat} (h : (Sym.load r 0 8).eval env = BitVec.ofNat 64 (x.cs.getD i 0).toNat)
    (hw : env.vars w = BitVec.ofNat 64 z) : (colS r w).eval env = x.cw i z := by
  show BinOp.apply .add .W64 ((Sym.load r 0 8).eval env) (BinOp.apply .mul .W64 (env.vars w) (BitVec.ofNat 64 8)) = _
  rw [h, hw, add64, mul64', ← BitVec.ofNat_mul, BitVec.ofNat_toNat, BitVec.setWidth_eq, Nat.mul_comm]
  rfl

/-- **At a column**: its four words. -/
theorem lc_step {ρ : RunCfg} {Sr : Nat} (hr : InRun ρ x Sr) (hp : Placed code k) (hx : Ok x) {s j i : Nat} (hA : At k x bf lc (LcQ x bf s j i) g st) :
    Eventually ρ.tr (fun st' ↦ ∃ g', At k x bf lk (LkQ x bf s j) g' st') st := by
  obtain ⟨-, hL, hS, hT, hC, hsrc, h86, h88, h140⟩ := hA.p
  have hro := hL.rows hx
  have hcov : ∃ h : i < x.cols.length, x.z0 + 4 * s + 4 ≤ x.cols[i].length := by
    obtain ⟨h, h'⟩ := cover hx hT.lt (i := i) (by rw [hsrc]; exact List.mem_singleton_self _) (z := 4 * s + 3) (by omega)
    exact ⟨h, by omega⟩
  obtain ⟨hi, hlen⟩ := hcov
  have hlen64 : x.cols[i].length < 2 ^ 64 := (hx.cols.2.2 i hi).2.1.1
  have hnc : x.cols.length < 2 ^ 64 := by rw [← hx.ncols]; exact BitVec.isLt _
  have hE := col_entry hx hi hL.inp
  have hl : (Sym.load 9 8 8).eval (lc.envAt k g st.data) = BitVec.ofNat 64 x.cols[i].length :=
    load_nat (by rw [env_reg (A := lc) (r := 9) (j := 88) (n := 16) rfl, h88]) hE.2
  have c4 : (SBool.not (.cmp .ult .W64 (.var 86) (.var 9))).eval (lc.envAt k g st.data) = false := by
    show (!(CmpOp.apply .ult .W64 (g 86) (g 9))) = false
    rw [h86, hL.g9, nlt_eval (by omega) hnc]
    exact decide_eq_false (by omega)
  have c3 : (SBool.and (.not (.cmp .ult .W64 (.var 81) (.load 9 8 8))) (.not (.cmp .eq .W64 (.var 81) (.load 9 8 8)))).eval
      (lc.envAt k g st.data) = false := by
    show (!(CmpOp.apply .ult .W64 (g 81) ((Sym.load 9 8 8).eval (lc.envAt k g st.data))) &&
      !(CmpOp.apply .eq .W64 (g 81) ((Sym.load 9 8 8).eval (lc.envAt k g st.data)))) = false
    rw [hl, hT.g81, gt_eval (by omega) hlen64]
    exact decide_eq_false (by omega)
  refine hA.walk hr hp hx wLc ⟨trivial, trivial, trivial, trivial⟩ ⟨fun st' h ↦ ?_, fun st' h ↦ ?_, fun st' h ↦ ?_, trivial⟩
  · exact absurd (c4.symm.trans (holds_cond h (b := true) (by decide +kernel))) (by decide)
  · exact absurd (c3.symm.trans (holds_cond h (b := true) (by decide +kernel))) (by decide)
  · have hg := gOf_ge (n := 132) (σ := sLcK) (by decide) (env := lc.envAt k g st.data)
    have hQ : Same x st.data st'.data → LkQ x bf s j (gOf sLcK (lc.envAt k g st.data)) st'.data := fun hSm ↦ by
      refine ⟨hL.move hx hA (fun j hj ↦ hg j (by omega)) hSm, hS.move fun j hj _ ↦ hg j (by omega),
        hT.move fun j hj _ ↦ hg j (by omega), fun q hq l hl ↦ (hg _ (by omega)).trans (hC q hq l hl), fun l hl ↦ ?_⟩
      have e : gOf sLcK (lc.envAt k g st.data) (132 + l) = (Sym.load 10 (8 * l) 8).eval (lc.envAt k g st.data) := by
        interval_cases l <;> rfl
      rw [e, load_cols hx (by rw [env_reg (A := lc) (r := 10) (j := 140) (n := 32) rfl, h140]) hi hlen hL.inp hl]
      unfold Ctx.tv
      rw [hsrc]
      rfl
    refine .done _ ⟨gOf sLcK (lc.envAt k g st.data), edgeF (B := lk) (Q' := LkQ x bf s j) hx hA h.1 h.2.2 eLcK (l := [(46, 96)]) rfl (by decide)
      (out_reg hx hL (hg 46 (by decide))) (fun q hq ↦ by cases hq) (fun q hq ↦ by cases hq) hQ⟩

theorem env_base {d : MachineData} {r j n : Nat} (h : A.rs[r]? = some (j, n)) : (A.envAt k g d).base r = g j := Env.base_eq (env_reg h)

/-- **A turn's columns**: the number in range and the four rows there. -/
theorem col_of (hx : Ok x) {s j i : Nat} {d : MachineData} (hL : LG x bf s g d) (hj : j < x.T) (hi : i ∈ srcCols (x.tm j).1) :
    ∃ h : i < x.cols.length, x.z0 + 4 * s + 4 ≤ x.cols[i].length ∧ x.cols[i].length < 2 ^ 64 := by
  have hro := hL.rows hx
  obtain ⟨h, h'⟩ := cover hx hj hi (z := 4 * s + 3) (by omega)
  exact ⟨h, by omega, (hx.cols.2.2 i h).2.1.1⟩

/-- **At a product**: the products of the two columns' words. -/
theorem lp_step {ρ : RunCfg} {Sr : Nat} (hr : InRun ρ x Sr) (hp : Placed code k) (hx : Ok x) {s j i i' : Nat} (hA : At k x bf lp (LpQ x bf s j i i') g st) :
    Eventually ρ.tr (fun st' ↦ ∃ g', At k x bf lk (LkQ x bf s j) g' st') st := by
  obtain ⟨-, hL, hS, hT, hC, hsrc, h84, h86, h88, h89, h140, h141⟩ := hA.p
  have hro := hL.rows hx
  obtain ⟨hi, hlen, hl64⟩ := col_of hx hL hT.lt (i := i) (by rw [hsrc]; exact List.mem_cons_self ..)
  obtain ⟨hi', hlen', hl64'⟩ := col_of hx hL hT.lt (i := i') (by rw [hsrc]; exact List.mem_cons_of_mem _ (List.mem_singleton_self _))
  have hnc : x.cols.length < 2 ^ 64 := by rw [← hx.ncols]; exact BitVec.isLt _
  have hl : (Sym.load 10 8 8).eval (lp.envAt k g st.data) = BitVec.ofNat 64 x.cols[i].length :=
    load_nat (by rw [env_reg (A := lp) (r := 10) (j := 88) (n := 16) rfl, h88]) (col_entry hx hi hL.inp).2
  have hl' : (Sym.load 11 8 8).eval (lp.envAt k g st.data) = BitVec.ofNat 64 x.cols[i'].length :=
    load_nat (by rw [env_reg (A := lp) (r := 11) (j := 89) (n := 16) rfl, h89]) (col_entry hx hi' hL.inp).2
  have ht2 : (Sym.load 9 16 8).eval (lp.envAt k g st.data) = BitVec.ofNat 64 i' := by
    have := load_term hx hA (by decide) (by decide) (r := 9) (w := 84) (n := 48) rfl h84 hT.lt
    rw [hsrc] at this
    exact this.2.2
  have c4 : (SBool.not (.cmp .ult .W64 (.var 86) (.var 9))).eval (lp.envAt k g st.data) = false := by
    show (!(CmpOp.apply .ult .W64 (g 86) (g 9))) = false
    rw [h86, hL.g9, nlt_eval (by omega) hnc]
    exact decide_eq_false (by omega)
  have c2 : (SBool.not (.cmp .ult .W64 (.load 9 16 8) (.var 9))).eval (lp.envAt k g st.data) = false := by
    show (!(CmpOp.apply .ult .W64 ((Sym.load 9 16 8).eval (lp.envAt k g st.data)) (g 9))) = false
    rw [ht2, hL.g9, nlt_eval (by omega) hnc]
    exact decide_eq_false (by omega)
  have c3 : (SBool.and (.not (.cmp .ult .W64 (.var 81) (.load 10 8 8))) (.not (.cmp .eq .W64 (.var 81) (.load 10 8 8)))).eval
      (lp.envAt k g st.data) = false := by
    show (!(CmpOp.apply .ult .W64 (g 81) ((Sym.load 10 8 8).eval (lp.envAt k g st.data))) &&
      !(CmpOp.apply .eq .W64 (g 81) ((Sym.load 10 8 8).eval (lp.envAt k g st.data)))) = false
    rw [hl, hT.g81, gt_eval (by omega) hl64]
    exact decide_eq_false (by omega)
  have c1 : (SBool.or (.cmp .ult .W64 (.var 81) (.load 11 8 8)) (.cmp .eq .W64 (.var 81) (.load 11 8 8))).eval (lp.envAt k g st.data) = true := by
    show (CmpOp.apply .ult .W64 (g 81) ((Sym.load 11 8 8).eval (lp.envAt k g st.data)) ||
      CmpOp.apply .eq .W64 (g 81) ((Sym.load 11 8 8).eval (lp.envAt k g st.data))) = true
    rw [hl', hT.g81, le_eval (by omega) hl64']
    exact decide_eq_true hlen'
  refine hA.walk hr hp hx wLp ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st' h ↦ ?_, fun st' h ↦ ?_, fun st' h ↦ ?_, fun st' h ↦ ?_, fun st' h ↦ ?_, trivial⟩
  · exact absurd (c4.symm.trans (holds_cond h (b := true) (by decide +kernel))) (by decide)
  · exact absurd (c3.symm.trans (holds_cond h (b := true) (by decide +kernel))) (by decide)
  · exact absurd (c2.symm.trans (holds_cond h (b := true) (by decide +kernel))) (by decide)
  · have hg := gOf_ge (n := 132) (σ := sLpK wLp.S3) (by simp [sLpK, List.range_succ]) (env := lp.envAt k g st.data)
    have hQ : Same x st.data st'.data → LkQ x bf s j (gOf (sLpK wLp.S3) (lp.envAt k g st.data)) st'.data := fun hSm ↦ by
      refine ⟨hL.move hx hA (fun j hj ↦ hg j (by omega)) hSm, hS.move fun j hj _ ↦ hg j (by omega),
        hT.move fun j hj _ ↦ hg j (by omega), fun q hq l hl ↦ (hg _ (by omega)).trans (hC q hq l hl), fun l hl ↦ ?_⟩
      have e : gOf (sLpK wLp.S3) (lp.envAt k g st.data) (132 + l) = (laneOf wLp.S3 .mm15 l).eval (lp.envAt k g st.data) := by
        interval_cases l <;> rfl
      have hr := List.all_eq_true.mp vLp l (List.mem_range.mpr hl)
      rw [e, red_eval hr (nib4_eval hl (by simp [List.getElem?_map, List.getElem?_range hl])), lo64_eval, hi64_eval,
        load_cols hx (by rw [env_reg (A := lp) (r := 12) (j := 140) (n := 32) rfl, h140]) hi hlen hL.inp hl,
        load_cols hx (by rw [env_reg (A := lp) (r := 13) (j := 141) (n := 32) rfl, h141]) hi' hlen' hL.inp hl]
      unfold Ctx.tv
      rw [hsrc]
      show 0#64 ^^^ rp _ _ = _
      rw [← k_mul]
      exact BitVec.zero_xor
    exact .done _ ⟨gOf (sLpK wLp.S3) (lp.envAt k g st.data), edgeF (B := lk) (Q' := LkQ x bf s j) hx hA h.1 h.2.2 eLpK (l := [(46, 96)]) rfl
      (by decide) (out_reg hx hL (hg 46 (by decide))) (fun q hq ↦ by cases hq) (fun q hq ↦ by cases hq) hQ⟩
  · exact absurd (c1.symm.trans (holds_cond h (b := false) (by decide +kernel))) (by decide)

/-- **The head of the loop over the terms** with any values at the ghosts 200 to 203, which the cut does not name. -/
theorem lt_set (hx : Ok x) {s j : Nat} (hA : At k x bf lt (LtQ x bf s j) g st) (v : Nat → BitVec 64) :
    ∃ g', At k x bf lt (LtQ x bf s j) g' st ∧ ∀ i < 4, g' (200 + i) = v i := by
  have one : ∀ {g : Nat → BitVec 64} (i : Nat) (w : BitVec 64), i < 4 → At k x bf lt (LtQ x bf s j) g st →
      At k x bf lt (LtQ x bf s j) (setG g (200 + i) w) st := fun {g} i w hi h ↦ by
    have hne : ∀ j < 200, setG g (200 + i) w j = g j := fun j hj ↦ setG_ne (by omega)
    refine h.update (by omega) (fun p hp ↦ ?_) (by interval_cases i <;> decide +kernel) ?_
    · have : lt.rs.all (fun p ↦ decide (p.1 < 200)) = true := by decide
      have := List.all_eq_true.mp this p hp
      rw [decide_eq_true_eq] at this
      omega
    · obtain ⟨-, hL, hS, hT, h84, h85⟩ := h.p
      exact ⟨hL.move hx h (fun j hj ↦ hne j (by omega)) ⟨fun _ _ ↦ rfl, fun _ h ↦ h⟩,
        hS.move fun j hj _ ↦ hne j (by omega), hT.move fun j hj _ ↦ hne j (by omega), (hne 84 (by decide)).trans h84,
        (hne 85 (by decide)).trans (h85.trans (by rw [hne 38 (by decide)]))⟩
  have h := one 3 (v 3) (by decide) (one 2 (v 2) (by decide) (one 1 (v 1) (by decide) (one 0 (v 0) (by decide) hA)))
  refine ⟨_, h, fun i hi ↦ ?_⟩
  interval_cases i <;> simp [setG]

/-- The coefficient's ghosts after the head's leaf. -/
theorem co_of {s j : Nat} (hL : LG x bf s g st.data) (h85 : g 85 = g 38 + BitVec.ofNat 64 (96 * j)) (hj : j < x.T) {G : Nat → BitVec 64}
    (h : ∀ q < 3, ∀ l < 4, G (120 + 4 * q + l) = (Sym.load 10 (8 * (4 * q + l)) 8).eval (lt.envAt k g st.data)) : CoG x j G := fun q hq l hl ↦
  (h q hq l hl).trans (load_co (A := lt) hL (r := 10) (w := 85) (n := 96) rfl h85 hj hq hl)

/-- **A term**: from the head of the loop over the terms to the accumulation. -/
theorem lt_step {ρ : RunCfg} {Sr : Nat} (hr : InRun ρ x Sr) (hp : Placed code k) (hx : Ok x) {s j : Nat} (hA0 : At k x bf lt (LtQ x bf s j) g st) :
    Eventually ρ.tr (fun st' ↦ ∃ g', At k x bf lk (LkQ x bf s j) g' st') st := by
  let i1 := match (x.tm j).1 with | .col i => i | .prod i _ => i | .index => 0
  let i2 := match (x.tm j).1 with | .col _ => 0 | .prod _ i => i | .index => 0
  obtain ⟨g, hA, hv⟩ := lt_set hx hA0 fun m ↦ match m with
    | 0 => x.ent i1 | 1 => x.ent i2 | 2 => x.cw i1 (x.z0 + 4 * s) | _ => x.cw i2 (x.z0 + 4 * s)
  have h200 : g 200 = x.ent i1 := hv 0 (by decide)
  have h201 : g 201 = x.ent i2 := hv 1 (by decide)
  have h202 : g 202 = x.cw i1 (x.z0 + 4 * s) := hv 2 (by decide)
  have h203 : g 203 = x.cw i2 (x.z0 + 4 * s) := hv 3 (by decide)
  clear hv hA0
  obtain ⟨-, hL, hS, hT, h84, h85⟩ := hA.p
  have hro := hL.rows hx
  have htm := load_term hx hA (by decide) (by decide) (r := 9) (w := 84) (n := 48) rfl h84 hT.lt
  have z0 : ∀ {v : BitVec 64}, (Sym.load 9 0 8).eval (lt.envAt k g st.data) = v → (zeroS (.load 9 0 8)).eval (lt.envAt k g st.data) = decide (v = 0) := fun {v} h ↦ by
    rw [zero_eval v.isLt (h.trans (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]))]
    congr 1
    exact propext ⟨fun h ↦ BitVec.eq_of_toNat_eq h, fun h ↦ by rw [h]; rfl⟩
  have z1 : ∀ {v : BitVec 64}, (Sym.load 9 0 8).eval (lt.envAt k g st.data) = v →
      (SBool.not (.cmp .eq .W64 (.load 9 0 8) (.lit 1))).eval (lt.envAt k g st.data) = decide (v ≠ 1) := fun {v} h ↦ by
    show (!(CmpOp.apply .eq .W64 ((Sym.load 9 0 8).eval (lt.envAt k g st.data)) (BitVec.ofNat 64 1))) = _
    rw [h, eq64, ← decide_not]
    congr 1
    exact propext ⟨fun h e ↦ h (by rw [e]; rfl), fun h e ↦ h (BitVec.eq_of_toNat_eq e)⟩
  refine hA.walk hr hp hx wLt ⟨trivial, trivial, trivial, trivial⟩ ⟨fun st' h ↦ ?_, fun st' h ↦ ?_, fun st' h ↦ ?_, trivial⟩
  · -- a column
    have hc := holds_cond h (c := zeroS (.load 9 0 8)) (b := true) (by decide +kernel)
    have hsrc : ∃ i, (x.tm j).1 = .col i := by
      revert htm
      cases (x.tm j).1 with
      | col i => exact fun _ ↦ ⟨i, rfl⟩
      | prod i i' => intro h; rw [z0 h.1] at hc; cases hc
      | index => intro h; rw [z0 h] at hc; cases hc
    obtain ⟨i, hsrc⟩ := hsrc
    have hi1 : i1 = i := by show (match (x.tm j).1 with | .col i => i | .prod i _ => i | .index => 0) = i; rw [hsrc]
    rw [hi1] at h200 h202
    rw [hsrc] at htm
    obtain ⟨hi, hlen, -⟩ := col_of hx hL hT.lt (i := i) (by rw [hsrc]; exact List.mem_singleton_self _)
    have hg := gOf_ge (n := 86) (σ := sLtC) (by decide) (env := lt.envAt k g st.data)
    have hSm := same_of hA h.1 (eOk_parts eLtC).1 (by decide)
    have hL' := hL.move hx hA (fun j hj ↦ hg j (by omega)) hSm
    have h86 : gOf sLtC (lt.envAt k g st.data) 86 = BitVec.ofNat 64 i := htm.2
    have h88 : gOf sLtC (lt.envAt k g st.data) 88 = x.ent i := h200
    have h140 : gOf sLtC (lt.envAt k g st.data) 140 = x.cw i (x.z0 + 4 * s) := h202
    have hk := col_kinds hx hi (z := x.z0 + 4 * s) (m := 4) hlen (by decide)
    refine lc_step hr hp hx (i := i) (edgeF (B := lc) (Q' := LcQ x bf s j i) hx hA h.1 h.2.2 eLtC (l := [(46, 96), (88, 16), (140, 32)]) rfl (by decide)
      (fun r q hq ↦ ?_) (fun q hq ↦ ?_) (fun q hq ↦ by cases hq) fun _ ↦ ⟨hL', ?_, ?_, co_of (k := k) hL h85 hT.lt ?_, hsrc, h86, h88, h140⟩)
    · rcases r with _ | _ | _ | r
      · cases hq
        exact ⟨by show InK x .out (gOf sLtC _ 46) 96; rw [hg 46 (by decide)]; exact hL.out4 hx, fun h ↦ by cases h⟩
      · cases hq
        exact ⟨by show InK x .rd (gOf sLtC _ 88) 16; rw [h88]; exact hk.1, fun h ↦ by cases h⟩
      · cases hq
        exact ⟨by show InK x .rd (gOf sLtC _ 140) 32; rw [h140]; exact hk.2, fun h ↦ by cases h⟩
      · cases hq
    · rcases List.mem_cons.mp hq with rfl | hq
      · show (entS (.var 86)).eval _ = (lc.envAt k _ _).base 9 + BitVec.ofInt 64 0
        rw [env_base (A := lc) (r := 9) (j := 88) (n := 16) rfl, h88, ent_eval (env := lc.envAt k (gOf sLtC (lt.envAt k g st.data)) st'.data) (v := .var 86) (i := i) hL'.g8 h86]
        exact (BitVec.add_zero _).symm
      · obtain rfl := List.mem_singleton.mp hq
        show (colS 9 80).eval _ = (lc.envAt k _ _).base 10 + BitVec.ofInt 64 0
        rw [env_base (A := lc) (r := 10) (j := 140) (n := 32) rfl, h140, colS_eval (env := lc.envAt k (gOf sLtC (lt.envAt k g st.data)) st'.data) (w := 80) (i := i) (z := x.z0 + 4 * s) ?_ ((hg 80 (by decide)).trans hT.g80)]
        · exact (BitVec.add_zero _).symm
        · refine load_nat (b := x.ent i) (by rw [env_reg (A := lc) (r := 9) (j := 88) (n := 16) rfl, h88]) ?_
          rw [show x.ent i + BitVec.ofNat 64 0 = x.ent i from BitVec.add_zero _]
          exact (col_entry hx hi hL'.inp).1
    · exact hS.move fun j hj h1 ↦ gOf_none fun q hq he ↦ by
        have : sLtC.all (fun q ↦ decide (q.1 < 90 ∨ 114 ≤ q.1)) = true := by decide
        have := List.all_eq_true.mp this q hq
        rw [decide_eq_true_eq] at this; omega
    · exact hT.move fun j hj _ ↦ hg j (by omega)
    · intro q hq l hl; interval_cases q <;> interval_cases l <;> rfl
  · -- the index
    have hc := holds_cond h (c := zeroS (.load 9 0 8)) (b := false) (by decide +kernel)
    have hc' := holds_cond h (c := .not (.cmp .eq .W64 (.load 9 0 8) (.lit 1))) (b := true) (by decide +kernel)
    have hsrc : (x.tm j).1 = .index := by
      revert htm
      cases (x.tm j).1 with
      | col i => intro h; rw [z0 h.1] at hc; cases hc
      | prod i i' => intro h; rw [z1 h.1] at hc'; cases hc'
      | index => exact fun _ ↦ rfl
    have hg := gOf_ge (n := 120) (σ := sLtK) (by decide) (env := lt.envAt k g st.data)
    have hSm := same_of hA h.1 (eOk_parts eLtK).1 (by decide)
    refine .done _ ⟨_, edgeF (B := lk) (Q' := LkQ x bf s j) hx hA h.1 h.2.2 eLtK (l := [(46, 96)]) rfl (by decide) (out_reg hx hL (hg 46 (by decide)))
      (fun q hq ↦ by cases hq) (fun q hq ↦ by cases hq) fun _ ↦ ⟨hL.move hx hA (fun j hj ↦ hg j (by omega)) hSm, hS.move fun j hj _ ↦ hg j (by omega),
        hT.move fun j hj _ ↦ hg j (by omega), co_of (k := k) hL h85 hT.lt ?_, fun l hl ↦ ?_⟩⟩
    · intro q hq l hl; interval_cases q <;> interval_cases l <;> rfl
    · have e : gOf sLtK (lt.envAt k g st.data) (132 + l) = g (74 + l) := by interval_cases l <;> rfl
      rw [e, hL.pw l hl]
      unfold Ctx.tv
      rw [hsrc]
      exact (gw _).symm
  · -- a product
    have hc := holds_cond h (c := zeroS (.load 9 0 8)) (b := false) (by decide +kernel)
    have hc' := holds_cond h (c := .not (.cmp .eq .W64 (.load 9 0 8) (.lit 1))) (b := false) (by decide +kernel)
    have hsrc : ∃ i i', (x.tm j).1 = .prod i i' := by
      revert htm
      cases (x.tm j).1 with
      | col i => intro h; rw [z0 h.1] at hc; cases hc
      | prod i i' => exact fun _ ↦ ⟨i, i', rfl⟩
      | index => intro h; rw [z1 h] at hc'; cases hc'
    obtain ⟨i, i', hsrc⟩ := hsrc
    have hi1 : i1 = i := by show (match (x.tm j).1 with | .col i => i | .prod i _ => i | .index => 0) = i; rw [hsrc]
    have hi2 : i2 = i' := by show (match (x.tm j).1 with | .col _ => 0 | .prod _ i => i | .index => 0) = i'; rw [hsrc]
    rw [hi1] at h200 h202
    rw [hi2] at h201 h203
    rw [hsrc] at htm
    obtain ⟨hi, hlen, -⟩ := col_of hx hL hT.lt (i := i) (by rw [hsrc]; exact List.mem_cons_self ..)
    obtain ⟨hi', hlen', -⟩ := col_of hx hL hT.lt (i := i') (by rw [hsrc]; exact List.mem_cons_of_mem _ (List.mem_singleton_self _))
    have hg := gOf_ge (n := 86) (σ := sLtP) (by decide) (env := lt.envAt k g st.data)
    have hSm := same_of hA h.1 (eOk_parts eLtP).1 (by decide)
    have hL' := hL.move hx hA (fun j hj ↦ hg j (by omega)) hSm
    have h84' : gOf sLtP (lt.envAt k g st.data) 84 = x.tp + BitVec.ofNat 64 (48 * j) := (hg 84 (by decide)).trans h84
    have h86 : gOf sLtP (lt.envAt k g st.data) 86 = BitVec.ofNat 64 i := htm.2.1
    have h88 : gOf sLtP (lt.envAt k g st.data) 88 = x.ent i := h200
    have h89 : gOf sLtP (lt.envAt k g st.data) 89 = x.ent i' := h201
    have h140 : gOf sLtP (lt.envAt k g st.data) 140 = x.cw i (x.z0 + 4 * s) := h202
    have h141 : gOf sLtP (lt.envAt k g st.data) 141 = x.cw i' (x.z0 + 4 * s) := h203
    have hk := col_kinds hx hi (z := x.z0 + 4 * s) (m := 4) hlen (by decide)
    have hk' := col_kinds hx hi' (z := x.z0 + 4 * s) (m := 4) hlen' (by decide)
    have hj := hT.lt
    have ht2 : (Sym.load 9 16 8).eval (lp.envAt k (gOf sLtP (lt.envAt k g st.data)) st'.data) = BitVec.ofNat 64 i' := by
      have h0 : TermAt x.m0.dmem (off x.tp (48 * j)) (x.tm j) := by rw [tm_getElem hj]; exact hx.blk.1.2 j hj
      have h2 := h0.1
      rw [hsrc] at h2
      refine load_bytes (b := x.tp + BitVec.ofNat 64 (48 * j)) (by rw [env_reg (A := lp) (r := 9) (j := 84) (n := 48) rfl, h84']) fun t ht ↦ ?_
      have := ProverAsm.Bus.X64.LayoutTables.bytes_of_usizeAt h2.2.2 t ht
      unfold off at this
      rw [add_ofNat, add_ofNat] at this
      rw [add_ofNat]
      exact (hL'.inp _ (hx.tmIn (48 * j + (16 + t)) (by omega))).trans this
    refine lp_step hr hp hx (i := i) (i' := i') (edgeF (B := lp) (Q' := LpQ x bf s j i i') hx hA h.1 h.2.2 eLtP
      (l := [(46, 96), (84, 48), (88, 16), (89, 16), (140, 32), (141, 32)]) rfl (by decide)
      (fun r q hq ↦ ?_) (fun q hq ↦ ?_) (fun q hq ↦ by cases hq) fun _ ↦ ⟨hL', ?_, ?_, co_of (k := k) hL h85 hT.lt ?_, hsrc, h84', h86, h88, h89, h140, h141⟩)
    · rcases r with _ | _ | _ | _ | _ | _ | r
      · cases hq
        exact ⟨by show InK x .out (gOf sLtP _ 46) 96; rw [hg 46 (by decide)]; exact hL.out4 hx, fun h ↦ by cases h⟩
      · cases hq
        exact ⟨by show InK x .rd (gOf sLtP _ 84) 48; rw [h84']; exact inK_tm hx (by omega) (by decide), fun h ↦ by cases h⟩
      · cases hq
        exact ⟨by show InK x .rd (gOf sLtP _ 88) 16; rw [h88]; exact hk.1, fun h ↦ by cases h⟩
      · cases hq
        exact ⟨by show InK x .rd (gOf sLtP _ 89) 16; rw [h89]; exact hk'.1, fun h ↦ by cases h⟩
      · cases hq
        exact ⟨by show InK x .rd (gOf sLtP _ 140) 32; rw [h140]; exact hk.2, fun h ↦ by cases h⟩
      · cases hq
        exact ⟨by show InK x .rd (gOf sLtP _ 141) 32; rw [h141]; exact hk'.2, fun h ↦ by cases h⟩
      · cases hq
    · have z16 : gOf sLtP (lt.envAt k g st.data) 82 = BitVec.ofNat 64 (16 + 48 * j) := (hg 82 (by decide)).trans hT.g82
      simp only [show lp.aliases = [alT, (entS (.var 86), 10, 0), (entS (.load 9 16 8), 11, 0), (colS 10 80, 12, 0), (colS 11 80, 13, 0)] from rfl,
        List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      · show BinOp.apply .add .W64 (gOf sLtP (lt.envAt k g st.data) 35) (gOf sLtP (lt.envAt k g st.data) 82) = (lp.envAt k _ _).base 9 + BitVec.ofNat 64 16
        rw [env_base (A := lp) (r := 9) (j := 84) (n := 48) rfl, h84', hL'.tm.1, z16, add64, add_ofNat, Nat.add_comm]
      · show (entS (.var 86)).eval _ = (lp.envAt k _ _).base 10 + BitVec.ofInt 64 0
        rw [env_base (A := lp) (r := 10) (j := 88) (n := 16) rfl, h88, ent_eval (env := lp.envAt k (gOf sLtP (lt.envAt k g st.data)) st'.data) (v := .var 86) (i := i) hL'.g8 h86]
        exact (BitVec.add_zero _).symm
      · show (entS (.load 9 16 8)).eval _ = (lp.envAt k _ _).base 11 + BitVec.ofInt 64 0
        rw [env_base (A := lp) (r := 11) (j := 89) (n := 16) rfl, h89, ent_eval (env := lp.envAt k (gOf sLtP (lt.envAt k g st.data)) st'.data) (v := .load 9 16 8) (i := i') hL'.g8 ht2]
        exact (BitVec.add_zero _).symm
      · show (colS 10 80).eval _ = (lp.envAt k _ _).base 12 + BitVec.ofInt 64 0
        rw [env_base (A := lp) (r := 12) (j := 140) (n := 32) rfl, h140, colS_eval (env := lp.envAt k (gOf sLtP (lt.envAt k g st.data)) st'.data) (w := 80) (i := i) (z := x.z0 + 4 * s) ?_ ((hg 80 (by decide)).trans hT.g80)]
        · exact (BitVec.add_zero _).symm
        · refine load_nat (b := x.ent i) (by rw [env_reg (A := lp) (r := 10) (j := 88) (n := 16) rfl, h88]) ?_
          rw [show x.ent i + BitVec.ofNat 64 0 = x.ent i from BitVec.add_zero _]
          exact (col_entry hx hi hL'.inp).1
      · show (colS 11 80).eval _ = (lp.envAt k _ _).base 13 + BitVec.ofInt 64 0
        rw [env_base (A := lp) (r := 13) (j := 141) (n := 32) rfl, h141, colS_eval (env := lp.envAt k (gOf sLtP (lt.envAt k g st.data)) st'.data) (w := 80) (i := i') (z := x.z0 + 4 * s) ?_ ((hg 80 (by decide)).trans hT.g80)]
        · exact (BitVec.add_zero _).symm
        · refine load_nat (b := x.ent i') (by rw [env_reg (A := lp) (r := 11) (j := 89) (n := 16) rfl, h89]) ?_
          rw [show x.ent i' + BitVec.ofNat 64 0 = x.ent i' from BitVec.add_zero _]
          exact (col_entry hx hi' hL'.inp).1
    · exact hS.move fun j hj h1 ↦ gOf_none fun q hq he ↦ by
        have : sLtP.all (fun q ↦ decide (q.1 < 90 ∨ 114 ≤ q.1)) = true := by decide
        have := List.all_eq_true.mp this q hq
        rw [decide_eq_true_eq] at this; omega
    · exact hT.move fun j hj _ ↦ hg j (by omega)
    · intro q hq l hl; interval_cases q <;> interval_cases l <;> rfl

end

end

end ProverAsm.Bus.X64.LeafFill
