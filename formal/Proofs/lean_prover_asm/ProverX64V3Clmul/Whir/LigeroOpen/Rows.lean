module

public import ProverX64V3Clmul.Whir.LigeroOpen.Edges
public import ProverX64V3Clmul.Whir.LigeroOpen.Facts
import ProverAsm.Whir.Rec.OpenFirst.PathModel
import all ProverX64V3Clmul.Whir.LigeroOpen.Checks
import ProverAsm.Heavy

/-!
# `LigeroWitness::open`: the opened rows

`t97q`, `t116` and `t125` find the leaf of the next query, `t97m` and `t159` copy a scalar. `row`: a whole row; `rows_loop`: from the loop's head to `F184`.
-/

namespace ProverX64V3Clmul.Whir.LigeroOpen

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.Open.HeapWalk
open ProverAsm.Runtime hiding setAt byteOf
open ProverX64V3Clmul.Whir.LigeroWitnessOpen (code)
open ProverX64V3Clmul.KeccakGkr.RowsSums
open ProverX64V3Clmul.Whir.Open (Has inLim_win)

set_option Elab.async false

public section

/-- A possible run to a state with `P`. -/
local notation "Ev" => Eventually (step1 Host.exe)

section
variable [Kraken.Labels] {E : Env} {x : Fx} {v : Vw} {ob : BitVec 64}

theorem nv_and_ {c c' : SBool} {p q : Prop} [Decidable p] [Decidable q] (hc : c.eval E = decide p) (hc' : c'.eval E = decide q) : (SBool.and c c').eval E = decide (p ∧ q) := by
  show (c.eval E && c'.eval E) = _
  rw [hc, hc', ← Bool.decide_and]

/-- `ja`: above. -/
theorem nv_ja {a b : Sym} {m n : Nat} (ha : a.eval E = BitVec.ofNat 64 m) (hb : b.eval E = BitVec.ofNat 64 n) (hm : m < 2 ^ 64) (hn : n < 2 ^ 64) :
    (SBool.and (.not (.cmp .ult .W64 a b)) (.not (.cmp .eq .W64 a b))).eval E = decide (n < m) :=
  (nv_and_ (nv_not (nv_lt ha hb hm hn)) (nv_not (nv_eq ha hb hm hn))).trans (decide_eq_decide.mpr (by omega))

theorem ev0 (a : Sym) : (SBool.cmp .eq .W64 (.bin .and .W64 a a) (.lit 0)).eval E = decide (a.eval E = 0) := by
  rw [ChunkWalk.ev_eq]
  show decide (BinOp.apply .and .W64 (a.eval E) (a.eval E) = 0#64) = _
  rw [ChunkWalk.and64, BitVec.and_self]
  rfl

/-- The numbers' sizes at the loop. -/
theorem FL.sizes {g : Nat → BitVec 64} {d : MachineData} {i : Nat} (hv : Ok' x v) (h : FL v ob i g d) (hp : Hp x (blks (osL v ob i)) d) :
    v.nq < 2 ^ 51 ∧ 0 < v.ps.length ∧ 48 * v.ps.length < 2 ^ 60 ∧ v.rb.toNat + 8 * (48 * v.ps.length) < 2 ^ 64 ∧ v.rb ≠ 0 ∧ ob.toNat + 384 * v.nq < 2 ^ 64 := by
  obtain ⟨s, hs, -⟩ := hv.find 0 hv.nq0
  have h1 := hp.size (mem_blks (o := v.rows) (os := osL v ob i) (by simp [osL]))
  have h2 := hp.size (mem_blks (o := v.out ob i) (os := osL v ob i) (by simp [osL]))
  have h3 := (h.blk.all v.rows (by simp [osL])).1
  obtain ⟨-, h4, h5, h6⟩ := h1
  have h4 : 8 * v.rc < 2 ^ 63 := h4
  have h6 : v.rb.toNat + 8 * v.rc < 2 ^ 64 := h6
  have h7 : ob.toNat + 384 * v.nq < 2 ^ 64 := h2.2.2.2
  exact ⟨hv.sizes, by omega, by omega, by omega, h5, h7⟩

end

section
variable [Host] {x : Fx} {v : Vw} {ob : BitVec 64} {k t j s b z : Nat} {g : Nat → BitVec 64} {st : MachineState}

/-- A step that writes the frame only leaves the blocks. -/
theorem FL.still {i : Nat} {d d' : MachineData} {g' : Nat → BitVec 64} {env : Env} (h : FL v ob i g d) (hs : Same x (blks (osL v ob i)) d.dmem d'.dmem (InLim env [])) (hg : ∀ j < 50, g' j = g j) (h51 : g' 51 = g 51) :
    FL v ob i g' d' := h.keep hg h51 (h.blk.keep hs (fun _ ho ↦ mem_blks ho) fun _ _ _ _ ↦ noW)

/-- **In a row**: the next scalar. -/
theorem t97m (hp : Placed code k) (hv : Ok' x v) (hj : j < 16) (h : HAt x k c97m (blks (osL v ob (16 * t + j))) (F97m v ob t j s) g st) :
    Ev (fun st' ↦ ∃ g', HAt x k c159 (blks (osL v ob (16 * t + j))) (F159 v ob t j s) g' st') st := by
  have f := h.p
  obtain ⟨z1, z2, z3, z4, z5, z6⟩ := f.toFL.sizes hv h.hp
  have hs := f.hs
  have q : (SBool.cmp .eq .W64 (.var 53) (.var 54)).eval (c97m.envAt k g st.data) = decide (48 * s + 3 * j = 48 * s + 48) :=
    (addr_eq (E := c97m.envAt k g st.data) (a := .var 53) (b := .var 54) (p := v.rb) (i := 8 * (48 * s + 3 * j)) (j := 8 * (48 * s + 48)) f.g53 f.g54 (by omega) (by omega)).trans (decide_eq_decide.mpr (by omega))
  have h0 : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 53) (.var 53)) (.lit 0)).eval (c97m.envAt k g st.data) = false := (ev0 _).trans (decide_eq_false fun e ↦ by
    have e : g 53 = 0 := e
    have := congrArg BitVec.toNat (f.g53.symm.trans e)
    rw [toNat_add_ofNat _ _ (by omega)] at this
    have h0 : v.rb.toNat = 0 := by have h : (0 : BitVec 64).toNat = 0 := rfl; omega
    exact z5 (BitVec.eq_of_toNat_eq h0))
  have no : ∀ {P : Prop} {b : SBool}, b.eval (c97m.envAt k g st.data) = false → b.eval (c97m.envAt k g st.data) = true → P := fun h1 h2 ↦ absurd (h1.symm.trans h2) (by decide)
  have ne : ∀ {P : Prop}, (SBool.not (.cmp .eq .W64 (.var 53) (.var 54))).eval (c97m.envAt k g st.data) = false → P := fun h1 ↦ by
    have := Decidable.not_not.mp (isF (nv_not q) h1); omega
  refine h.at2.walk hp w97m (by exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩)
    ⟨fun st1 hl ↦ no h0 hl.2.1.2.2.1, fun st1 hl ↦ no h0 hl.2.1.2.2.2.1, fun st1 hl ↦ no h0 hl.2.1.2.2.2.1, fun st1 hl ↦ no h0 hl.2.1.2.2.2.1, fun st1 hl ↦ no h0 hl.2.1.2.2.2.1, fun st1 hl ↦ no h0 hl.2.1.2.2.2.1, fun st1 hl ↦ no h0 hl.2.1.2.2.2.1,
      fun st1 hl ↦ .done _ ⟨_, h.to hv.ok (F159.good hv) hv.F hl e97m fun _ hs ↦ ?_⟩,
      fun st1 hl ↦ ne hl.2.1.2.2.1, fun st1 hl ↦ ne hl.2.1.2.2.2.1, fun st1 hl ↦ ne hl.2.1.2.2.2.1, fun st1 hl ↦ ne hl.2.1.2.2.2.1, fun st1 hl ↦ ne hl.2.1.2.2.2.1, fun st1 hl ↦ ne hl.2.1.2.2.2.1, fun st1 hl ↦ ne hl.2.1.2.2.2.1, trivial⟩
  exact { toFL := f.toFL.still hs (fun j hj ↦ ChunkWalk.gOf_low (N := 50) (by decide) _ hj) rfl
          ht := f.ht, hs := f.hs, hp := f.hp, g52 := f.g52, g53 := f.g53, g54 := f.g54, hj := hj
          g55 := (gp8 f.g32 (nv_add (gv f.g51) (nv_mul (gv f.g51) 2))).trans (by rw [show 16 * t + j + (16 * t + j) * 2 = 3 * (16 * t + j) by omega]) }

omit [Host] in
/-- The search's window before its first step. -/
theorem win0 [Kraken.Labels] : ∀ s < v.ps.length, v.p s = v.q t → 0 ≤ s ∧ s < 0 + v.ps.length := fun s hs _ ↦ ⟨Nat.zero_le _, by omega⟩

/-- **The queries' end**: the rows are there. -/
theorem t97e (hp : Placed code k) (hv : Ok' x v) (h : HAt x k c97m (blks (osL v ob (16 * v.nq))) (F97q v ob v.nq) g st) :
    Ev (fun st' ↦ ∃ g', HAt x k c184 (blks (osL v ob (16 * v.nq))) (F184 v ob) g' st') st := by
  have f := h.p
  obtain ⟨z1, z2, z3, z4, z5, z6⟩ := f.toFL.sizes hv h.hp
  have q : (SBool.cmp .eq .W64 (.var 52) (.var 35)).eval (c97m.envAt k g st.data) = decide (v.nq = v.nq) :=
    (ChunkWalk.ev_eq _ _).trans (decide_eq_decide.mpr ⟨fun _ ↦ rfl, fun _ ↦ f.g52.trans f.g35.symm⟩)
  have qA := nv_ja (E := c97m.envAt k g st.data) (nv_lit 48) (gv f.g27) (by decide) (by omega)
  have qn : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 24) (.var 24)) (.lit 0)).eval (c97m.envAt k g st.data) = false := (ev0 _).trans (decide_eq_false fun e ↦ by
    have := congrArg BitVec.toNat (f.g24.symm.trans e)
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    have h : (0 : BitVec 64).toNat = 0 := rfl
    omega)
  have rA : ∀ {P : Prop}, _ → P := fun h ↦ absurd (isT qA h) (by omega)
  have rt : ∀ {P : Prop}, (SBool.cmp .eq .W64 (.var 52) (.var 35)).eval (c97m.envAt k g st.data) = false → P := fun h ↦ absurd rfl (isF q h)
  have rn : ∀ {P : Prop}, (SBool.not (.cmp .eq .W64 (.var 52) (.var 35))).eval (c97m.envAt k g st.data) = true → P := fun h ↦ absurd rfl (isT (nv_not q) h)
  have r0 : ∀ {P : Prop}, (SBool.cmp .eq .W64 (.bin .and .W64 (.var 24) (.var 24)) (.lit 0)).eval (c97m.envAt k g st.data) = true → P := fun h ↦ absurd (qn.symm.trans h) (by decide)
  have mk : ∀ {st1 : MachineState}, Same x (blks (osL v ob (16 * v.nq))) st.data.dmem st1.data.dmem (InLim (c97m.envAt k g st.data) []) → F184 v ob (gOf [] (c97m.envAt k g st.data)) st1.data := fun hs ↦
    { toGh := f.toGh.keep fun _ _ ↦ rfl, blk := f.blk.keep hs (fun _ ho ↦ mem_blks ho) fun _ _ _ _ ↦ noW, g30 := f.g30, g32 := f.g32, g51 := f.g51 }
  have ok0 : ∀ {st1 : MachineState} {cs}, (⟨cs, w97m.S0, .at 184⟩ : Leaf).Holds (c97m.envAt k g st.data) k st1 → Ev (fun st' ↦ ∃ g', HAt x k c184 (blks (osL v ob (16 * v.nq))) (F184 v ob) g' st') st1 := fun hl ↦
    .done _ ⟨_, h.to hv.ok (F184.good hv) hv.F hl e97e fun _ hs ↦ mk hs⟩
  have ok2 : ∀ {st1 : MachineState} {cs}, (⟨cs, w97m.S2, .at 184⟩ : Leaf).Holds (c97m.envAt k g st.data) k st1 → Ev (fun st' ↦ ∃ g', HAt x k c184 (blks (osL v ob (16 * v.nq))) (F184 v ob) g' st') st1 := fun hl ↦
    .done _ ⟨_, h.to hv.ok (F184.good hv) hv.F hl e97f fun _ hs ↦ mk hs⟩
  refine h.at2.walk hp w97m (by exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩)
    ⟨fun st1 hl ↦ rA hl.2.1.1, fun st1 hl ↦ ok0 hl, fun st1 hl ↦ rt hl.2.1.1, fun st1 hl ↦ rn hl.2.1.1, fun st1 hl ↦ r0 hl.2.1.2.1, fun st1 hl ↦ ok2 hl, fun st1 hl ↦ rt hl.2.1.1, fun st1 hl ↦ ?_,
      fun st1 hl ↦ rA hl.2.1.1, fun st1 hl ↦ ok0 hl, fun st1 hl ↦ rt hl.2.1.1, fun st1 hl ↦ rn hl.2.1.1, fun st1 hl ↦ r0 hl.2.1.2.1, fun st1 hl ↦ ok2 hl, fun st1 hl ↦ rt hl.2.1.1, trivial⟩
  rcases f.end_ with e | e
  · exact absurd (((ev0 (E := c97m.envAt k g st.data) (.var 53)).trans (decide_eq_true e)).symm.trans hl.2.1.2.1) (by decide)
  · exact absurd e (of_decide_eq_true ((nv_not (ChunkWalk.ev_eq (.var 53) (.var 54))).symm.trans hl.2.1.1))

/-- **The next query is read**: with one leaf only it is this one, and else the search begins. -/
theorem t97q (hp : Placed code k) (hv : Ok' x v) (ht : t < v.nq) (h : HAt x k c97q (blks (osL v ob (16 * t))) (F97q v ob t) g st) :
    Ev (fun st' ↦ (∃ s g', HAt x k c159 (blks (osL v ob (16 * t))) (F159 v ob t 0 s) g' st') ∨ ∃ g', HAt x k c116 (blks (osL v ob (16 * t))) (F116' v ob t 0 v.ps.length) g' st') st := by
  have f := h.p
  obtain ⟨z1, z2, z3, z4, z5, z6⟩ := f.toFL.sizes hv h.hp
  have hqw := hv.qw
  have q : (SBool.cmp .eq .W64 (.var 52) (.var 35)).eval (c97q.envAt k g st.data) = decide (t = v.nq) :=
    (addr_eq (E := c97q.envAt k g st.data) (a := .var 52) (b := .var 35) (p := v.a.q) (i := 8 * t) (j := 8 * v.nq) f.g52 f.g35 (by omega) (by omega)).trans (decide_eq_decide.mpr (by omega))
  have qA := nv_ja (E := c97q.envAt k g st.data) (nv_lit 48) (gv f.g27) (by decide) (by omega)
  have q1 := nv_eq (E := c97q.envAt k g st.data) (gv f.g24) (nv_lit 1) (by omega) (by decide)
  have qn : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 24) (.var 24)) (.lit 0)).eval (c97q.envAt k g st.data) = false := (ev0 _).trans (decide_eq_false fun e ↦ by
    have := congrArg BitVec.toNat (f.g24.symm.trans e)
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    have h : (0 : BitVec 64).toNat = 0 := rfl
    omega)
  have l4 : (Sym.load 4 0 8).eval (c97q.envAt k g st.data) = BitVec.ofNat 64 (v.q t) := by
    refine (load_reg (A := c97q) (b := g 52) (sz := 8) rfl).trans ?_
    rw [BitVec.add_zero, f.g52, ← hv.qs t ht]
    congr 1
    exact Open.wordOf_congr fun i hi ↦ h.hp.read hv.ok ((hv.q t ht).2.2 i hi)
  have l5 : (Sym.load 5 0 8).eval (c97q.envAt k g st.data) = BitVec.ofNat 64 (v.p 0) := by
    refine (load_reg (A := c97q) (b := g 22) (sz := 8) rfl).trans ?_
    rw [← (f.blk.all v.pos (by simp [osL])).2 0 z2, f.g22]
  have hqt : v.q t < 2 ^ 64 := by rw [← hv.qs t ht]; exact Open.word_lt _ _
  have hp0 : v.p 0 < 2 ^ 64 := by rw [← (f.blk.all v.pos (by simp [osL])).2 0 z2]; exact Open.word_lt _ _
  have ql := nv_eq l5 l4 hp0 hqt
  have rA : ∀ {P : Prop}, _ → P := fun h ↦ absurd (isT qA h) (by omega)
  have rt : ∀ {P : Prop}, (SBool.cmp .eq .W64 (.var 52) (.var 35)).eval (c97q.envAt k g st.data) = true → P := fun h ↦ absurd (isT q h) (by omega)
  have r0 : ∀ {P : Prop}, (SBool.cmp .eq .W64 (.bin .and .W64 (.var 24) (.var 24)) (.lit 0)).eval (c97q.envAt k g st.data) = true → P := fun h ↦ absurd (qn.symm.trans h) (by decide)
  have one : (SBool.cmp .eq .W64 (.var 24) (.lit 1)).eval (c97q.envAt k g st.data) = true → v.p 0 = v.q t := fun h ↦ by
    have h1 := isT q1 h
    obtain ⟨s, hs, e⟩ := hv.find t ht
    obtain rfl : s = 0 := by omega
    exact e
  have rl : ∀ {P : Prop}, (SBool.not (.cmp .eq .W64 (.load 5 0 8) (.load 4 0 8))).eval (c97q.envAt k g st.data) = true → (SBool.cmp .eq .W64 (.var 24) (.lit 1)).eval (c97q.envAt k g st.data) = true → P := fun h h1 ↦
    absurd (one h1) (isT (nv_not ql) h)
  have g52' : (Sym.bin .add .W64 (.lit 8) (.var 52)).eval (c97q.envAt k g st.data) = at8 v.a.q (t + 1) := (gq' f.g52).trans (by rw [show 8 + 8 * t = 8 * (t + 1) by omega])
  have okS : ∀ {st1 : MachineState} {cs}, (⟨cs, w97q.S2, .at 159⟩ : Leaf).Holds (c97q.envAt k g st.data) k st1 → (SBool.cmp .eq .W64 (.var 24) (.lit 1)).eval (c97q.envAt k g st.data) = true →
      Ev (fun st' ↦ (∃ s g', HAt x k c159 (blks (osL v ob (16 * t))) (F159 v ob t 0 s) g' st') ∨ ∃ g', HAt x k c116 (blks (osL v ob (16 * t))) (F116' v ob t 0 v.ps.length) g' st') st1 := fun hl h1 ↦
    .done _ (.inl ⟨0, _, h.to hv.ok (F159.good hv (j := 0)) hv.F hl e97q fun _ hs ↦
      { toFL := f.toFL.still hs (fun j hj ↦ ChunkWalk.gOf_low (N := 50) (by decide) _ hj) rfl
        ht := ht, hs := z2, hp := one h1, g52 := g52', g53 := f.g25.trans (at8_zero _), g54 := f.g34, hj := by decide
        g55 := (gp8 f.g32 (nv_add (gv f.g51) (nv_mul (gv f.g51) 2))).trans (by rw [show 16 * t + 16 * t * 2 = 3 * (16 * t + 0) by omega]) }⟩)
  have okM : ∀ {st1 : MachineState} {cs}, (⟨cs, w97q.S5, .at 116⟩ : Leaf).Holds (c97q.envAt k g st.data) k st1 → (SBool.cmp .eq .W64 (.var 24) (.lit 1)).eval (c97q.envAt k g st.data) = false →
      Ev (fun st' ↦ (∃ s g', HAt x k c159 (blks (osL v ob (16 * t))) (F159 v ob t 0 s) g' st') ∨ ∃ g', HAt x k c116 (blks (osL v ob (16 * t))) (F116' v ob t 0 v.ps.length) g' st') st1 := fun hl h1 ↦ by
    have hn1 := isF q1 h1
    refine .done _ (.inr ⟨_, h.to hv.ok (F116.good hv) hv.F hl e97s fun _ hs ↦ ?_⟩)
    exact { toFL := f.toFL.still hs (fun j hj ↦ ChunkWalk.gOf_low (N := 50) (by decide) _ hj) rfl
            ht := ht, g52 := f.g52, g56 := l4, g58 := rfl, hb := by omega, win := win0, hz := by omega, g57 := f.g24
            g55 := (gp8 f.g22 (nv_add (nv_shrv (gv f.g24) (nv_lit 1) (by omega) (by decide)) (nv_lit 0))).trans (by rw [Nat.shiftRight_eq_div_pow, Nat.pow_one, Nat.add_comm]) }
  refine h.at2.walk hp w97q (by exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩)
    ⟨fun st1 hl ↦ rA hl.2.1.1, fun st1 hl ↦ rt hl.2.1.1, fun st1 hl ↦ rl hl.2.1.1 hl.2.1.2.2.2.1, fun st1 hl ↦ okS hl hl.2.1.2.2.2.1, fun st1 hl ↦ r0 hl.2.1.2.1, fun st1 hl ↦ r0 hl.2.1.2.1, fun st1 hl ↦ rt hl.2.1.1, fun st1 hl ↦ okM hl hl.2.1.2.2.1,
      fun st1 hl ↦ ?_, fun st1 hl ↦ rA hl.2.1.1, fun st1 hl ↦ rt hl.2.1.1, fun st1 hl ↦ rl hl.2.1.1 hl.2.1.2.2.2.1, fun st1 hl ↦ okS hl hl.2.1.2.2.2.1, fun st1 hl ↦ r0 hl.2.1.2.1, fun st1 hl ↦ r0 hl.2.1.2.1, fun st1 hl ↦ rt hl.2.1.1,
      fun st1 hl ↦ okM hl hl.2.1.2.2.1, trivial⟩
  rcases f.end_ with e | e
  · exact absurd (((ev0 (E := c97q.envAt k g st.data) (.var 53)).trans (decide_eq_true e)).symm.trans hl.2.1.2.1) (by decide)
  · exact absurd e (of_decide_eq_true ((nv_not (ChunkWalk.ev_eq (.var 53) (.var 54))).symm.trans hl.2.1.1))

/-- **A step of the search.** -/
theorem t116 (hp : Placed code k) (hv : Ok' x v) (h : HAt x k c116 (blks (osL v ob (16 * t))) (F116' v ob t b z) g st) :
    Ev (fun st' ↦ (∃ b' z' g', z' < z ∧ HAt x k c116 (blks (osL v ob (16 * t))) (F116' v ob t b' z') g' st') ∨ ∃ b' g', HAt x k c125 (blks (osL v ob (16 * t))) (F125 v ob t b') g' st') st := by
  have f := h.p
  obtain ⟨z1, z2, z3, z4, z5, z6⟩ := f.toFL.sizes hv h.hp
  have hz := f.hz
  have hb := f.hb
  have hm : b + z / 2 < v.ps.length := by omega
  have l4 : (Sym.load 4 0 8).eval (c116.envAt k g st.data) = BitVec.ofNat 64 (v.p (b + z / 2)) := by
    refine (load_reg (A := c116) (b := g 55) (sz := 8) rfl).trans ?_
    rw [BitVec.add_zero, ← (f.blk.all v.pos (by simp [osL])).2 _ hm, f.g55]
  have hqt : v.q t < 2 ^ 64 := by rw [← hv.qs t f.ht]; exact Open.word_lt _ _
  have hpm : v.p (b + z / 2) < 2 ^ 64 := by rw [← (f.blk.all v.pos (by simp [osL])).2 _ hm]; exact Open.word_lt _ _
  have hh : (hfS (.var 57)).eval (c116.envAt k g st.data) = BitVec.ofNat 64 (z / 2) := (nv_shrv (gv f.g57) (nv_lit 1) (by omega) (by decide)).trans (by rw [Nat.shiftRight_eq_div_pow, Nat.pow_one])
  have hl' : lfS.eval (c116.envAt k g st.data) = BitVec.ofNat 64 (z - z / 2) := nv_sub (gv f.g57) hh (by omega)
  have hbs : bsS.eval (c116.envAt k g st.data) = BitVec.ofNat 64 (if v.q t < v.p (b + z / 2) then b else b + z / 2) :=
    nv_ite (nv_ja l4 (gv f.g56) hpm hqt) (gv f.g58) ((nv_add hh (gv f.g58)).trans (by rw [Nat.add_comm]))
  obtain ⟨n1, n2⟩ := ProverAsm.Whir.Rec.OpenFirst.search_any (X := v.p) (x := v.q t) hv.mono hz hb f.win
  have q := nv_ja hl' (nv_lit 1) (by omega) (by decide)
  refine h.at2.walk hp w116 ⟨trivial, trivial, trivial⟩ ⟨fun st1 hl ↦ .done _ (.inl ?_), fun st1 hl ↦ .done _ (.inr ?_), trivial⟩
  · have h1 := isT q hl.2.1.1
    refine ⟨if v.q t < v.p (b + z / 2) then b else b + z / 2, z - z / 2, _, by omega, h.to hv.ok (F116.good hv) hv.F hl e116 fun _ hs ↦ ?_⟩
    exact { toFL := f.toFL.still hs (fun j hj ↦ ChunkWalk.gOf_low (N := 50) (by decide) _ hj) rfl
            ht := f.ht, g52 := f.g52, g56 := f.g56, g58 := hbs, hb := n1, win := n2, hz := by omega, g57 := hl'
            g55 := (gp8 f.g22 (nv_add (nv_shrv hl' (nv_lit 1) (by omega) (by decide)) hbs)).trans (by rw [Nat.shiftRight_eq_div_pow, Nat.pow_one, Nat.add_comm]) }
  · have h1 := isF q hl.2.1.1
    have e1 : z - z / 2 = 1 := by omega
    rw [e1] at n1 n2
    refine ⟨if v.q t < v.p (b + z / 2) then b else b + z / 2, _, h.to hv.ok (F125.good hv) hv.F hl e116e fun _ hs ↦ ?_⟩
    exact { toFL := f.toFL.still hs (fun j hj ↦ ChunkWalk.gOf_low (N := 50) (by decide) _ hj) rfl
            ht := f.ht, g52 := f.g52, g56 := f.g56, g58 := hbs, hb := n1, win := n2, g55 := gp8 f.g22 hbs }

/-- **The leaf is found.** -/
theorem t125 (hp : Placed code k) (hv : Ok' x v) (h : HAt x k c125 (blks (osL v ob (16 * t))) (F125 v ob t b) g st) :
    Ev (fun st' ↦ ∃ g', HAt x k c159 (blks (osL v ob (16 * t))) (F159 v ob t 0 b) g' st') st := by
  have f := h.p
  obtain ⟨z1, z2, z3, z4, z5, z6⟩ := f.toFL.sizes hv h.hp
  have hb : b < v.ps.length := by have := f.hb; omega
  have he : v.p b = v.q t := by
    obtain ⟨s, hs, e⟩ := hv.find t f.ht
    have := f.win s hs e
    obtain rfl : s = b := by omega
    exact e
  have l4 : (Sym.load 4 0 8).eval (c125.envAt k g st.data) = BitVec.ofNat 64 (v.q t) := by
    refine (load_reg (A := c125) (b := g 55) (sz := 8) rfl).trans ?_
    rw [BitVec.add_zero, ← he, ← (f.blk.all v.pos (by simp [osL])).2 _ hb, f.g55]
  have hqt : v.q t < 2 ^ 64 := by rw [← hv.qs t f.ht]; exact Open.word_lt _ _
  have ql := nv_eq l4 (gv f.g56) hqt hqt
  have h48 : (Sym.bin .mul .W64 (.var 58) (.lit 48)).eval (c125.envAt k g st.data) = BitVec.ofNat 64 (b * 48) := nv_mul (gv f.g58) 48
  have qc := nv_lt (gv (E := c125.envAt k g st.data) f.g27) h48 (by omega) (by omega)
  have qA := nv_ja (nv_lit 48) (nv_sub (gv (E := c125.envAt k g st.data) f.g27) h48 (by omega)) (by decide) (by omega)
  have hrw : rwS.eval (c125.envAt k g st.data) = at8 v.rb (48 * b) := (gp8 f.g25 h48).trans (by rw [Nat.mul_comm b])
  refine h.at2.walk hp w125 (by exact ⟨trivial, trivial, trivial, trivial, trivial⟩) ⟨fun st1 hl ↦ absurd rfl (isT (nv_not ql) hl.2.1.1), fun st1 hl ↦ absurd (isT qc hl.2.1.1) (by omega),
    fun st1 hl ↦ absurd (isT qA hl.2.1.1) (by omega), fun st1 hl ↦ .done _ ⟨_, h.to hv.ok (F159.good hv (j := 0)) hv.F hl e125 fun _ hs ↦ ?_⟩, trivial⟩
  exact { toFL := f.toFL.still hs (fun j hj ↦ ChunkWalk.gOf_low (N := 50) (by decide) _ hj) rfl
          ht := f.ht, hs := hb, hp := he, g52 := (gq' f.g52).trans (by rw [show 8 + 8 * t = 8 * (t + 1) by omega]), g53 := hrw, hj := by decide
          g54 := (pv_add hrw (gv f.g33)).trans (by rw [show 8 * (48 * b) + 384 = 8 * (48 * b + 48) by omega])
          g55 := (gp8 f.g32 (nv_add (gv f.g51) (nv_mul (gv f.g51) 2))).trans (by rw [show 16 * t + 16 * t * 2 = 3 * (16 * t + 0) by omega]) }

omit [Host] in
/-- A word of an opened leaf's row is the query's. -/
theorem word_eq [Kraken.Labels] (h : v.p s = v.q t) {m : Nat} (hm : m < 48) : v.rowW (48 * s + m) = v.outW (48 * t + m) := by
  unfold Vw.rowW Vw.outW
  rw [show (48 * s + m) / 48 = s by omega, show (48 * t + m) / 48 = t by omega, show (48 * s + m) % 48 = m by omega, show (48 * t + m) % 48 = m by omega, h]

/-- **A scalar is copied**: one of the row is next, or a query, or there is none. -/
theorem t159 (hp : Placed code k) (hv : Ok' x v) (h : HAt x k c159 (blks (osL v ob (16 * t + j))) (F159 v ob t j s) g st) :
    Ev (fun st' ↦ (j + 1 < 16 ∧ ∃ g', HAt x k c97m (blks (osL v ob (16 * t + (j + 1)))) (F97m v ob t (j + 1) s) g' st') ∨
      (t + 1 < v.nq ∧ ∃ g', HAt x k c97q (blks (osL v ob (16 * (t + 1)))) (F97q v ob (t + 1)) g' st') ∨ (t + 1 = v.nq ∧ ∃ g', HAt x k c97m (blks (osL v ob (16 * (t + 1)))) (F97q v ob (t + 1)) g' st')) st := by
  have f := h.p
  obtain ⟨z1, z2, z3, z4, z5, z6⟩ := f.toFL.sizes hv h.hp
  have ht := f.ht
  have hj := f.hj
  have hs := f.hs
  have mr : v.rows ∈ osL v ob (16 * t + j) := by simp [osL]
  have mo : v.out ob (16 * t + j) ∈ osL v ob (16 * t + j) := by simp [osL]
  have q := nv_eq (E := c159.envAt k g st.data) (gv f.g51) (gv f.g30) (by omega) (by omega)
  have hb : ((c159.envAt k g st.data).regions)[5]? = some (g 55, 24) := rfl
  have hpt : Part (v.out ob (16 * t + j)).b (g 55) 24 := ⟨8 * (3 * (16 * t + j)), f.g55, by show _ ≤ 384 * v.nq; omega, by decide⟩
  have ld : ∀ {c : Nat}, c < 3 → (Sym.load 4 (8 * c) 8).eval (c159.envAt k g st.data) = BitVec.ofNat 64 (v.outW (3 * (16 * t + j) + c)) := fun {c} hc ↦ by
    refine (load_reg (A := c159) (b := g 53) (sz := 24) rfl).trans ?_
    rw [f.g53, shift_add, show 8 * (48 * s + 3 * j) + 8 * c = 8 * (48 * s + (3 * j + c)) by omega, show 3 * (16 * t + j) + c = 48 * t + (3 * j + c) by omega, ← word_eq f.hp (by omega)]
    exact congrArg _ ((f.blk.all _ mr).2 _ (by omega))
  have outlt : ∀ {c : Nat}, c < 3 → v.outW (3 * (16 * t + j) + c) < 2 ^ 64 := fun {c} _ ↦ by unfold Vw.outW; exact BitVec.isLt _
  have blkN : ∀ {st1 : MachineState}, Match (c159.envAt k g st.data) w159.S0 st1.data → Same x (blks (osL v ob (16 * t + j))) st.data.dmem st1.data.dmem (InLim (c159.envAt k g st.data) [(5, 0, 24)]) →
      Blk (osL v ob (16 * t + j + 1)) st1.data.dmem := fun {st1} hm hsm ↦ by
    refine f.blk.head hsm rfl (fun y hy ↦ offW h.hp (mem_blks (List.mem_cons_of_mem _ hy)) (mem_blks mo) (f.blk.ne hy) hb hpt (Nat.le_refl _)) ⟨by show 8 * (3 * (16 * t + j + 1)) ≤ 384 * v.nq; omega, ?_⟩
    have hg : ∀ c < 3, wordOf st1.data.dmem (ob + BitVec.ofNat 64 (8 * (3 * (16 * t + j) + c))) 8 = v.outW (3 * (16 * t + j) + c) := fun c hc ↦ by
      have hw : WordAt st1.data.dmem (g 55 + BitVec.ofNat 64 (8 * c)) 8 ((Sym.load 4 (8 * c) 8).eval (c159.envAt k g st.data)).toNat := by
        have : c = 0 ∨ c = 1 ∨ c = 2 := by omega
        rcases this with rfl | rfl | rfl
        · exact HAt.wroteW hm hb (by decide) fun i hi ↦ (m159 i hi).1
        · exact HAt.wroteW hm hb (by decide) fun i hi ↦ (m159 i hi).2.1
        · exact HAt.wroteW hm hb (by decide) fun i hi ↦ (m159 i hi).2.2
      have := hw.2
      rw [ld hc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (outlt hc), f.g55, shift_add] at this
      rwa [Nat.mul_add 8 (3 * (16 * t + j)) c]
    exact Has.upd (d := st.data) (d' := st1.data) (b := ob) (n := 3 * (16 * t + j + 1)) (F' := v.outW) (w := 3 * (16 * t + j)) (k := 3) (W := InLim (c159.envAt k g st.data) [(5, 0, 24)])
      (by unfold NoWrap; omega) (by omega) (fun i hi hn ↦ hsm _ (.inr (.inr ⟨_, mem_blks mo, inRange_lt (a := ob) (by show i < 384 * v.nq; omega)⟩)) hn)
      (fun q hq ↦ by
        obtain ⟨i, -, h2, rfl⟩ := inLim_win hq hb (by unfold NoWrap; rw [f.g55, toNat_add_ofNat _ _ (by omega)]; omega) (Nat.le_refl _)
        exact ⟨i, by omega, by rw [f.g55, shift_add]⟩)
      (fun i hi hn ↦ (f.blk.all _ mo).2 i (by omega)) hg
  have g51' : (Sym.bin .add .W64 (.var 51) (.lit 1)).eval (c159.envAt k g st.data) = BitVec.ofNat 64 (16 * t + j + 1) := nv_add (gv f.g51) (nv_lit 1)
  have g53' : (Sym.bin .add .W64 (.lit 24) (.var 53)).eval (c159.envAt k g st.data) = at8 v.rb (48 * s + 3 * (j + 1)) := (gq' f.g53).trans (by rw [show 24 + 8 * (48 * s + 3 * j) = 8 * (48 * s + 3 * (j + 1)) by omega])
  have hlo : ∀ i < 50, gOf s159 (c159.envAt k g st.data) i = g i := fun i hi ↦ ChunkWalk.gOf_low (N := 50) (by decide) _ hi
  have fl : ∀ {st1 : MachineState}, Blk (osL v ob (16 * t + j + 1)) st1.data.dmem → FL v ob (16 * t + j + 1) (gOf s159 (c159.envAt k g st.data)) st1.data := fun hb ↦
    ⟨f.toGh.keep fun i hi ↦ hlo i (by omega), hb, f.g30, f.g32, f.g33, f.g34, f.g35, g51'⟩
  refine h.at2.walk hp w159 ⟨trivial, trivial, trivial⟩ ⟨fun st1 hl ↦ .done _ ?_, fun st1 hl ↦ absurd (Decidable.not_not.mp (isF (nv_not q) hl.2.1.1)) (by omega), trivial⟩
  by_cases h1 : j + 1 < 16
  · exact .inl ⟨h1, _, h.to hv.ok (F97m.good hv (i := 16 * t + j)) hv.F hl e159m fun _ hs' ↦ { toFL := fl (blkN hl.1 hs'), ht := ht, hs := hs, hp := f.hp, g52 := f.g52, g53 := g53', g54 := f.g54 }⟩
  · have e1 : 16 * t + j + 1 = 16 * (t + 1) := by omega
    have fq : ∀ {st1 : MachineState}, Blk (osL v ob (16 * t + j + 1)) st1.data.dmem → F97q v ob (t + 1) (gOf s159 (c159.envAt k g st.data)) st1.data := fun hb ↦
      { toFL := e1 ▸ fl hb, g52 := f.g52, end_ := .inr (g53'.trans (by rw [show 48 * s + 3 * (j + 1) = 48 * s + 48 by omega]; exact f.g54.symm)) }
    by_cases h2 : t + 1 < v.nq
    · exact .inr (.inl ⟨h2, _, h.to hv.ok (F97q.good hv h2) hv.F hl e159q fun _ hs' ↦ fq (blkN hl.1 hs')⟩)
    · exact .inr (.inr ⟨by omega, _, h.to hv.ok (F97e.good hv (i := 16 * t + j)) hv.F hl e159m fun _ hs' ↦ fq (blkN hl.1 hs')⟩)

/-- **The result's buffer is asked for.** -/
theorem t27 (hp : Placed code k) (hv : Ok' x v) {Sr : Nat} (hmal : MallocSpec x.rt Sr) (hSr : Sr + 656 ≤ x.S) (h : HAt x k c27 (blks [v.pos, v.rows]) (F27 v) g st) :
    Ev (fun st' ↦ ∃ new g', HAt x k c48 new (F48 v new) g' st') st := by
  have f := h.p
  have h1 := hv.sizes
  have h0 := hv.nq0
  have e1 : (Sym.bin .mul .W64 (.lit 16) (.var 2)).eval (c27.envAt k g st.data) = BitVec.ofNat 64 (16 * v.nq) := nv_mul' 16 (gv f.g2)
  have e2 : szS.eval (c27.envAt k g st.data) = BitVec.ofNat 64 (384 * v.nq) := (nv_add (nv_mul e1 8) (nv_mul (nv_mul e1 8) 2)).trans (num_eq (by omega))
  have e0 := (ev0 (E := c27.envAt k g st.data) szS).trans (decide_eq_false fun e ↦ by
    have := congrArg BitVec.toNat (e2.symm.trans e)
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    have h : (0 : BitVec 64).toNat = 0 := rfl
    omega)
  have q := nv_lt e1 (nv_lit 384307168202282325) (by omega) (by decide)
  refine h.at2.walk hp w27 (by exact ⟨trivial, rfl, trivial, trivial⟩) ⟨fun st1 hl ↦ absurd (e0.symm.trans hl.2.1.1) (by decide), fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, trivial⟩
  · have hrdi : (reg st1.data .rdi).toNat = 384 * v.nq := by
      rw [show reg st1.data .rdi = _ from hl.1.regs .rdi _ r27.2, e2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    refine (h.malloc hv.ok hl.1 hl.2.2 (Stp := fun _ ↦ False) hmal (by rw [hv.F]; exact hSr) r27.1 hrdi (by omega) rfl (σ := s27) (res := [(.rax, 32)]) (lim := []) (P' := F48 v) (hv.F.symm ▸ e27) fun d2 new' hg hp2 hs ↦ ?_).mono
      fun st2 h2 ↦ ⟨_, _, (h2.resolve_right id).choose_spec⟩
    have hF : F48 v new' (gC s27 [(.rax, 32)] [] (c27.envAt k g st.data) d2) d2 :=
      { toGh := f.toGh.keep fun j hj ↦ by
          have hn : (30 : Nat) ≠ j ∧ (50 : Nat) ≠ j ∧ (32 : Nat) ≠ j := by omega
          rw [gC_gok s27 [(.rax, 32)] [] _ d2 j (by simp [exOf, hn.2.2.symm])]
          exact ChunkWalk.gOf_low (N := 30) (by decide) _ hj
        blk := f.blk.keep hs (fun _ ho ↦ mem_blks ho) fun _ _ _ _ ↦ noW, g30 := e1, got := hg }
    obtain ⟨r1, r2⟩ := F48.good (k := k) hv _ _ hF hp2
    exact ⟨r1, r2, hF⟩
  · have : (SBool.cmp .ult .W64 (.bin .mul .W64 (.lit 16) (.var 2)) (.lit 384307168202282325)).eval (c27.envAt k g st.data) = false := (Bool.or_eq_false_iff.mp hl.2.1.1).1
    exact absurd (isF q this) (by omega)

/-- **`malloc`'s answer**: it was refused, or the loop begins. The buffer is aligned to 8 bytes. -/
theorem t48 (hp : Placed code k) (hv : Ok' x v) {new : List (BitVec 64 × Nat)} (h : HAt x k c48 new (F48 v new) g st) :
    Ev (fun st' ↦ (∃ ob g', ob.toNat % 8 = 0 ∧ HAt x k c97q (blks (osL v ob (16 * 0))) (F97q v ob 0) g' st') ∨ Runtime.AllocAbort st') st := by
  have f := h.p
  refine h.at2.walk hp w48 (by exact ⟨rfl, trivial, trivial⟩) ⟨fun st1 hl ↦ .done _ (.inr (.of_raw hl.2.2.1 ?_)), fun st1 hl ↦ .done _ (.inl ?_), trivial⟩
  · rw [show reg st1.data .rdi = _ from hl.1.regs .rdi _ r48]
    show BitVec.ofNat 64 8 ≠ 0
    decide
  · have hne : ¬ g 32 = 0 := isF (ev0 (.var 32)) hl.2.1.1
    obtain ⟨-, hal, rfl, hn⟩ := f.got.resolve_left fun h ↦ hne h.1
    have hk : Hp x (blks (osL v (g 32) (16 * 0))) st1.data → Same x (blks (osL v (g 32) (16 * 0))) st.data.dmem st1.data.dmem (InLim (c48.envAt k g st.data) []) → F97q v (g 32) 0 (gOf s48 (c48.envAt k g st.data)) st1.data := fun _ hs ↦
      { toGh := f.toGh.keep fun j hj ↦ ChunkWalk.gOf_low (N := 30) (by decide) _ hj
        blk := by
          have hb := f.blk.keep hs (fun _ ho ↦ List.mem_cons_of_mem _ (mem_blks ho)) fun _ _ _ _ ↦ noW
          refine ⟨List.nodup_cons.mpr ⟨fun hm ↦ hn _ hm rfl, hb.nd⟩, fun o ho ↦ ?_⟩
          rcases List.mem_cons.mp ho with rfl | ho
          · exact ⟨Nat.zero_le _, fun j hj ↦ absurd hj (Nat.not_lt_zero j)⟩
          · exact hb.all o ho
        g30 := f.g30, g32 := rfl, g33 := rfl, g34 := congrArg (· + BitVec.ofNat 64 384) f.g25, g35 := (gp8 f.g3 (gv f.g2)), g51 := rfl
        g52 := f.g3.trans (at8_zero _), end_ := .inl rfl }
    exact ⟨g 32, _, hal 3 (by decide) (by have := hv.nq0; show 8 ≤ 384 * v.nq; omega), h.to hv.ok (F97q.good hv hv.nq0) hv.F hl e48 hk⟩

/-- Before query `t`, or after the last one. -/
def AtQ (x : Fx) (v : Vw) (ob : BitVec 64) (k t : Nat) (st : MachineState) : Prop :=
  (t < v.nq ∧ ∃ g, HAt x k c97q (blks (osL v ob (16 * t))) (F97q v ob t) g st) ∨ (t = v.nq ∧ ∃ g, HAt x k c97m (blks (osL v ob (16 * t))) (F97q v ob t) g st)

/-- **The rest of a row.** -/
theorem row (hp : Placed code k) (hv : Ok' x v) : ∀ (n j : Nat) (g : Nat → BitVec 64) (st : MachineState), 16 - j ≤ n → HAt x k c159 (blks (osL v ob (16 * t + j))) (F159 v ob t j s) g st → Ev (AtQ x v ob k (t + 1)) st
  | 0, j, g, st, hn, h => by have := h.p.hj; omega
  | n + 1, j, g, st, hn, h => (t159 hp hv h).bind fun st1 h1 ↦ by
    rcases h1 with ⟨hj, g1, h1⟩ | h1 | h1
    · exact (t97m hp hv hj h1).bind fun st2 ⟨g2, h2⟩ ↦ row hp hv n (j + 1) g2 st2 (by omega) h2
    · exact .done _ (.inl h1)
    · exact .done _ (.inr h1)

/-- **The search of a query's leaf.** -/
theorem search (hp : Placed code k) (hv : Ok' x v) : ∀ (n b z : Nat) (g : Nat → BitVec 64) (st : MachineState), z ≤ n → HAt x k c116 (blks (osL v ob (16 * t))) (F116' v ob t b z) g st →
    Ev (fun st' ↦ ∃ b g', HAt x k c125 (blks (osL v ob (16 * t))) (F125 v ob t b) g' st') st
  | 0, b, z, g, st, hn, h => by have := h.p.hz; omega
  | n + 1, b, z, g, st, hn, h => (t116 hp hv h).bind fun st1 h1 ↦ by
    rcases h1 with ⟨b', z', g1, hz, h1⟩ | h1
    · exact search hp hv n b' z' g1 st1 (by omega) h1
    · exact .done _ h1

/-- **The opened rows**: each query's row goes to the result. -/
theorem rows_loop (hp : Placed code k) (hv : Ok' x v) : ∀ (n t : Nat) (st : MachineState), v.nq - t ≤ n → AtQ x v ob k t st → Ev (fun st' ↦ ∃ g', HAt x k c184 (blks (osL v ob (16 * v.nq))) (F184 v ob) g' st') st := by
  intro n
  induction n with
  | zero =>
    intro t st hn h
    rcases h with ⟨ht, -⟩ | ⟨rfl, g, h⟩
    · omega
    · exact t97e hp hv h
  | succ n ih =>
    intro t st hn h
    rcases h with ⟨ht, g, h⟩ | ⟨rfl, g, h⟩
    · refine (t97q hp hv ht h).bind fun st1 h1 ↦ ?_
      have go : ∀ {s g1 st1}, HAt x k c159 (blks (osL v ob (16 * t))) (F159 v ob t 0 s) g1 st1 → Ev (fun st' ↦ ∃ g', HAt x k c184 (blks (osL v ob (16 * v.nq))) (F184 v ob) g' st') st1 := fun {s g1 st1} h1 ↦
        (row hp hv 16 0 g1 st1 (Nat.le_refl _) h1).bind fun st2 h2 ↦ ih (t + 1) st2 (by omega) h2
      rcases h1 with ⟨s, g1, h1⟩ | ⟨g1, h1⟩
      · exact go h1
      · exact (search hp hv _ 0 _ g1 st1 (Nat.le_refl _) h1).bind fun st2 ⟨b, g2, h2⟩ ↦ (t125 hp hv h2).bind fun st3 ⟨g3, h3⟩ ↦ go h3
    · exact t97e hp hv h

/-- **The opened rows, from the start on**, or a refused allocation. -/
theorem rows_done (hp : Placed code k) (hv : Ok' x v) {Sr : Nat} (hmal : MallocSpec x.rt Sr) (hSr : Sr + 656 ≤ x.S) (h : HAt x k c27 (blks [v.pos, v.rows]) (F27 v) g st) :
    Ev (fun st' ↦ (∃ ob, ob.toNat % 8 = 0 ∧ ∃ g', HAt x k c184 (blks (osL v ob (16 * v.nq))) (F184 v ob) g' st') ∨ Runtime.AllocAbort st') st :=
  (t27 hp hv hmal hSr h).bind fun _ ⟨_, _, h1⟩ ↦ (t48 hp hv h1).bind fun st2 h2 ↦ by
    rcases h2 with ⟨ob, g2, ha, h2⟩ | h2
    · exact (rows_loop hp hv _ 0 st2 (Nat.le_refl _) (.inl ⟨hv.nq0, g2, h2⟩)).mono fun _ h ↦ .inl ⟨ob, ha, h⟩
    · exact .done _ (.inr h2)

end

end

#guard_axioms rows_done

end ProverX64V3Clmul.Whir.LigeroOpen
