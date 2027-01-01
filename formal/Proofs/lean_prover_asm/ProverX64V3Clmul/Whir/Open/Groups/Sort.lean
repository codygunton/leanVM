module

public import ProverX64V3Clmul.Whir.Open.Groups.Copy
import all ProverX64V3Clmul.Whir.Open.Groups.Checks
import ProverAsm.Heavy

/-!
# `CutTree::groups`: the inlined sort

Twenty numbers or fewer are sorted by insertion, two numbers a turn of the loop at `c210`. `s210` takes the pair, `s224` and `s229` (`s246` and `s251`) move the first (the second) number down, and
`s237` and `s203` put it in its place.
-/

namespace ProverX64V3Clmul.Whir.Open.Groups

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.Open.HeapWalk
open ProverAsm.Runtime hiding setAt byteOf
open ProverAsm.Commit.X64.Rows (setAt Kept)
open ProverX64V3Clmul.Commit.CutTreeGroups (code)
open ProverX64V3Clmul.KeccakGkr.RowsSums

set_option Elab.async false

public section

section
variable [Host] {x : Fx} {v : Cx} {k : Nat} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState} {S : SState} {F : Nat → Nat} {s h u : Nat}

/-- The state at cut `c` with the block. -/
abbrev AtC (x : Fx) (k : Nat) (v : Cx) (c : Cut2) (F : (Nat → BitVec 64) → MachineData → Prop) (st : MachineState) : Prop := ∃ g, HAt x k c v.new F g st

omit [Host] in
theorem p_lt [Kraken.Labels] {d : MachineData} (hp : Hp x v.new d) {i : Nat} (hi : i ≤ v.n) : v.p.toNat + 8 * i < 2 ^ 64 := by
  have := (hp.size (c := (v.p, 8 * v.n)) (List.mem_singleton_self _)).2.2.2
  simp only at this; omega

/-- **The block after one number is written** at a region of 8 bytes. -/
theorem put1 (h : HAt x k A v.new P g st) (hm : Match (A.envAt k g st.data) S st'.data) {r i : Nat} {b : BitVec 64} (hb : (A.regions g)[r]? = some (b, 8)) (hi : b = at8 v.p i) (hin : i < v.n)
    (hs : Same x v.new st.data.dmem st'.data.dmem (InLim (A.envAt k g st.data) [(r, 0, 8)])) {y : Sym} (hf : ∀ t < 8, findWrite r (0 + t) S.mem = some (y, t)) {z : Nat}
    (hy : y.eval (A.envAt k g st.data) = BitVec.ofNat 64 z) (hz : z < 2 ^ 64) (hF : Has v.n F v.p st.data) : Has v.n (setAt F i z) v.p st'.data := by
  refine after (env := A.envAt k g st.data) h.hp (r := r) (lo := 0) (hi := 8) (sz := 8) (j := i) (w := i) (m := 1) hb hi hs (by omega) (by omega) (Nat.le_refl _) (by omega) (by omega) (by decide)
    (by omega) (fun j hj hn ↦ by rw [setAt_ne _ _ (by omega)]; exact hF j hj) fun j hj ↦ ?_
  obtain rfl : j = 0 := by omega
  rw [Nat.add_zero, setAt_self]
  exact wrote1 (v := v) (j := i) hm hb hi (by omega) (by decide) hf hy hz

/-- **The sort's loop**: a pair in order stays; else its first or its second number is taken out. -/
theorem s210 (hp : Placed code k) (hv : Ok' x v) (h : HAt x k c210 v.new (F210 v s F) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtC x k v c224 (FIns v 0 s s (F s) F) st' ∨ AtC x k v c246 (FIns v 1 s (s + 1) (F (s + 1)) F) st' ∨
      AtC x k v c210 (F210 v (s + 2) F) st' ∨ (s + 2 = v.n ∧ Srt v.T v.n F) ∧ AtC x k v c139 (F139 v 1 F) st') st := by
  have f := h.p
  have h1 := f.lt; have h2 := f.s0; have h3 := f.even
  have hpn := fun i hi ↦ p_lt (i := i) h.hp hi
  have m0 := read1 (A := c210) (k := k) (g := g) (st := st) (r := 2) (o := 0) rfl f.g25 (by omega : 8 * (s - 1) + 0 = 8 * (s - 1)) f.has (by omega)
  have m8 := read1 (A := c210) (k := k) (g := g) (st := st) (r := 2) (o := 8) rfl f.g25 (by omega : 8 * (s - 1) + 8 = 8 * s) f.has (by omega)
  have m16 := read1 (A := c210) (k := k) (g := g) (st := st) (r := 2) (o := 16) rfl f.g25 (by omega : 8 * (s - 1) + 16 = 8 * (s + 1)) f.has (by omega)
  have l0 := has_lt f.has (show s - 1 < v.n by omega)
  have l8 := has_lt f.has (show s < v.n by omega)
  have l16 := has_lt f.has (show s + 1 < v.n by omega)
  have q1 := nv_lt m8 m0 l8 l0
  have q2 := nv_not (nv_lt m16 m8 l16 l8)
  have e21 : (Sym.bin .add .W64 (.lit 16) (.var 21)).eval (c210.envAt k g st.data) = at8 v.p (s + 2) := by
    rw [at8, show 8 * (s + 2) = 16 + 8 * s by omega]; exact gq' f.g21
  have e22 : (Sym.bin .add .W64 (.lit 16) (.var 22)).eval (c210.envAt k g st.data) = at8 v.p (s + 2 + 1) := by
    rw [at8, show 8 * (s + 2 + 1) = 16 + 8 * (s + 1) by omega]; exact gq' f.g22
  have q3 := addr_eq (b := .var 24) e21 (show (Sym.var 24).eval (c210.envAt k g st.data) = _ from f.g24) (hpn _ h1) (hpn _ (Nat.le_refl _))
  refine h.at2.walk hp w210 ⟨trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st' hl ↦ .done _ ?_, fun st' hl ↦ .done _ ?_, fun st' hl ↦ .done _ ?_, fun st' hl ↦ .done _ ?_, trivial⟩
  · have e := isT q1 hl.2.1.1
    exact .inl ⟨_, h.to hv.ok (FIns.good hv _ _ _ _ _ _ (by decide)) hv.F hl c210a fun hp hs ↦
      { g2 := f.g2, g3 := f.g3, g5 := f.g5, g18 := f.g18, g19 := f.g19, s0 := h2, lt := h1, even := h3, g21 := f.g21, g22 := f.g22, g24 := f.g24, g28 := m8, hole := f.srt.take,
        has := after0 hs (Nat.le_refl _) f.has, u64 := l8, h0 := h2, g25 := f.g21, g26 := f.g21, g27 := m0, gt := e }⟩
  · have e := isF q1 hl.2.1.2.2.1
    have e2 := isT q2 hl.2.1.2.1
    have e3 : 8 * (s + 2) = 8 * v.n := isT q3 hl.2.1.1
    have hS : Srt v.T v.n F := by
      have := (f.srt.stay h2 (by omega)).stay (by omega) (by show F s ≤ F (s + 1); omega)
      rwa [show s + 1 + 1 = v.n by omega] at this
    exact .inr (.inr (.inr ⟨⟨by omega, hS⟩, _, h.to hv.ok (F139.good hv _ _) hv.F hl c210b fun hp hs ↦
      { g2 := f.g2, g3 := f.g3, g5 := f.g5, g18 := f.g18, g19 := f.g19, srt := hS, kept := .one (by omega), has := after0 hs (Nat.le_refl _) f.has, lt := by omega, g21 := rfl,
        g25 := f.g19.trans (at8_zero _) }⟩))
  · have e := isF q1 hl.2.1.2.2.1
    have e2 := isT q2 hl.2.1.2.1
    have e3 : ¬ 8 * (s + 2) = 8 * v.n := isF q3 hl.2.1.1
    exact .inr (.inr (.inl ⟨_, h.to hv.ok (F210.good hv _ _) hv.F hl c210c fun hp hs ↦
      { g2 := f.g2, g3 := f.g3, g5 := f.g5, g18 := f.g18, g19 := f.g19, s0 := by omega, lt := by omega, even := by omega, g21 := e21, g22 := e22, g24 := f.g24,
        g25 := by have := gq (E := c210.envAt k g st.data) (n := 8) f.g21; rwa [show 8 * s + 8 = 8 * (s + 2 - 1) by omega] at this,
        srt := (f.srt.stay h2 (by omega)).stay (by omega) (by show F s ≤ F (s + 1); omega), has := after0 hs (Nat.le_refl _) f.has }⟩))
  · have e := isF q1 hl.2.1.2.1
    have e2 := not_not.mp (isF q2 hl.2.1.1)
    exact .inr (.inl ⟨_, h.to hv.ok (FIns.good hv _ _ _ _ _ _ (by decide)) hv.F hl c210d fun hp hs ↦
      { g2 := f.g2, g3 := f.g3, g5 := f.g5, g18 := f.g18, g19 := f.g19, s0 := h2, lt := h1, even := h3, g21 := f.g21, g22 := f.g22, g24 := f.g24, g28 := m16,
        hole := (f.srt.stay h2 (by omega)).take, has := after0 hs (Nat.le_refl _) f.has, u64 := l16, h0 := by omega, g25 := f.g22, g26 := f.g22, g27 := m8, gt := e2 }⟩)

/-- What a move of the number before the place gives. -/
theorem move {b i : Nat} (H : HAt x k (cIns i) v.new (FIns v b s h u F) g st) (hb : b ≤ 1) :
    (SBool.cmp .eq .W64 b26 (.var 19)).eval ((cIns i).envAt k g st.data) = decide (h = 1) ∧ F (h - 1) < 2 ^ 64 := by
  have f := H.p
  have := f.lt; have := f.hole.le; have := f.h0
  have hpn := fun i hi ↦ p_lt (i := i) H.hp hi
  refine ⟨?_, has_lt f.has (by omega)⟩
  have h1 : b26.eval ((cIns i).envAt k g st.data) = v.p + BitVec.ofNat 64 (8 * h - 8) := gqn (c := 8) f.g26 (by omega) (by decide)
  have h2 : (Sym.var 19).eval ((cIns i).envAt k g st.data) = v.p + BitVec.ofNat 64 0 := f.g19.trans (at8_zero _)
  have := hpn h (by omega)
  rw [addr_eq h1 h2 (by omega) (by omega), decide_eq_decide]
  omega

/-- The facts that stay while a number is being inserted, its place one lower. -/
theorem FIns.down {b i : Nat} {σ : List (Nat × Sym)} {st' : MachineState} (H : HAt x k (cIns i) v.new (FIns v b s h u F) g st) (hb : b ≤ 1)
    (hm : Match ((cIns i).envAt k g st.data) S st'.data) (hf : ∀ t < 8, findWrite 2 (0 + t) S.mem = some (.var 27, t))
    (hσ : ∀ j < 29, 18 ≤ j → j ≠ 25 → gOf σ ((cIns i).envAt k g st.data) j = g j) (hσ' : ∀ j < 18, gOf σ ((cIns i).envAt k g st.data) j = g j)
    (hs : Same x v.new st.data.dmem st'.data.dmem (InLim ((cIns i).envAt k g st.data) [(2, 0, 8)])) :
    FI v b s (h - 1) u (setAt F h (F (h - 1))) (gOf σ ((cIns i).envAt k g st.data)) st'.data := by
  have f := H.p
  have := f.lt; have := f.hole.le; have := f.h0
  exact { g2 := (hσ' _ (by decide)).trans f.g2, g3 := (hσ' _ (by decide)).trans f.g3, g5 := (hσ' _ (by decide)).trans f.g5, g18 := (hσ _ (by decide) (by decide) (by decide)).trans f.g18,
          g19 := (hσ _ (by decide) (by decide) (by decide)).trans f.g19, s0 := f.s0, lt := f.lt, even := f.even, g21 := (hσ _ (by decide) (by decide) (by decide)).trans f.g21,
          g22 := (hσ _ (by decide) (by decide) (by decide)).trans f.g22, g24 := (hσ _ (by decide) (by decide) (by decide)).trans f.g24,
          g28 := (hσ _ (by decide) (by decide) (by decide)).trans f.g28, hole := f.hole.step f.h0 f.gt,
          has := put1 H hm rfl f.g25 (by omega) hs hf (gv f.g27) (move H hb).2 f.has, u64 := f.u64 }

/-- **The first number of a pair**: the number before its place moves up. -/
theorem s224 (hp : Placed code k) (hv : Ok' x v) (H : HAt x k c224 v.new (FIns v 0 s h u F) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtC x k v c237 (F237 v s (h - 1) u (setAt F h (F (h - 1)))) st' ∨ (1 < h ∧ AtC x k v c229 (FPrev v 0 s (h - 1) u (setAt F h (F (h - 1)))) st')) st := by
  have f := H.p
  have hs0 := f.s0; have h0 := f.h0; have hle := f.hole.le
  have q := (move (i := 224) H (by decide)).1
  refine H.at2.walk hp w224 ⟨trivial, trivial, trivial⟩ ⟨fun st' hl ↦ .done _ ?_, fun st' hl ↦ .done _ ?_, trivial⟩
  · have e := isT q hl.2.1.1
    subst e
    exact .inl ⟨_, H.to hv.ok (F237.good hv _ _ _ _) hv.F hl c224a fun hp hs ↦
      { FIns.down (σ := σfirst ++ [(30, .var 21)]) H (by decide) hl.1 f224a (fun j h1 h2 h3 ↦ by interval_cases j <;> first | exact absurd rfl h3 | rfl) (fun j hj ↦ by interval_cases j <;> rfl) hs with
        g25 := f.g19.trans (at8_zero _), g29 := f.g19.trans (at8_zero _), put := fun h0 ↦ absurd h0 (by decide), hs := hs0, g30 := f.g21 }⟩
  · have e := isF q hl.2.1.1
    exact .inr ⟨by omega, _, H.to hv.ok (FPrev.good hv _ _ _ _ _ _ (by decide)) hv.F hl c224b fun hp hs ↦
      { FIns.down (σ := σback) H (by decide) hl.1 f224b (fun j h1 h2 h3 ↦ by interval_cases j <;> first | exact absurd rfl h3 | rfl) (fun j hj ↦ by interval_cases j <;> rfl) hs with
        h0 := by omega
        g25 := by have := gqn (E := c224.envAt k g st.data) (c := 16) f.g26 (by omega) (by decide); rwa [show 8 * h - 16 = 8 * (h - 1 - 1) by omega] at this
        g26 := f.g26.trans (by rw [show h - 1 + 1 = h by omega])
        g29 := by have := gqn (E := c224.envAt k g st.data) (c := 8) f.g26 (by omega) (by decide); rwa [show 8 * h - 8 = 8 * (h - 1) by omega] at this }⟩

/-- **The second number of a pair**: the number before its place moves up. -/
theorem s246 (hp : Placed code k) (hv : Ok' x v) (H : HAt x k c246 v.new (FIns v 1 s h u F) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtC x k v c203 (FPut v 1 s (h - 1) u (setAt F h (F (h - 1)))) st' ∨ (1 < h ∧ AtC x k v c251 (FPrev v 1 s (h - 1) u (setAt F h (F (h - 1)))) st')) st := by
  have f := H.p
  have h0 := f.h0; have hle := f.hole.le
  have q := (move (i := 246) H (by decide)).1
  refine H.at2.walk hp w246 ⟨trivial, trivial, trivial⟩ ⟨fun st' hl ↦ .done _ ?_, fun st' hl ↦ .done _ ?_, trivial⟩
  · have e := isT q hl.2.1.1
    subst e
    exact .inl ⟨_, H.to hv.ok (F203.good hv _ _ _ _) hv.F hl c246a fun hp hs ↦
      { FIns.down (σ := σfirst) H (by decide) hl.1 f246a (fun j h1 h2 h3 ↦ by interval_cases j <;> first | exact absurd rfl h3 | rfl) (fun j hj ↦ by interval_cases j <;> rfl) hs with
        g25 := f.g19.trans (at8_zero _), g29 := f.g19.trans (at8_zero _), put := fun h0 ↦ absurd h0 (by decide) }⟩
  · have e := isF q hl.2.1.1
    exact .inr ⟨by omega, _, H.to hv.ok (FPrev.good hv _ _ _ _ _ _ (by decide)) hv.F hl c246b fun hp hs ↦
      { FIns.down (σ := σback) H (by decide) hl.1 f246b (fun j h1 h2 h3 ↦ by interval_cases j <;> first | exact absurd rfl h3 | rfl) (fun j hj ↦ by interval_cases j <;> rfl) hs with
        h0 := by omega
        g25 := by have := gqn (E := c246.envAt k g st.data) (c := 16) f.g26 (by omega) (by decide); rwa [show 8 * h - 16 = 8 * (h - 1 - 1) by omega] at this
        g26 := f.g26.trans (by rw [show h - 1 + 1 = h by omega])
        g29 := by have := gqn (E := c246.envAt k g st.data) (c := 8) f.g26 (by omega) (by decide); rwa [show 8 * h - 8 = 8 * (h - 1) by omega] at this }⟩

/-- The number before the place, compared. -/
theorem prev {b i : Nat} (H : HAt x k (cPrev i) v.new (FPrev v b s h u F) g st) (hb : b ≤ 1) :
    (Sym.load 2 0 8).eval ((cPrev i).envAt k g st.data) = BitVec.ofNat 64 (F (h - 1)) ∧
      (SBool.cmp .ult .W64 (.var 28) (.load 2 0 8)).eval ((cPrev i).envAt k g st.data) = decide (u < F (h - 1)) := by
  have f := H.p
  have := f.lt; have := f.hole.le; have := f.h0
  have m := read1 (A := cPrev i) (k := k) (g := g) (st := st) (r := 2) (o := 0) rfl f.g25 (by omega : 8 * (h - 1) + 0 = 8 * (h - 1)) f.has (by omega)
  exact ⟨m, nv_lt (gv f.g28) m f.u64 (has_lt f.has (by omega))⟩

theorem s229 (hp : Placed code k) (hv : Ok' x v) (H : HAt x k c229 v.new (FPrev v 0 s h u F) g st) (hlt : h < s) :
    Eventually (step1 Host.exe) (fun st' ↦ AtC x k v c224 (FIns v 0 s h u F) st' ∨ AtC x k v c237 (F237 v s h u F) st') st := by
  have f := H.p
  have q := prev (i := 229) H (by decide)
  refine H.at2.walk hp w229 ⟨trivial, trivial, trivial⟩ ⟨fun st' hl ↦ .done _ ?_, fun st' hl ↦ .done _ ?_, trivial⟩
  · have e := isT q.2 hl.2.1.1
    exact .inl ⟨_, H.to hv.ok (FIns.good hv _ _ _ _ _ _ (by decide)) hv.F hl c229a fun hp hs ↦
      { f.toFI with has := after0 hs (Nat.le_refl _) f.has, h0 := f.h0, g25 := f.g29, g26 := f.g29, g27 := q.1, gt := e }⟩
  · have e := isF q.2 hl.2.1.1
    exact .inr ⟨_, H.to hv.ok (F237.good hv _ _ _ _) hv.F hl c229b fun hp hs ↦
      { f.toFI with has := after0 hs (Nat.le_refl _) f.has, g25 := f.g29, g29 := f.g29, put := fun _ ↦ by omega, hs := hlt, g30 := f.g21 }⟩

theorem s251 (hp : Placed code k) (hv : Ok' x v) (H : HAt x k c251 v.new (FPrev v 1 s h u F) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtC x k v c246 (FIns v 1 s h u F) st' ∨ AtC x k v c203 (FPut v 1 s h u F) st') st := by
  have f := H.p
  have q := prev (i := 251) H (by decide)
  refine H.at2.walk hp w251 ⟨trivial, trivial, trivial⟩ ⟨fun st' hl ↦ .done _ ?_, fun st' hl ↦ .done _ ?_, trivial⟩
  · have e := isT q.2 hl.2.1.1
    exact .inl ⟨_, H.to hv.ok (FIns.good hv _ _ _ _ _ _ (by decide)) hv.F hl c251a fun hp hs ↦
      { f.toFI with has := after0 hs (Nat.le_refl _) f.has, h0 := f.h0, g25 := f.g29, g26 := f.g29, g27 := q.1, gt := e }⟩
  · have e := isF q.2 hl.2.1.1
    exact .inr ⟨_, H.to hv.ok (F203.good hv _ _ _ _) hv.F hl c251b fun hp hs ↦
      { f.toFI with has := after0 hs (Nat.le_refl _) f.has, g25 := f.g29, g29 := f.g29, put := fun _ ↦ by omega }⟩

/-- **The first number of a pair goes to its place**, and the second one is compared. -/
theorem s237 (hp : Placed code k) (hv : Ok' x v) (H : HAt x k c237 v.new (F237 v s h u F) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtC x k v c246 (FIns v 1 s (s + 1) (F (s + 1)) (setAt F h u)) st' ∨ AtC x k v c210 (F210 v (s + 2) (setAt F h u)) st' ∨
      AtC x k v c139 (F139 v 1 (setAt F h u)) st') st := by
  have f := H.p
  have h1 := f.lt; have h2 := f.s0; have h3 := f.even; have h4 := f.hs
  have hpn := fun i hi ↦ p_lt (i := i) H.hp hi
  have m0 := read1 (A := c237) (k := k) (g := g) (st := st) (r := 2) (o := 0) rfl f.g30 (by omega : 8 * s + 0 = 8 * s) f.has (by omega)
  have m8 := read1 (A := c237) (k := k) (g := g) (st := st) (r := 2) (o := 8) rfl f.g30 (by omega : 8 * s + 8 = 8 * (s + 1)) f.has (by omega)
  have q1 := nv_not (nv_lt m8 m0 (has_lt f.has (by omega)) (has_lt f.has (by omega)))
  have e21 : (Sym.bin .add .W64 (.lit 16) (.var 21)).eval (c237.envAt k g st.data) = at8 v.p (s + 2) := by
    rw [at8, show 8 * (s + 2) = 16 + 8 * s by omega]; exact gq' f.g21
  have e22 : (Sym.bin .add .W64 (.lit 16) (.var 22)).eval (c237.envAt k g st.data) = at8 v.p (s + 2 + 1) := by
    rw [at8, show 8 * (s + 2 + 1) = 16 + 8 * (s + 1) by omega]; exact gq' f.g22
  have q3 := addr_eq (b := .var 24) e21 (show (Sym.var 24).eval (c237.envAt k g st.data) = _ from f.g24) (hpn _ h1) (hpn _ (Nat.le_refl _))
  have hS := f.hole.put f.put
  have n0 : setAt F h u s = F s := setAt_ne _ _ (by omega)
  have n1 : setAt F h u (s + 1) = F (s + 1) := setAt_ne _ _ (by omega)
  refine H.at2.walk hp w237 ⟨trivial, trivial, trivial, trivial⟩ ⟨fun st' hl ↦ .done _ ?_, fun st' hl ↦ .done _ ?_, fun st' hl ↦ .done _ ?_, trivial⟩
  · have e2 := isT q1 hl.2.1.2.1
    have e3 : 8 * (s + 2) = 8 * v.n := isT q3 hl.2.1.1
    exact .inr (.inr ⟨_, H.to hv.ok (F139.good hv _ _) hv.F hl c237a fun hp hs ↦
      { g2 := f.g2, g3 := f.g3, g5 := f.g5, g18 := f.g18, g19 := f.g19,
        srt := by have := hS.stay (by omega) (show setAt F h u s ≤ setAt F h u (s + 1) by omega); rwa [show s + 0 + 1 + 1 = v.n by omega] at this,
        kept := .one (by omega), has := put1 H hl.1 (r := 3) rfl f.g25 (by omega) hs f237a (gv f.g28) f.u64 f.has, lt := by omega, g21 := rfl, g25 := f.g19.trans (at8_zero _) }⟩)
  · have e2 := isT q1 hl.2.1.2.1
    have e3 : ¬ 8 * (s + 2) = 8 * v.n := isF q3 hl.2.1.1
    exact .inr (.inl ⟨_, H.to hv.ok (F210.good hv _ _) hv.F hl c237b fun hp hs ↦
      { g2 := f.g2, g3 := f.g3, g5 := f.g5, g18 := f.g18, g19 := f.g19, s0 := by omega, lt := by omega, even := by omega, g21 := e21, g22 := e22, g24 := f.g24,
        g25 := by have := gq (E := c237.envAt k g st.data) (n := 8) f.g21; rwa [show 8 * s + 8 = 8 * (s + 2 - 1) by omega] at this,
        srt := hS.stay (by omega) (show setAt F h u s ≤ setAt F h u (s + 1) by omega), has := put1 H hl.1 (r := 3) rfl f.g25 (by omega) hs f237b (gv f.g28) f.u64 f.has }⟩)
  · have e2 := not_not.mp (isF q1 hl.2.1.1)
    exact .inl ⟨_, H.to hv.ok (FIns.good hv _ _ _ _ _ _ (by decide)) hv.F hl c237c fun hp hs ↦
      { g2 := f.g2, g3 := f.g3, g5 := f.g5, g18 := f.g18, g19 := f.g19, s0 := h2, lt := h1, even := h3, g21 := f.g21, g22 := f.g22, g24 := f.g24, g28 := m8,
        hole := by rw [← n1]; exact hS.take, has := put1 H hl.1 (r := 3) rfl f.g25 (by omega) hs f237c (gv f.g28) f.u64 f.has, u64 := has_lt f.has (by omega), h0 := by omega,
        g25 := f.g22, g26 := f.g22, g27 := m0.trans (by rw [show s + 1 - 1 = s from rfl, n0]), gt := by rw [show s + 1 - 1 = s from rfl, n0]; exact e2 }⟩

/-- **The second number of a pair goes to its place.** -/
theorem s203 (hp : Placed code k) (hv : Ok' x v) (H : HAt x k c203 v.new (FPut v 1 s h u F) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtC x k v c210 (F210 v (s + 2) (setAt F h u)) st' ∨ AtC x k v c139 (F139 v 1 (setAt F h u)) st') st := by
  have f := H.p
  have h1 := f.lt; have h2 := f.s0; have h3 := f.even; have hle := f.hole.le
  have hpn := fun i hi ↦ p_lt (i := i) H.hp hi
  have e21 : (Sym.bin .add .W64 (.lit 16) (.var 21)).eval (c203.envAt k g st.data) = at8 v.p (s + 2) := by
    rw [at8, show 8 * (s + 2) = 16 + 8 * s by omega]; exact gq' f.g21
  have e22 : (Sym.bin .add .W64 (.lit 16) (.var 22)).eval (c203.envAt k g st.data) = at8 v.p (s + 2 + 1) := by
    rw [at8, show 8 * (s + 2 + 1) = 16 + 8 * (s + 1) by omega]; exact gq' f.g22
  have q3 := addr_eq (b := .var 24) e21 (show (Sym.var 24).eval (c203.envAt k g st.data) = _ from f.g24) (hpn _ h1) (hpn _ (Nat.le_refl _))
  have hS := f.hole.put f.put
  refine H.at2.walk hp w203 ⟨trivial, trivial, trivial⟩ ⟨fun st' hl ↦ .done _ ?_, fun st' hl ↦ .done _ ?_, trivial⟩
  · have e3 : 8 * (s + 2) = 8 * v.n := isT q3 hl.2.1.1
    exact .inr ⟨_, H.to hv.ok (F139.good hv _ _) hv.F hl c203a fun hp hs ↦
      { g2 := f.g2, g3 := f.g3, g5 := f.g5, g18 := f.g18, g19 := f.g19, srt := by rwa [show s + 1 + 1 = v.n by omega] at hS,
        kept := .one (by omega), has := put1 H hl.1 (r := 2) rfl f.g25 (by omega) hs f203a (gv f.g28) f.u64 f.has, lt := by omega, g21 := rfl, g25 := f.g19.trans (at8_zero _) }⟩
  · have e3 : ¬ 8 * (s + 2) = 8 * v.n := isF q3 hl.2.1.1
    exact .inl ⟨_, H.to hv.ok (F210.good hv _ _) hv.F hl c203b fun hp hs ↦
      { g2 := f.g2, g3 := f.g3, g5 := f.g5, g18 := f.g18, g19 := f.g19, s0 := by omega, lt := by omega, even := by omega, g21 := e21, g22 := e22, g24 := f.g24,
        g25 := by have := gq (E := c203.envAt k g st.data) (n := 8) f.g21; rwa [show 8 * s + 8 = 8 * (s + 2 - 1) by omega] at this,
        srt := hS, has := put1 H hl.1 (r := 2) rfl f.g25 (by omega) hs f203b (gv f.g28) f.u64 f.has }⟩

end

end

end ProverX64V3Clmul.Whir.Open.Groups
