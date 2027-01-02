module

public import ProverAsm.Whir.Rec.OpenFirst.Order.Facts
public import ProverAsm.Whir.Rec.OpenFirst.Order.Edges
import all ProverAsm.Whir.Rec.OpenFirst.Order.Checks
import ProverAsm.Heavy

/-!
# The opened leaves are sorted: the inlined sort

It takes the numbers two at a time and puts each in its place among those before it, as `Groups/Sort.lean` says. Each theorem goes from a cut to the next ones.
-/

namespace ProverAsm.Whir.Rec.OpenFirst.Order

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.Open.HeapWalk
open ProverX64V3Clmul.Whir.Open.Groups (Cx F79 F261 F210 FI FIns FPrev FPut F237 FD F139 F158 F177 F186 F189 F110 Base pn bl elt_eval p_lt put1 after after0 wrote1 read1 has_lt AtC)
open ProverX64V3Clmul.Whir.Open
open ProverAsm.Runtime hiding setAt setAt_ne byteOf
open ProverAsm.Commit.X64.Rows (setAt Kept)
open ProverX64V3Clmul.KeccakGkr.RowsSums hiding Cx
open ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis (code)

set_option Elab.async false

public section

section
variable [Host] {x : Fx} {v : Cx} {k : Nat} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState} {S : SState} {F : Nat → Nat} {s h u : Nat}

/-- The state at cut `c` with the block. -/
abbrev AtC (x : Fx) (k : Nat) (v : Cx) (c : Cut2) (F : (Nat → BitVec 64) → MachineData → Prop) (st : MachineState) : Prop := ∃ g, HAt x k c v.new F g st

/-- **The sort's loop**: a pair in order stays; else its first or its second number is taken out. -/
theorem s7142 (hp : Placed code k) (hv : Here x v) (h : HAt x k c7142 v.new (F210 v s F) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtC x k v c7148 (FIns v 0 s s (F s) F) st' ∨ AtC x k v c7168 (FIns v 1 s (s + 1) (F (s + 1)) F) st' ∨
      AtC x k v c7142 (F210 v (s + 2) F) st' ∨ (s + 2 = v.n ∧ Srt v.T v.n F) ∧ AtC x k v c7069 (F139 v 1 F) st') st := by
  have f := h.p
  have h1 := f.lt; have h2 := f.s0; have h3 := f.even
  have hpn := fun i hi ↦ p_lt (i := i) h.hp hi
  have m0 := read1 (A := c7142) (k := k) (g := g) (st := st) (r := 2) (o := 0) rfl f.g25 (by omega : 8 * (s - 1) + 0 = 8 * (s - 1)) f.has (by omega)
  have m8 := read1 (A := c7142) (k := k) (g := g) (st := st) (r := 2) (o := 8) rfl f.g25 (by omega : 8 * (s - 1) + 8 = 8 * s) f.has (by omega)
  have m16 := read1 (A := c7142) (k := k) (g := g) (st := st) (r := 2) (o := 16) rfl f.g25 (by omega : 8 * (s - 1) + 16 = 8 * (s + 1)) f.has (by omega)
  have l0 := has_lt f.has (show s - 1 < v.n by omega)
  have l8 := has_lt f.has (show s < v.n by omega)
  have l16 := has_lt f.has (show s + 1 < v.n by omega)
  have q1 := nv_not (nv_lt m8 m0 l8 l0)
  have q2 := nv_not (nv_lt m16 m8 l16 l8)
  have e21 : (Sym.bin .add .W64 (.lit 16) (.var 21)).eval (c7142.envAt k g st.data) = at8 v.p (s + 2) := by
    rw [at8, show 8 * (s + 2) = 16 + 8 * s by omega]; exact gq' f.g21
  have e22 : (Sym.bin .add .W64 (.lit 16) (.var 22)).eval (c7142.envAt k g st.data) = at8 v.p (s + 2 + 1) := by
    rw [at8, show 8 * (s + 2 + 1) = 16 + 8 * (s + 1) by omega]; exact gq' f.g22
  have q3 := addr_eq (b := .var 24) e21 (show (Sym.var 24).eval (c7142.envAt k g st.data) = _ from f.g24) (hpn _ h1) (hpn _ (Nat.le_refl _))
  refine h.at2.walk hp w7142 ⟨trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st' hl ↦ .done _ ?_, fun st' hl ↦ .done _ ?_, fun st' hl ↦ .done _ ?_, fun st' hl ↦ .done _ ?_, trivial⟩
  · have e := isT q1 hl.2.1.2.2.1
    have e2 := isT q2 hl.2.1.2.1
    have e3 : 8 * (s + 2) = 8 * v.n := isT q3 hl.2.1.1
    have hS : Srt v.T v.n F := by
      have := (f.srt.stay h2 (by omega)).stay (by omega) (by show F s ≤ F (s + 1); omega)
      rwa [show s + 1 + 1 = v.n by omega] at this
    exact .inr (.inr (.inr ⟨⟨by omega, hS⟩, _, h.to hv.ok (F139.good hv _ _) hv.F hl c7142b fun hp hs ↦
      { g2 := f.g2, g3 := f.g3, g5 := f.g5, g18 := f.g18, g19 := f.g19, srt := hS, kept := .one (by omega), has := after0 hs (Nat.le_refl _) f.has, lt := by omega, g21 := rfl,
        g25 := f.g19.trans (at8_zero _) }⟩))
  · have e := isT q1 hl.2.1.2.2.1
    have e2 := isT q2 hl.2.1.2.1
    have e3 : ¬ 8 * (s + 2) = 8 * v.n := isF q3 hl.2.1.1
    exact .inr (.inr (.inl ⟨_, h.to hv.ok (F210.good hv _ _) hv.F hl c7142c fun hp hs ↦
      { g2 := f.g2, g3 := f.g3, g5 := f.g5, g18 := f.g18, g19 := f.g19, s0 := by omega, lt := by omega, even := by omega, g21 := e21, g22 := e22, g24 := f.g24,
        g25 := by have := gq (E := c7142.envAt k g st.data) (n := 8) f.g21; rwa [show 8 * s + 8 = 8 * (s + 2 - 1) by omega] at this,
        srt := (f.srt.stay h2 (by omega)).stay (by omega) (by show F s ≤ F (s + 1); omega), has := after0 hs (Nat.le_refl _) f.has }⟩))
  · have e := isT q1 hl.2.1.2.1
    have e2 := not_not.mp (isF q2 hl.2.1.1)
    exact .inr (.inl ⟨_, h.to hv.ok (FIns.good hv _ _ _ _ _ _ (by decide)) hv.F hl c7142d fun hp hs ↦
      { g2 := f.g2, g3 := f.g3, g5 := f.g5, g18 := f.g18, g19 := f.g19, s0 := h2, lt := h1, even := h3, g21 := f.g21, g22 := f.g22, g24 := f.g24, g28 := m16,
        hole := (f.srt.stay h2 (by omega)).take, has := after0 hs (Nat.le_refl _) f.has, u64 := l16, h0 := by omega, g25 := f.g22, g26 := f.g22, g27 := m8, gt := e2 }⟩)
  · have e := not_not.mp (isF q1 hl.2.1.1)
    exact .inl ⟨_, h.to hv.ok (FIns.good hv _ _ _ _ _ _ (by decide)) hv.F hl c7142a fun hp hs ↦
      { g2 := f.g2, g3 := f.g3, g5 := f.g5, g18 := f.g18, g19 := f.g19, s0 := h2, lt := h1, even := h3, g21 := f.g21, g22 := f.g22, g24 := f.g24, g28 := m8, hole := f.srt.take,
        has := after0 hs (Nat.le_refl _) f.has, u64 := l8, h0 := h2, g25 := f.g21, g26 := f.g21, g27 := m0, gt := e }⟩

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
theorem s7148 (hp : Placed code k) (hv : Here x v) (H : HAt x k c7148 v.new (FIns v 0 s h u F) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtC x k v c7160 (F237 v s (h - 1) u (setAt F h (F (h - 1)))) st' ∨ (1 < h ∧ AtC x k v c7153 (FPrev v 0 s (h - 1) u (setAt F h (F (h - 1)))) st')) st := by
  have f := H.p
  have hs0 := f.s0; have h0 := f.h0; have hle := f.hole.le
  have q := (move (i := 7148) H (by decide)).1
  refine H.at2.walk hp w7148 ⟨trivial, trivial, trivial⟩ ⟨fun st' hl ↦ .done _ ?_, fun st' hl ↦ .done _ ?_, trivial⟩
  · have e := isT q hl.2.1.1
    subst e
    exact .inl ⟨_, H.to hv.ok (F237.good hv _ _ _ _) hv.F hl c7148a fun hp hs ↦
      { FIns.down (σ := σfirst ++ [(30, .var 21)]) H (by decide) hl.1 f7148a (fun j h1 h2 h3 ↦ by interval_cases j <;> first | exact absurd rfl h3 | rfl) (fun j hj ↦ by interval_cases j <;> rfl) hs with
        g25 := f.g19.trans (at8_zero _), g29 := f.g19.trans (at8_zero _), put := fun h0 ↦ absurd h0 (by decide), hs := hs0, g30 := f.g21 }⟩
  · have e := isF q hl.2.1.1
    exact .inr ⟨by omega, _, H.to hv.ok (FPrev.good hv _ _ _ _ _ _ (by decide)) hv.F hl c7148b fun hp hs ↦
      { FIns.down (σ := σback) H (by decide) hl.1 f7148b (fun j h1 h2 h3 ↦ by interval_cases j <;> first | exact absurd rfl h3 | rfl) (fun j hj ↦ by interval_cases j <;> rfl) hs with
        h0 := by omega
        g25 := by have := gqn (E := c7148.envAt k g st.data) (c := 16) f.g26 (by omega) (by decide); rwa [show 8 * h - 16 = 8 * (h - 1 - 1) by omega] at this
        g26 := f.g26.trans (by rw [show h - 1 + 1 = h by omega])
        g29 := by have := gqn (E := c7148.envAt k g st.data) (c := 8) f.g26 (by omega) (by decide); rwa [show 8 * h - 8 = 8 * (h - 1) by omega] at this }⟩

/-- **The second number of a pair**: the number before its place moves up. -/
theorem s7168 (hp : Placed code k) (hv : Here x v) (H : HAt x k c7168 v.new (FIns v 1 s h u F) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtC x k v c7135 (FPut v 1 s (h - 1) u (setAt F h (F (h - 1)))) st' ∨ (1 < h ∧ AtC x k v c7173 (FPrev v 1 s (h - 1) u (setAt F h (F (h - 1)))) st')) st := by
  have f := H.p
  have h0 := f.h0; have hle := f.hole.le
  have q := (move (i := 7168) H (by decide)).1
  refine H.at2.walk hp w7168 ⟨trivial, trivial, trivial⟩ ⟨fun st' hl ↦ .done _ ?_, fun st' hl ↦ .done _ ?_, trivial⟩
  · have e := isT q hl.2.1.1
    subst e
    exact .inl ⟨_, H.to hv.ok (F203.good hv _ _ _ _) hv.F hl c7168a fun hp hs ↦
      { FIns.down (σ := σfirst) H (by decide) hl.1 f7168a (fun j h1 h2 h3 ↦ by interval_cases j <;> first | exact absurd rfl h3 | rfl) (fun j hj ↦ by interval_cases j <;> rfl) hs with
        g25 := f.g19.trans (at8_zero _), g29 := f.g19.trans (at8_zero _), put := fun h0 ↦ absurd h0 (by decide) }⟩
  · have e := isF q hl.2.1.1
    exact .inr ⟨by omega, _, H.to hv.ok (FPrev.good hv _ _ _ _ _ _ (by decide)) hv.F hl c7168b fun hp hs ↦
      { FIns.down (σ := σback) H (by decide) hl.1 f7168b (fun j h1 h2 h3 ↦ by interval_cases j <;> first | exact absurd rfl h3 | rfl) (fun j hj ↦ by interval_cases j <;> rfl) hs with
        h0 := by omega
        g25 := by have := gqn (E := c7168.envAt k g st.data) (c := 16) f.g26 (by omega) (by decide); rwa [show 8 * h - 16 = 8 * (h - 1 - 1) by omega] at this
        g26 := f.g26.trans (by rw [show h - 1 + 1 = h by omega])
        g29 := by have := gqn (E := c7168.envAt k g st.data) (c := 8) f.g26 (by omega) (by decide); rwa [show 8 * h - 8 = 8 * (h - 1) by omega] at this }⟩

/-- The number before the place, compared. -/
theorem prev {b i : Nat} (H : HAt x k (cPrev i) v.new (FPrev v b s h u F) g st) (hb : b ≤ 1) :
    (Sym.load 2 0 8).eval ((cPrev i).envAt k g st.data) = BitVec.ofNat 64 (F (h - 1)) ∧
      (SBool.cmp .ult .W64 (.var 28) (.load 2 0 8)).eval ((cPrev i).envAt k g st.data) = decide (u < F (h - 1)) := by
  have f := H.p
  have := f.lt; have := f.hole.le; have := f.h0
  have m := read1 (A := cPrev i) (k := k) (g := g) (st := st) (r := 2) (o := 0) rfl f.g25 (by omega : 8 * (h - 1) + 0 = 8 * (h - 1)) f.has (by omega)
  exact ⟨m, nv_lt (gv f.g28) m f.u64 (has_lt f.has (by omega))⟩

theorem s7153 (hp : Placed code k) (hv : Here x v) (H : HAt x k c7153 v.new (FPrev v 0 s h u F) g st) (hlt : h < s) :
    Eventually (step1 Host.exe) (fun st' ↦ AtC x k v c7148 (FIns v 0 s h u F) st' ∨ AtC x k v c7160 (F237 v s h u F) st') st := by
  have f := H.p
  have q := prev (i := 7153) H (by decide)
  refine H.at2.walk hp w7153 ⟨trivial, trivial, trivial⟩ ⟨fun st' hl ↦ .done _ ?_, fun st' hl ↦ .done _ ?_, trivial⟩
  · have e := isT q.2 hl.2.1.1
    exact .inl ⟨_, H.to hv.ok (FIns.good hv _ _ _ _ _ _ (by decide)) hv.F hl c7153a fun hp hs ↦
      { f.toFI with has := after0 hs (Nat.le_refl _) f.has, h0 := f.h0, g25 := f.g29, g26 := f.g29, g27 := q.1, gt := e }⟩
  · have e := isF q.2 hl.2.1.1
    exact .inr ⟨_, H.to hv.ok (F237.good hv _ _ _ _) hv.F hl c7153b fun hp hs ↦
      { f.toFI with has := after0 hs (Nat.le_refl _) f.has, g25 := f.g29, g29 := f.g29, put := fun _ ↦ by omega, hs := hlt, g30 := f.g21 }⟩

theorem s7173 (hp : Placed code k) (hv : Here x v) (H : HAt x k c7173 v.new (FPrev v 1 s h u F) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtC x k v c7168 (FIns v 1 s h u F) st' ∨ AtC x k v c7135 (FPut v 1 s h u F) st') st := by
  have f := H.p
  have q := prev (i := 7173) H (by decide)
  refine H.at2.walk hp w7173 ⟨trivial, trivial, trivial⟩ ⟨fun st' hl ↦ .done _ ?_, fun st' hl ↦ .done _ ?_, trivial⟩
  · have e := isT q.2 hl.2.1.1
    exact .inl ⟨_, H.to hv.ok (FIns.good hv _ _ _ _ _ _ (by decide)) hv.F hl c7173a fun hp hs ↦
      { f.toFI with has := after0 hs (Nat.le_refl _) f.has, h0 := f.h0, g25 := f.g29, g26 := f.g29, g27 := q.1, gt := e }⟩
  · have e := isF q.2 hl.2.1.1
    exact .inr ⟨_, H.to hv.ok (F203.good hv _ _ _ _) hv.F hl c7173b fun hp hs ↦
      { f.toFI with has := after0 hs (Nat.le_refl _) f.has, g25 := f.g29, g29 := f.g29, put := fun _ ↦ by omega }⟩

/-- **The first number of a pair goes to its place**, and the second one is compared. -/
theorem s7160 (hp : Placed code k) (hv : Here x v) (H : HAt x k c7160 v.new (F237 v s h u F) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtC x k v c7168 (FIns v 1 s (s + 1) (F (s + 1)) (setAt F h u)) st' ∨ AtC x k v c7142 (F210 v (s + 2) (setAt F h u)) st' ∨
      AtC x k v c7069 (F139 v 1 (setAt F h u)) st') st := by
  have f := H.p
  have h1 := f.lt; have h2 := f.s0; have h3 := f.even; have h4 := f.hs
  have hpn := fun i hi ↦ p_lt (i := i) H.hp hi
  have m0 := read1 (A := c7160) (k := k) (g := g) (st := st) (r := 2) (o := 0) rfl f.g30 (by omega : 8 * s + 0 = 8 * s) f.has (by omega)
  have m8 := read1 (A := c7160) (k := k) (g := g) (st := st) (r := 2) (o := 8) rfl f.g30 (by omega : 8 * s + 8 = 8 * (s + 1)) f.has (by omega)
  have q1 := nv_not (nv_lt m8 m0 (has_lt f.has (by omega)) (has_lt f.has (by omega)))
  have e21 : (Sym.bin .add .W64 (.lit 16) (.var 21)).eval (c7160.envAt k g st.data) = at8 v.p (s + 2) := by
    rw [at8, show 8 * (s + 2) = 16 + 8 * s by omega]; exact gq' f.g21
  have e22 : (Sym.bin .add .W64 (.lit 16) (.var 22)).eval (c7160.envAt k g st.data) = at8 v.p (s + 2 + 1) := by
    rw [at8, show 8 * (s + 2 + 1) = 16 + 8 * (s + 1) by omega]; exact gq' f.g22
  have q3 := addr_eq (b := .var 24) e21 (show (Sym.var 24).eval (c7160.envAt k g st.data) = _ from f.g24) (hpn _ h1) (hpn _ (Nat.le_refl _))
  have hS := f.hole.put f.put
  have n0 : setAt F h u s = F s := setAt_ne _ _ (by omega)
  have n1 : setAt F h u (s + 1) = F (s + 1) := setAt_ne _ _ (by omega)
  refine H.at2.walk hp w7160 ⟨trivial, trivial, trivial, trivial⟩ ⟨fun st' hl ↦ .done _ ?_, fun st' hl ↦ .done _ ?_, fun st' hl ↦ .done _ ?_, trivial⟩
  · have e2 := isT q1 hl.2.1.2.1
    have e3 : 8 * (s + 2) = 8 * v.n := isT q3 hl.2.1.1
    exact .inr (.inr ⟨_, H.to hv.ok (F139.good hv _ _) hv.F hl c7160a fun hp hs ↦
      { g2 := f.g2, g3 := f.g3, g5 := f.g5, g18 := f.g18, g19 := f.g19,
        srt := by have := hS.stay (by omega) (show setAt F h u s ≤ setAt F h u (s + 1) by omega); rwa [show s + 0 + 1 + 1 = v.n by omega] at this,
        kept := .one (by omega), has := put1 H hl.1 (r := 3) rfl f.g25 (by omega) hs f7160a (gv f.g28) f.u64 f.has, lt := by omega, g21 := rfl, g25 := f.g19.trans (at8_zero _) }⟩)
  · have e2 := isT q1 hl.2.1.2.1
    have e3 : ¬ 8 * (s + 2) = 8 * v.n := isF q3 hl.2.1.1
    exact .inr (.inl ⟨_, H.to hv.ok (F210.good hv _ _) hv.F hl c7160b fun hp hs ↦
      { g2 := f.g2, g3 := f.g3, g5 := f.g5, g18 := f.g18, g19 := f.g19, s0 := by omega, lt := by omega, even := by omega, g21 := e21, g22 := e22, g24 := f.g24,
        g25 := by have := gq (E := c7160.envAt k g st.data) (n := 8) f.g21; rwa [show 8 * s + 8 = 8 * (s + 2 - 1) by omega] at this,
        srt := hS.stay (by omega) (show setAt F h u s ≤ setAt F h u (s + 1) by omega), has := put1 H hl.1 (r := 3) rfl f.g25 (by omega) hs f7160b (gv f.g28) f.u64 f.has }⟩)
  · have e2 := not_not.mp (isF q1 hl.2.1.1)
    exact .inl ⟨_, H.to hv.ok (FIns.good hv _ _ _ _ _ _ (by decide)) hv.F hl c7160c fun hp hs ↦
      { g2 := f.g2, g3 := f.g3, g5 := f.g5, g18 := f.g18, g19 := f.g19, s0 := h2, lt := h1, even := h3, g21 := f.g21, g22 := f.g22, g24 := f.g24, g28 := m8,
        hole := by rw [← n1]; exact hS.take, has := put1 H hl.1 (r := 3) rfl f.g25 (by omega) hs f7160c (gv f.g28) f.u64 f.has, u64 := has_lt f.has (by omega), h0 := by omega,
        g25 := f.g22, g26 := f.g22, g27 := m0.trans (by rw [show s + 1 - 1 = s from rfl, n0]), gt := by rw [show s + 1 - 1 = s from rfl, n0]; exact e2 }⟩

/-- **The second number of a pair goes to its place.** -/
theorem s7135 (hp : Placed code k) (hv : Here x v) (H : HAt x k c7135 v.new (FPut v 1 s h u F) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtC x k v c7142 (F210 v (s + 2) (setAt F h u)) st' ∨ AtC x k v c7069 (F139 v 1 (setAt F h u)) st') st := by
  have f := H.p
  have h1 := f.lt; have h2 := f.s0; have h3 := f.even; have hle := f.hole.le
  have hpn := fun i hi ↦ p_lt (i := i) H.hp hi
  have e21 : (Sym.bin .add .W64 (.lit 16) (.var 21)).eval (c7135.envAt k g st.data) = at8 v.p (s + 2) := by
    rw [at8, show 8 * (s + 2) = 16 + 8 * s by omega]; exact gq' f.g21
  have e22 : (Sym.bin .add .W64 (.lit 16) (.var 22)).eval (c7135.envAt k g st.data) = at8 v.p (s + 2 + 1) := by
    rw [at8, show 8 * (s + 2 + 1) = 16 + 8 * (s + 1) by omega]; exact gq' f.g22
  have q3 := addr_eq (b := .var 24) e21 (show (Sym.var 24).eval (c7135.envAt k g st.data) = _ from f.g24) (hpn _ h1) (hpn _ (Nat.le_refl _))
  have hS := f.hole.put f.put
  refine H.at2.walk hp w7135 ⟨trivial, trivial, trivial⟩ ⟨fun st' hl ↦ .done _ ?_, fun st' hl ↦ .done _ ?_, trivial⟩
  · have e3 : 8 * (s + 2) = 8 * v.n := isT q3 hl.2.1.1
    exact .inr ⟨_, H.to hv.ok (F139.good hv _ _) hv.F hl c7135a fun hp hs ↦
      { g2 := f.g2, g3 := f.g3, g5 := f.g5, g18 := f.g18, g19 := f.g19, srt := by rwa [show s + 1 + 1 = v.n by omega] at hS,
        kept := .one (by omega), has := put1 H hl.1 (r := 2) rfl f.g25 (by omega) hs f7135a (gv f.g28) f.u64 f.has, lt := by omega, g21 := rfl, g25 := f.g19.trans (at8_zero _) }⟩
  · have e3 : ¬ 8 * (s + 2) = 8 * v.n := isF q3 hl.2.1.1
    exact .inl ⟨_, H.to hv.ok (F210.good hv _ _) hv.F hl c7135b fun hp hs ↦
      { g2 := f.g2, g3 := f.g3, g5 := f.g5, g18 := f.g18, g19 := f.g19, s0 := by omega, lt := by omega, even := by omega, g21 := e21, g22 := e22, g24 := f.g24,
        g25 := by have := gq (E := c7135.envAt k g st.data) (n := 8) f.g21; rwa [show 8 * s + 8 = 8 * (s + 2 - 1) by omega] at this,
        srt := hS, has := put1 H hl.1 (r := 2) rfl f.g25 (by omega) hs f7135b (gv f.g28) f.u64 f.has }⟩

end

end


end ProverAsm.Whir.Rec.OpenFirst.Order
