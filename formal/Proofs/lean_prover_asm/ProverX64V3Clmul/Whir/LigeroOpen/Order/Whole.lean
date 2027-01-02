module

public import ProverX64V3Clmul.Whir.LigeroOpen.Order.Run
public import ProverX64V3Clmul.Whir.Open.Groups.Calls
import all ProverX64V3Clmul.Whir.LigeroOpen.Order.Checks
import ProverAsm.Heavy

/-!
# The queries are sorted and made unique: the whole stretch

`s1077`: the inlined sort of fewer than 21 numbers. `s1112`: after the library's sort.
-/

namespace ProverX64V3Clmul.Whir.LigeroOpen.Order

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.Open.HeapWalk
open ProverX64V3Clmul.Whir.Open.Groups (Cx F79 F261 F210 FI FIns FPrev FPut F237 FD F139 F158 F177 F186 F189 F110 Base pn bl elt_eval p_lt put1 after after0 wrote1 read1 has_lt AtC)
open ProverX64V3Clmul.Whir.Open
open ProverAsm.Runtime hiding setAt setAt_ne byteOf
open ProverAsm.Commit.X64.Rows (setAt Kept)
open ProverX64V3Clmul.KeccakGkr.RowsSums hiding Cx
open ProverX64V3Clmul.Whir.LigeroWitnessOpen (code)

set_option Elab.async false

open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir

public section

section
variable [Host] {x : Fx} {v : Cx} {k : Nat} {g : Nat → BitVec 64} {st st' : MachineState}

/-- `dedup`'s scan after the library's sort. -/
theorem s1112 (hp : Placed code k) (hv : Here x v) {F : Nat → Nat} (h : HAt x k c1112 v.new (F261 v F) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtC x k v c1114 (F139 v 1 F) st') st := by
  have f := h.p
  have hn := f.n2
  exact h.at2.walk hp w1112 ⟨trivial, trivial⟩ ⟨fun st' hl ↦ .done _ ⟨_, h.to hv.ok (F139.good hv _ _) hv.F hl c1112a fun hp hs ↦
    { g2 := f.g2, g3 := f.g3, g5 := f.g5, g18 := f.g18, g19 := f.g19, srt := f.srt, kept := .one (by omega), has := after0 hs (Nat.le_refl _) f.has, lt := by omega, g21 := rfl,
      g25 := f.g19.trans (at8_zero _) }⟩, trivial⟩

/-- **The sort.** -/
theorem s1077 (hp : Placed code k) (hv : Here x v) (hn : v.n < 2 ^ 60) (h : HAt x k c1077 v.new (F79 v) g st) :
    Eventually (step1 Host.exe) (Sorted x k v) st := by
  have f := h.p
  have hn2 := f.n2
  have hx := hv.ok
  have h0 : g 19 = at8 v.p 0 := f.g19.trans (at8_zero _)
  have hpl := p_lt h.hp (Nat.le_refl v.n)
  have g2 : (Sym.var 2).eval (c1077.envAt k g st.data) = BitVec.ofNat 64 v.n := gv f.g2
  have q2 := nv_not (nv_eq g2 (nv_lit 2) (by omega) (by decide))
  have q1 := nv_not (nv_odd g2)
  have m0 := read1 (A := c1077) (k := k) (g := g) (st := st) (r := 2) (o := 0) rfl h0 (by omega : 8 * 0 + 0 = 8 * 0) f.has (by omega)
  have m8 := read1 (A := c1077) (k := k) (g := g) (st := st) (r := 2) (o := 8) rfl h0 (by omega : 8 * 0 + 8 = 8 * 1) f.has (by omega)
  have l0 := has_lt f.has (show 0 < v.n by omega)
  have l1 := has_lt f.has (show 1 < v.n by omega)
  have qs := nv_not (nv_lt m8 m0 l1 l0)
  have gp19 : ∀ n : Nat, (Sym.bin .add .W64 (.var 19) (.lit n)).eval (c1077.envAt k g st.data) = v.p + BitVec.ofNat 64 n := fun n ↦ gp f.g19 (nv_lit n)
  have e24 : end79.eval (c1077.envAt k g st.data) = at8 v.p v.n := gp8 f.g19 g2
  have s2 : v.T 0 ≤ v.T 1 → Srt v.T 2 v.T := fun e ↦ (Srt.one v.T).stay (by decide) e
  have sw : v.T 1 < v.T 0 → Srt v.T 2 (setAt (setAt v.T 1 (v.T 0)) 0 (v.T 1)) := fun e ↦ ((Srt.one v.T).take.step (by decide) e).put fun h ↦ absurd h (by decide)
  have hsw : ∀ {S : SState} {st' : MachineState}, Match (c1077.envAt k g st.data) S st'.data → (∀ t < 8, findWrite 2 (0 + t) S.mem = some (.load 2 8 8, t)) →
      (∀ t < 8, findWrite 2 (8 + t) S.mem = some (.load 2 0 8, t)) → Same x v.new st.data.dmem st'.data.dmem (InLim (c1077.envAt k g st.data) [(2, 0, 16)]) →
      Has v.n (setAt (setAt v.T 1 (v.T 0)) 0 (v.T 1)) v.p st'.data := fun {S st'} hm h1 h2 hs ↦ by
    refine after (env := c1077.envAt k g st.data) h.hp (r := 2) (lo := 0) (hi := 16) (sz := 16) (j := 0) (w := 0) (m := 2) rfl h0 hs (by omega) (by omega) (by decide) (by omega) (Nat.le_refl _)
      (by decide) (by omega) (fun j hj hn ↦ by rw [setAt_ne _ _ (by omega), setAt_ne _ _ (by omega)]; exact f.has j hj) fun j hj ↦ ?_
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · exact wrote1 (v := v) (j := 0) (i := 0) hm rfl h0 (by omega) (by decide) h1 m8 l1
    · exact wrote1 (v := v) (j := 0) (i := 1) hm rfl h0 (by omega) (by decide) h2 m0 l0
  have scan : ∀ {st' F cs S}, (⟨cs, S, .at c1114.i⟩ : Leaf).Holds (c1077.envAt k g st.data) k st' → ∀ {lim}, edgeC 0 σscan c1077 c1114 S lim = true → Srt v.T v.n F →
      (Same x v.new st.data.dmem st'.data.dmem (InLim (c1077.envAt k g st.data) lim) → Has v.n F v.p st'.data) → Sorted x k v st' := fun {st' F cs S} hl {lim} hok hS hH ↦
    ⟨F, _, h.to hx (F139.good hv _ _) hv.F hl hok fun hp hs ↦
      { g2 := f.g2, g3 := f.g3, g5 := f.g5, g18 := f.g18, g19 := f.g19, srt := hS, kept := .one (by omega), has := hH hs, lt := by omega, g21 := rfl, g25 := h0 }⟩
  have from2 : ∀ {st' F cs S}, (⟨cs, S, .at c1188.i⟩ : Leaf).Holds (c1077.envAt k g st.data) k st' → ∀ {lim}, edgeC 0 σ1077b c1077 c1188 S lim = true → Srt v.T 2 F → v.n % 2 = 0 → v.n ≠ 2 →
      (Same x v.new st.data.dmem st'.data.dmem (InLim (c1077.envAt k g st.data) lim) → Has v.n F v.p st'.data) → Eventually (step1 Host.exe) (Sorted x k v) st' :=
    fun {st' F cs S} hl {lim} hok hS h1 h2 hH ↦ r1188 hp hv _ 2 F st' (Nat.le_refl _) ⟨_, h.to hx (F210.good hv _ _) hv.F hl hok fun hp hs ↦
      { g2 := f.g2, g3 := f.g3, g5 := f.g5, g18 := f.g18, g19 := f.g19, s0 := by decide, lt := by omega, even := by omega, g21 := gp19 16, g22 := gp19 24, g24 := e24, g25 := gp19 8, srt := hS,
        has := hH hs }⟩
  refine h.at2.walk hp w1077 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st' hl ↦ ?_, fun st' hl ↦ .done _ ?_, fun st' hl ↦ ?_, fun st' hl ↦ .done _ ?_, fun st' hl ↦ ?_, fun st' hl ↦ .done _ ?_, trivial⟩
  · have e := isT q2 hl.2.1.1
    have e1 := isT q1 hl.2.1.2.1
    exact r1188 hp hv _ 1 v.T st' (Nat.le_refl _) ⟨_, h.to hx (F210.good hv _ _) hv.F hl c1077b fun hp hs ↦
      { g2 := f.g2, g3 := f.g3, g5 := f.g5, g18 := f.g18, g19 := f.g19, s0 := by decide, lt := by omega, even := by omega, g21 := gp19 8, g22 := gp19 16, g24 := e24, g25 := h0, srt := .one _,
        has := after0 hs (Nat.le_refl _) f.has }⟩
  · have e2 := not_not.mp (isF q2 hl.2.1.1)
    have e1 := isT q1 hl.2.1.2.1
    omega
  · have e := isT (q2) hl.2.1.1
    have e1 := isF q1 hl.2.1.2.2.1
    exact from2 hl c1077c (s2 (by have := isT qs hl.2.1.2.1; omega)) (by omega) e fun hs ↦ after0 hs (Nat.le_refl _) f.has
  · have e := not_not.mp (isF (q2) hl.2.1.1)
    exact scan hl c1077d (by rw [e]; exact s2 (by have := isT qs hl.2.1.2.1; omega)) fun hs ↦ after0 hs (Nat.le_refl _) f.has
  · have e := isT (q2) hl.2.1.1
    have e1 := isF q1 hl.2.1.2.2.1
    exact from2 hl c1077e (sw (by have := isF qs hl.2.1.2.1; omega)) (by omega) e fun hs ↦ hsw hl.1 f1077a f1077b hs
  · have e := not_not.mp (isF (q2) hl.2.1.1)
    exact scan hl c1077f (by rw [e]; exact sw (by have := isF qs hl.2.1.2.1; omega)) fun hs ↦ hsw hl.1 f1077c f1077d hs


end

end

end ProverX64V3Clmul.Whir.LigeroOpen.Order
