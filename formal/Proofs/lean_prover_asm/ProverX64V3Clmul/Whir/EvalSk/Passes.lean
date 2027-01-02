module

public import ProverX64V3Clmul.Whir.EvalSk.Steps
import all ProverX64V3Clmul.Whir.EvalSk.Checks
import ProverAsm.Heavy

/-!
# `eval_sk_at_vks`: the passes

- `s131`: the last basis vector. `r178`: the loop of one pass. `s148`: a pass. `r148`: all passes, to the cut before the return.
-/

namespace ProverX64V3Clmul.Whir.EvalSk

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.Open ProverX64V3Clmul.Whir.Open.HeapWalk
open ProverAsm.Runtime hiding setAt byteOf
open ProverX64V3Clmul.Whir.WhirInduceEvalSkAtVks (code)
open ProverX64V3Clmul.KeccakGkr.RowsSums
open ProverAsm.Model.Whir.Induce (vanAt basisK)

set_option Elab.async false

public section

section
variable [Host] {x : Fx} {v : Cx} {k : Nat} {g : Nat → BitVec 64} {st st' : MachineState}

/-- **The last basis vector.** -/
theorem s131 (hp : Placed code k) (hv : Ok' x v) (h : HAt x k c131 v.two (F131 x v) g st) : Eventually (step1 Host.exe) (fun st' ↦ AtT x k v c148 (F148 x v 0) st') st := by
  have f := h.p
  have hn := hv.n; have h0 := f.n0
  refine h.at2.walk hp w131 ⟨trivial, trivial⟩ ⟨fun st' hl ↦ .done _ ⟨_, h.to hv.ok (F148.good hv 0) hv.F hl e131 fun hp1 hs ↦ ?_⟩, trivial⟩
  have hL : Has v.n (fun m ↦ 2 ^ (m + 1)) v.lp st'.data := by
    refine putW h.hp (lb_mem v) (N := v.n) (w := v.n - 1) (o := 0) (c := 1) (Nat.le_refl _) hl.1 (r := 13) rfl f.g30 rfl rfl (by decide) (by omega) hs (wrapL h.hp f.g30 (c := 1) (by decide) (by omega))
      (fun j hj hj' ↦ f.hasL j (by omega)) fun j hj ↦ ?_
    obtain rfl : j = 0 := by omega
    refine ⟨_, f131, (nv_shlv (nv_lit 1) (gv f.g4) (by omega)).trans (num_eq ?_), pow_lt (by omega)⟩
    rw [Nat.one_mul]
    congr 1; omega
  have e1 : v.n - 1 + 1 = v.n := by omega
  exact { toB2 := f.toB2.keep (by omega) hs (offL h.hp f.ne (r := 13) rfl f.g30 (c := 1) rfl (by decide) (by omega) (by decide)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩, lt := h0, g23 := f.g23, g24 := f.g4
          g33 := (nv_add (gv f.g23) (nv_lit 1)).trans (num_eq e1), hasL := hL.congr fun j hj ↦ lay_zero (by omega), g25 := rfl, g30 := f.g19.trans (at8_zero _) }

/-- **A pass's loop.** -/
theorem r178 (hp : Placed code k) (hv : Ok' x v) {i : Nat} : ∀ m j st, v.n - j ≤ m → AtT x k v c178 (F178 x v i j) st → Eventually (step1 Host.exe) (fun st' ↦ AtT x k v c144 (F144 x v i) st') st :=
  fun m j st hm ⟨g, h⟩ ↦ by
    have f := h.p
    have hn := hv.n; have hlt := f.lt; have hj := f.jl
    have q1 := nv_eq (E := c178.envAt k g st.data) (gv f.g23) (gv f.g21) (by omega) (by omega)
    have hj1 : (av 21 1).eval (c178.envAt k g st.data) = BitVec.ofNat 64 (j + 1) := nv_add (gv f.g21) (nv_lit 1)
    have q2 := nv_not (nv_eq (E := c178.envAt k g st.data) (gv f.g32) hj1 (by omega) (by omega))
    have hL : ∀ {st' : MachineState}, Match (c178.envAt k g st.data) w178.S1 st'.data → Same x v.two st.data.dmem st'.data.dmem (InLim (c178.envAt k g st.data) [(13, 0, 8)]) →
        Has (v.n - i) (lay i (j + 1)) v.lp st'.data ∧ ∀ {g'}, AllOf (fun j ↦ g' j = g j) keptG → B2 x v (i + 2) g' st'.data := fun hm hs ↦ by
      refine ⟨?_, fun hg ↦ f.toB2.keep (by omega) hs (offL h.hp f.ne (r := 13) rfl f.g30 (c := 2) rfl (by decide) (by omega) (by decide)) hg⟩
      refine putW h.hp (lb_mem v) (N := v.n) (w := j) (o := 0) (c := 1) (by omega) hm (r := 13) rfl f.g30 rfl rfl (by decide) (by omega) hs (wrapL h.hp f.g30 (c := 2) (by decide) (by omega))
        (fun m hm hm' ↦ (f.hasL m hm).trans ?_) fun t ht ↦ ?_
      · unfold lay
        by_cases hc : m < j
        · rw [ite_eq_left hc, ite_eq_left (by omega)]
        · rw [ite_eq_right hc, ite_eq_right (by omega)]
      · obtain rfl : t = 0 := by omega
        refine ⟨_, f178, ?_, num_lt _⟩
        have hr := readO (A := c178) (k := k) (g := g) (r := 13) (sz := 16) (o := 1) rfl f.g30 f.hasL hj
        have e1 : lay i j (j + 1) = num (vanAt i (basisK (i + 2 + j))) := by
          unfold lay
          rw [ite_eq_right (by omega)]
          congr 3; omega
        have e2 : lay i (j + 1) (j + 0 + 0) = num (vanAt (i + 1) (basisK (i + 2 + j))) := by
          unfold lay
          rw [ite_eq_left (by omega)]
          rfl
        rw [e1] at hr
        rw [eval_nxS, show (Sym.load 13 8 8).eval (c178.envAt k g st.data) = _ from hr, gv (E := c178.envAt k g st.data) f.g31, e2]
        exact num_step i _
    refine h.at2.walk hp w178 ⟨trivial, trivial, trivial, trivial⟩ ⟨fun st' hl ↦ ?_, fun st' hl ↦ ?_, fun st' hl ↦ ?_, trivial⟩
    · have := isT q1 hl.2.1.1; omega
    · have e := isT q2 hl.2.1.1
      match m with
      | 0 => omega
      | m + 1 =>
        refine r178 hp hv (i := i) m (j + 1) st' (by omega) ⟨_, h.to hv.ok (F178.good hv _ _) hv.F hl e178a fun hp1 hs ↦ ?_⟩
        obtain ⟨h1, h2⟩ := hL hl.1 hs
        exact { toB2 := h2 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩, lt := hlt, g23 := f.g23, g24 := f.g24, g33 := f.g33, hasL := h1, jl := by omega, g25 := f.g25, g32 := f.g32, g21 := hj1, g31 := f.g31, g30 := gp8 f.g20 hj1 }
    · have e := not_not.mp (isF q2 hl.2.1.1)
      refine .done _ ⟨_, h.to hv.ok (F144.good hv _) hv.F hl e178b fun hp1 hs ↦ ?_⟩
      obtain ⟨h1, h2⟩ := hL hl.1 hs
      exact { toB2 := h2 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩, lt := hlt, g23 := f.g23, g24 := f.g24, g33 := f.g33, g25 := f.g25
              hasL := (Has.take h1 (m := v.n - (i + 1)) (by omega)).congr fun m hm ↦ by rw [lay_next hm, e] }

/-- **A pass.** -/
theorem s148 (hp : Placed code k) (hv : Ok' x v) {i : Nat} (h : HAt x k c148 v.two (F148 x v i) g st) : Eventually (step1 Host.exe) (fun st' ↦ AtT x k v c144 (F144 x v i) st') st := by
  have f := h.p
  have hn := hv.n; have hlt := f.lt
  have g24 : (Sym.var 24).eval (c148.envAt k g st.data) = BitVec.ofNat 64 (v.n - i) := gv f.g24
  have g33 : (Sym.var 33).eval (c148.envAt k g st.data) = BitVec.ofNat 64 v.n := gv f.g33
  have q0 := nv_eq ((nv_and2 g24 g24).trans (num_eq (Nat.and_self _))) (nv_lit 0) (by omega) (by decide)
  have q3 := nv_eq ((nv_and2 g33 g33).trans (num_eq (Nat.and_self _))) (nv_lit 0) (by omega) (by decide)
  have q1 := nv_not (nv_lt (E := c148.envAt k g st.data) (gv f.g25) (gv f.g4) (by omega) (by omega))
  have q4 := nv_eq g24 (nv_lit 1) (by omega) (by decide)
  have hi1 : (av 25 1).eval (c148.envAt k g st.data) = BitVec.ofNat 64 (i + 1) := nv_add (gv f.g25) (nv_lit 1)
  have hw : NoWrap (g 30) 16 := Part.noWrap (c := v.sb) ⟨8 * i, f.g30, by show 8 * i + 16 ≤ 8 * (v.n + 1); omega, by decide⟩ (h.hp.noWrap (sb_mem v))
  have hS : ∀ {S : SState} {st' : MachineState}, (∀ t < 8, findWrite 14 (8 + t) S.mem = some (nxS (.load 14 0 8) (.load 13 0 8), t)) → Match (c148.envAt k g st.data) S st'.data → Same x v.two st.data.dmem st'.data.dmem (InLim (c148.envAt k g st.data) [(14, 8, 16)]) →
      (∀ {g'}, AllOf (fun j ↦ g' j = g j) keptG → B2 x v (i + 2) g' st'.data) ∧ Has (v.n - i) (lay i 0) v.lp st'.data := fun hf hm hs ↦ by
    have hoff : ∀ q, InRange v.lb.1 v.lb.2 q → ¬ InLim (c148.envAt k g st.data) [(14, 8, 16)] q :=
      offW h.hp (lb_mem v) (sb_mem v) f.ne.symm (env := c148.envAt k g st.data) (r := 14) (sz := 16) rfl ⟨8 * i, f.g30, by show 8 * i + 16 ≤ 8 * (v.n + 1); omega, by decide⟩ (Nat.le_refl _)
    refine ⟨fun ⟨e4, e5, e18, e19, e20, e34, e35, e40, e41, e42, e43, e44, e45, e46, e47, e48, _⟩ ↦
      { ro := by rw [e18, e34, e35, e40, e41, e42, e43, e44, e45, e46, e47, e48]; exact f.ro, g4 := e4.trans f.g4, g5 := e5.trans f.g5, g19 := e19.trans f.g19, al1 := f.al1, n0 := f.n0
        g20 := e20.trans f.g20, ne := f.ne, hasS := ?_ }, Has.keep f.hasL hs (lb_mem v) (by omega) hoff⟩
    refine putW h.hp (sb_mem v) (N := v.n + 1) (w := i) (o := 1) (c := 1) (by omega) hm (r := 14) (sz := 16) rfl f.g30 rfl rfl (by decide) (by omega) hs hw (fun j hj hj' ↦ f.hasS j (by omega)) fun t ht ↦ ?_
    obtain rfl : t = 0 := by omega
    refine ⟨_, hf, ?_, num_lt _⟩
    have h1 := readO (A := c148) (k := k) (g := g) (r := 14) (sz := 16) (o := 0) rfl f.g30 f.hasS (by omega)
    have h2 := readO (A := c148) (k := k) (g := g) (r := 13) (sz := 8) (o := 0) rfl (f.g20.trans (at8_zero _)) f.hasL (by omega)
    rw [eval_nxS, show (Sym.load 13 0 8).eval (c148.envAt k g st.data) = _ from h2, show (Sym.load 14 0 8).eval (c148.envAt k g st.data) = _ from h1]
    exact num_step i (i + 1)
  have g31 : (Sym.load 14 0 8).eval (c148.envAt k g st.data) = BitVec.ofNat 64 (sk i) := readO (A := c148) (k := k) (g := g) (r := 14) (sz := 16) (o := 0) rfl f.g30 f.hasS (by omega)
  refine h.at2.walk hp w148 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st' hl ↦ ?_, fun st' hl ↦ ?_, fun st' hl ↦ ?_, fun st' hl ↦ ?_, fun st' hl ↦ ?_, fun st' hl ↦ ?_, trivial⟩
  · have := isT q0 hl.2.1.1; omega
  · have h1 : (_ && _) = true := hl.2.1.1
    have := isT q1 (Bool.and_eq_true_iff.mp h1).1; omega
  · have := isT q1 hl.2.1.1; omega
  · have := isT q3 hl.2.1.1; omega
  · have e := isT q4 hl.2.1.1
    refine .done _ ⟨_, h.to hv.ok (F144.good hv _) hv.F hl e148a fun hp1 hs ↦ ?_⟩
    obtain ⟨h1, h2⟩ := hS f148a hl.1 hs
    exact { toB2 := h1 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩, lt := hlt, g23 := f.g23, g24 := f.g24, g33 := f.g33, hasL := fun j hj ↦ by omega, g25 := hi1 }
  · have e := isF q4 hl.2.1.1
    refine r178 hp hv _ 0 st' (Nat.le_refl _) ⟨_, h.to hv.ok (F178.good hv i 0) hv.F hl e148b fun hp1 hs ↦ ?_⟩
    obtain ⟨h1, h2⟩ := hS f148 hl.1 hs
    exact { toB2 := h1 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩, lt := hlt, g23 := f.g23, g24 := f.g24, g33 := f.g33, hasL := h2, jl := by omega, g25 := hi1, g32 := nv_sub g24 (nv_lit 1) (by omega), g21 := rfl, g31 := g31
            g30 := f.g20.trans (at8_zero _) }

/-- **The passes**, to the cut before the return. -/
theorem r148 (hp : Placed code k) (hv : Ok' x v) : ∀ m i st, v.n - i ≤ m → AtT x k v c148 (F148 x v i) st → Eventually (step1 Host.exe) (fun st' ↦ AtT x k v c200 (B2 x v (v.n + 1)) st') st :=
  fun m i st hm ⟨g, h⟩ ↦ (s148 hp hv h).bind fun st1 ⟨g1, h1⟩ ↦ by
    have f := h1.p
    have hn := hv.n; have hlt := f.lt
    have q := nv_eq (E := c144.envAt k g1 st1.data) (gv f.g25) (gv f.g4) (by omega) (by omega)
    have B : ∀ {c : Nat} {g'} {d : MachineData}, c ≤ i + 2 → Same x v.two st1.data.dmem d.dmem (InLim (c144.envAt k g1 st1.data) []) → AllOf (fun j ↦ g' j = g1 j) keptG → B2 x v c g' d := fun hc hs hg ↦
      B2.keep { toB1 := f.toB1, n0 := f.n0, g20 := f.g20, ne := f.ne, hasS := Has.take f.hasS hc } (by omega) hs (fun _ _ ↦ noW) hg
    refine h1.at2.walk hp w144 ⟨trivial, trivial, trivial⟩ ⟨fun st' hl ↦ ?_, fun st' hl ↦ ?_, trivial⟩
    · have e := isT q hl.2.1.1
      exact .done _ ⟨_, h1.to hv.ok (B2.good200 hv) hv.F hl e144a fun hp1 hs ↦ B (by omega) hs ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩⟩
    · have e := isF q hl.2.1.1
      match m with
      | 0 => omega
      | m + 1 =>
        refine r148 hp hv m (i + 1) st' (by omega) ⟨_, h1.to hv.ok (F148.good hv _) hv.F hl e144b fun hp1 hs ↦ ?_⟩
        exact { toB2 := B (by omega) hs ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩, lt := by omega, g23 := f.g23, g24 := (nv_sub (gv f.g24) (nv_lit 1) (by omega)).trans (num_eq (by omega)), g33 := f.g33
                hasL := Has.keep f.hasL hs (lb_mem v) (by omega) fun _ _ ↦ noW, g25 := f.g25, g30 := gp8 f.g19 (gv f.g25) }

end

end

end ProverX64V3Clmul.Whir.EvalSk
