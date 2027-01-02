module

public import ProverX64V3Clmul.Whir.EvalSk.Facts
import all ProverX64V3Clmul.Whir.EvalSk.Checks
import ProverAsm.Heavy

/-!
# `eval_sk_at_vks`: the basis vectors

- `putW`: a step that writes some words of a list. `s49`: the layer is filled, by 16, by 4 and one by one.
-/

namespace ProverX64V3Clmul.Whir.EvalSk

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.Open ProverX64V3Clmul.Whir.Open.HeapWalk
open ProverAsm.Runtime hiding setAt byteOf
open ProverX64V3Clmul.Whir.WhirInduceEvalSkAtVks (code)
open ProverX64V3Clmul.KeccakGkr.RowsSums

set_option Elab.async false

public section

section
variable [Host] {x : Fx} {v : Cx} {k : Nat} {g : Nat → BitVec 64} {st st' : MachineState}

/-- **A step writes the words `w + o` to `w + o + c` of a list.** -/
theorem putW {A : Cut2} {new : List (BitVec 64 × Nat)} {S : SState} {p b : BitVec 64} {N n w o c r sz lo hi : Nat} {F : Nat → Nat} (hp : Hp x new st.data) (hc : (p, 8 * N) ∈ new) (hn : n ≤ N)
    (hm : Match (A.envAt k g st.data) S st'.data) (hb : (A.regions g)[r]? = some (b, sz)) (hj : b = at8 p w) (hlo : lo = 8 * o) (hhi : hi = 8 * (o + c)) (hsz : hi ≤ sz) (hwn : w + o + c ≤ n)
    (hs : Same x new st.data.dmem st'.data.dmem (InLim (A.envAt k g st.data) [(r, lo, hi)])) (hbw : NoWrap b sz)
    (old : ∀ j < n, ¬(w + o ≤ j ∧ j < w + o + c) → wordOf st.data.dmem (at8 p j) 8 = F j)
    (hv : ∀ j < c, ∃ u, (∀ i < 8, findWrite r (8 * (o + j) + i) S.mem = some (u, i)) ∧ u.eval (A.envAt k g st.data) = BitVec.ofNat 64 (F (w + o + j)) ∧ F (w + o + j) < 2 ^ 64) :
    Has n F p st'.data := by
  subst hlo hhi
  have hw := hp.noWrap hc
  have hz := (hp.size hc).2.2.2
  simp only at hz
  refine Has.upd (w := w + o) (k := c) (by unfold NoWrap at hw ⊢; simp only at hw; omega) hwn
    (fun i hi hW ↦ hs _ (.inr (.inr ⟨_, hc, inRange_lt (a := p) (by show i < 8 * N; omega)⟩)) hW) (fun q hq ↦ ?_) old fun j hj' ↦ ?_
  · obtain ⟨i, h1, h2, rfl⟩ := inLim_win hq hb hbw hsz
    refine ⟨i - 8 * o, by omega, ?_⟩
    rw [hj, shift_add]
    congr 2; omega
  · obtain ⟨u, hf, hu, hl⟩ := hv j hj'
    have := (HAt.wroteW hm hb (o := 8 * (o + j)) (by omega) hf).2
    rw [hu, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl, hj, shift_add] at this
    rw [show 8 * (w + o + j) = 8 * w + 8 * (o + j) by omega]
    exact this

omit [Host] in
theorem Has.take {n m : Nat} {F : Nat → Nat} {p : BitVec 64} {d : MachineData} (h : Has n F p d) (hm : m ≤ n) : Has m F p d := fun j hj ↦ h j (by omega)

/-- A word of a cut's region, by its place. -/
theorem readO {A : Cut2} {r sz o w n : Nat} {b p : BitVec 64} {F : Nat → Nat} (hb : (A.regions g)[r]? = some (b, sz)) (hj : b = at8 p w) (h : Has n F p st.data) (hin : w + o < n) :
    (Sym.load r (8 * o) 8).eval (A.envAt k g st.data) = BitVec.ofNat 64 (F (w + o)) := by
  rw [← h _ hin]
  refine (load_reg hb).trans ?_
  rw [hj, shift_add, show 8 * w + 8 * o = 8 * (w + o) by omega]

/-! ## Numbers -/

section
omit [Host]
variable [Kraken.Labels] {E : Env} {a : Sym} {m : Nat}

theorem nv_dec (h : a.eval E = BitVec.ofNat 64 m) (h1 : 1 ≤ m) (h2 : m < 2 ^ 64) : (Sym.bin .add .W64 a (.lit 18446744073709551615)).eval E = BitVec.ofNat 64 (m - 1) := by
  refine (nv_add h (nv_lit _)).trans (BitVec.eq_of_toNat_eq ?_)
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem nv_m16 (h : a.eval E = BitVec.ofNat 64 m) (hm : m < 64) : (Sym.bin .and .W64 a (.lit 18446744073709551600)).eval E = BitVec.ofNat 64 (m / 16 * 16) :=
  (nv_and h (by decide) (by decide)).trans (num_eq ((by decide : ∀ m < 64, m &&& 18446744073709551600 = m / 16 * 16) m hm))

theorem nv_m4 (h : a.eval E = BitVec.ofNat 64 m) (hm : m < 64) : (Sym.bin .and .W64 a (.lit 18446744073709551612)).eval E = BitVec.ofNat 64 (m / 4 * 4) :=
  (nv_and h (by decide) (by decide)).trans (num_eq ((by decide : ∀ m < 64, m &&& 18446744073709551612 = m / 4 * 4) m hm))

/-- A lane of the vector of basis vectors. -/
theorem nv_sl (h : a.eval E = BitVec.ofNat 64 m) (hm : m < 64) : (sl a).eval E = BitVec.ofNat 64 (2 ^ m) := by
  have h63 : (Sym.bin .and .W64 a (.lit 63)).eval E = BitVec.ofNat 64 m :=
    (nv_and h (by decide) (by decide)).trans (num_eq (by rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hm]))
  refine (nv_ite (nv_lt h63 (nv_lit 64) (by omega) (by decide)) (nv_shlv (nv_lit 1) h63 hm) (nv_lit 0)).trans (num_eq ?_)
  rw [ite_eq_left hm, Nat.one_mul]

omit [Kraken.Labels] in
theorem pow_lt {m : Nat} (h : m < 64) : 2 ^ m < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) h

end

/-! ## The first layer -/

/-- At a cut with both buffers. -/
abbrev AtT (x : Fx) (k : Nat) (v : Cx) (c : Cut2) (F : (Nat → BitVec 64) → MachineData → Prop) (st : MachineState) : Prop := ∃ g, HAt x k c v.two F g st

/-- The ghosts that stay. -/
@[expose] def keptG : List Nat := [4, 5, 18, 19, 20, 34, 35, 40, 41, 42, 43, 44, 45, 46, 47, 48]

omit [Host] in
/-- The values stay when the layer is written. -/
theorem B2.keep [Kraken.Labels] {c : Nat} {d d' : MachineData} {W : BitVec 64 → Prop} {g g' : Nat → BitVec 64} (h : B2 x v c g d) (hc : c ≤ v.n + 1) (hs : Same x v.two d.dmem d'.dmem W)
    (hW : ∀ q, InRange v.sb.1 v.sb.2 q → ¬ W q) (hg : AllOf (fun j ↦ g' j = g j) keptG) : B2 x v c g' d' := by
  obtain ⟨e4, e5, e18, e19, e20, e34, e35, e40, e41, e42, e43, e44, e45, e46, e47, e48, -⟩ := hg
  exact { ro := by rw [e18, e34, e35, e40, e41, e42, e43, e44, e45, e46, e47, e48]; exact h.ro, g4 := e4.trans h.g4, g5 := e5.trans h.g5, g19 := e19.trans h.g19, al1 := h.al1, n0 := h.n0,
          g20 := e20.trans h.g20, ne := h.ne, hasS := Has.keep h.hasS hs (sb_mem v) hc hW }

/-- A range of a part of the layer is off the values. -/
theorem offL (hp : Hp x v.two st.data) (hne : v.sb ≠ v.lb) {A : Cut2} {r w c lo hi sz : Nat} {b : BitVec 64} (hb : (A.regions g)[r]? = some (b, sz)) (hj : b = at8 v.lp w) (hz : sz = 8 * c) (h0 : 0 < c)
    (hw : w + c ≤ v.n) (hi' : hi ≤ sz) : ∀ q, InRange v.sb.1 v.sb.2 q → ¬ InLim (A.envAt k g st.data) [(r, lo, hi)] q :=
  offW hp (sb_mem v) (lb_mem v) hne (env := A.envAt k g st.data) hb ⟨8 * w, hj, by show 8 * w + sz ≤ 8 * v.n; omega, by omega⟩ hi'

/-- A part of the layer does not wrap. -/
theorem wrapL (hp : Hp x v.two st.data) {w c : Nat} {b : BitVec 64} (hj : b = at8 v.lp w) (h0 : 0 < c) (hw : w + c ≤ v.n) : NoWrap b (8 * c) :=
  Part.noWrap (c := v.lb) ⟨8 * w, hj, by show 8 * w + 8 * c ≤ 8 * v.n; omega, by omega⟩ (hp.noWrap (lb_mem v))

/-- **One by one.** -/
theorem r123 (hp : Placed code k) (hv : Ok' x v) : ∀ m a st, v.n - a ≤ m → AtT x k v c123 (F123 x v a) st → Eventually (step1 Host.exe) (fun st' ↦ AtT x k v c131 (F131 x v) st') st :=
  fun m a st hm ⟨g, h⟩ ↦ by
    have f := h.p
    have hlt := f.lt; have hn := hv.n
    have q := nv_not (nv_eq (E := c123.envAt k g st.data) (gv f.g4) (nv_add (gv f.g24) (nv_lit 1)) (by omega) (by omega))
    have hF : ∀ {st' : MachineState}, Match (c123.envAt k g st.data) w123.S0 st'.data → Same x v.two st.data.dmem st'.data.dmem (InLim (c123.envAt k g st.data) [(13, 0, 8)]) →
        B2 x v 1 (gOf [(23, av 23 1), (24, av 24 1), (30, wd 20 (av 23 1))] (c123.envAt k g st.data)) st'.data ∧ Has (a + 1) (fun m ↦ 2 ^ (m + 1)) v.lp st'.data := fun hm hs ↦ by
      refine ⟨f.toB2.keep (by omega) hs (offL h.hp f.ne (r := 13) rfl f.g30 (c := 1) rfl (by decide) (by omega) (by decide)) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩, ?_⟩
      refine putW h.hp (lb_mem v) (N := v.n) (w := a) (o := 0) (c := 1) (by omega) hm (r := 13) rfl f.g30 rfl rfl (by decide) (by omega) hs (wrapL h.hp f.g30 (c := 1) (by decide) (by omega))
        (fun j hj hj' ↦ f.hasL j (by omega)) fun j hj ↦ ?_
      obtain rfl : j = 0 := by omega
      refine ⟨_, f123, ?_, pow_lt (by omega)⟩
      refine (nv_shlv (nv_lit 1) ((nv_trunc (gv f.g24)).trans (num_eq (Nat.mod_eq_of_lt (by omega)))) (by omega)).trans (num_eq ?_)
      rw [Nat.one_mul]
    refine h.at2.walk hp w123 ⟨trivial, trivial, trivial⟩ ⟨fun st' hl ↦ ?_, fun st' hl ↦ ?_, trivial⟩
    · have e := isT q hl.2.1.1
      match m with
      | 0 => omega
      | m + 1 =>
        refine r123 hp hv m (a + 1) st' (by omega) ⟨_, h.to hv.ok (F123.good hv _) hv.F hl e123a fun hp1 hs ↦ ?_⟩
        obtain ⟨h1, h2⟩ := hF hl.1 hs
        exact { toB2 := h1, hasL := h2, lt := by omega, g23 := nv_add (gv f.g23) (nv_lit 1), g24 := nv_add (gv f.g24) (nv_lit 1), g30 := gp8 f.g20 (nv_add (gv f.g23) (nv_lit 1)) }
    · have e := not_not.mp (isF q hl.2.1.1)
      refine .done _ ⟨_, h.to hv.ok (F131.good hv) hv.F hl e123b fun hp1 hs ↦ ?_⟩
      obtain ⟨h1, h2⟩ := hF hl.1 hs
      have e1 : a + 1 = v.n - 1 := by omega
      exact { toB2 := { h1 with }, hasL := e1 ▸ h2, g23 := e1 ▸ nv_add (gv f.g23) (nv_lit 1), g30 := e1 ▸ gp8 f.g20 (nv_add (gv f.g23) (nv_lit 1)) }

/-- The writes of a pass by `w`. -/
theorem fillW {A : Cut2} {S : SState} {w a M sz : Nat} (hv : Ok' x v) (hpx : Hp x v.two st.data) (f : Fv x v w a M g st.data) (hw : 0 < w) (hz : sz = 8 * w)
    (hb : (A.regions g)[13]? = some (g 30, sz)) (hm : Match (A.envAt k g st.data) S st'.data)
    (hs : Same x v.two st.data.dmem st'.data.dmem (InLim (A.envAt k g st.data) [(13, 0, sz)]))
    (hf : ∀ j < w, ∃ u, (∀ t < 8, findWrite 13 (8 * j + t) S.mem = some (u, t)) ∧ u.eval (A.envAt k g st.data) = BitVec.ofNat 64 (2 ^ (a + j + 1))) :
    (∀ {g'}, AllOf (fun j ↦ g' j = g j) keptG → B2 x v 1 g' st'.data) ∧ Has (a + w) (fun m ↦ 2 ^ (m + 1)) v.lp st'.data := by
  have hle := f.le; have h0 := f.n0; have hn := hv.n
  have hM : M ≤ v.n - 1 := f.top ▸ Nat.div_mul_le_self _ _
  refine ⟨fun hg ↦ f.toB2.keep (by omega) hs (offL hpx f.ne hb f.g30 hz hw (by omega) (Nat.le_refl _)) hg, ?_⟩
  refine putW hpx (lb_mem v) (N := v.n) (w := a) (o := 0) (c := w) (by omega) hm hb f.g30 rfl (by omega) (Nat.le_refl _) (by omega) hs (by rw [hz]; exact wrapL hpx f.g30 hw (by omega))
    (fun j hj hj' ↦ f.hasL j (by omega)) fun j hj ↦ ?_
  obtain ⟨u, h1, h2⟩ := hf j hj
  refine ⟨u, by rw [Nat.zero_add]; exact h1, h2.trans (num_eq (by simp only [Nat.add_zero])), pow_lt (by omega)⟩

/-- **By 4.** -/
theorem r112 (hp : Placed code k) (hv : Ok' x v) {M : Nat} : ∀ m a st, M - a ≤ m → AtT x k v c112 (Fv x v 4 a M) st → Eventually (step1 Host.exe) (fun st' ↦ AtT x k v c131 (F131 x v) st') st :=
  fun m a st hm ⟨g, h⟩ ↦ by
    have f := h.p
    have hle := f.le; have hn := hv.n; have h0 := f.n0; have htop := f.top; have hmd := f.md
    have q1 := nv_not (nv_eq (E := c112.envAt k g st.data) (gv f.g23) (nv_add (nv_lit 4) (gv f.g25)) (by omega) (by omega))
    have q2 := nv_eq (E := c112.envAt k g st.data) (gv f.g24) (gv f.g23) (by omega) (by omega)
    have hw : ∀ {S : SState}, (∀ j < 4, ∀ t < 8, findWrite 13 (8 * j + t) S.mem = some (sl (.var (26 + j)), t)) →
        ∀ j < 4, ∃ u, (∀ t < 8, findWrite 13 (8 * j + t) S.mem = some (u, t)) ∧ u.eval (c112.envAt k g st.data) = BitVec.ofNat 64 (2 ^ (a + j + 1)) := fun hf j hj ↦ by
      refine ⟨_, hf j hj, nv_sl ?_ (by omega)⟩
      match j, hj with
      | 0, _ => exact f.g26
      | 1, _ => exact f.g27
      | 2, _ => exact f.g28
      | 3, _ => exact f.g29
    refine h.at2.walk hp w112 ⟨trivial, trivial, trivial, trivial⟩ ⟨fun st' hl ↦ ?_, fun st' hl ↦ ?_, fun st' hl ↦ ?_, trivial⟩
    · have e := isT q1 hl.2.1.1
      match m with
      | 0 => omega
      | m + 1 =>
        refine r112 hp hv (M := M) m (a + 4) st' (by omega) ⟨_, h.to hv.ok (Fv.good112 hv _ _) hv.F hl e112a fun hp1 hs ↦ ?_⟩
        obtain ⟨h1, h2⟩ := fillW hv h.hp f (by decide) rfl rfl hl.1 hs (hw f112a)
        have hi : (va 4 25).eval (c112.envAt k g st.data) = BitVec.ofNat 64 (a + 4) := (nv_add (nv_lit 4) (gv f.g25)).trans (num_eq (Nat.add_comm _ _))
        exact { toB2 := h1 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩, hasL := h2, le := by omega, top := f.top, md := by omega, g23 := f.g23, g24 := f.g24, g25 := hi, g26 := (nv_add (gv f.g26) (nv_lit 4)).trans (num_eq (by omega)),
                g27 := (nv_add (gv f.g27) (nv_lit 4)).trans (num_eq (by omega)), g28 := (nv_add (gv f.g28) (nv_lit 4)).trans (num_eq (by omega)),
                g29 := (nv_add (gv f.g29) (nv_lit 4)).trans (num_eq (by omega)), g30 := gp8 f.g20 hi }
    · have e := not_not.mp (isF q1 hl.2.1.2.1)
      have e2 := isT q2 hl.2.1.1
      refine .done _ ⟨_, h.to hv.ok (F131.good hv) hv.F hl e112b fun hp1 hs ↦ ?_⟩
      obtain ⟨h1, h2⟩ := fillW hv h.hp f (by decide) rfl rfl hl.1 hs (hw f112b)
      exact { toB2 := h1 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩, hasL := Has.take h2 (by omega), g23 := e2 ▸ f.g23, g30 := e2 ▸ gp8 f.g20 (gv f.g23) }
    · have e := not_not.mp (isF q1 hl.2.1.2.1)
      have e2 := isF q2 hl.2.1.1
      refine r123 hp hv _ M st' (Nat.le_refl _) ⟨_, h.to hv.ok (F123.good hv _) hv.F hl e112c fun hp1 hs ↦ ?_⟩
      obtain ⟨h1, h2⟩ := fillW hv h.hp f (by decide) rfl rfl hl.1 hs (hw f112b)
      exact { toB2 := h1 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩, hasL := Has.take h2 (by omega), lt := by omega, g23 := f.g23, g24 := nv_add (gv f.g23) (nv_lit 1), g30 := gp8 f.g20 (gv f.g23) }

theorem s100 (hp : Placed code k) (hv : Ok' x v) {a : Nat} (h : HAt x k c100 v.two (F100 x v a) g st) : Eventually (step1 Host.exe) (fun st' ↦ AtT x k v c131 (F131 x v) st') st := by
  have f := h.p
  have hle := f.le; have hn := hv.n; have h0 := f.n0; have hmd := f.md
  refine h.at2.walk hp w100 ⟨trivial, trivial⟩ ⟨fun st' hl ↦ ?_, trivial⟩
  refine r112 hp hv (M := (v.n - 1) / 4 * 4) _ a st' (Nat.le_refl _) ⟨_, h.to hv.ok (Fv.good112 hv _ _) hv.F hl e100 fun hp1 hs ↦ ?_⟩
  exact { toB2 := f.toB2.keep (by omega) hs (fun _ _ ↦ noW) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩, hasL := Has.keep f.hasL hs (lb_mem v) (by omega) fun _ _ ↦ noW, le := by omega, top := rfl, md := hmd,
          g23 := nv_m4 (gv f.g24) (by omega), g24 := f.g24, g25 := f.g23, g26 := f.g25, g27 := (nv_add (gv f.g25) (nv_lit 1)).trans (num_eq (by omega)), g28 := (nv_add (gv f.g25) (nv_lit 2)).trans (num_eq (by omega)), g29 := (nv_add (gv f.g25) (nv_lit 3)).trans (num_eq (by omega)),
          g30 := gp8 f.g20 (gv f.g23) }

/-- **By 16.** -/
theorem r76 (hp : Placed code k) (hv : Ok' x v) {M : Nat} : ∀ m a st, M - a ≤ m → AtT x k v c76 (Fv x v 16 a M) st → Eventually (step1 Host.exe) (fun st' ↦ AtT x k v c131 (F131 x v) st') st :=
  fun m a st hm ⟨g, h⟩ ↦ by
    have f := h.p
    have hle := f.le; have hn := hv.n; have h0 := f.n0; have htop := f.top; have hmd := f.md
    have q1 := nv_not (nv_eq (E := c76.envAt k g st.data) (gv f.g23) (nv_add (nv_lit 16) (gv f.g25)) (by omega) (by omega))
    have q2 := nv_eq (E := c76.envAt k g st.data) (gv f.g24) (gv f.g23) (by omega) (by omega)
    have h12 : (v.n - 1) &&& 12 = 0 ↔ (v.n - 1) % 16 < 4 := (by decide : ∀ m < 64, m &&& 12 = 0 ↔ m % 16 < 4) (v.n - 1) (by omega)
    have q3 := nv_eq8 (E := c76.envAt k g st.data) (nv_and (w := .W8) (m := 12) (gv f.g24) (by decide) (by decide)) (nv_lit 0) (Nat.lt_of_le_of_lt Nat.and_le_left (by omega)) (by decide)
    have hw : ∀ {S : SState}, (∀ j < 16, ∀ t < 8, findWrite 13 (8 * j + t) S.mem = some (s16 j, t)) →
        ∀ j < 16, ∃ u, (∀ t < 8, findWrite 13 (8 * j + t) S.mem = some (u, t)) ∧ u.eval (c76.envAt k g st.data) = BitVec.ofNat 64 (2 ^ (a + j + 1)) := fun hf j hj ↦ by
      refine ⟨_, hf j hj, nv_sl ?_ (by omega)⟩
      have hg : ∀ i < 4, (Sym.var (26 + i)).eval (c76.envAt k g st.data) = BitVec.ofNat 64 (a + i + 1) := fun i hi ↦ by
        match i, hi with
        | 0, _ => exact f.g26
        | 1, _ => exact f.g27
        | 2, _ => exact f.g28
        | 3, _ => exact f.g29
      split
      · exact hg j (by assumption)
      · exact (nv_add (hg (j % 4) (by omega)) (nv_lit _)).trans (num_eq (by omega))
    refine h.at2.walk hp w76 ⟨trivial, trivial, trivial, trivial, trivial⟩ ⟨fun st' hl ↦ ?_, fun st' hl ↦ ?_, fun st' hl ↦ ?_, fun st' hl ↦ ?_, trivial⟩
    · have e := isT q1 hl.2.1.1
      match m with
      | 0 => omega
      | m + 1 =>
        refine r76 hp hv (M := M) m (a + 16) st' (by omega) ⟨_, h.to hv.ok (Fv.good76 hv _ _) hv.F hl e76a fun hp1 hs ↦ ?_⟩
        obtain ⟨h1, h2⟩ := fillW hv h.hp f (by decide) rfl rfl hl.1 hs (hw f76a)
        have hi : (va 16 25).eval (c76.envAt k g st.data) = BitVec.ofNat 64 (a + 16) := (nv_add (nv_lit 16) (gv f.g25)).trans (num_eq (Nat.add_comm _ _))
        exact { toB2 := h1 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩, hasL := h2, le := by omega, top := f.top, md := by omega, g23 := f.g23, g24 := f.g24, g25 := hi, g26 := (nv_add (gv f.g26) (nv_lit 16)).trans (num_eq (by omega)),
                g27 := (nv_add (gv f.g27) (nv_lit 16)).trans (num_eq (by omega)), g28 := (nv_add (gv f.g28) (nv_lit 16)).trans (num_eq (by omega)),
                g29 := (nv_add (gv f.g29) (nv_lit 16)).trans (num_eq (by omega)), g30 := gp8 f.g20 hi }
    · have e := not_not.mp (isF q1 hl.2.1.2.1)
      have e2 := isT q2 hl.2.1.1
      refine .done _ ⟨_, h.to hv.ok (F131.good hv) hv.F hl e76b fun hp1 hs ↦ ?_⟩
      obtain ⟨h1, h2⟩ := fillW hv h.hp f (by decide) rfl rfl hl.1 hs (hw f76b)
      exact { toB2 := h1 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩, hasL := Has.take h2 (by omega), g23 := e2 ▸ f.g23, g30 := e2 ▸ gp8 f.g20 (gv f.g23) }
    · have e := not_not.mp (isF q1 hl.2.1.2.2.1)
      have e2 := isF q2 hl.2.1.2.1
      refine r123 hp hv _ M st' (Nat.le_refl _) ⟨_, h.to hv.ok (F123.good hv _) hv.F hl e76c fun hp1 hs ↦ ?_⟩
      obtain ⟨h1, h2⟩ := fillW hv h.hp f (by decide) rfl rfl hl.1 hs (hw f76c)
      exact { toB2 := h1 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩, hasL := Has.take h2 (by omega), lt := by omega, g23 := f.g23, g24 := nv_add (gv f.g23) (nv_lit 1), g30 := gp8 f.g20 (gv f.g23) }
    · have e := not_not.mp (isF q1 hl.2.1.2.2.1)
      have e3 := mt h12.mpr (isF q3 hl.2.1.1)
      refine s100 hp hv (a := M) (h.to hv.ok (F100.good hv _) hv.F hl e76d fun hp1 hs ↦ ?_)
      obtain ⟨h1, h2⟩ := fillW hv h.hp f (by decide) rfl rfl hl.1 hs (hw f76c)
      exact { toB2 := h1 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩, hasL := Has.take h2 (by omega), le := by omega, md := by omega, g23 := f.g23, g24 := f.g24, g25 := nv_add (gv f.g23) (nv_lit 1) }

/-- **The layer's words but the last**, of two or more. -/
theorem s49 (hp : Placed code k) (hv : Ok' x v) (h : HAt x k c49 v.two (B2 x v 1) g st) (h2 : 2 ≤ v.n) : Eventually (step1 Host.exe) (fun st' ↦ AtT x k v c131 (F131 x v) st') st := by
  have f := h.p
  have hn := hv.n
  have g4 : (Sym.var 4).eval (c49.envAt k g st.data) = BitVec.ofNat 64 v.n := gv f.g4
  have q17 := nv_not (nv_lt g4 (nv_lit 17) (by omega) (by decide))
  have q5 := nv_not (nv_lt g4 (nv_lit 5) (by omega) (by decide))
  have hnm : nm.eval (c49.envAt k g st.data) = BitVec.ofNat 64 (v.n - 1) := nv_dec g4 (by omega) (by omega)
  have none : ∀ {d : MachineData}, Has 0 (fun m ↦ 2 ^ (m + 1)) v.lp d := fun _ h ↦ absurd h (Nat.not_lt_zero _)
  refine h.at2.walk hp w49 ⟨trivial, trivial, trivial, trivial⟩ ⟨fun st' hl ↦ ?_, fun st' hl ↦ ?_, fun st' hl ↦ ?_, trivial⟩
  · have e := isT q17 hl.2.1.1
    refine r76 hp hv (M := (v.n - 1) / 16 * 16) _ 0 st' (Nat.le_refl _) ⟨_, h.to hv.ok (Fv.good76 hv _ _) hv.F hl e49a fun hp1 hs ↦ ?_⟩
    exact { toB2 := f.keep (by omega) hs (fun _ _ ↦ noW) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩, hasL := none, le := by omega, top := rfl, md := Nat.dvd_zero _, g23 := nv_m16 hnm (by omega), g24 := hnm, g25 := rfl,
            g26 := rfl, g27 := rfl, g28 := rfl, g29 := rfl, g30 := f.g20.trans (at8_zero _) }
  · have e := isT q5 hl.2.1.2.1
    refine s100 hp hv (a := 0) (h.to hv.ok (F100.good hv _) hv.F hl e49b fun hp1 hs ↦ ?_)
    exact { toB2 := f.keep (by omega) hs (fun _ _ ↦ noW) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩, hasL := none, le := by omega, md := Nat.dvd_zero _, g23 := rfl, g24 := hnm, g25 := rfl }
  · refine r123 hp hv _ 0 st' (Nat.le_refl _) ⟨_, h.to hv.ok (F123.good hv _) hv.F hl e49c fun hp1 hs ↦ ?_⟩
    exact { toB2 := f.keep (by omega) hs (fun _ _ ↦ noW) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩, hasL := none, lt := by omega, g23 := rfl, g24 := rfl, g30 := f.g20.trans (at8_zero _) }

end

end

end ProverX64V3Clmul.Whir.EvalSk
