module

public import ProverX64V3Clmul.Whir.ExtendTable.Zeros
import all ProverX64V3Clmul.Whir.ExtendTable.Checks
import ProverAsm.Heavy

/-!
# `stack_open::basis::extend_table`: the elements by a factor

- `s120`: the list's new length is stored, and the factor's kind chooses the loop.
- `s143`, `s159`, `s187`: an element times an `eq` factor; `s220` by a set bit, `s243` by a clear one. `elems`: all elements.
-/

namespace ProverX64V3Clmul.Whir.ExtendTable

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.Open ProverX64V3Clmul.Whir.Open.HeapWalk
open ProverAsm.Runtime hiding setAt byteOf
open ProverX64V3Clmul.KeccakGkr.RowsSums
open ProverX64V3Clmul.Whir.BasisExtendTable (code)
open ProverX64V3Clmul.Whir.Kernels (acEq acEq_eval net_red outV_eval outA_eval)
open ProverX64V3Clmul.Whir.ChunkWalk (sh2_eval shN_eval)
open ProverAsm.Field.Lanes (red)
open ProverAsm.Model.Whir.StackOpen (Factor)
open LeanVM.Parameters

set_option Elab.async false

public section

section
variable [Host] {x : Fx} {v : Cx} {k : Nat} {w : BitVec 64 × Nat} {g : Nat → BitVec 64} {st : MachineState} {i j o : Nat} {p : E} {d : MachineData}

/-! ## The cuts -/

theorem Ew.regs (hv : Ok' x v) (h : Ew v w o i j g d) (hp : Hp x (blk w) d) {B : Cut2} (hs : Shape L [] [] [(5, 24), (50, 24), (51, 24)] B) : HeapWalk.Regs x B (blk w) g := by
  have := nums hv h.lt; have := h.room; have := h.jlt
  exact reg3 hv h.toBase hp hs h.g50 h.g51 (by omega) (by omega)

/-- The places of the two elements, as the loop has them. -/
theorem Ew.al (h : Ew v w o i j g d) {B : Cut2} (h4 : (B.regions g)[4]? = some (g 50, 24)) (h5 : (B.regions g)[5]? = some (g 51, 24)) :
    (key 45 25).eval (B.envAt k g d) = (B.envAt k g d).base 4 + BitVec.ofInt 64 (o : Int) ∧ (key 45 46).eval (B.envAt k g d) = (B.envAt k g d).base 5 + BitVec.ofInt 64 (o : Int) :=
  ⟨alA h4 (pv_add (E := B.envAt k g d) (a := .var 45) h.g45 (gv h.g25)) h.g50 (by omega), alA h5 (pv_add (E := B.envAt k g d) (a := .var 45) h.g45 (gv h.g46)) h.g51 (by omega)⟩

theorem F143.good (hv : Ok' x v) : Good x k c143 (blk w) (F143 v w p i j) := fun _ _ h hp ↦
  ⟨h.toEw.regs hv hp (L.cut_shape ..), aliasOk ⟨al0 rfl rfl, (h.toEw.al rfl rfl).1, (h.toEw.al rfl rfl).2, trivial⟩⟩

theorem F159.good (hv : Ok' x v) : Good x k c159 (blk w) (F159 v w p i j) := fun _ _ h hp ↦
  ⟨h.toEw.regs hv hp (L.cut_shape ..), aliasOk ⟨al0 rfl rfl, (h.toEw.al rfl rfl).1, (h.toEw.al rfl rfl).2, trivial⟩⟩

theorem F187.good (hv : Ok' x v) : Good x k c187 (blk w) (F187 v w p i j) := fun _ _ h hp ↦
  ⟨h.toEw.regs hv hp (L.cut_shape ..), aliasOk ⟨al0 rfl rfl, (h.toEw.al rfl rfl).1, (h.toEw.al rfl rfl).2, trivial⟩⟩

theorem F220.good (hv : Ok' x v) : Good x k c220 (blk w) (F220 v w i j) := fun _ _ h hp ↦
  ⟨h.toEw.regs hv hp (L.cut_shape ..), aliasOk ⟨al0 rfl rfl, (h.toEw.al rfl rfl).1, (h.toEw.al rfl rfl).2, trivial⟩⟩

theorem F243.good (hv : Ok' x v) : Good x k c243 (blk w) (F243 v w i j) := fun _ _ h hp ↦ ⟨reg1 hv h.toBase hp (L.cut_shape ..), aliasOk ⟨al0 rfl rfl, trivial⟩⟩

theorem F46.good (hv : Ok' x v) : Good x k c46 (blk w) (F46 v w i) := fun _ _ h hp ↦ ⟨reg1 hv h.toBase hp (L.cut_shape ..), aliasOk ⟨al0 rfl rfl, trivial⟩⟩

/-! ## The choice -/

/-- **The factor's kind chooses the loop.** -/
theorem s120 (hp : Placed code k) (hv : Ok' x v) (h : HAt x k c120 (blk w) (F120 v w i) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtV x k w c243 (F243 v w i 0) st' ∨ AtV x k w c220 (F220 v w i 0) st' ∨ ∃ p, AtV x k w c143 (F143 v w p i 0) st') st := by
  have f := h.p
  obtain ⟨n1, n2, n3⟩ := nums hv f.lt
  have hroom := f.room
  have g24 : (Sym.var 24).eval (c120.envAt k g st.data) = _ := gv f.g24
  have g22 : (Sym.var 22).eval (c120.envAt k g st.data) = _ := gv f.g22
  have g41 : (Sym.var 41).eval (c120.envAt k g st.data) = _ := gv f.g41
  have q1 := nv_le g24 g22 (by omega) (by omega)
  have eB : bS.eval (c120.envAt k g st.data) = BitVec.ofNat 64 (v.s + 2 ^ i + 2 ^ i) := (nv_ite (nv_over' g41 g22 (by omega) (by omega)) g41 g22).trans (by rw [ite_eq_left (by omega)])
  have e24 : (x3 (e8 24)).eval (c120.envAt k g st.data) = BitVec.ofNat 64 (24 * (v.s + 2 ^ i)) := nv_x3 (nv_mul g24 8) (by omega)
  have hH : ∀ {st' : MachineState}, Hp x (blk w) st'.data → Same x (blk w) st.data.dmem st'.data.dmem (InLim (c120.envAt k g st.data) [(3, 16, 24)]) → HasE (v.s + 2 ^ i + 2 ^ i) (v.D i 0) w.1 st'.data.dmem :=
    fun hp1 hs ↦ f.has.hdr hv f.toBase hp1 rfl hs (by omega)
  have a50 : (ad (.var 21) (.var 25)).eval (c120.envAt k g st.data) = w.1 + BitVec.ofNat 64 (24 * (v.s + 0)) := gp (E := c120.envAt k g st.data) f.g21 (gv f.g25)
  have a51 : (ad (.var 21) (x3 (e8 24))).eval (c120.envAt k g st.data) = w.1 + BitVec.ofNat 64 (24 * (v.s + 2 ^ i + 0)) := gp (E := c120.envAt k g st.data) f.g21 e24
  have odd := fun {j m : Nat} (hg : g j = BitVec.ofNat 64 m) ↦ nv_odd (E := c120.envAt k g st.data) (gv hg)
  have hfac := f.fac
  refine h.at2.walk hp w120 ⟨trivial, trivial, trivial, trivial, trivial⟩ ⟨fun st' hl ↦ ?_, fun st' hl ↦ .done _ ?_, fun st' hl ↦ .done _ ?_, fun st' hl ↦ .done _ ?_, trivial⟩
  · have := isT q1 hl.2.1.1; omega
  · have fe : v.fac i = .fixed false := by
      revert hfac
      cases v.fac i with
      | fixed b =>
        intro hfac
        cases b with
        | false => rfl
        | true => exact absurd (isT (odd hfac.2) hl.2.1.1) (by decide)
      | eq p => intro hfac; exact absurd (isT (odd hfac.1) hl.2.1.2.1) (by decide)
    exact .inl ⟨_, h.to hv.ok (F243.good hv) hv.F hl e120a fun hp1 hs ↦
      { f.toLp with g24 := f.g24, g41 := f.g41, g48 := g22, g49 := eB, jlt := n1, has := hH hp1 hs, fe := fe }⟩
  · have fe : v.fac i = .fixed true := by
      revert hfac
      cases v.fac i with
      | fixed b =>
        intro hfac
        cases b with
        | true => rfl
        | false => exact absurd rfl (isF (odd hfac.2) hl.2.1.1)
      | eq p => intro hfac; exact absurd (isT (odd hfac.1) hl.2.1.2.1) (by decide)
    exact .inr (.inl ⟨_, h.to hv.ok (F220.good hv) hv.F hl e120b fun hp1 hs ↦
      { f.toLp with g24 := f.g24, g41 := f.g41, g48 := g22, g49 := eB, jlt := n1, has := hH hp1 hs, g45 := f.g21.trans (BitVec.add_zero _).symm, g46 := e24, g47 := g24, g50 := a50, g51 := a51, fe := fe }⟩)
  · obtain ⟨p, fe⟩ : ∃ p, v.fac i = .eq p := by
      revert hfac
      cases v.fac i with
      | fixed b => intro hfac; exact absurd rfl (isF (odd (m := 0) hfac.1) hl.2.1.1)
      | eq p => exact fun _ ↦ ⟨p, rfl⟩
    rw [fe] at hfac
    obtain ⟨-, h1, h2, h3⟩ := hfac
    exact .inr (.inr ⟨p, _, h.to hv.ok (F143.good hv) hv.F hl e120c fun hp1 hs ↦
      { f.toLp with g24 := f.g24, g41 := f.g41, g48 := g22, g49 := eB, jlt := n1, has := hH hp1 hs, g45 := gq' (E := c120.envAt k g st.data) (n := 16) (m := 0) (f.g21.trans (BitVec.add_zero _).symm)
                    g46 := e24, g47 := g24, g50 := a50, g51 := a51, fe := fe
                    gp := fun l hl ↦ by rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2) with rfl | rfl | rfl <;> [exact h1; exact h2; exact h3] }⟩)

/-! ## The product -/

omit [Host] in
theorem xo0 [Kraken.Labels] {E : Env} (a : Sym) : (xo (.lit 0) a).eval E = a.eval E := by
  show BinOp.apply .xor .W64 0#64 (a.eval E) = _
  rw [ChunkWalk.xor64, BitVec.zero_xor]

theorem F143.pG (h : F143 v w p i j g d) {B : Cut2} : ∀ l < 3, (pG l).eval (B.envAt k g d) = ChunkWalk.limb p l := fun l hl ↦ by
  have := h.gp l hl
  rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2) with rfl | rfl | rfl <;> exact this

/-- **The element is loaded**, and its product's third coefficient is made. -/
theorem s143 (hp : Placed code k) (hv : Ok' x v) (h : HAt x k c143 (blk w) (F143 v w p i j) g st) : Eventually (step1 Host.exe) (fun st' ↦ AtV x k w c159 (F159 v w p i j) st') st := by
  have f := h.p
  obtain ⟨n1, n2, n3⟩ := nums hv f.lt
  have hj := f.jlt; have hroom := f.room
  have q1 := nv_eq (E := c143.envAt k g st.data) (gv f.g49) (gv f.g48) (by omega) (by omega)
  have q2 := nv_not (nv_lt (E := c143.envAt k g st.data) (gv f.g47) (gv f.g41) (by omega) (by omega))
  have ld : ∀ l < 3, (xL l).eval (c143.envAt k g st.data) = ChunkWalk.limb (v.T i j) l := fun l hl ↦ by
    have := load_el (k := k) (A := c143) (r := 4) f.has rfl f.g50 (by omega) hl
    rwa [D_at hj] at this
  refine h.at2.walk hp w143 ⟨trivial, trivial, trivial, trivial⟩ ⟨fun st' hl ↦ ?_, fun st' hl ↦ ?_, fun st' hl ↦ .done _ ?_, trivial⟩
  · have := isT q1 hl.2.1.1; omega
  · have := isT q2 hl.2.1.1; omega
  · refine ⟨_, h.to hv.ok (F159.good hv) hv.F hl e143 fun hp1 hs ↦ ?_⟩
    have e1 := acEq_eval (env := c143.envAt k g st.data) _ _ _ net2.1
    have e2 := acEq_eval (env := c143.envAt k g st.data) _ _ _ net2.2
    exact { f.toLp with
      g24 := f.g24, g41 := f.g41, g48 := f.g48, g49 := f.g49, jlt := f.jlt, has := f.has.stay hs (by omega), g45 := f.g45, g46 := f.g46, g47 := f.g47, g50 := f.g50, g51 := f.g51, fe := f.fe, gp := f.gp
      gx := fun l hl ↦ by rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2) with rfl | rfl | rfl <;> [exact ld 0 (by decide); exact ld 1 (by decide); exact ld 2 (by decide)]
      p2 := by
        refine Eq.trans ?_ (net_red ld f.pG (l := 2) (by decide))
        rw [← e1, ← e2]; rfl }

/-- **The product's other coefficients**, and its third limb. -/
theorem s159 (hp : Placed code k) (hv : Ok' x v) (h : HAt x k c159 (blk w) (F159 v w p i j) g st) : Eventually (step1 Host.exe) (fun st' ↦ AtV x k w c187 (F187 v w p i j) st') st := by
  have f := h.p
  obtain ⟨n1, n2, n3⟩ := nums hv f.lt
  have hj := f.jlt; have hroom := f.room
  have hA : At2 k x.m0 x.F x.Out ProverX64V3Clmul.Whir.Open.HeapWalk.noH c159' (fun _ _ ↦ True) g st (some x.Out) := by
    refine up_at h (ws := ⟨4, 0, 8, .var 60⟩ :: c159.words) (bs := c159.bounds) (fun q hq t ht ↦ ?_) fun q hq ↦ h.at2.m.bounds q.1 q.2 hq
    rcases List.mem_cons.mp hq with rfl | hq
    · have h1 := f.has (v.s + j) (by omega) (0 + t) (by simp only at ht; omega)
      rw [D_at hj, show (0 + t) / 8 = 0 by simp only at ht; omega, show (0 + t) % 8 = t by simp only at ht; omega, ← f.gx 0 (by decide), ← shift_add, ← f.g50] at h1
      exact h1
    · exact h.at2.m.known q hq t ht
  refine hA.walk hp w159 ⟨trivial, trivial⟩ ⟨fun st' hl ↦ .done _ ?_, trivial⟩
  refine ⟨_, h.to hv.ok (F187.good hv) hv.F hl e159 fun hp1 hs ↦ ?_⟩
  have gx : ∀ l < 3, (xG l).eval (c159.envAt k g st.data) = ChunkWalk.limb (v.T i j) l := f.gx
  exact { f.toLp with
    g24 := f.g24, g41 := f.g41, g48 := f.g48, g49 := f.g49, jlt := f.jlt, has := f.has.stay hs (by omega), g45 := f.g45, g46 := f.g46, g47 := f.g47, g50 := f.g50, g51 := f.g51, fe := f.fe, gp := f.gp
    gx := fun l hl ↦ by rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2) with rfl | rfl | rfl <;> [exact f.gx 0 (by decide); exact f.gx 1 (by decide); exact f.gx 2 (by decide)]
    p01 := fun l hl ↦ by
      obtain ⟨e1, e2⟩ := net01 l hl
      refine Eq.trans ?_ (net_red gx f.toF143.pG (l := l) (by omega))
      rw [← acEq_eval (env := c159.envAt k g st.data) _ _ _ e1, ← acEq_eval (env := c159.envAt k g st.data) _ _ _ e2]; rfl
    p2 := by
      have e := (acEq_eval (env := c159.envAt k g st.data) _ _ _ out2).trans (outA_eval (shN_eval _))
      rw [xo0] at e
      refine Eq.trans e ?_
      show 0#64 ^^^ red (g 63) (g 64) = _
      rw [BitVec.zero_xor]; exact f.p2 }

/-! ## The stores -/

/-- **Two elements that are written**: `v.s + j` and its partner in the new half. -/
theorem eput (hv : Ok' x v) (f : Ew v w o i j g st.data) {A : Cut2} {st' : MachineState} (hp : Hp x (blk w) st'.data) (h4 : (A.regions g)[4]? = some (g 50, 24)) (h5 : (A.regions g)[5]? = some (g 51, 24))
    (hs : Same x (blk w) st.data.dmem st'.data.dmem (InLim (A.envAt k g st.data) [(4, 0, 24), (5, 0, 24)]))
    (e4 : ∀ u < 24, st'.data.dmem.get? (g 50 + BitVec.ofNat 64 u) = some (NativeRustcX64.Sym.byteOf (ChunkWalk.limb (v.T i j * (v.fac i).eval false) (u / 8)) (u % 8)))
    (e5 : ∀ u < 24, st'.data.dmem.get? (g 51 + BitVec.ofNat 64 u) = some (NativeRustcX64.Sym.byteOf (ChunkWalk.limb (v.T i j * (v.fac i).eval true) (u / 8)) (u % 8))) :
    HasE (v.s + 2 ^ i + 2 ^ i) (v.D i (j + 1)) w.1 st'.data.dmem := by
  obtain ⟨n1, n2, n3⟩ := nums hv f.lt
  have hj := f.jlt; have hroom := f.room
  refine f.has.put hs (by omega) (fun p ↦ p = v.s + j ∨ p = v.s + 2 ^ i + j) (fun p hp' u hu hW ↦ ?_) fun p hp' ↦ ?_
  · rcases inLim_append.mp (show InLim (A.envAt k g st.data) ([(4, 0, 24)] ++ [(5, 0, 24)]) _ from hW) with hW | hW
    · have := win_el (c := 1) hp h4 f.g50 (by omega) hp' hu hW; exact .inl (by omega)
    · have := win_el (c := 1) hp h5 f.g51 (by omega) hp' hu hW; exact .inr (by omega)
  · by_cases h1 : p = v.s + j
    · refine .inl ⟨.inl h1, fun u hu ↦ ?_⟩
      rw [h1, D_lo, ← e4 u hu, f.g50, shift_add]
    · by_cases h2 : p = v.s + 2 ^ i + j
      · refine .inl ⟨.inr h2, fun u hu ↦ ?_⟩
        rw [h2, D_hi hj, ← e5 u hu, f.g51, shift_add]
      · exact .inr ⟨fun h ↦ h.elim h1 h2, hp', D_off h1 h2⟩

omit [Host] in
/-- The next element's ghosts. -/
theorem El.next (f : El v w i j g st.data) {st' : MachineState} (hj : j + 1 < 2 ^ i) (hh : HasE (v.s + 2 ^ i + 2 ^ i) (v.D i (j + 1)) w.1 st'.data.dmem) {g' : Nat → BitVec 64}
    (h1 : ∀ j < 37, g' j = g j) (h2 : g' 41 = g 41) (h3 : g' 49 = g 49) (h4 : g' 48 = g 48 + 1#64) : El v w i (j + 1) g' st'.data :=
  { g5 := (h1 _ (by decide)).trans f.g5, g18 := (h1 _ (by decide)).trans f.g18, g34 := (h1 _ (by decide)).trans f.g34, g20 := (h1 _ (by decide)).trans f.g20, g21 := (h1 _ (by decide)).trans f.g21
    g22 := (h1 _ (by decide)).trans f.g22, al8 := f.al8, room := f.room, lt := f.lt, g25 := (h1 _ (by decide)).trans f.g25, g26 := (h1 _ (by decide)).trans f.g26, g27 := (h1 _ (by decide)).trans f.g27
    g28 := (h1 _ (by decide)).trans f.g28, g30 := (h1 _ (by decide)).trans f.g30, g24 := (h1 _ (by decide)).trans f.g24, g41 := h2.trans f.g41, g49 := h3.trans f.g49, jlt := hj, has := hh
    g48 := by rw [h4, f.g48, ← Nat.add_assoc]; exact (BitVec.ofNat_add _ _).symm }

omit [Host] in
/-- **All elements are done.** -/
theorem El.last (f : El v w i j g st.data) {st' : MachineState} (hj : j + 1 = 2 ^ i) (hh : HasE (v.s + 2 ^ i + 2 ^ i) (v.D i (j + 1)) w.1 st'.data.dmem) : F46 v w i g st'.data := by
  have e : v.s + 2 ^ (i + 1) = v.s + 2 ^ i + 2 ^ i := by rw [Nat.pow_succ]; omega
  exact { f.toLp with g41 := by rw [e]; exact f.g41, has := by rw [e]; exact (hj ▸ hh).congr fun q hq ↦ (D_full f.lt (by omega)).symm }

theorem Ew.next (f : Ew v w o i j g st.data) {st' : MachineState} {A : Cut2} (hj : j + 1 < 2 ^ i) (hh : HasE (v.s + 2 ^ i + 2 ^ i) (v.D i (j + 1)) w.1 st'.data.dmem) :
    Ew v w o i (j + 1) (gOf σn (A.envAt k g st.data)) st'.data :=
  { f.toEl.next hj hh (g' := gOf σn (A.envAt k g st.data)) (fun _ h ↦ ChunkWalk.gOf_low (N := 37) (by decide) _ h) rfl rfl (ChunkWalk.add64 _ _) with
    g45 := (gq' (E := A.envAt k g st.data) (n := 24) f.g45).trans (by congr 2; omega), g46 := f.g46, g47 := (nv_add (gv (E := A.envAt k g st.data) f.g47) (nv_lit 1)).trans (num_eq (by omega))
    g50 := (gq (E := A.envAt k g st.data) (n := 24) f.g50).trans (by congr 2), g51 := (gq (E := A.envAt k g st.data) (n := 24) f.g51).trans (by congr 2) }

/-- **The product and the sum are stored**: the next element, or the factor is done. -/
theorem s187 (hp : Placed code k) (hv : Ok' x v) (h : HAt x k c187 (blk w) (F187 v w p i j) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ (j + 1 < 2 ^ i ∧ AtV x k w c143 (F143 v w p i (j + 1)) st') ∨ AtV x k w c46 (F46 v w i) st') st := by
  have f := h.p
  obtain ⟨n1, n2, n3⟩ := nums hv f.lt
  have hj := f.jlt; have hroom := f.room
  have q1 := nv_not (nv_eq (E := c187.envAt k g st.data) (gv f.g24) (nv_add (gv f.g48) (nv_lit 1)) (by omega) (by omega))
  have hiE : ∀ (y : Sym), ∀ l < 3, (hiS y l).eval (c187.envAt k g st.data) = y.eval (c187.envAt k g st.data) ^^^ ChunkWalk.limb (v.T i j * p) l := fun y l hl ↦ by
    rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2) with rfl | rfl | rfl
    · exact (outV_eval (sh2_eval (by decide))).trans (congrArg _ (f.p01 0 (by decide)))
    · exact (outV_eval (sh2_eval (by decide))).trans (congrArg _ (f.p01 1 (by decide)))
    · exact (ChunkWalk.xor64 _ _).trans (congrArg _ f.p2)
  have hh : ∀ {st' : MachineState}, Match (c187.envAt k g st.data) w187.S0 st'.data → Hp x (blk w) st'.data →
      Same x (blk w) st.data.dmem st'.data.dmem (InLim (c187.envAt k g st.data) [(4, 0, 24), (5, 0, 24)]) → HasE (v.s + 2 ^ i + 2 ^ i) (v.D i (j + 1)) w.1 st'.data.dmem := fun {st'} hm hp1 hs ↦ by
    refine eput hv f.toEw hp1 rfl rfl hs (fun u hu ↦ ?_) fun u hu ↦ ?_
    · have h1 := out4 u hu
      rw [hm.mem 4 (g 50) 24 rfl u hu]
      unfold memByte
      revert h1
      cases findWrite 4 u w187.S0.mem with
      | none => intro h1; cases h1
      | some y =>
        intro h1
        simp only [Bool.and_eq_true, beq_iff_eq] at h1
        simp only
        rw [h1.2, acEq_eval _ _ _ h1.1, hiE _ _ (by omega), show (xG (u / 8)).eval (c187.envAt k g st.data) = _ from f.gx _ (by omega), ← ChunkWalk.limb_add, f.fe]
        congr 3
        show _ = v.T i j * (1 + p)
        rw [mul_add, mul_one]
    · have h1 := out5 u hu
      rw [hm.mem 5 (g 51) 24 rfl u hu]
      unfold memByte
      revert h1
      cases findWrite 5 u w187.S0.mem with
      | none => intro h1; cases h1
      | some y =>
        intro h1
        simp only [Bool.and_eq_true, beq_iff_eq] at h1
        simp only
        rw [h1.2, ← xo0 y.1, acEq_eval _ _ _ h1.1, hiE _ _ (by omega), f.fe]
        exact congrArg (fun z ↦ some (NativeRustcX64.Sym.byteOf z (u % 8))) (BitVec.zero_xor)
  refine h.at2.walk hp w187 ⟨trivial, trivial, trivial⟩ ⟨fun st' hl ↦ .done _ (.inl ?_), fun st' hl ↦ .done _ (.inr ?_), trivial⟩
  · have h1 := isT q1 hl.2.1.1
    exact ⟨by omega, _, h.to hv.ok (F143.good hv) hv.F hl e187a fun hp1 hs ↦ { f.toEw.next (A := c187) (by omega) (hh hl.1 hp1 hs) with fe := f.fe, gp := f.gp }⟩
  · have h1 := isF q1 hl.2.1.1
    exact ⟨_, h.to hv.ok (F46.good hv) hv.F hl e187b fun hp1 hs ↦ f.toEl.last (by omega) (hh hl.1 hp1 hs)⟩

/-- **An element by a set bit**: it moves to the new half. -/
theorem s220 (hp : Placed code k) (hv : Ok' x v) (h : HAt x k c220 (blk w) (F220 v w i j) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ (j + 1 < 2 ^ i ∧ AtV x k w c220 (F220 v w i (j + 1)) st') ∨ AtV x k w c46 (F46 v w i) st') st := by
  have f := h.p
  obtain ⟨n1, n2, n3⟩ := nums hv f.lt
  have hj := f.jlt; have hroom := f.room
  have q0 := nv_eq (E := c220.envAt k g st.data) (gv f.g49) (gv f.g48) (by omega) (by omega)
  have q2 := nv_not (nv_lt (E := c220.envAt k g st.data) (gv f.g47) (gv f.g41) (by omega) (by omega))
  have q1 := nv_not (nv_eq (E := c220.envAt k g st.data) (gv f.g24) (nv_add (gv f.g48) (nv_lit 1)) (by omega) (by omega))
  have ld : ∀ l < 3, (Sym.load 4 (8 * l) 8).eval (c220.envAt k g st.data) = ChunkWalk.limb (v.T i j) l := fun l hl ↦ by
    have := load_el (k := k) (A := c220) (r := 4) f.has rfl f.g50 (by omega) hl
    rwa [D_at hj] at this
  have hh : ∀ {st' : MachineState}, Match (c220.envAt k g st.data) w220.S2 st'.data → Hp x (blk w) st'.data →
      Same x (blk w) st.data.dmem st'.data.dmem (InLim (c220.envAt k g st.data) [(4, 0, 24), (5, 0, 24)]) → HasE (v.s + 2 ^ i + 2 ^ i) (v.D i (j + 1)) w.1 st'.data.dmem := fun {st'} hm hp1 hs ↦ by
    refine eput hv f.toEw hp1 rfl rfl hs (fun u hu ↦ ?_) fun u hu ↦ ?_
    · rw [wr_el hm (r := 4) (m := 3) rfl (Nat.le_refl _) (f := fun _ ↦ .lit 0) f220a hu, f.fe, show v.T i j * (Factor.fixed true).eval false = 0 from mul_zero _, ChunkWalk.limb_zero]; rfl
    · rw [wr_el hm (r := 5) (m := 3) rfl (Nat.le_refl _) (f := fun l ↦ .load 4 (8 * l) 8) f220b hu, ld _ (by omega), f.fe, show v.T i j * (Factor.fixed true).eval true = v.T i j from mul_one _]
  refine h.at2.walk hp w220 ⟨trivial, trivial, trivial, trivial, trivial⟩ ⟨fun st' hl ↦ ?_, fun st' hl ↦ ?_, fun st' hl ↦ .done _ (.inl ?_), fun st' hl ↦ .done _ (.inr ?_), trivial⟩
  · have := isT q0 hl.2.1.1; omega
  · have := isT q2 hl.2.1.1; omega
  · have h1 := isT q1 hl.2.1.1
    exact ⟨by omega, _, h.to hv.ok (F220.good hv) hv.F hl e220a fun hp1 hs ↦ { f.toEw.next (A := c220) (by omega) (hh hl.1 hp1 hs) with fe := f.fe }⟩
  · have h1 := isF q1 hl.2.1.1
    exact ⟨_, h.to hv.ok (F46.good hv) hv.F hl e220b fun hp1 hs ↦ f.toEl.last (by omega) (hh hl.1 hp1 hs)⟩

/-- **An element by a clear bit**: nothing changes. -/
theorem s243 (hp : Placed code k) (hv : Ok' x v) (h : HAt x k c243 (blk w) (F243 v w i j) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ (j + 1 < 2 ^ i ∧ AtV x k w c243 (F243 v w i (j + 1)) st') ∨ AtV x k w c46 (F46 v w i) st') st := by
  have f := h.p
  obtain ⟨n1, n2, n3⟩ := nums hv f.lt
  have hj := f.jlt; have hroom := f.room
  have q0 := nv_eq (E := c243.envAt k g st.data) (gv f.g49) (gv f.g48) (by omega) (by omega)
  have q1 := nv_not (nv_eq (E := c243.envAt k g st.data) (gv f.g24) (nv_add (gv f.g48) (nv_lit 1)) (by omega) (by omega))
  have hh : ∀ {st' : MachineState}, Same x (blk w) st.data.dmem st'.data.dmem (InLim (c243.envAt k g st.data) []) → HasE (v.s + 2 ^ i + 2 ^ i) (v.D i (j + 1)) w.1 st'.data.dmem := fun hs ↦
    (f.has.stay hs (by omega)).congr fun q _ ↦ D_clear f.fe hj q
  refine h.at2.walk hp w243 ⟨trivial, trivial, trivial, trivial⟩ ⟨fun st' hl ↦ ?_, fun st' hl ↦ .done _ (.inl ?_), fun st' hl ↦ .done _ (.inr ?_), trivial⟩
  · have := isT q0 hl.2.1.1; omega
  · have h1 := isT q1 hl.2.1.1
    exact ⟨by omega, _, h.to hv.ok (F243.good hv) hv.F hl e243a fun hp1 hs ↦
      { f.toEl.next (g' := gOf [(48, ad (.var 48) (.lit 1))] (c243.envAt k g st.data)) (by omega) (hh hs) (fun _ h ↦ ChunkWalk.gOf_low (N := 37) (by decide) _ h) rfl rfl (ChunkWalk.add64 _ _) with fe := f.fe }⟩
  · have h1 := isF q1 hl.2.1.1
    exact ⟨_, h.to hv.ok (F46.good hv) hv.F hl e243b fun hp1 hs ↦ f.toEl.last (by omega) (hh hs)⟩

/-! ## The loops -/

theorem r143 (hp : Placed code k) (hv : Ok' x v) : ∀ n, ∀ {j : Nat} {st : MachineState}, 2 ^ i = j + n → AtV x k w c143 (F143 v w p i j) st → Eventually (step1 Host.exe) (fun st' ↦ AtV x k w c46 (F46 v w i) st') st
  | 0, _, _, hn, ⟨_, h⟩ => absurd h.p.jlt (by omega)
  | n + 1, _, _, hn, ⟨_, h⟩ => (s143 hp hv h).bind fun _ ⟨_, h⟩ ↦ (s159 hp hv h).bind fun _ ⟨_, h⟩ ↦ (s187 hp hv h).bind fun _ h ↦ h.elim (fun h ↦ r143 hp hv n (by omega) h.2) fun h ↦ .done _ h

theorem r220 (hp : Placed code k) (hv : Ok' x v) : ∀ n, ∀ {j : Nat} {st : MachineState}, 2 ^ i = j + n → AtV x k w c220 (F220 v w i j) st → Eventually (step1 Host.exe) (fun st' ↦ AtV x k w c46 (F46 v w i) st') st
  | 0, _, _, hn, ⟨_, h⟩ => absurd h.p.jlt (by omega)
  | n + 1, _, _, hn, ⟨_, h⟩ => (s220 hp hv h).bind fun _ h ↦ h.elim (fun h ↦ r220 hp hv n (by omega) h.2) fun h ↦ .done _ h

theorem r243 (hp : Placed code k) (hv : Ok' x v) : ∀ n, ∀ {j : Nat} {st : MachineState}, 2 ^ i = j + n → AtV x k w c243 (F243 v w i j) st → Eventually (step1 Host.exe) (fun st' ↦ AtV x k w c46 (F46 v w i) st') st
  | 0, _, _, hn, ⟨_, h⟩ => absurd h.p.jlt (by omega)
  | n + 1, _, _, hn, ⟨_, h⟩ => (s243 hp hv h).bind fun _ h ↦ h.elim (fun h ↦ r243 hp hv n (by omega) h.2) fun h ↦ .done _ h

/-- **All elements by factor `i`.** -/
theorem elems (hp : Placed code k) (hv : Ok' x v) (h : HAt x k c120 (blk w) (F120 v w i) g st) : Eventually (step1 Host.exe) (fun st' ↦ AtV x k w c46 (F46 v w i) st') st :=
  (s120 hp hv h).bind fun _ h ↦ by
    rcases h with h | h | ⟨p, h⟩
    · exact r243 hp hv _ (Nat.zero_add _).symm h
    · exact r220 hp hv _ (Nat.zero_add _).symm h
    · exact r143 hp hv _ (Nat.zero_add _).symm h

end

end

end ProverX64V3Clmul.Whir.ExtendTable
