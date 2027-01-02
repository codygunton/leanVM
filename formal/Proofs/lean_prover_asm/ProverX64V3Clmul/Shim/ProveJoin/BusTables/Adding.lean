module

public import ProverX64V3Clmul.Shim.ProveJoin.BusTables.Go
import ProverX64V3Clmul.Shim.ProveJoin.BusTables.Walks
import ProverAsm.Bus.X64.Products.Slots.Tramp.Head
import ProverAsm.Runtime.Fragment
import ProverAsm.Heavy

/-!
# The sum of two forms' coefficients

The code adds the new form's elements to the running form's in place, by words: four elements a turn (`quads`), then one a turn (`ones`). `Adding` is the state with `m` of the `n` elements done: each word of them is
the XOR of the two forms' words. The two copies of the source have one proof, `b` says which.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.BusTables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit

set_option linter.unusedSectionVars false
set_option Elab.async false

@[expose] public section

/-- **What the sum carries in registers**: the table, its first column, the running form's number of products (in the second copy), the new form's capacity, buffer, number of products, and constant. -/
structure Car where
  t : BitVec 64
  p : BitVec 64
  k : BitVec 64
  cap : BitVec 64
  buf : BitVec 64
  len : BitVec 64
  l0 : BitVec 64
  l1 : BitVec 64
  l2 : BitVec 64

/-- The ghosts from 18 on: the carried values, `x` for 21 to 29, and the two windows. -/
abbrev Car.ghosts (c : Car) (x21 x22 x23 x24 x25 x26 x27 x28 x29 w1 w2 : BitVec 64) : List (BitVec 64) :=
  [c.t, c.p, c.k, x21, x22, x23, x24, x25, x26, x27, x28, x29, c.cap, c.buf, 0, 0, 0, c.len, c.l0, c.l1, c.l2, 0, w1, w2]

/-- The registers have them. -/
structure Car.In (c : Car) (b : Bool) (m : MachineData) : Prop where
  t : reg m .r15 = c.t
  p : reg m .rbp = c.p
  k : b = true → reg m .rbx = c.k
  cap : reg m .r14 = c.cap
  buf : reg m .r13 = c.buf
  len : reg m .r12 = c.len
  top : reg m (topR b) = c.l2
  low : ∀ j, 64 * j < 512 → lane64 (m.zmms.get512 .mm3) j = [c.l0, c.l1].getD j 0

/-- Word `j` of element `e` of a buffer. -/
abbrev limbAt (a : BitVec 64) (e j : Nat) : BitVec 64 := a + BitVec.ofNat 64 (24 * e + 8 * j)

/-- **`m` of `n` elements are added**: `x` has the words of the running form, at `a`, and `y` those of the new one. `d0` is the memory before. -/
structure Adding [Kraken.Labels] (S : Nat) (m0 : MachineData) (c : Car) (b : Bool) (a : BitVec 64) (x y : Nat → Nat → BitVec 64) (n : Nat) (d0 : DataMem) (m : Nat) (st : MachineData) : Prop where
  car : c.In b st
  done : ∀ e < n, ∀ j < 3, WordAt st.dmem (limbAt a e j) 8 (if e < m then x e j ^^^ y e j else x e j).toNat
  new : ∀ e < n, ∀ j < 3, WordAt st.dmem (limbAt c.buf e j) 8 (y e j).toNat
  frame : FrSame m0 [] d0 st.dmem
  same : ∀ q, ¬ scratchRet m0 S q → ¬ InRange a (24 * n) q → st.dmem.get? q = d0.get? q

/-- Where the two buffers are: two held blocks, with room for `n` elements. -/
structure Bufs (own : List (BitVec 64 × Nat)) (a b : BitVec 64) (za zb n : Nat) : Prop where
  fst : (a, za) ∈ own
  snd : (b, zb) ∈ own
  ne : (a, za) ≠ (b, zb)
  ha : 24 * n ≤ za
  hb : 24 * n ≤ zb

end

public section

theorem bv_add64 (x y : BitVec 64) : BinOp.add.apply .W64 x y = x + y := by
  show BitVec.setWidth 64 (BitVec.setWidth 64 x + BitVec.setWidth 64 y) = _
  simp only [BitVec.setWidth_eq]

theorem bv_xor64 (x y : BitVec 64) : BinOp.xor.apply .W64 x y = x ^^^ y := by
  show BitVec.setWidth 64 (BitVec.setWidth 64 x ^^^ BitVec.setWidth 64 y) = _
  simp only [BitVec.setWidth_eq]

theorem bv_eq64 {x y : BitVec 64} {t : Bool} (h : CmpOp.eq.apply .W64 x y = t) : (t = true ↔ x = y) := by
  rw [← h]
  show (BitVec.setWidth 64 _ == BitVec.setWidth 64 _) = true ↔ _
  rw [BitVec.setWidth_eq, BitVec.setWidth_eq, beq_iff_eq]

section
variable [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw W : List (BitVec 64 × Nat)}
  {m0 : MachineData} {lines' : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {k : Nat} {s0 st : MachineState} {R : MachineState → Prop}
  {c : Car} {b : Bool} {a : BitVec 64} {x y : Nat → Nat → BitVec 64} {n m : Nat} {d0 : DataMem} {za zb : Nat}

variable (H : Home rt S σ T pool wp tb cell sc blocks rw W m0)
include H

/-- The windows of `u` elements from the `m`-th. -/
theorem windows (h : KeptAt rt S σ T pool wp tb cell sc 2936 blocks W m0 σ' lines' own st.data) (B : Bufs own a c.buf za zb n) {u : Nat} (hu : 0 < u) (hm : m + u ≤ n) :
    (∀ r ∈ [(limbAt a m 0, 24 * u), (limbAt c.buf m 0, 24 * u)], Seen S m0 st.data.dmem r) ∧ Apart (limbAt a m 0) (24 * u) (limbAt c.buf m 0) (24 * u) ∧
      (∀ q, InRange (limbAt a m 0) (24 * u) q → InRange a za q ∧ InRange a (24 * n) q) := by
  have ha := B.ha
  have hb := B.hb
  obtain ⟨-, wa, -, -, -, -⟩ := own_live h B.fst
  obtain ⟨-, wb, -, -, -, -⟩ := own_live h B.snd
  have s1 := (own_seen H h B.fst).part (o := 24 * m + 8 * 0) (k := 24 * u) (by simp only; omega) (by omega)
  have s2 := (own_seen H h B.snd).part (o := 24 * m + 8 * 0) (k := 24 * u) (by simp only; omega) (by omega)
  have sub : ∀ {p : BitVec 64} {z : Nat}, NoWrap p z → 24 * n ≤ z → ∀ q, InRange (limbAt p m 0) (24 * u) q → InRange p z q ∧ InRange p (24 * n) q := fun {p z} hw hz q hq ↦ by
    have hw' := hw
    unfold NoWrap at hw'
    have e : (limbAt p m 0).toNat = p.toNat + (24 * m + 8 * 0) := toNat_add_ofNat _ _ (by omega)
    have := (inRange_iff (by omega)).mp hq
    exact ⟨(inRange_iff hw).mpr (by omega), (inRange_iff (by omega)).mpr (by omega)⟩
  refine ⟨fun r hr ↦ ?_, ?_, sub wa ha⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact s1
    · exact s2
  · exact Fragment.apart_of_disjoint (by omega) (by omega) s1.noWrap s2.noWrap fun q h1 h2 ↦ B.ne (own_eq h B.fst B.snd (sub wa ha q h1).1 (sub wb hb q h2).1)

/-- **A turn's memory**: the words of `u` elements are the XORs, and nothing else off the stack changed. -/
theorem Adding.turn (h : KeptAt rt S σ T pool wp tb cell sc 2936 blocks W m0 σ' lines' own st.data) (B : Bufs own a c.buf za zb n) (A : Adding S m0 c b a x y n d0 m st.data) {u : Nat} (hu : 0 < u) (hm : m + u ≤ n)
    {st' : MachineData} (hc : c.In b st') (hf : FrSame m0 [] st.data.dmem st'.dmem)
    (hw : ∀ e < u, ∀ j < 3, WordAt st'.dmem (limbAt a m 0 + BitVec.ofNat 64 (24 * e + 8 * j)) 8 (x (m + e) j ^^^ y (m + e) j).toNat)
    (ho : ∀ q, ¬ scratchRet m0 S q → ¬ InRange (limbAt a m 0) (24 * u) q → st'.dmem.get? q = st.data.dmem.get? q) : Adding S m0 c b a x y n d0 (m + u) st' := by
  have ha := B.ha
  have hb := B.hb
  obtain ⟨-, wa, -, -, -, -⟩ := own_live h B.fst
  obtain ⟨-, wb, -, -, -, -⟩ := own_live h B.snd
  obtain ⟨-, hap, hsub⟩ := windows H h B hu hm
  replace wa : a.toNat + za ≤ 2 ^ 64 := wa
  replace wb : c.buf.toNat + zb ≤ 2 ^ 64 := wb
  have nat : ∀ {p : BitVec 64} {z : Nat}, p.toNat + z ≤ 2 ^ 64 → 24 * n ≤ z → ∀ e < n, ∀ j < 3, ∀ i < 8, (limbAt p e j + BitVec.ofNat 64 i).toNat = p.toNat + (24 * e + 8 * j + i) := fun hw hz e he j hj i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)]
  have win : (limbAt a m 0).toNat = a.toNat + (24 * m + 8 * 0) := toNat_add_ofNat _ _ (by omega)
  refine ⟨hc, fun e he j hj ↦ ?_, fun e he j hj ↦ ?_, (A.frame.trans hf).mono rfl, fun q h1 h2 ↦ (ho q h1 fun hx ↦ h2 (hsub q hx).2).trans (A.same q h1 h2)⟩
  · by_cases hin : m ≤ e ∧ e < m + u
    · rw [ite_eq_left (show e < m + u from hin.2)]
      have := hw (e - m) (by omega) j hj
      rw [show m + (e - m) = e by omega, BitVec.add_assoc, ← BitVec.ofNat_add, show 24 * m + 8 * 0 + (24 * (e - m) + 8 * j) = 24 * e + 8 * j by omega] at this
      exact this
    · have hi : (if e < m + u then x e j ^^^ y e j else x e j) = if e < m then x e j ^^^ y e j else x e j := by
        by_cases h1 : e < m
        · rw [ite_eq_left h1, ite_eq_left (show e < m + u by omega)]
        · rw [ite_eq_right h1, ite_eq_right (show ¬ e < m + u by omega)]
      rw [hi]
      refine (A.done e he j hj).of_agree fun i hi ↦ ho _ (h.own_stk H B.fst ?_) fun hx ↦ ?_
      · refine (inRange_iff wa).mpr ?_
        rw [nat wa ha e he j hj i hi]
        omega
      · have := (inRange_iff (by omega)).mp hx
        rw [nat wa ha e he j hj i hi] at this
        omega
  · refine (A.new e he j hj).of_agree fun i hi ↦ ?_
    have hb' : InRange c.buf zb (limbAt c.buf e j + BitVec.ofNat 64 i) := by
      refine (inRange_iff wb).mpr ?_
      rw [nat wb hb e he j hj i hi]
      omega
    exact ho _ (h.own_stk H B.snd hb') fun hx ↦ B.ne (own_eq h B.fst B.snd (hsub _ hx).1 hb')

omit H in
theorem xors_mem : ∀ (l o i : Nat), i < l → (⟨1, o + 8 * i, 8, xo (.load 1 (o + 8 * i) 8) (.load 2 (o + 8 * i) 8)⟩ : Write) ∈ xors o l
  | l + 1, o, 0, _ => by rw [Nat.mul_zero, Nat.add_zero]; exact List.mem_cons_self
  | l + 1, o, i + 1, h => by
    have := xors_mem l (o + 8) i (by omega)
    rw [show o + 8 * (i + 1) = o + 8 + 8 * i by omega]
    exact List.mem_cons_of_mem _ this

omit H in
/-- The carried registers, for a template. -/
theorem Car.In.regs {mc : MachineData} (h : c.In b mc) {E : Env} (v : E.vars 18 = c.t ∧ E.vars 19 = c.p ∧ E.vars 20 = c.k ∧ E.vars 30 = c.cap ∧ E.vars 31 = c.buf ∧ E.vars 35 = c.len ∧ E.vars 38 = c.l2)
    {l : List (Reg64 × Sym)} (hl : AllOf (fun r ↦ reg mc r.1 = r.2.eval E) l) : AllOf (fun r ↦ reg mc r.1 = r.2.eval E) (carR b ++ l) := by
  obtain ⟨v1, v2, v3, v4, v5, v6, v7⟩ := v
  cases b
  · exact ⟨h.t.trans v1.symm, h.p.trans v2.symm, h.cap.trans v4.symm, h.buf.trans v5.symm, h.len.trans v6.symm, h.top.trans v7.symm, hl⟩
  · exact ⟨h.t.trans v1.symm, h.p.trans v2.symm, (h.k rfl).trans v3.symm, h.cap.trans v4.symm, h.buf.trans v5.symm, h.len.trans v6.symm, h.top.trans v7.symm, hl⟩

omit H in
/-- The carried registers, from a leaf. -/
theorem Car.In.of {mc : MachineData} {E : Env} (v : E.vars 18 = c.t ∧ E.vars 19 = c.p ∧ E.vars 20 = c.k ∧ E.vars 30 = c.cap ∧ E.vars 31 = c.buf ∧ E.vars 35 = c.len ∧ E.vars 38 = c.l2)
    (hv : E.vars 36 = c.l0 ∧ E.vars 37 = c.l1) {l : List (Reg64 × Sym)} (h : AllOf (fun r ↦ reg mc r.1 = r.2.eval E) (carR b ++ l)) (h3 : AllOf (fun v ↦ VecOk E v.2 (mc.zmms.get512 v.1)) carV) :
    c.In b mc ∧ AllOf (fun r ↦ reg mc r.1 = r.2.eval E) l := by
  obtain ⟨v1, v2, v3, v4, v5, v6, v7⟩ := v
  have low : ∀ j, 64 * j < 512 → lane64 (mc.zmms.get512 .mm3) j = [c.l0, c.l1].getD j 0 := fun j hj ↦ (h3.1 j hj).trans (match j with
    | 0 => hv.1
    | 1 => hv.2
    | _ + 2 => rfl)
  cases b
  · obtain ⟨g1, g2, g4, g5, g6, g7, hl⟩ := h
    exact ⟨⟨g1.trans v1, g2.trans v2, fun h ↦ (by cases h), g4.trans v4, g5.trans v5, g6.trans v6, g7.trans v7, low⟩, hl⟩
  · obtain ⟨g1, g2, g3, g4, g5, g6, g7, hl⟩ := h
    exact ⟨⟨g1.trans v1, g2.trans v2, fun _ ↦ g3.trans v3, g4.trans v4, g5.trans v5, g6.trans v6, g7.trans v7, low⟩, hl⟩

omit H in
theorem Car.In.vec {mc : MachineData} (h : c.In b mc) {E : Env} (hv : E.vars 36 = c.l0 ∧ E.vars 37 = c.l1) : AllOf (fun v ↦ VecOk E v.2 (mc.zmms.get512 v.1)) carV :=
  ⟨fun j hj ↦ (h.low j hj).trans (match j with
    | 0 => hv.1.symm
    | 1 => hv.2.symm
    | _ + 2 => rfl), trivial⟩

/-- **The state after a turn of `u` elements**, from its leaf. -/
theorem Adding.leaf (h : KeptAt rt S σ T pool wp tb cell sc 2936 blocks W m0 σ' lines' own st.data) (B : Bufs own a c.buf za zb n) (A : Adding S m0 c b a x y n d0 m st.data) {u : Nat} (hu : 0 < u) (hm : m + u ≤ n)
    {E : Env} {e : Exp} {st' : MachineState} {r2 : BitVec 64 × Nat} (G : Got S m0 [(limbAt a m 0, 24 * u), r2] E k e st.data.dmem s0 st') (hE : E.mem0 = st.data.dmem) (b1 : E.base 1 = limbAt a m 0) (b2 : E.base 2 = limbAt c.buf m 0)
    (hc : c.In b st'.data) (hw : e.words = xors 0 (3 * u)) (hl : e.lim = [(1, 0, 24 * u)]) : Adding S m0 c b a x y n d0 (m + u) st'.data := by
  have wa : NoWrap (limbAt a m 0) (24 * u) := ((windows H h B hu hm).1 _ List.mem_cons_self).noWrap
  have hf := G.frame
  rw [hl] at hf
  refine A.turn H h B hu hm hc hf (fun e' he j hj ↦ ?_) fun q h1 h2 ↦ G.off q h1 fun p hp _ b' n' hb ↦ ?_
  · have hx := mem_of_allOf G.words (hw ▸ xors_mem (3 * u) 0 (3 * e' + j) (by omega))
    have at3 : ∀ p : BitVec 64, limbAt p m 0 + BitVec.ofNat 64 (0 + 8 * (3 * e' + j)) = limbAt p (m + e') j := fun p ↦ by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 24 * m + 8 * 0 + (0 + 8 * (3 * e' + j)) = 24 * (m + e') + 8 * j by omega]
    have w1 := A.done (m + e') (by omega) j hj
    rw [ite_eq_right (show ¬ m + e' < m by omega)] at w1
    have l1 : E.load 1 (0 + 8 * (3 * e' + j)) 8 = x (m + e') j := ProverAsm.Bus.X64.Products.Tramp.load_of_wordAt b1 (by rw [at3, hE]; exact w1)
    have l2 : E.load 2 (0 + 8 * (3 * e' + j)) 8 = y (m + e') j := ProverAsm.Bus.X64.Products.Tramp.load_of_wordAt b2 (by rw [at3, hE]; exact A.new (m + e') (by omega) j hj)
    have hx' : WordAt st'.data.dmem (E.base 1 + BitVec.ofNat 64 (0 + 8 * (3 * e' + j))) 8 (BinOp.xor.apply .W64 (E.load 1 (0 + 8 * (3 * e' + j)) 8) (E.load 2 (0 + 8 * (3 * e' + j)) 8)).toNat := hx
    rw [b1, l1, l2, bv_xor64, show 0 + 8 * (3 * e' + j) = 24 * e' + 8 * j by omega] at hx'
    exact hx'
  · rw [hl] at hp
    obtain rfl := List.mem_singleton.mp hp
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    intro hx
    exact h2 ((inRange_iff wa).mpr (by simp only at hx; omega))

#guard_axioms Adding.leaf

end

end

end ProverX64V3Clmul.Shim.ProveJoin.BusTables
