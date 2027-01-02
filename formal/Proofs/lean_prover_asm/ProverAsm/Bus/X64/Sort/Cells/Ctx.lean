module

public import ProverAsm.Bus.X64.Sort.Cells.Ev
public import Bridge.ProverAsm.Statement.Runtime.Basic

/-!
# Where a sort's cells are

`Ctx`: the slice of `N` words at `v`, the scratch of `NB` words at `b`, the blocks `P` whose keys are read, the ancestor's pivot's word `an`, `memcpy`'s GOT slot `got`, the
frame of `F` bytes at `fb` in the stack bytes `lo` to `hi`. In the frame the bytes `h1` to `h2` are cells of one byte, the four from `q` one cell, the rest words.
`Ctx.Ok`: these areas do not wrap around, and each that the sort writes is apart from each other one. From it: cells from one place do not wrap (`wrap_of`), cells of two places are
apart (`apart_of`), and what may be written is in `Ctx.W` (`W_of`).
-/

namespace ProverAsm.Bus.X64.Sort.Cells

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

structure Ctx where
  v : BitVec 64
  N : Nat
  b : BitVec 64
  NB : Nat
  P : List (BitVec 64)
  an : BitVec 64 := 0
  hasAn : Bool := false
  got : BitVec 64
  lo : Nat
  hi : Nat
  fb : BitVec 64
  F : Nat
  h1 : Nat := 0
  h2 : Nat := 0
  q : Nat := F

namespace Ctx
variable (Y : Ctx)

/-- A cell's address. -/
def addr : Loc → BitVec 64
  | .v i => Y.v + BitVec.ofNat 64 (8 * i)
  | .b i => Y.b + BitVec.ofNat 64 (8 * i)
  | .f o | .f4 o | .f1 o => Y.fb + BitVec.ofNat 64 o
  | .k p => p + BitVec.ofNat 64 32
  | .a => Y.an
  | .g => Y.got

/-- The `c` cells from a place are there. -/
def OkR : Loc → Nat → Prop
  | .v i, c => i + c ≤ Y.N
  | .b i, c => i + c ≤ Y.NB
  | .f o, c => o % 8 = 0 ∧ o + 8 * c ≤ Y.F ∧ (o + 8 * c ≤ Y.h1 ∨ Y.h2 ≤ o) ∧ (o + 8 * c ≤ Y.q ∨ Y.q + 4 ≤ o)
  | .f4 o, c => c = 1 ∧ o = Y.q ∧ Y.q + 4 ≤ Y.F ∧ (Y.q + 4 ≤ Y.h1 ∨ Y.h2 ≤ Y.q)
  | .f1 o, c => Y.h1 ≤ o ∧ o + c ≤ Y.h2
  | .k p, c => c = 1 ∧ p ∈ Y.P
  | .a, c => c = 1 ∧ Y.hasAn = true
  | .g, c => c = 1

/-- The `n` bytes at `a` are off the stack's part. -/
def Off (a : BitVec 64) (n : Nat) : Prop := a.toNat + n ≤ Y.lo ∨ Y.hi ≤ a.toNat

structure Ok : Prop where
  vw : NoWrap Y.v (8 * Y.N)
  bw : NoWrap Y.b (8 * Y.NB)
  vs : Y.v.toNat + 8 * Y.N < 2 ^ 64
  bs : Y.b.toNat + 8 * Y.NB < 2 ^ 64
  kw : ∀ p ∈ Y.P, NoWrap (p + BitVec.ofNat 64 32) 8
  aw : Y.hasAn = true → NoWrap Y.an 8
  gw : NoWrap Y.got 8
  hw : Y.hi ≤ 2 ^ 64
  flo : Y.lo ≤ Y.fb.toNat
  fhi : Y.fb.toNat + Y.F ≤ Y.hi
  h2F : Y.h2 ≤ Y.F
  vb : Apart Y.v (8 * Y.N) Y.b (8 * Y.NB)
  vk : ∀ p ∈ Y.P, Apart Y.v (8 * Y.N) (p + BitVec.ofNat 64 32) 8
  bk : ∀ p ∈ Y.P, Apart Y.b (8 * Y.NB) (p + BitVec.ofNat 64 32) 8
  va : Y.hasAn = true → Apart Y.v (8 * Y.N) Y.an 8
  ba : Y.hasAn = true → Apart Y.b (8 * Y.NB) Y.an 8
  vg : Apart Y.v (8 * Y.N) Y.got 8
  bg : Apart Y.b (8 * Y.NB) Y.got 8
  sv : Y.Off Y.v (8 * Y.N)
  sb : Y.Off Y.b (8 * Y.NB)
  sk : ∀ p ∈ Y.P, Y.Off (p + BitVec.ofNat 64 32) 8
  sa : Y.hasAn = true → Y.Off Y.an 8
  sg : Y.Off Y.got 8

/-- The bytes that the sort may write: the slice, the scratch, the stack's part. -/
def W (p : BitVec 64) : Prop := InRange Y.v (8 * Y.N) p ∨ InRange Y.b (8 * Y.NB) p ∨ (Y.lo ≤ p.toNat ∧ p.toNat < Y.hi)

end Ctx

end

public section

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

theorem Loc.Apart.symm {l l' : Loc} {c c' : Nat} (h : l.Apart c l' c') : l'.Apart c' l c := by
  cases l <;> cases l' <;> simp only [Loc.Apart] at h ⊢ <;> omega

namespace Ctx
variable {Y : Ctx} {l l' : Loc} {c c' j : Nat}

/-- Where a cell is, as a number. -/
private def Pos (Y : Ctx) (l : Loc) : Prop := match l with
  | .v i => (Y.addr l).toNat = Y.v.toNat + 8 * i | .b i => (Y.addr l).toNat = Y.b.toNat + 8 * i
  | .f o => (Y.addr l).toNat = Y.fb.toNat + o | .f4 o => (Y.addr l).toNat = Y.fb.toNat + o | .f1 o => (Y.addr l).toNat = Y.fb.toNat + o
  | .k _ => True | .a => True | .g => True

theorem addr_add (h : Y.OkR l c) (hj : j < c) : Y.addr (l.add j) = Y.addr l + BitVec.ofNat 64 (l.sz * j) := by
  have e : ∀ (x : BitVec 64) (m n : Nat), x + BitVec.ofNat 64 m + BitVec.ofNat 64 n = x + BitVec.ofNat 64 (m + n) := fun x m n ↦ by rw [BitVec.add_assoc, BitVec.ofNat_add]
  cases l <;> simp only [Loc.add, addr, Loc.sz, e, OkR] at h ⊢
  · congr 2; omega
  · congr 2; omega
  · obtain rfl : j = 0 := by omega
    simp
  · congr 2; omega
  all_goals
    obtain rfl : j = 0 := by omega
    simp

/-- A cell of a range is there. -/
theorem okR_add (h : Y.OkR l c) (hj : j < c) : Y.OkR (l.add j) 1 := by
  cases l <;> simp only [Loc.add, OkR] at h ⊢ <;> first | omega | exact ⟨trivial, h.2⟩ | rfl | trivial

/-- Where the cells of a place begin, as a number. -/
private theorem toNat_addr (hY : Y.Ok) (h : Y.OkR l c) (hc : 0 < c) :
    (Y.addr l).toNat + l.sz * c ≤ 2 ^ 64 ∧ Y.Pos l := by
  have h1 := hY.vw; have h2 := hY.bw; have h3 := hY.fhi; have h4 := hY.hw; have h5 := hY.h2F
  unfold NoWrap at h1 h2
  cases l <;> simp only [Pos, addr, OkR, Loc.sz, and_true] at h ⊢
  · rw [toNat_add_ofNat _ _ (by omega)]; omega
  · rw [toNat_add_ofNat _ _ (by omega)]; omega
  · rw [toNat_add_ofNat _ _ (by omega)]; omega
  · rw [toNat_add_ofNat _ _ (by omega)]; omega
  · rw [toNat_add_ofNat _ _ (by omega)]; omega
  · have := hY.kw _ h.2; unfold NoWrap at this; omega
  · have := hY.aw h.2; unfold NoWrap at this; omega
  · have := hY.gw; unfold NoWrap at this; omega

theorem wrap_of (hY : Y.Ok) (h : Y.OkR l c) (hc : 0 < c) : (Y.addr l).toNat + l.sz * c ≤ 2 ^ 64 := (toNat_addr hY h hc).1

/-- **Cells of two places are apart**, one of them written. -/
theorem apart_of (hY : Y.Ok) (h : Y.OkR l c) (h' : Y.OkR l' c') (hc : 0 < c) (hc' : 0 < c') (hw : l.wr = true ∨ l'.wr = true) (ha : l.Apart c l' c') :
    (Y.addr l).toNat + l.sz * c ≤ (Y.addr l').toNat ∨ (Y.addr l').toNat + l'.sz * c' ≤ (Y.addr l).toNat := by
  have t := (toNat_addr hY h hc).2
  have t' := (toNat_addr hY h' hc').2
  have e7 := hY.flo; have e8 := hY.fhi; have e9 := hY.h2F
  have p1 : ∀ {x n y m}, Apart x n y m → x.toNat + n ≤ y.toNat ∨ y.toNat + m ≤ x.toNat := fun h ↦ h
  have p2 : ∀ {x n}, Y.Off x n → x.toNat + n ≤ Y.lo ∨ Y.hi ≤ x.toNat := fun h ↦ h
  have key : ∀ {l l' : Loc} {c c' : Nat}, Y.OkR l c → Y.OkR l' c' → l.wr = true → l.Apart c l' c' → Y.Pos l → Y.Pos l' →
      (Y.addr l).toNat + l.sz * c ≤ (Y.addr l').toNat ∨ (Y.addr l').toNat + l'.sz * c' ≤ (Y.addr l).toNat := by
    intro l l' c c' h h' hw ha t t'
    cases l' with
    | v j =>
      have e1 := p1 hY.vb; have e4 := p2 hY.sv
      cases l <;> simp only [Pos, OkR, Loc.sz, Loc.Apart, Loc.wr, Bool.false_eq_true] at h h' t t' ha hw ⊢ <;> omega
    | b j =>
      have e1 := p1 hY.vb; have e4 := p2 hY.sb
      cases l <;> simp only [Pos, OkR, Loc.sz, Loc.Apart, Loc.wr, Bool.false_eq_true] at h h' t t' ha hw ⊢ <;> omega
    | f j | f4 j | f1 j =>
      have e1 := p2 hY.sv; have e4 := p2 hY.sb
      cases l <;> simp only [Pos, OkR, Loc.sz, Loc.Apart, Loc.wr, Bool.false_eq_true] at h h' t t' ha hw ⊢ <;> omega
    | k p =>
      have hp : p ∈ Y.P := h'.2
      have hc : c' = 1 := h'.1
      have e1 := p1 (hY.vk p hp); have e2 := p1 (hY.bk p hp); have e4 := p2 (hY.sk p hp)
      generalize hz : p + BitVec.ofNat 64 32 = z at e1 e2 e4
      have hz' : Y.addr (.k p) = z := hz
      rw [hz']
      cases l <;> simp only [Pos, OkR, Loc.sz, Loc.wr, Bool.false_eq_true] at h t hw ⊢ <;> omega
    | a =>
      have hp : Y.hasAn = true := h'.2
      have hc : c' = 1 := h'.1
      have e1 := p1 (hY.va hp); have e2 := p1 (hY.ba hp); have e4 := p2 (hY.sa hp)
      have hz' : Y.addr .a = Y.an := rfl
      rw [hz']
      cases l <;> simp only [Pos, OkR, Loc.sz, Loc.wr, Bool.false_eq_true] at h t hw ⊢ <;> omega
    | g =>
      have hc : c' = 1 := h'
      have e1 := p1 hY.vg; have e2 := p1 hY.bg; have e4 := p2 hY.sg
      have hz' : Y.addr .g = Y.got := rfl
      rw [hz']
      cases l <;> simp only [Pos, OkR, Loc.sz, Loc.wr, Bool.false_eq_true] at h t hw ⊢ <;> omega
  rcases hw with hw | hw
  · exact key h h' hw ha t t'
  · exact (key h' h hw ha.symm t' t).symm

/-- A written cell's bytes are in `W`. -/
theorem W_of (hY : Y.Ok) (h : Y.OkR l c) (hc : 0 < c) (hw : l.wr = true) {p : BitVec 64} (h1 : (Y.addr l).toNat ≤ p.toNat) (h2 : p.toNat < (Y.addr l).toNat + l.sz * c) : Y.W p := by
  have t := (toNat_addr hY h hc).2
  have e1 := hY.vw; have e2 := hY.bw; have e7 := hY.flo; have e8 := hY.fhi; have e9 := hY.h2F
  unfold NoWrap at e1 e2
  unfold W
  rw [inRange_iff e1, inRange_iff e2]
  cases l <;> simp only [Pos, OkR, Loc.sz, Loc.wr, Bool.false_eq_true] at h t hw h2 <;> omega

end Ctx

namespace Loc
variable {l l' : Loc} {c c' j j' : Nat}

theorem Apart.ne (h : l.Apart c l' c') (hj : j < c) (hj' : j' < c') : l.add j ≠ l'.add j' := by
  cases l <;> cases l' <;> simp only [Apart, add, ne_eq, v.injEq, b.injEq, f.injEq, f1.injEq, reduceCtorEq, not_false_eq_true] at h ⊢ <;> omega

/-- A cell that is none of a place's is apart from them. -/
theorem apart_of_not {Y : Ctx} (h : Y.OkR l 1) (h' : Y.OkR l' c') (hw : l'.wr = true) (hn : ∀ j < c', l'.add j ≠ l) : l.Apart 1 l' c' := by
  cases l <;> cases l' <;> simp only [Apart, Loc.wr, Bool.false_eq_true] at hw ⊢
  · rename_i i j; have := hn (i - j); simp only [add, ne_eq, v.injEq] at this; omega
  · rename_i i j; have := hn (i - j); simp only [add, ne_eq, b.injEq] at this; omega
  · rename_i i j; have := hn ((i - j) / 8); simp only [add, ne_eq, f.injEq, Ctx.OkR] at this h h'; omega
  · simp only [Ctx.OkR] at h h'; have := hn 0 (by omega); simp only [add, ne_eq, f4.injEq] at this; omega
  · rename_i i j; have := hn (i - j); simp only [add, ne_eq, f1.injEq] at this; omega

theorem add_inj {Y : Ctx} (h : Y.OkR l c) (hj : j < c) (hj' : j' < c) (e : l.add j = l.add j') : j = j' := by
  cases l <;> simp only [add, v.injEq, b.injEq, f.injEq, f1.injEq, Ctx.OkR] at e h <;> omega

end Loc

end

end ProverAsm.Bus.X64.Sort.Cells
