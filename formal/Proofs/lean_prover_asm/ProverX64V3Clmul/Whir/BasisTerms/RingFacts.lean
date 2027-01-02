module

public import ProverX64V3Clmul.Whir.BasisTerms.Patterns
public import ProverX64V3Clmul.Whir.BasisTerms.RingChecks
public import ProverAsm.Model.Whir.StackOpen.Weight
public import ProverAsm.Mle.Loop

/-!
# `Terms::lift`'s blocks: the rings' numbers, tables and arrays

- `lookup_get`, `apply_bytes`, `row_sum`: a ring's value by the `24` byte tables.
- `Win`, `segL`, `segRow`, `segCol`: a ring's window on the block, and the part of it in one row of the high factor. `seg_ok`: that part is the whole of a row of the low factor or the
  whole block. `val_in`, `val_out`: the ring's value.
- `Nm`: a symbolic word is a number. `W`: the ghosts of a ring, a segment and a block of `64`, as numbers; `St`: a cut's ghosts are these.
- `Arr`: an array of the locals holds given words. `own_at`, `keep_at`: parts of the locals are the claim's, and the bytes outside a cut's own parts stay.
-/

namespace ProverX64V3Clmul.Whir.BasisTerms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Runtime ProverX64V3Clmul.Whir.Chunks ProverX64V3Clmul.Whir.ChunkWalk
  ProverX64V3Clmul.Whir.Kernels
open ProverAsm.Contract.Whir (lookupTables)
open ProverAsm.Model.Whir.StackOpen (RingWeight eBit limbAt apply_eq_sum sum_range_blocks)
open ProverAsm.Statement.Whir (EsAt)
open ProverX64V3Clmul.Whir.BasisTermsClosure02 (code)

/-! ## The byte tables -/

@[expose] public section

/-- Byte `c` of an element. -/
def byteE (x : E) (c : Nat) : Nat := (byteOf (limb x (c / 8)) (c % 8)).toNat

/-- **Entry `v` of table `c`** of the weights `w`. -/
def tabE (w : Array E) (c v : Nat) : E := ∑ b ∈ Finset.range 8, if v.testBit b then w.getD (8 * c + b) 0 else 0

end

public section

theorem flat_getE (f : Nat → List E) (k : Nat) (hf : ∀ i, (f i).length = k) (n : Nat) : ∀ (i : Nat), i < n → ∀ o < k,
    ((List.range n).flatMap f).getD (k * i + o) 0 = (f i).getD o 0 := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    intro i hi o ho
    have hl : ((List.range n).flatMap f).length = k * n := by
      simp [List.length_flatMap, hf, Nat.mul_comm]
    rw [List.range_succ, List.flatMap_append]
    by_cases h : i < n
    · have : k * i + k ≤ k * n := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h
      rw [List.getD_append _ _ _ _ (by omega)]; exact ih i h o ho
    · obtain rfl : i = n := by omega
      rw [List.getD_append_right _ _ _ _ (by omega), hl, Nat.add_sub_cancel_left]
      simp

/-- **An entry of the tables in memory.** -/
theorem lookup_get (w : Array E) {c v : Nat} (hc : c < w.size / 8) (hv : v < 256) : (lookupTables w).getD (259 * c + v) 0 = tabE w c v := by
  rw [lookupTables, flat_getE _ 259 (fun _ ↦ by simp) _ c hc v (by omega), List.getD_append _ _ _ _ (by simpa using hv), List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hv, Option.map_some, Option.getD_some, ProverAsm.Mle.foldl_if_add_eq_sum]
  rfl

theorem lookup_len (w : Array E) : (lookupTables w).length = 259 * (w.size / 8) := by
  simp [lookupTables, List.length_flatMap, Nat.mul_comm]

theorem byteE_lt (x : E) (c : Nat) : byteE x c < 256 := UInt8.toNat_lt _

theorem eBit_byte (x : E) {c b : Nat} (hc : c < 24) (hb : b < 8) : eBit x (8 * c + b) = (byteE x c).testBit b := by
  have e : limbAt x (c / 8) = ⟨UInt64.ofBitVec (limb x (c / 8))⟩ := by
    rcases (by omega : c / 8 = 0 ∨ c / 8 = 1 ∨ c / 8 = 2) with h | h | h <;> rw [h] <;> rfl
  rw [eBit, show (8 * c + b) / 64 = c / 8 by omega, show (8 * c + b) % 64 = 8 * (c % 8) + b by omega, e, byteE, byteOf]
  show (limb x (c / 8)).toNat.testBit _ = _
  rw [UInt8.toNat_ofNat', show (2 ^ 8 : Nat) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, decide_eq_true hb, Bool.true_and, Nat.add_comm]

/-- **A ring's value**, a table for each byte. -/
theorem apply_bytes (w : Array E) (x : E) : (⟨w, []⟩ : RingWeight).apply x = ∑ c ∈ Finset.range 24, tabE w c (byteE x c) := by
  rw [apply_eq_sum, show ProverAsm.Model.Whir.StackOpen.degreeE = 8 * 24 from rfl, sum_range_blocks]
  refine Finset.sum_congr rfl fun c hc ↦ Finset.sum_congr rfl fun b hb ↦ ?_
  rw [eBit_byte x (Finset.mem_range.mp hc) (Finset.mem_range.mp hb)]

/-- The tables of the first `16` bytes, and of the last `8`. -/
theorem tab_lo (w : Array E) (hw : w.size = 192) {c : Nat} (hc : c < 16) (v : Nat) : tabE (w.extract 0 128) c v = tabE w c v := by
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  have hb := Finset.mem_range.mp hb
  have : (w.extract 0 128).getD (8 * c + b) 0 = w.getD (8 * c + b) 0 := by
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_extract, hw]
    rw [ite_eq_left (by omega), Nat.zero_add]
  rw [this]

theorem tab_hi (w : Array E) (hw : w.size = 192) {c : Nat} (hc : c < 8) (v : Nat) : tabE (w.extract 128 192) c v = tabE w (16 + c) v := by
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  have hb := Finset.mem_range.mp hb
  have : (w.extract 128 192).getD (8 * c + b) 0 = w.getD (8 * (16 + c) + b) 0 := by
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_extract, hw]
    rw [ite_eq_left (by omega)]; congr 2; omega
  rw [this]

end

/-! ## A ring on a block -/

@[expose] public section

/-- **The ring's window holds the block `h`.** -/
structure Win (r : RingJ) (h : Nat) : Prop where
  lo : r.off ≤ 1024 * h
  hi : 1024 * h + 1024 ≤ r.off + r.len

/-- The place of the block in the window. -/
def winX (r : RingJ) (h : Nat) : Nat := 1024 * h - r.off
/-- A segment's length; the row of the segment at the element `d` of the block, and its place in the row. -/
def segL (r : RingJ) : Nat := min r.lo.length 1024
def segRow (r : RingJ) (h d : Nat) : Nat := (winX r h + d) / r.lo.length
def segCol (r : RingJ) (h d : Nat) : Nat := (winX r h + d) % r.lo.length

/-- What is left of a segment after `b` blocks of `64`, and the elements of the block `b`. -/
def segRem (r : RingJ) (b : Nat) : Nat := segL r - 64 * b
def segN (r : RingJ) (b : Nat) : Nat := min (segRem r b) 64

/-- The product at element `x` of block `b` of a segment. -/
def prodE (r : RingJ) (h d b x : Nat) : E := r.lo.getD (segCol r h d + 64 * b + x) 0 * r.hi.getD (segRow r h d) 0

end

public section

variable {r : RingJ} {h d b n : Nat}

theorem segL_dvd (hs : r.Shape n) : segL r ∣ 1024 ∧ 32 ∣ segL r ∧ 0 < segL r ∧ segL r ≤ 1024 ∧ segL r ≤ r.lo.length := by
  have h1 := hs.lo32
  have h2 := hs.lo0
  unfold segL
  rcases hs.block with hb | hb
  · have := Nat.le_of_dvd (by decide) hb
    rw [Nat.min_eq_left this]; exact ⟨hb, h1, h2, this, Nat.le_refl _⟩
  · have := Nat.le_of_dvd h2 hb
    rw [Nat.min_eq_right this]; exact ⟨Nat.dvd_refl _, by decide, by decide, Nat.le_refl _, this⟩

/-- **A segment** is a row of the low factor, or the whole block. -/
theorem seg_ok (hs : r.Shape n) (w : Win r h) (hd : segL r ∣ d) (hd' : d < 1024) : segRow r h d < r.hi.length ∧ segCol r h d + segL r ≤ r.lo.length ∧ d + segL r ≤ 1024 ∧
    (if ¬ (1024 - d < r.lo.length - segCol r h d) then r.lo.length - segCol r h d else 1024 - d) = segL r := by
  obtain ⟨d1, -, d3, d4, d5⟩ := segL_dvd hs
  have h1 := w.lo
  have h2 := w.hi
  have hx : 1024 ∣ winX r h := Nat.dvd_sub (Nat.dvd_mul_right ..) hs.off
  have e1 : d + segL r ≤ 1024 := by
    obtain ⟨p, hp⟩ := hd
    obtain ⟨q, hq⟩ := d1
    rw [hp] at hd' ⊢
    rw [hq] at hd'
    have : p < q := Nat.lt_of_mul_lt_mul_left hd'
    calc segL r * p + segL r = segL r * (p + 1) := (Nat.mul_succ _ _).symm
      _ ≤ segL r * q := Nat.mul_le_mul_left _ this
      _ = 1024 := hq.symm
  refine ⟨?_, ?_, e1, ?_⟩
  · refine (Nat.div_lt_iff_lt_mul hs.lo0).mpr ?_
    rw [Nat.mul_comm, hs.tile]; unfold winX; omega
  all_goals
    unfold segCol
    rcases hs.block with hb | hb
    · have hL : segL r = r.lo.length := Nat.min_eq_left (Nat.le_of_dvd (by decide) hb)
      have : (winX r h + d) % r.lo.length = 0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_add (Nat.dvd_trans hb hx) (hL ▸ hd))
      rw [this]
      first
        | omega
        | (rw [hL] at e1 ⊢; rw [ite_eq_left (by omega)]; omega)
    · have hL : segL r = 1024 := Nat.min_eq_right (Nat.le_of_dvd hs.lo0 hb)
      have h0 : d = 0 := by rw [hL] at hd; exact Nat.eq_zero_of_dvd_of_lt hd hd'
      subst h0
      have hm : 1024 ∣ (winX r h + 0) % r.lo.length := (Nat.dvd_mod_iff hb).2 hx
      have hl := Nat.mod_lt (winX r h + 0) hs.lo0
      obtain ⟨p, hp⟩ := hm
      obtain ⟨q, hq⟩ := hb
      rw [hp, hq] at hl ⊢
      have : p < q := Nat.lt_of_mul_lt_mul_left hl
      rw [hL]
      first
        | omega
        | (split <;> omega)

/-- **The ring's value** at element `x` of block `b` of the segment at `d`. -/
theorem val_in (hs : r.Shape n) (w : Win r h) (hd : segL r ∣ d) (hd' : d < 1024) {x : Nat} (hx : 64 * b + x < segL r) :
    r.val (1024 * h + (d + 64 * b + x)) = (⟨r.w, []⟩ : RingWeight).apply (prodE r h d b x) := by
  obtain ⟨-, h2, h3, -⟩ := seg_ok hs w hd hd'
  have w1 := w.lo
  have w2 := w.hi
  have hy : 1024 * h + (d + 64 * b + x) - r.off = (winX r h + d) + (64 * b + x) := by unfold winX; omega
  have hm : ((winX r h + d) + (64 * b + x)) % r.lo.length = segCol r h d + 64 * b + x := by
    have hc : (winX r h + d) % r.lo.length + segL r ≤ r.lo.length := h2
    rw [Nat.add_mod, Nat.mod_eq_of_lt (a := 64 * b + x) (by omega), Nat.mod_eq_of_lt (by omega)]; unfold segCol; omega
  have hq : ((winX r h + d) + (64 * b + x)) / r.lo.length = segRow r h d := by
    have e := Nat.div_add_mod (winX r h + d) r.lo.length
    have hc : (winX r h + d) % r.lo.length + segL r ≤ r.lo.length := h2
    have hz : ((winX r h + d) % r.lo.length + (64 * b + x)) / r.lo.length = 0 := Nat.div_eq_of_lt (by omega)
    rw [show winX r h + d + (64 * b + x) = r.lo.length * ((winX r h + d) / r.lo.length) + ((winX r h + d) % r.lo.length + (64 * b + x)) by omega, Nat.mul_add_div hs.lo0, hz,
      Nat.add_zero]
    rfl
  rw [RingJ.val, ite_eq_left (by omega), hy, hm, hq]; rfl

/-- A window that does not hold the block has no element of it. -/
theorem val_out (hs : r.Shape n) (w : ¬ Win r h) {x : Nat} (hx : x < 1024) : r.val (1024 * h + x) = 0 := by
  rw [RingJ.val, ite_eq_right]
  rintro ⟨h1, h2⟩
  obtain ⟨p, hp⟩ := hs.off
  obtain ⟨q, hq⟩ := hs.len
  exact w ⟨by omega, by omega⟩

/-- The blocks of `64` of a segment have `32` or `64` elements. -/
theorem segN_or (hs : r.Shape n) (hb : 64 * b < segL r) : (segN r b = 32 ∧ segRem r b = 32) ∨ (segN r b = 64 ∧ 64 ≤ segRem r b) := by
  obtain ⟨-, ⟨p, hp⟩, -⟩ := segL_dvd hs
  unfold segN segRem
  omega

end

/-! ## Numbers -/

@[expose] public section

/-- **The word `s` is the number `n`.** -/
def Nm [Kraken.Labels] (env : Env) (s : Sym) (n : Nat) : Prop := s.eval env = BitVec.ofNat 64 n ∧ n < 2 ^ 64

end

public section

section nm
variable [Kraken.Labels] {env : Env} {s t : Sym} {c : SBool} {x y : Nat}

theorem Nm.add (h : Nm env s x) (h' : Nm env t y) (hlt : x + y < 2 ^ 64) : Nm env (.bin .add .W64 s t) (x + y) :=
  ⟨by show BinOp.apply .add .W64 (s.eval env) (t.eval env) = _; rw [h.1, h'.1, add64, nadd], hlt⟩
theorem Nm.sub (h : Nm env s x) (h' : Nm env t y) (hle : y ≤ x) : Nm env (.bin .sub .W64 s t) (x - y) :=
  ⟨by show BinOp.apply .sub .W64 (s.eval env) (t.eval env) = _; rw [h.1, h'.1, sub64, nsub hle], Nat.lt_of_le_of_lt (Nat.sub_le _ _) h.2⟩
theorem Nm.mul (h : Nm env s x) (h' : Nm env t y) (hlt : x * y < 2 ^ 64) : Nm env (.bin .mul .W64 s t) (x * y) :=
  ⟨by show BinOp.apply .mul .W64 (s.eval env) (t.eval env) = _; rw [h.1, h'.1, mul64, nmul], hlt⟩
theorem Nm.lit (x : Nat) (hlt : x < 2 ^ 64) : Nm env (.lit x) x := ⟨rfl, hlt⟩
theorem Nm.and_self (h : Nm env s x) : Nm env (.bin .and .W64 s s) x :=
  ⟨by show BinOp.apply .and .W64 (s.eval env) (s.eval env) = _; rw [and64, BitVec.and_self, h.1], h.2⟩
theorem Nm.ult (h : Nm env s x) (h' : Nm env t y) : (SBool.cmp .ult .W64 s t).eval env = decide (x < y) := by
  rw [ev_ult, h.1, h'.1, toNat_ofNat_of h.2, toNat_ofNat_of h'.2]
theorem Nm.eq (h : Nm env s x) (h' : Nm env t y) : (SBool.cmp .eq .W64 s t).eval env = decide (x = y) := by
  rw [ev_eq, h.1, h'.1]; exact decide_eq_decide.mpr ⟨ofNat_inj h.2 h'.2, fun e ↦ by rw [e]⟩
/-- The test `t < s`, as the code makes it. -/
theorem Nm.gt (h : Nm env s x) (h' : Nm env t y) : (SBool.and (.not (.cmp .ult .W64 s t)) (.not (.cmp .eq .W64 s t))).eval env = decide (y < x) := by
  show (!SBool.eval _ _ && !SBool.eval _ _) = _
  rw [h.ult h', h.eq h', ← decide_not, ← decide_not, ← Bool.decide_and]
  exact decide_eq_decide.mpr (by omega)
theorem ev_not {P : Prop} [Decidable P] (h : c.eval env = decide P) : (SBool.not c).eval env = decide (¬ P) := by
  show (!SBool.eval _ _) = _
  rw [h, decide_not]
theorem Nm.ite {P : Prop} [Decidable P] (hc : c.eval env = decide P) (h : Nm env s x) (h' : Nm env t y) : Nm env (.ite c s t) (if P then x else y) := by
  have e : (Sym.ite c s t).eval env = if c.eval env then s.eval env else t.eval env := rfl
  by_cases hP : P
  · rw [ite_eq_left hP]; exact ⟨by rw [e, hc, ite_eq_left (decide_eq_true hP)]; exact h.1, h.2⟩
  · rw [ite_eq_right hP]; exact ⟨by rw [e, hc, ite_eq_right (by simpa using hP)]; exact h'.1, h'.2⟩
theorem Nm.of (h : Nm env s x) (e : x = y) : Nm env s y := e ▸ h

end nm

end

/-! ## The ghosts of a ring -/

@[expose] public section

/-- Ring `i`. -/
abbrev rg (D : Dat) (i : Nat) : RingJ := D.rings.getD i default

/-- **The ghosts at the block `h`**: of the ring `i`, of its segment at the element `d`, of the segment's block `b`. -/
def W (A : BasisTermsAt) (D : Dat) (h i d b : Nat) : Nat → BitVec 64 :=
  let r := rg D i
  let nm := BitVec.ofNat 64
  fun
  | 43 => nm 1024
  | 50 => nm h
  | 51 => nm (24 * h)
  | 52 => 0#64 - nm (24 * h)
  | 53 => ent A (1024 * h)
  | 63 => A.rb + nm (176 * i)
  | 64 => A.rb + nm (176 * D.rings.length)
  | 134 => ent A (1024 * h) + nm 160
  | 70 => A.lp i
  | 71 => nm r.lo.length
  | 72 => A.hp i
  | 73 => nm r.hi.length
  | 74 => A.t0 i
  | 75 => A.t1 i
  | 80 => nm (winX r h)
  | 81 => ent A (1024 * h)
  | 82 => ent A (1024 * h) + nm 160
  | 83 => nm 1024
  | 132 => nm 16
  | 133 => nm 8
  | 84 => nm d
  | 48 => nm (segRow r h d)
  | 49 => nm (segCol r h d)
  | 85 => nm (segL r)
  | 86 => nm (d + segL r)
  | 87 => limb (r.hi.getD (segRow r h d) 0) 0
  | 88 => limb (r.hi.getD (segRow r h d) 0) 1
  | 89 => limb (r.hi.getD (segRow r h d) 0) 2
  | 90 => nm ((segL r + 63) / 64)
  | 91 => ent A (1024 * h + d)
  | 92 => A.lp i + nm (24 * segCol r h d)
  | 93 => ent A (1024 * h + d + 64 * b) + nm 160
  | 94 => nm b
  | 95 => nm (segRem r b)
  | 96 => nm (segN r b)
  | 97 => nm (segRem r b)
  | 101 => nm (segN r b)
  | 102 => nm (64 * b)
  | 103 => BinOp.apply .mulhi .W64 (nm (2 ^ 64 - 6148914691236517205)) (nm 1512 - nm (24 * segN r b))
  | 104 => nm (24 * segN r b)
  | 105 => A.lp i + nm (24 * (segCol r h d + 64 * b + segN r b))
  | 106 => A.lp i + nm (24 * (segCol r h d + 64 * b))
  | 109 => 0#64
  | 110 => nm (1536 * b)
  | 135 => nm (segN r b)
  | _ => 0

/-- The ghosts of a block, a ring, its window, a segment's start, its numbers, its blocks, one of them before and after its first numbers. -/
def lB : List Nat := [43, 50, 51, 52, 53]
def lR : List Nat := lB ++ [63, 64, 134]
def lW : List Nat := lR ++ [70, 71, 72, 73, 74, 75, 80, 81, 82, 83, 132, 133]
def lD : List Nat := lW ++ [84]
def lP : List Nat := lD ++ [48, 49]
def lG : List Nat := lP ++ [85, 86, 87, 88, 89]
def lK : List Nat := lG ++ [90, 91, 92]
def lBk : List Nat := lK ++ [93, 94, 95]
def lM : List Nat := lBk ++ [96, 97, 101, 102, 103, 104, 105, 106, 109, 110, 135]

/-- **The ghosts `l` are `w`.** -/
def St (l : List Nat) (w g : Nat → BitVec 64) : Prop := ∀ j ∈ l, g j = w j

/-- The edge's ghosts are none of `l`. -/
def free (σ : List (Nat × Sym)) (l : List Nat) : Bool := l.all fun j ↦ (σ.lookup j).isNone

end

public section

section st
variable {A : BasisTermsAt} {D : Dat} {h i d b d' b' : Nat} {g w w' : Nat → BitVec 64} {l l' : List Nat}

theorem St.sub (hg : St l w g) (hl : l'.all (l.contains ·) = true) : St l' w g := fun j hj ↦ hg j (by
  simpa using List.all_eq_true.mp hl j hj)

theorem St.keep [Kraken.Labels] {env : Env} {σ : List (Nat × Sym)} (hg : St l w env.vars) (hσ : free σ l = true) : St l w (gOf σ env) := fun j hj ↦
  (gOf_none (Option.isNone_iff_eq_none.mp (List.all_eq_true.mp hσ j hj))).trans (hg j hj)

theorem St.app (hg : St l w g) (hg' : St l' w g) : St (l ++ l') w g := fun j hj ↦ (List.mem_append.mp hj).elim (hg j) (hg' j)

theorem St.cons {j : Nat} (h1 : g j = w j) (hg : St l w g) : St (j :: l) w g := fun j' hj ↦ by
  rcases List.mem_cons.mp hj with rfl | hj
  · exact h1
  · exact hg j' hj
theorem St.nil : St [] w g := fun _ hj ↦ by cases hj

theorem W_ring (hg : St lR (W A D h i d b) g) : St lR (W A D h i d' b') g := fun j hj ↦ (hg j hj).trans (by
  simp only [lR, lB, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
theorem W_win (hg : St lW (W A D h i d b) g) : St lW (W A D h i d' b') g := fun j hj ↦ (hg j hj).trans (by
  simp only [lW, lR, lB, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
theorem W_seg (hg : St lK (W A D h i d b) g) : St lK (W A D h i d b') g := fun j hj ↦ (hg j hj).trans (by
  simp only [lK, lG, lP, lD, lW, lR, lB, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
theorem W_blk (hg : St lB (W A D h i d b) g) {i' : Nat} : St lB (W A D h i' d' b') g := fun j hj ↦ (hg j hj).trans (by
  simp only [lB, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl <;> rfl)

theorem St_of_Qk (hq : Qk A h g) : St lB (W A D h i d b) g := fun j hj ↦ by
  simp only [lB, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl
  exacts [hq.2.1, hq.1.1, hq.1.2.1, hq.1.2.2, hq.2.2]

theorem Qh_of_St (hg : St l (W A D h i d b) g) (hl : lB.all (l.contains ·) = true) : Qh h g :=
  have hg := hg.sub hl
  ⟨hg 50 (by decide), hg 51 (by decide), hg 52 (by decide)⟩

end st

end

/-! ## The arrays of the locals -/

@[expose] public section

/-- Byte `x` of the locals. -/
def lc (m : MachineData) (x : Nat) : BitVec 64 := locP m + BitVec.ofNat 64 x

/-- **The entries `lo` to `hi` of an array of the locals** at byte `o`, `n` words each, are `v`. -/
def Arr (m : MachineData) (d : DataMem) (o n lo hi : Nat) (v : Nat → Nat → BitVec 64) : Prop :=
  ∀ x, lo ≤ x → x < hi → ∀ l < n, ∀ t < 8, d.get? (lc m (o + 8 * (n * x + l) + t)) = some (byteOf (v x l) t)

/-- A part of the locals: its ghost, its size and its place. -/
abbrev Part := Nat × Nat × Nat
def Part.ws (T : List Part) : List (Nat × Nat) := T.map fun t ↦ (t.1, t.2.1)

/-- **The parts `T` are at their places**, apart from each other. -/
structure Parts (m : MachineData) (T : List Part) (g : Nat → BitVec 64) : Prop where
  at_ : ∀ t ∈ T, 0 < t.2.1 ∧ t.2.2 + t.2.1 ≤ 6064 ∧ g t.1 = lc m t.2.2
  sep : T.Pairwise fun t u ↦ t.2.2 + t.2.1 ≤ u.2.2 ∨ u.2.2 + u.2.1 ≤ t.2.2

end

public section

section arr
variable {m : MachineData} {d d' : DataMem} {o n lo hi mid : Nat} {v : Nat → Nat → BitVec 64}

theorem idx_le {n x l hi : Nat} (hx : x < hi) (hl : l < n) : n * x + l < n * hi :=
  Nat.lt_of_lt_of_le (by rw [Nat.mul_succ]; omega) (Nat.mul_le_mul_left n hx)

theorem Arr.keep (h : Arr m d o n lo hi v) (hk : ∀ x, o + 8 * (n * lo) ≤ x → x < o + 8 * (n * hi) → d'.get? (lc m x) = d.get? (lc m x)) : Arr m d' o n lo hi v :=
  fun x h1 h2 l hl t ht ↦ by
    have a1 := idx_le h2 hl
    have a2 := Nat.mul_le_mul_left n h1
    rw [hk _ (by omega) (by omega)]; exact h x h1 h2 l hl t ht

theorem Arr.sub (h : Arr m d o n lo hi v) {lo' hi' : Nat} (h1 : lo ≤ lo') (h2 : hi' ≤ hi) : Arr m d o n lo' hi' v :=
  fun x a b ↦ h x (Nat.le_trans h1 a) (Nat.lt_of_lt_of_le b h2)

theorem Arr.app (h : Arr m d o n lo mid v) (h' : Arr m d o n mid hi v) : Arr m d o n lo hi v := fun x a b ↦ by
  rcases Nat.lt_or_ge x mid with h1 | h1
  · exact h x a h1
  · exact h' x h1 b

theorem Arr.nil : Arr m d o n lo lo v := fun x a b ↦ by omega

/-- The entries from the bytes of a region at entry `lo`. -/
theorem Arr.of_bytes {p : BitVec 64} {F : Nat → BitVec 64} {N : Nat} (h : ∀ i < N, d.get? (p + BitVec.ofNat 64 i) = some (byteOf (F (i / 8)) (i % 8)))
    (hp : p = lc m (o + 8 * (n * lo))) (hN : N = 8 * (n * (hi - lo))) (hF : ∀ x, lo ≤ x → x < hi → ∀ l < n, F (n * (x - lo) + l) = v x l) : Arr m d o n lo hi v :=
  fun x a b l hl t ht ↦ by
    have h1 := idx_le (n := n) (show x - lo < hi - lo by omega) hl
    have h2 := h (8 * (n * (x - lo) + l) + t) (by omega)
    rw [show (8 * (n * (x - lo) + l) + t) / 8 = n * (x - lo) + l by omega, show (8 * (n * (x - lo) + l) + t) % 8 = t by omega, hF x a b l hl, hp, lc, add_ofNat_add] at h2
    have h3 : n * x = n * lo + n * (x - lo) := by rw [← Nat.mul_add, Nat.add_sub_cancel' a]
    rw [lc, show o + 8 * (n * x + l) + t = o + 8 * (n * lo) + (8 * (n * (x - lo) + l) + t) by omega]
    exact h2

/-- **A walk's load of an entry's word.** -/
theorem Arr.load [Kraken.Labels] {env : Env} (h : Arr m env.mem0 o n lo hi v) {r off p x l : Nat} (hb : env.base r = lc m p) (h1 : lo ≤ x) (h2 : x < hi) (hl : l < n)
    (e : p + off = o + 8 * (n * x + l)) : env.load r off 8 = v x l :=
  load_word (by rw [hb, lc, add_ofNat_add, e]; rfl) (wordAt_of_bytes (a := lc m (o + 8 * (n * x + l))) fun t ht ↦ by
    rw [lc, add_ofNat_add]; exact h x h1 h2 l hl t ht)

end arr

variable [Kraken.Labels] {A : BasisTermsAt} {D : Dat} {nB : Nat} {N : New} {c : Claim} {m : MachineData} {S B : Nat} {g : Nat → BitVec 64}

theorem lc_nat (h : Ok L.F (Xc A D nB N c m S)) (hS : frame + B ≤ S) {x : Nat} (hx : x < 6112) :
    (lc m x).toNat = (locP m).toNat + x ∧ (locP m).toNat + 6112 = (rspOf m).toNat ∧ (rspOf m).toNat - S + B ≤ (locP m).toNat := by
  obtain ⟨p1, p2, p3⟩ := place h hS
  refine ⟨?_, p2, p1⟩
  rw [lc, BitVec.toNat_add, BitVec.toNat_ofNat]; omega

/-- **Parts of the locals are the claim's stack.** -/
theorem own_at (h : Ok L.F (Xc A D nB N c m S)) (hS : frame + B ≤ S) {T : List Part} (hT : Parts m T g) : StOwn L.F (Xc A D nB N c m S) (Part.ws T) g := by
  refine ⟨fun p hp ↦ ?_, ?_⟩
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hp
    obtain ⟨h1, h2, h3⟩ := hT.at_ t ht
    obtain ⟨e, p2, p1⟩ := lc_nat h hS (x := t.2.2) (by omega)
    simp only [h3]
    exact stReg h1 (by omega) (by omega)
  · unfold Part.ws
    rw [List.pairwise_map]
    refine hT.sep.imp_of_mem fun {t u} ht hu htu ↦ ?_
    obtain ⟨h1, h2, h3⟩ := hT.at_ t ht
    obtain ⟨h1', h2', h3'⟩ := hT.at_ u hu
    have e := (lc_nat h hS (x := t.2.2) (by omega)).1
    have e' := (lc_nat h hS (x := u.2.2) (by omega)).1
    simp only [h3, h3', Apart, e, e']
    omega

end

end ProverX64V3Clmul.Whir.BasisTerms
