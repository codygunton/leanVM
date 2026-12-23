module

public import ProverAsm.Bus.X64.Products.RL.B.Blocks

/-!
# `RL`'s scalar message (part b): the ranges a cut holds

Some of part b's sizes need their counts' ranges where no branch checks them: a tree's values'
length at its turn (the new values' `__rust_alloc` of `96 ⌈n / 8⌉`), a `coarsen`'s `Vec`'s capacity
(its `__rust_alloc`, `__rust_realloc` of `16 c`). A cut holds ranges `[lo, hi)` of terms over its
ghosts (`SBd`, `BdOk`). Along a leaf, `B`'s under the leaf's ghosts follow from `A`'s, the leaf's
branch (`condR`: `x < c`, `x ≤ c`, `x ≥ c`, `x ≠ 0`) and the terms' shapes (`shapeR`: a literal, a
sum, a shift, a product by a literal, an `ite`, `max(x, c)`), to a depth (`rng`; `rng_sound`).
-/

namespace ProverAsm.Bus.X64.Products.RL.B

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- A range a cut holds: a term over its ghosts at least `lo`, below `hi`. -/
abbrev SBd := GT × Nat × Nat

/-- A range `[lo, hi)` of `v`. -/
def InR (r : Nat × Nat) (v : BitVec 64) : Prop := r.1 ≤ v.toNat ∧ v.toNat < r.2

/-- No range. -/
def fullR : Nat × Nat := (0, 2 ^ 64)

/-- Both ranges. -/
def meet (a b : Nat × Nat) : Nat × Nat := (max a.1 b.1, min a.2 b.2)

theorem inR_full (v : BitVec 64) : InR fullR v := ⟨Nat.zero_le _, v.isLt⟩

theorem inR_meet {a b : Nat × Nat} {v : BitVec 64} (ha : InR a v) (hb : InR b v) : InR (meet a b) v :=
  ⟨Nat.max_le.mpr ⟨ha.1, hb.1⟩, Nat.lt_min.mpr ⟨ha.2, hb.2⟩⟩

/-- The range the leaf's branch `p` gives `s`. -/
def condR (s : Sym) (p : SBool × Bool) : Nat × Nat :=
  match p with
  | (.and (.not (.cmp .ult .W64 x (.lit c))) (.not (.cmp .eq .W64 x' (.lit c'))), false) =>
    if x == s && x' == s && c == c' && decide (c < 2 ^ 64) then (0, c + 1) else fullR
  | (.cmp .ult .W64 x (.lit c), true) => if x == s && decide (c < 2 ^ 64) then (0, c) else fullR
  | (.not (.cmp .ult .W64 x (.lit c)), false) => if x == s && decide (c < 2 ^ 64) then (0, c) else fullR
  | (.not (.cmp .ult .W64 x (.lit c)), true) => if x == s && decide (c < 2 ^ 64) then (c, 2 ^ 64) else fullR
  | (b, z) => match zc b z with
    | some (t, .W64, false) => if t == s then (1, 2 ^ 64) else fullR
    | _ => fullR

/-- The range the leaf's branch `cs` gives `s`. -/
def condsR (cs : List (SBool × Bool)) (s : Sym) : Nat × Nat := cs.foldr (fun p r => meet (condR s p) r) fullR

/-- The range `A`'s ranges `As` give `s`. -/
def lookR (As : List (Sym × Nat × Nat)) (s : Sym) : Nat × Nat :=
  As.foldr (fun q r => if q.1 == s then meet q.2 r else r) fullR

/-- The range of `s` by its shape, `f` its parts' ranges. -/
def shapeR (f : Sym → Nat × Nat) : Sym → Nat × Nat
  | .lit n => (n % 2 ^ 64, n % 2 ^ 64 + 1)
  | .bin .add .W64 a b =>
    if (f a).2 + (f b).2 ≤ 2 ^ 64 + 1 then ((f a).1 + (f b).1, (f a).2 + (f b).2 - 1) else fullR
  | .bin .shr .W64 a (.lit k) => if k < 64 then ((f a).1 / 2 ^ k, ((f a).2 - 1) / 2 ^ k + 1) else fullR
  | .bin .shl .W64 a (.lit k) =>
    if k < 64 ∧ ((f a).2 - 1) * 2 ^ k < 2 ^ 64 then ((f a).1 * 2 ^ k, ((f a).2 - 1) * 2 ^ k + 1) else fullR
  | .bin .mul .W64 a (.lit m) =>
    if m < 2 ^ 64 ∧ ((f a).2 - 1) * m < 2 ^ 64 then ((f a).1 * m, ((f a).2 - 1) * m + 1) else fullR
  | .ite (.not (.cmp .ult .W64 x (.lit c))) a b =>
    if x == a && decide (c < 2 ^ 64) then (min (max c (f a).1) (f b).1, max (f a).2 (f b).2)
    else (min (f a).1 (f b).1, max (f a).2 (f b).2)
  | .ite _ a b => (min (f a).1 (f b).1, max (f a).2 (f b).2)
  | _ => fullR

/-- **The range of `s`** from `A`'s ranges `As` and the leaf's branch `cs`, to depth `n`. -/
def rng (As : List (Sym × Nat × Nat)) (cs : List (SBool × Bool)) : Nat → Sym → Nat × Nat
  | 0, s => meet (lookR As s) (condsR cs s)
  | n + 1, s => meet (meet (lookR As s) (condsR cs s)) (shapeR (rng As cs n) s)

/-- A cut's ranges at ghosts `g`. -/
def BdOk (g : Nat → BitVec 64) (bs : List SBd) : Prop := ∀ q ∈ bs, InR q.2 (q.1.eval g)

/-- A cut's ranges over symbolic values. -/
def symBd (bs : List SBd) : List (Sym × Nat × Nat) := bs.map fun q => (q.1.toSym, q.2)

/-- **The check of a leaf's ranges**: `B`'s ranges `bsB` under the leaf's ghosts `σ` follow from
`A`'s `bsA` and the leaf's branch `cs`. -/
def bndOk (bsA : List SBd) (σ : List (Nat × Sym)) (cs : List (SBool × Bool)) (bsB : List SBd) : Bool :=
  bsB.all fun q => let r := rng (symBd bsA) cs 4 (q.1.sub σ); decide (q.2.1 ≤ r.1 ∧ r.2 ≤ q.2.2)

/-- A range's ghosts. -/
def SBd.vars (q : SBd) : List Nat := q.1.vars

/-- **The ranges tree `t`'s cut at directive `i` holds**: the later trees' values' lengths (and its
own at its turn: a leaf into the next tree's turn brings that tree's, `tB`) below `2^59`; after a `coarsen`'s capacity overflow check (its `__rust_alloc`,
6476 and 6567) the new capacity (1124) from `4` to below `2^59`. -/
def bdS (t i : Nat) : List SBd :=
  (if i == 6476 || i == 6567 then [(.var 1124, 4, 2 ^ 59)] else []) ++
    ((List.range 3).filter fun u => t < u || (u == t && i == 6371)).map fun u => (.var (1702 + 10 * u), 0, 2 ^ 59)

/-- The tree whose facts a leaf of tree `k` brings to a cut at directive `n`: the next tree's at its
turn (6371, `next k`), else `k`'s. -/
def tB (k n : Nat) : Nat := if n == 6371 then k + 1 else k

theorem tB_ne {k n : Nat} (h : n ≠ 6371) : tB k n = k := by
  simp [tB, h]

/-- **The check of a call's ranges**: `B`'s read no result (`ex`) and follow from `A`'s (`bndOk`). -/
def callBnd (bsA : List SBd) (σ : List (Nat × Sym)) (ex : List Nat) (cs : List (SBool × Bool))
    (bsB : List SBd) : Bool :=
  bsB.all (fun q => q.vars.all fun j => !ex.contains j) && bndOk bsA σ cs bsB

/-! ## Soundness -/

section
variable [Kraken.Labels]

omit [Kraken.Labels] in
theorem ult64 (x : BitVec 64) {c : Nat} (hc : c < 2 ^ 64) :
    CmpOp.apply .ult .W64 x (BitVec.ofNat 64 c) = decide (x.toNat < c) := by
  simp only [CmpOp.apply, low, Width.bits, BitVec.setWidth_eq, BitVec.ult, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hc]

omit [Kraken.Labels] in
theorem eq64 (x : BitVec 64) {c : Nat} (hc : c < 2 ^ 64) :
    CmpOp.apply .eq .W64 x (BitVec.ofNat 64 c) = decide (x.toNat = c) := by
  simp only [CmpOp.apply, low, Width.bits, BitVec.setWidth_eq]
  have e : (x == BitVec.ofNat 64 c) = decide (x.toNat = (BitVec.ofNat 64 c).toNat) := by
    by_cases h : x = BitVec.ofNat 64 c
    · simp [h]
    · rw [beq_eq_false_iff_ne.mpr h, eq_comm, decide_eq_false_iff_not]
      exact fun he => h (BitVec.eq_of_toNat_eq he)
  rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]

theorem condR_sound {e : Env} (s : Sym) (p : SBool × Bool) (hp : p.1.eval e = p.2) : InR (condR s p) (s.eval e) := by
  unfold condR
  split
  · rename_i x c x' c'
    split
    · rename_i h
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, hc⟩ := h
      simp only [SBool.eval, Sym.eval, ult64 _ hc, eq64 _ hc, Bool.and_eq_false_iff, Bool.not_eq_false',
        decide_eq_true_eq] at hp
      exact ⟨Nat.zero_le _, by omega⟩
    · exact inR_full _
  · rename_i x c
    split
    · rename_i h
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨rfl, hc⟩ := h
      simp only [SBool.eval, Sym.eval, ult64 _ hc, decide_eq_true_eq] at hp
      exact ⟨Nat.zero_le _, hp⟩
    · exact inR_full _
  · rename_i x c
    split
    · rename_i h
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨rfl, hc⟩ := h
      simp only [SBool.eval, Sym.eval, ult64 _ hc, Bool.not_eq_false', decide_eq_true_eq] at hp
      exact ⟨Nat.zero_le _, hp⟩
    · exact inR_full _
  · rename_i x c
    split
    · rename_i h
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨rfl, hc⟩ := h
      simp only [SBool.eval, Sym.eval, ult64 _ hc, Bool.not_eq_true', decide_eq_false_iff_not] at hp
      exact ⟨by omega, (Sym.eval e x).isLt⟩
    · exact inR_full _
  · rename_i b z _ _ _ _
    split
    · rename_i t hz
      split
      · rename_i ht
        rw [beq_iff_eq] at ht
        subst ht
        have h0 := zc_spec b z hz hp
        refine ⟨?_, (Sym.eval e t).isLt⟩
        rcases Nat.eq_zero_or_pos (Sym.eval e t).toNat with h | h
        · rw [eq64 _ (by decide), h] at h0; simp at h0
        · exact h
      · exact inR_full _
    · exact inR_full _

theorem condsR_sound {e : Env} {cs : List (SBool × Bool)} (hc : CondsOk e cs) (s : Sym) :
    InR (condsR cs s) (s.eval e) := by
  unfold condsR
  induction cs with
  | nil => exact inR_full _
  | cons p cs ih =>
    rw [List.foldr_cons]
    obtain ⟨h1, h2⟩ := hc
    exact inR_meet (condR_sound s p h1) (ih h2)

theorem lookR_sound {e : Env} {As : List (Sym × Nat × Nat)} (hA : ∀ q ∈ As, InR q.2 (q.1.eval e)) (s : Sym) :
    InR (lookR As s) (s.eval e) := by
  unfold lookR
  induction As with
  | nil => exact inR_full _
  | cons q As ih =>
    rw [List.foldr_cons]
    have ih' := ih fun q' hq' => hA q' (List.mem_cons_of_mem _ hq')
    split
    · rename_i h
      rw [beq_iff_eq] at h
      subst h
      exact inR_meet (hA q (List.mem_cons_self ..)) ih'
    · exact ih'

omit [Kraken.Labels] in
theorem shc64 {k : Nat} (hk : k < 64) : shiftCount .W64 (BitVec.ofNat 64 k) = k := by
  simp only [shiftCount, low, Width.bits, shiftMask, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [show (0x3f : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem shapeR_sound {e : Env} {f : Sym → Nat × Nat} (hf : ∀ s, InR (f s) (s.eval e)) (s : Sym) :
    InR (shapeR f s) (s.eval e) := by
  unfold shapeR
  split
  · rename_i n
    simp only [Sym.eval, InR, BitVec.toNat_ofNat]
    omega
  · rename_i a b
    split
    · rename_i h
      have ha := hf a
      have hb := hf b
      simp only [InR] at ha hb ⊢
      simp only [Sym.eval, BinOp.apply, ext, low, Width.bits, BitVec.setWidth_eq, BitVec.toNat_add]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    · exact inR_full _
  · rename_i a k
    split
    · rename_i hk
      have ha := hf a
      simp only [InR] at ha ⊢
      simp only [Sym.eval, BinOp.apply, ext, low, Width.bits, BitVec.setWidth_eq, shc64 hk,
        BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      refine ⟨Nat.div_le_div_right ha.1, Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))⟩
    · exact inR_full _
  · rename_i a k
    split
    · rename_i h
      obtain ⟨hk, hm⟩ := h
      have ha := hf a
      simp only [InR] at ha ⊢
      have hle : (Sym.eval e a).toNat * 2 ^ k ≤ ((f a).2 - 1) * 2 ^ k := Nat.mul_le_mul_right _ (by omega)
      simp only [Sym.eval, BinOp.apply, ext, low, Width.bits, BitVec.setWidth_eq, shc64 hk,
        BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
      rw [Nat.mod_eq_of_lt (by omega)]
      exact ⟨Nat.mul_le_mul_right _ ha.1, by omega⟩
    · exact inR_full _
  · rename_i a m
    split
    · rename_i h
      obtain ⟨hm, hlt⟩ := h
      have ha := hf a
      simp only [InR] at ha ⊢
      have hle : (Sym.eval e a).toNat * m ≤ ((f a).2 - 1) * m := Nat.mul_le_mul_right _ (by omega)
      simp only [Sym.eval, BinOp.apply, ext, low, Width.bits, BitVec.setWidth_eq, BitVec.toNat_mul,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm]
      rw [Nat.mod_eq_of_lt (by omega)]
      exact ⟨Nat.mul_le_mul_right _ ha.1, by omega⟩
    · exact inR_full _
  · rename_i x c a b
    have ha := hf a
    have hb := hf b
    simp only [InR] at ha hb
    split
    · rename_i h
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨rfl, hc⟩ := h
      simp only [InR, Sym.eval, SBool.eval, ult64 _ hc]
      split
      · rename_i h'
        simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h'
        omega
      · omega
    · simp only [InR, Sym.eval]
      split <;> omega
  · rename_i c a b _
    have ha := hf a
    have hb := hf b
    simp only [InR] at ha hb
    simp only [InR, Sym.eval]
    split <;> omega
  · exact inR_full _

theorem rng_sound {e : Env} {As : List (Sym × Nat × Nat)} (hA : ∀ q ∈ As, InR q.2 (q.1.eval e))
    {cs : List (SBool × Bool)} (hc : CondsOk e cs) : ∀ (n : Nat) (s : Sym), InR (rng As cs n s) (s.eval e)
  | 0, s => inR_meet (lookR_sound hA s) (condsR_sound hc s)
  | n + 1, s => inR_meet (inR_meet (lookR_sound hA s) (condsR_sound hc s))
      (shapeR_sound (rng_sound hA hc n) s)

/-- **A leaf's ranges**: `B`'s under the leaf's ghosts, given `A`'s (`bndOk`). -/
theorem bndOk_sound {bsA bsB : List SBd} {σ : List (Nat × Sym)} {cs : List (SBool × Bool)}
    (h : bndOk bsA σ cs bsB = true) {e : Env} (hA : BdOk e.vars bsA) (hc : CondsOk e cs) :
    BdOk (gOf σ e) bsB := fun q hq => by
  have h' := of_decide_eq_true (List.all_eq_true.mp h q hq)
  have hr := rng_sound (As := symBd bsA) (fun q' hq' => by
    obtain ⟨q'', hq'', rfl⟩ := List.mem_map.mp hq'
    rw [GT.eval_toSym]; exact hA q'' hq'') hc 4 (q.1.sub σ)
  rw [GT.eval_sub] at hr
  exact ⟨Nat.le_trans h'.1 hr.1, Nat.lt_of_lt_of_le hr.2 h'.2⟩

end

section
variable [Host]

/-- **A call's ranges**: `B`'s after it, given `A`'s (`callBnd`). -/
theorem callBnd_sound {bsA bsB : List SBd} {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)}
    {resM : List (Nat × Nat × Nat)} {cs : List (SBool × Bool)}
    (h : callBnd bsA σ (exOf res resM) cs bsB = true) {e : Env} (hA : BdOk e.vars bsA) (hc : CondsOk e cs)
    (d2 : MachineData) : BdOk (gC σ res resM e d2) bsB := fun q hq => by
  simp only [callBnd, Bool.and_eq_true] at h
  have hg : q.1.eval (gC σ res resM e d2) = q.1.eval (gOf σ e) := GT.eval_congr _ fun j hj => gC_gOf (by
    have := List.all_eq_true.mp (List.all_eq_true.mp h.1 q hq) j hj
    simpa using this)
  rw [hg]
  exact bndOk_sound h.2 hA hc q hq

end

end

end ProverAsm.Bus.X64.Products.RL.B
