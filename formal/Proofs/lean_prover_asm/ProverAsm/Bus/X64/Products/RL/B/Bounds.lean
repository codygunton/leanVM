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

/-- The cuts of a `coarsen`'s growth, after its capacity overflow check: the new capacity (1124). -/
def grI : List Nat := [6475, 6476, 6480, 6566, 6567, 6571]

/-- The cuts of a `coarsen`'s second loop holding its `Vec`'s capacity (1122): the head, the body,
the run to push into a full `Vec`, the growth, the push. -/
def coI : List Nat := [6438, 6441, 6453, 6486, 6529, 6532, 6544, 6577] ++ grI

/-- **The ranges tree `t`'s cut at directive `i` holds**: the later trees' values' lengths (and its
own at its turn: a leaf into the next tree's turn brings that tree's, `tB`) below `2^59`; in a
`coarsen`'s second loop its `Vec`'s capacity (1122) below `2^59`, and after its capacity overflow
check the new capacity (1124) from `4` to below `2^59`. -/
def bdS (t i : Nat) : List SBd :=
  (if grI.contains i then [(.var 1124, 4, 2 ^ 59)] else []) ++
    (if coI.contains i then [(.var 1122, 0, 2 ^ 59)] else []) ++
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

/-! ## The lengths within their capacities -/

/-- A fit a cut holds: `(x, y, s)`, the term `x` over its ghosts at most `y` (below it when `s`). -/
abbrev SFit := GT × GT × Bool

/-- A `Vec`'s length within its capacity, ghosts `len` and `cap`. -/
def lc (len cap : Nat) : SFit := (.var len, .var cap, false)

/-- Each tree's values' and runs' lengths within their capacities. -/
def fBase : List SFit :=
  (List.range 3).flatMap fun u => [lc (1702 + 10 * u) (1700 + 10 * u), lc (1705 + 10 * u) (1703 + 10 * u)]

/-- **The fits tree `t`'s cut at directive `i` holds**: each tree's values' and runs' lengths within
their capacities (`ValsFit`, `RunsFit`); in a `coarsen`'s second loop its `Vec`'s length (1121)
within its capacity (1122; below it at the push, equal to it for the growth, below the new capacity
1124 in the growth); the first runs' (1128 within 1126) while part b holds them (`R1`). -/
def fS (t i : Nat) : List SFit :=
  fBase ++
    (if [6438, 6441, 6453, 6529, 6532, 6544].contains i then [lc 1121 1122] else []) ++
    (if [6453, 6544].contains i then [lc 1122 1121] else []) ++
    (if [6486, 6577].contains i then [(.var 1121, .var 1122, true)] else []) ++
    (if grI.contains i then [(.var 1121, .var 1124, true)] else []) ++
    (if (bsS t i).contains R1 then [lc 1128 1126] else [])

/-- The fit `(x, y, s)` at ghosts `g`. -/
def FitG (g : Nat → BitVec 64) (q : SFit) : Prop :=
  if q.2.2 then (q.1.eval g).toNat < (q.2.1.eval g).toNat else (q.1.eval g).toNat ≤ (q.2.1.eval g).toNat

/-- A cut's fits at ghosts `g`. -/
def FitOk (g : Nat → BitVec 64) (fs : List SFit) : Prop := ∀ q ∈ fs, FitG g q

/-- A `coarsen`'s new capacity from `c`: `max(c ? 2 c : 1, 4)`. -/
def growS (c : Sym) : Sym :=
  let d : Sym := .ite (.cmp .eq .W64 (.bin .and .W64 c c) (.lit 0)) (.lit 1) (.bin .add .W64 c c)
  .ite (.not (.cmp .ult .W64 d (.lit 5))) d (.lit 4)

/-- **A fit of `B` from `A`'s** (`A`'s fits `fA`, ranges `bA`; the leaf's ghosts `σ` and branch `cs`),
`x'`, `y'` `B`'s terms under `σ`: both `A`'s fit's (below when `A`'s is, or by the branch `x' ≠ y'`);
the same term, or equal by the branch; `x'` one more than `A`'s strict fit's; by the ranges (`rng`); or `y'` a `coarsen`'s
new capacity from `A`'s `x' ≤ c`, `c` below `2^59`. -/
def fitOne (fA : List SFit) (bA : List SBd) (σ : List (Nat × Sym)) (cs : List (SBool × Bool)) (q : SFit) :
    Bool :=
  let x := q.1.sub σ
  let y := q.2.1.sub σ
  let R := rng (symBd bA) cs 4
  fA.any (fun p => x == p.1.toSym && y == p.2.1.toSym &&
      (!q.2.2 || p.2.2 || cs.contains (.not (.cmp .eq .W64 x y), true))) ||
    (!q.2.2 && (x == y || cs.contains (.not (.cmp .eq .W64 x y), false) ||
      cs.contains (.not (.cmp .eq .W64 y x), false))) ||
    fA.any (fun p => p.2.2 && x == .bin .add .W64 p.1.toSym (.lit 1) && y == p.2.1.toSym && !q.2.2) ||
    decide ((R x).2 ≤ (R y).1 + (if q.2.2 then 0 else 1)) ||
    fA.any (fun p => !p.2.2 && x == p.1.toSym && y == growS p.2.1.toSym && decide ((R p.2.1.toSym).2 ≤ 2 ^ 59))

/-- **The check of a leaf's fits**: `B`'s `fB` from `A`'s (`fitOne`), reading no result (`ex`). -/
def fitOk (fA : List SFit) (bA : List SBd) (σ : List (Nat × Sym)) (ex : List Nat) (cs : List (SBool × Bool))
    (fB : List SFit) : Bool :=
  fB.all fun q => (q.1.vars ++ q.2.1.vars).all (fun j => !ex.contains j) && fitOne fA bA σ cs q

section
variable [Kraken.Labels]

omit [Kraken.Labels] in
theorem cmpEq64 (a b : BitVec 64) : CmpOp.apply .eq .W64 a b = decide (a = b) := by
  by_cases h : a = b <;> simp [CmpOp.apply, low, h]

omit [Kraken.Labels] in
theorem cmpUlt64 (a b : BitVec 64) : CmpOp.apply .ult .W64 a b = decide (a.toNat < b.toNat) := by
  simp [CmpOp.apply, low, BitVec.ult]

/-- `growS c` above every `x ≤ c`, `c` below `2^59`. -/
theorem growS_gt {e : Env} {c : Sym} {x : BitVec 64} (hc : (c.eval e).toNat < 2 ^ 59)
    (hx : x.toNat ≤ (c.eval e).toNat) : x.toNat < ((growS c).eval e).toNat := by
  have hand : BinOp.apply .and .W64 (c.eval e) (c.eval e) = c.eval e := by
    simp [BinOp.apply, low, ext]
  have hadd : (BinOp.apply .add .W64 (c.eval e) (c.eval e)).toNat = 2 * (c.eval e).toNat := by
    simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, BitVec.toNat_add]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  simp only [growS, Sym.eval, SBool.eval, hand, cmpEq64, cmpUlt64]
  by_cases h0 : c.eval e = 0
  · have hx0 : x.toNat = 0 := by rw [h0] at hx; simpa using hx
    have hz : decide (c.eval e = BitVec.ofNat 64 0) = true := decide_eq_true h0
    rw [hz, hx0]
    simp only [↓reduceIte]
    split <;> decide
  · have hz : decide (c.eval e = BitVec.ofNat 64 0) = false := decide_eq_false h0
    have hpos : 0 < (c.eval e).toNat := by
      rcases Nat.eq_zero_or_pos (c.eval e).toNat with h | h
      · exact absurd (BitVec.eq_of_toNat_eq (by rw [h]; rfl)) h0
      · exact h
    rw [hz]
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hb : decide ((BinOp.apply .add .W64 (c.eval e) (c.eval e)).toNat < (BitVec.ofNat 64 5).toNat)
    · simp only [Bool.not_false, ↓reduceIte]
      rw [hadd]; omega
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have := of_decide_eq_true hb
      rw [hadd] at this
      have h5 : (BitVec.ofNat 64 5).toNat = 5 := rfl
      have h4 : (BitVec.ofNat 64 4).toNat = 4 := rfl
      rw [h4]; rw [h5] at this; omega

/-- **A leaf's fit** (`fitOne`): `B`'s under the leaf's ghosts, given `A`'s fits and ranges. -/
theorem fitOne_sound {fA : List SFit} {bA : List SBd} {σ : List (Nat × Sym)} {cs : List (SBool × Bool)}
    {q : SFit} (h : fitOne fA bA σ cs q = true) {e : Env} (hF : FitOk e.vars fA) (hA : BdOk e.vars bA)
    (hc : CondsOk e cs) : FitG (gOf σ e) q := by
  obtain ⟨x, y, s⟩ := q
  have hR := rng_sound (As := symBd bA) (fun q' hq' => by
    obtain ⟨q'', hq'', rfl⟩ := List.mem_map.mp hq'
    rw [GT.eval_toSym]; exact hA q'' hq'') hc 4
  have hfa : ∀ p ∈ fA, FitG e.vars p := hF
  unfold FitG
  dsimp only
  rw [← GT.eval_sub, ← GT.eval_sub]
  simp only [fitOne, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
    decide_eq_true_eq] at h
  rcases h with (((⟨p, hp, ⟨⟨hx, hy⟩, hs⟩⟩ | ⟨hs, he⟩) | ⟨p, hp, ⟨⟨⟨hs', hx⟩, hy⟩, hs⟩⟩) | hr) |
      ⟨p, hp, ⟨⟨hs', hx⟩, hy⟩, hr⟩
  · have hpf := hfa p hp
    unfold FitG at hpf
    rw [hx, hy, GT.eval_toSym, GT.eval_toSym]
    rcases s
    · simp only [Bool.false_eq_true, ↓reduceIte]
      split at hpf <;> omega
    · simp only [↓reduceIte]
      rcases hs with (hs | hs) | hs
      · cases hs
      · rw [hs] at hpf; simpa using hpf
      · have hne := mem_of_allOf hc (List.contains_iff_mem.mp hs)
        simp only [SBool.eval, cmpEq64, Bool.not_eq_true', decide_eq_false_iff_not] at hne
        rw [hx, hy, GT.eval_toSym, GT.eval_toSym] at hne
        have hne' : (p.1.eval e.vars).toNat ≠ (p.2.1.eval e.vars).toNat := fun h' => hne (BitVec.eq_of_toNat_eq h')
        split at hpf <;> omega
  · rcases s
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rcases he with (he | he) | he
      · rw [he]
      · have h' := mem_of_allOf hc (List.contains_iff_mem.mp he)
        simp only [SBool.eval, cmpEq64, Bool.not_eq_false', decide_eq_true_eq] at h'
        exact Nat.le_of_eq (congrArg BitVec.toNat h')
      · have h' := mem_of_allOf hc (List.contains_iff_mem.mp he)
        simp only [SBool.eval, cmpEq64, Bool.not_eq_false', decide_eq_true_eq] at h'
        exact Nat.le_of_eq (congrArg BitVec.toNat h'.symm)
    · cases hs
  · have hpf := hfa p hp
    unfold FitG at hpf
    rw [hs'] at hpf
    simp only [↓reduceIte] at hpf
    rcases s
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hx, hy, GT.eval_toSym]
      simp only [Sym.eval, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, BitVec.toNat_add,
        GT.eval_toSym, BitVec.toNat_ofNat]
      have := (p.2.1.eval e.vars).isLt
      rw [Nat.mod_eq_of_lt (by omega : 1 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
      omega
    · cases hs
  · have hx := hR (x.sub σ)
    have hy := hR (y.sub σ)
    unfold InR at hx hy
    rcases s <;> simp only [Bool.false_eq_true, ↓reduceIte] at hr ⊢ <;> omega
  · have hpf := hfa p hp
    unfold FitG at hpf
    rw [hs'] at hpf
    simp only [Bool.false_eq_true, ↓reduceIte] at hpf
    have hc' := hR p.2.1.toSym
    unfold InR at hc'
    rw [GT.eval_toSym] at hc'
    have hg := growS_gt (e := e) (c := p.2.1.toSym) (x := p.1.eval e.vars) (by rw [GT.eval_toSym]; omega)
      (by rw [GT.eval_toSym]; exact hpf)
    rw [hx, hy, GT.eval_toSym]
    rcases s <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

/-- **A leaf's fits** (`fitOk`): `B`'s under the leaf's ghosts. -/
theorem fitOk_gOf {fA fB : List SFit} {bA : List SBd} {σ : List (Nat × Sym)} {ex : List Nat}
    {cs : List (SBool × Bool)} (h : fitOk fA bA σ ex cs fB = true) {e : Env} (hF : FitOk e.vars fA)
    (hA : BdOk e.vars bA) (hc : CondsOk e cs) : FitOk (gOf σ e) fB := fun q hq => by
  have h' := List.all_eq_true.mp h q hq
  simp only [Bool.and_eq_true] at h'
  exact fitOne_sound h'.2 hF hA hc

end

section
variable [Host]

/-- **A call's fits** (`fitOk`, reading no result): `B`'s after it. -/
theorem fitOk_gC {fA fB : List SFit} {bA : List SBd} {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)}
    {resM : List (Nat × Nat × Nat)} {cs : List (SBool × Bool)} (h : fitOk fA bA σ (exOf res resM) cs fB = true)
    {e : Env} (hF : FitOk e.vars fA) (hA : BdOk e.vars bA) (hc : CondsOk e cs) (d2 : MachineData) :
    FitOk (gC σ res resM e d2) fB := fun q hq => by
  have h' := List.all_eq_true.mp h q hq
  simp only [Bool.and_eq_true] at h'
  have hk : ∀ j ∈ q.1.vars ++ q.2.1.vars, gC σ res resM e d2 j = gOf σ e j := fun j hj => gC_gOf (by
    have := List.all_eq_true.mp h'.1 j hj
    simpa using this)
  have h1 : q.1.eval (gC σ res resM e d2) = q.1.eval (gOf σ e) :=
    GT.eval_congr _ fun j hj => hk j (List.mem_append_left _ hj)
  have h2 : q.2.1.eval (gC σ res resM e d2) = q.2.1.eval (gOf σ e) :=
    GT.eval_congr _ fun j hj => hk j (List.mem_append_right _ hj)
  have := fitOne_sound h'.2 hF hA hc
  unfold FitG at this ⊢
  rw [h1, h2]
  exact this

end

/-- **`fBase`'s fits**: each tree's values and runs within their capacities. -/
theorem fitOk_base {g : Nat → BitVec 64} : FitOk g fBase ↔ ValsFit g ∧ RunsFit g := by
  have ev : ∀ u, FitG g (lc (1702 + 10 * u) (1700 + 10 * u)) ↔ (stG g u 2).toNat ≤ (stG g u 0).toNat := fun u => by
    simp [FitG, lc, GT.eval, stG, show 1700 + 10 * u + 2 = 1702 + 10 * u by omega]
  have er : ∀ u, FitG g (lc (1705 + 10 * u) (1703 + 10 * u)) ↔ (stG g u 5).toNat ≤ (stG g u 3).toNat := fun u => by
    simp [FitG, lc, GT.eval, stG, show 1700 + 10 * u + 5 = 1705 + 10 * u by omega,
      show 1700 + 10 * u + 3 = 1703 + 10 * u by omega]
  constructor
  · intro h
    refine ⟨fun u hu => (ev u).mp (h _ ?_), fun u hu => (er u).mp (h _ ?_)⟩ <;>
      exact List.mem_flatMap.mpr ⟨u, List.mem_range.mpr hu, by simp⟩
  · rintro ⟨hv, hr⟩ q hq
    obtain ⟨u, hu, hq⟩ := List.mem_flatMap.mp hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact (ev u).mpr (hv u (List.mem_range.mp hu))
    · exact (er u).mpr (hr u (List.mem_range.mp hu))

/-- The fits at the cuts holding the trees' and the `SplitEq`'s `Vec`s only (a turn's head, after
the second runs' `free`, part f's head): `fBase`'s. -/
theorem fS_LS : ∀ t < 3, ∀ i ∈ [6371, 7062, 8474], fS t i = fBase := by decide

end

end ProverAsm.Bus.X64.Products.RL.B
