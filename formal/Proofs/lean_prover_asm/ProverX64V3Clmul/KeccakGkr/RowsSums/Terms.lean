module

public import ProverAsm.Field.F192Lanes
public import ProverX64V3Clmul.Field.Powers.Mul
public import ProverX64V3Clmul.KeccakGkr.RowsSums.Contract
public meta import Lean.ToExpr

/-!
# Products of `F192`s in symbolic words, as sums of terms

The words of an inlined product, and of the sums built from such products, are linear in the carry-less products of the factors' limbs. A word is an
XOR of terms (`den`): a limb, or the low or the high word of a product of two limbs, under a linear map (`opV`): a shift to the left, the top nibble,
or the top nibble's entry of the reduction's table.

- `nf`: a symbolic word's terms, each ghost's terms given (`nf_sound`); `lookM`: the reduction table's lookup, as the executor writes it;
- `stepTab`: the terms of a cut's ghosts from those of the cut before (`stepTab_sound`); a ghost that holds a sum of named limbs gets their names,
  where a name `i` stands for the terms `D i`;
- `redT`, `coefT`: the terms of a product's limb (`den_redT`) and of an unreduced product's coefficient (`den_coefT`), of sums of named elements.
-/

namespace ProverX64V3Clmul.KeccakGkr.RowsSums

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.FieldE
open ProverAsm.Field.Lanes (tabV4 spill shuf_spill4 pl ph pl_xor_left pl_xor_right ph_xor_left ph_xor_right)

@[expose] public section

/-! ## Terms -/

/-- A named limb, or a word of the product of two. -/
inductive Atom
  | v (i : Nat)
  | lo (i j : Nat)
  | hi (i j : Nat)
  deriving DecidableEq, Repr, Lean.ToExpr

/-- The linear map `k`: a shift to the left by `k < 64`; `64` the top nibble; else the reduction table's entry of the word. -/
def opV (k : Nat) (x : BitVec 64) : BitVec 64 :=
  if k < 64 then x <<< k else if k = 64 then x >>> 60 else gSpillOf (x >>> 60)

abbrev Term := Nat × Atom

/-- An atom's value, `b` the named limbs'. -/
def Atom.val (b : Nat → BitVec 64) : Atom → BitVec 64
  | .v i => b i
  | .lo i j => pl (b i) (b j)
  | .hi i j => ph (b i) (b j)

/-- The terms' XOR. -/
def den (b : Nat → BitVec 64) (l : List Term) : BitVec 64 := l.foldr (fun t acc ↦ opV t.1 (t.2.val b) ^^^ acc) 0#64

/-- A term more: twice is none. -/
def ins (t : Term) : List Term → List Term
  | [] => [t]
  | u :: l => if t = u then l else u :: ins t l

/-- The sum of two lists of terms. -/
def addT (l l' : List Term) : List Term := l.foldr ins l'

/-- The map `k` after a term's. -/
def opT (k : Nat) (t : Term) : Option Term :=
  if k < 64 then (if t.1 + k < 64 then some (t.1 + k, t.2) else none)
  else if k = 64 then (if t.1 = 0 then some (64, t.2) else none)
  else none

def mapT (k : Nat) (l : List Term) : Option (List Term) := l.mapM (opT k)

/-- The names of a sum of limbs. -/
def plainOf (l : List Term) : Option (List Nat) := l.mapM fun t ↦ match t with
  | (0, .v i) => some i
  | _ => none

/-- A word of the product of two named limbs, the lower name first. -/
def prodA (h : Bool) (i j : Nat) : Atom := if h then .hi (min i j) (max i j) else .lo (min i j) (max i j)

/-- The product of two sums of named limbs. -/
def prodT (h : Bool) (a b : List Nat) : List Term :=
  (a.flatMap fun i ↦ b.map fun j ↦ (0, prodA h i j)).foldr ins []

/-! ## A symbolic word's terms -/

/-- `x` of `x >>> 60`, as `vpsrlq` leaves it, or `vpshufd` after it. -/
def topOf : Sym → Option Sym
  | .bin .shr .W64 x (.lit 60) => some x
  | .bin .or .W64 (.un .trunc .W32 (.bin .shr .W64 x (.lit 60))) (.bin .shl .W64 (.bin .shr .W64 (.bin .shr .W64 y (.lit 60)) (.lit 32)) (.lit 32)) =>
    if x = y then some x else none
  | _ => none

mutual
/-- A word `x >>> 60` inside a symbolic word, `x` a ghost. -/
def findTop : Sym → Option (Sym × Nat)
  | .bin op w a b => match topOf (.bin op w a b) with
    | some (.var g) => some (.bin op w a b, g)
    | _ => match findTop a with
      | some r => some r
      | none => findTop b
  | .un _ _ a => findTop a
  | .ite c a b => match findTopB c with
    | some r => some r
    | none => match findTop a with
      | some r => some r
      | none => findTop b
  | _ => none
def findTopB : SBool → Option (Sym × Nat)
  | .cmp _ _ a b => match findTop a with
    | some r => some r
    | none => findTop b
  | .not a => findTopB a
  | .and a b => match findTopB a with
    | some r => some r
    | none => findTopB b
  | _ => none
end

/-- The table's lookup by `x >>> 60`, `x` the ghost `g`: `g`. -/
def lookM (s : Sym) : Option Nat := match findTop s with
  | some (m, g) => if topOf m = some (.var g) ∧ (List.range 4).any (fun j ↦ s = shufLaneSym tabV4 [m, m, m, m] j) then some g else none
  | none => none

/-- **The terms of a symbolic word**, `e` its ghosts'. -/
def nf (e : Nat → Option (List Term)) : Sym → Option (List Term)
  | .lit n => if n = 0 then some [] else none
  | .var g => e g
  | .bin op w a b =>
    if w ≠ .W64 then none else match op with
    | .xor => match nf e a, nf e b with
      | some l, some l' => some (addT l l')
      | _, _ => none
    | .clmul => match (nf e a).bind plainOf, (nf e b).bind plainOf with
      | some l, some l' => some (prodT false l l')
      | _, _ => none
    | .clmulhi => match (nf e a).bind plainOf, (nf e b).bind plainOf with
      | some l, some l' => some (prodT true l l')
      | _, _ => none
    | .add => if a = b then (nf e a).bind (mapT 1) else none
    | .shl => match b with
      | .lit n => if n < 64 then (nf e a).bind (mapT n) else none
      | _ => none
    | .mul => match b with
      | .lit n => if n = 8 then (nf e a).bind (mapT 3) else if n = 2 then (nf e a).bind (mapT 1) else none
      | _ => none
    | .shr => match b with
      | .lit n => if n = 60 then (nf e a).bind (mapT 64) else none
      | _ => none
    | .or => match a with
      | .un .trunc .W32 x => if b = .bin .shl .W64 (.bin .shr .W64 x (.lit 32)) (.lit 32) then nf e x else none
      | _ => match lookM (.bin .or .W64 a b) with
        | some g => (e g).bind fun l ↦ if l.all (fun t ↦ t.1 = 0) then some (l.map fun t ↦ (65, t.2)) else none
        | none => none
    | _ => none
  | _ => none

/-! ## The terms at a cut -/

abbrev Tab := List (Nat × List Term)

/-- A ghost's terms: the ghosts `100` to `171` are the named limbs `0` to `71`, the others are the table's. -/
def look (e : Tab) (g : Nat) : Option (List Term) := if 100 ≤ g ∧ g < 172 then some [(0, .v (g - 100))] else List.lookup g e

/-- A name's terms. -/
def expand (D : Nat → List Term) (p : List Nat) : List Term := (p.flatMap D).foldr ins []

/-- Terms with their limbs' names replaced. -/
def expandT (D : Nat → List Term) (l : List Term) : List Term :=
  l.foldr (fun t acc ↦ match t with
    | (0, .v i) => addT (D i) acc
    | t => ins t acc) []

def plainT (p : List Nat) : List Term := p.map fun i ↦ (0, .v i)

/-- **The terms of the ghosts `gs` after an edge** whose ghosts are `σ`: those of their words; the names `nm` where a word is their sum. -/
def stepTab (D : Nat → List Term) (nm : List (Nat × List Nat)) (σ : List (Nat × Sym)) (gs : List Nat) (eA : Tab) : Option Tab :=
  gs.mapM fun j ↦ (nf (look eA) (sv σ j)).bind fun l ↦ match List.lookup j nm with
    | some p => if addT l (plainT p) = [] ∨ addT (expandT D l) (expand D p) = [] then some (j, plainT p) else none
    | none => some (j, l)

/-! ## Products of sums of elements -/

/-- Limb `k` of the sum of the elements `xs`. -/
def limbs (xs : List Nat) (k : Nat) : List Nat := xs.map (3 * · + k)

/-- Coefficient `k` of the unreduced product of two sums of elements, its low word or its high one. -/
def coefT (h : Bool) (xs ys : List Nat) (k : Nat) : List Term :=
  let p := fun (a b : List Nat) ↦ prodT h a b
  let l := fun k ↦ limbs xs k
  let r := fun k ↦ limbs ys k
  match k with
  | 0 => addT (p (l 0) (r 0)) (addT (p (l 1 ++ l 2) (r 1 ++ r 2)) (addT (p (l 1) (r 1)) (p (l 2) (r 2))))
  | 1 => addT (p (l 0) (r 0)) (addT (p (l 1 ++ l 2) (r 1 ++ r 2)) (p (l 0 ++ l 1) (r 0 ++ r 1)))
  | _ => addT (p (l 0) (r 0)) (addT (p (l 1) (r 1)) (p (l 0 ++ l 2) (r 0 ++ r 2)))

/-- Limb `k` of the product of two sums of elements. -/
def redT (xs ys : List Nat) (k : Nat) : List Term :=
  let h := coefT true xs ys k
  coefT false xs ys k ++ (h ++ (h.map (fun t ↦ (1, t.2)) ++ (h.map (fun t ↦ (3, t.2)) ++ (h.map (fun t ↦ (4, t.2)) ++ h.map fun t ↦ (65, t.2)))))

end

public section

variable {b : Nat → BitVec 64}

/-! ## The maps are linear -/

theorem gSpillOf_xor (x y : BitVec 64) : gSpillOf (x ^^^ y) = gSpillOf x ^^^ gSpillOf y := by
  simp only [gSpillOf, BitVec.ushiftRight_xor_distrib, BitVec.shiftLeft_xor_distrib]
  ac_rfl

theorem opV_xor (k : Nat) (x y : BitVec 64) : opV k (x ^^^ y) = opV k x ^^^ opV k y := by
  unfold opV
  split
  · exact BitVec.shiftLeft_xor_distrib _ _ _
  · split
    · exact BitVec.ushiftRight_xor_distrib _ _ _
    · rw [BitVec.ushiftRight_xor_distrib, gSpillOf_xor]

theorem opV_zero (k : Nat) : opV k 0#64 = 0#64 := by
  have h := opV_xor k 0#64 0#64
  rw [BitVec.xor_self] at h
  rw [h, BitVec.xor_self]

theorem den_cons (t : Term) (l : List Term) : den b (t :: l) = opV t.1 (t.2.val b) ^^^ den b l := rfl

theorem den_append (l l' : List Term) : den b (l ++ l') = den b l ^^^ den b l' := by
  induction l with
  | nil => exact (BitVec.zero_xor).symm
  | cons t l ih => rw [List.cons_append, den_cons, ih, den_cons, BitVec.xor_assoc]

theorem den_ins (t : Term) : ∀ l, den b (ins t l) = opV t.1 (t.2.val b) ^^^ den b l
  | [] => rfl
  | u :: l => by
    unfold ins
    split
    · rename_i h
      subst h
      rw [den_cons, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
    · rw [den_cons, den_ins t l, den_cons, ← BitVec.xor_assoc, ← BitVec.xor_assoc, BitVec.xor_comm (opV u.1 _)]

theorem den_foldr_ins (l l' : List Term) : den b (l.foldr ins l') = den b l ^^^ den b l' := by
  induction l with
  | nil => exact (BitVec.zero_xor).symm
  | cons t l ih => rw [List.foldr_cons, den_ins, ih, den_cons, BitVec.xor_assoc]

theorem den_addT (l l' : List Term) : den b (addT l l') = den b l ^^^ den b l' := den_foldr_ins l l'

theorem den_norm (l : List Term) : den b (l.foldr ins []) = den b l := by
  rw [den_foldr_ins]; exact BitVec.xor_zero

theorem eq_of_addT {l l' : List Term} (h : addT l l' = []) : den b l = den b l' := by
  have := den_addT (b := b) l l'
  rw [h] at this
  exact BitVec.xor_eq_zero_iff.mp this.symm

theorem opT_sound {k : Nat} {t t' : Term} (h : opT k t = some t') : opV t'.1 (t'.2.val b) = opV k (opV t.1 (t.2.val b)) := by
  unfold opT at h
  split at h
  · rename_i hk
    split at h
    · rename_i ht
      cases h
      simp only [opV, hk, ht, show t.1 < 64 by omega, ite_true, BitVec.shiftLeft_add]
    · cases h
  · split at h
    · rename_i hk
      split at h
      · rename_i ht
        cases h
        subst hk
        simp [opV, ht]
      · cases h
    · cases h

theorem mapT_sound {k : Nat} : ∀ {l l' : List Term}, mapT k l = some l' → den b l' = opV k (den b l)
  | [], l', h => by cases h; exact (opV_zero k).symm
  | t :: l, l', h => by
    simp only [mapT, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨t', h1, l1, h2, rfl⟩ := h
    rw [den_cons, den_cons, opV_xor, opT_sound h1, mapT_sound (l := l) h2]

/-- The XOR of named limbs. -/
@[expose] def xorN (b : Nat → BitVec 64) (p : List Nat) : BitVec 64 := p.foldr (fun i acc ↦ b i ^^^ acc) 0#64

theorem den_plainT (p : List Nat) : den b (plainT p) = xorN b p := by
  induction p with
  | nil => rfl
  | cons i p ih =>
    show opV 0 (b i) ^^^ den b (plainT p) = _
    rw [ih]
    simp [opV, xorN]

theorem plainOf_sound : ∀ {l : List Term} {p : List Nat}, plainOf l = some p → den b l = xorN b p
  | [], p, h => by cases h; rfl
  | t :: l, p, h => by
    simp only [plainOf, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨i, h1, p1, h2, rfl⟩ := h
    split at h1
    · cases h1
      rw [den_cons, plainOf_sound (l := l) h2]
      simp [opV, xorN, Atom.val]
    · cases h1

theorem pl_comm (x y : BitVec 64) : pl x y = pl y x := by unfold pl; rw [ProverAsm.Field.clmul_comm]
theorem ph_comm (x y : BitVec 64) : ph x y = ph y x := by unfold ph; rw [ProverAsm.Field.clmul_comm]

/-- The low or the high word of a product. -/
@[expose] def wd (h : Bool) (x y : BitVec 64) : BitVec 64 := if h then ph x y else pl x y

theorem wd_left (h : Bool) (x x' y : BitVec 64) : wd h (x ^^^ x') y = wd h x y ^^^ wd h x' y := by
  cases h
  · exact pl_xor_left _ _ _
  · exact ph_xor_left _ _ _

theorem wd_right (h : Bool) (x y y' : BitVec 64) : wd h x (y ^^^ y') = wd h x y ^^^ wd h x y' := by
  cases h
  · exact pl_xor_right _ _ _
  · exact ph_xor_right _ _ _

theorem wd_zero_left (h : Bool) (y : BitVec 64) : wd h 0#64 y = 0#64 := by
  have e := wd_left h 0#64 0#64 y
  rw [BitVec.xor_self] at e
  rw [e, BitVec.xor_self]

theorem wd_zero_right (h : Bool) (x : BitVec 64) : wd h x 0#64 = 0#64 := by
  have e := wd_right h x 0#64 0#64
  rw [BitVec.xor_self] at e
  rw [e, BitVec.xor_self]

theorem prodA_val (h : Bool) (i j : Nat) : (prodA h i j).val b = wd h (b i) (b j) := by
  unfold prodA wd
  rcases Nat.le_total i j with hij | hij <;> cases h <;> simp only [Bool.false_eq_true, ite_true, ite_false, Atom.val, Nat.min_eq_left, Nat.max_eq_right,
    Nat.min_eq_right, Nat.max_eq_left, hij]
  · exact pl_comm _ _
  · exact ph_comm _ _

theorem den_prodT (h : Bool) (p q : List Nat) : den b (prodT h p q) = wd h (xorN b p) (xorN b q) := by
  rw [prodT, den_norm]
  induction p with
  | nil => exact (wd_zero_left h _).symm
  | cons i p ih =>
    rw [List.flatMap_cons, den_append, ih]
    show _ = wd h (b i ^^^ xorN b p) _
    rw [wd_left]
    congr 1
    clear ih
    induction q with
    | nil => exact (wd_zero_right h _).symm
    | cons j q ih2 =>
      show opV 0 ((prodA h i j).val b) ^^^ den b _ = wd h (b i) (b j ^^^ xorN b q)
      rw [ih2, wd_right, prodA_val]
      simp [opV]

/-! ## The lookup -/

/-- A word from its halves, as `vpshufd` moves them. -/
theorem halves_sound [Kraken.Labels] {env : Env} (x : Sym) :
    (Sym.bin .or .W64 (.un .trunc .W32 x) (.bin .shl .W64 (.bin .shr .W64 x (.lit 32)) (.lit 32))).eval env = x.eval env := by
  have hs : shiftCount .W64 (BitVec.ofNat 64 32) = 32 := rfl
  simp only [Sym.eval, BinOp.apply, UnOp.apply, low_W64, ext_W64, hs]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [ext, low, BitVec.getLsbD_or, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft, Width.bits]
  by_cases h : i < 32
  · simp [h, hi]
  · simp only [h, hi]
    simp [show 32 + (i - 32) = i by omega]

theorem topOf_sound [Kraken.Labels] {env : Env} {s x : Sym} (h : topOf s = some x) : s.eval env = x.eval env >>> 60 := by
  have shr : ∀ y : Sym, (Sym.bin .shr .W64 y (.lit 60)).eval env = y.eval env >>> 60 := fun y ↦ by
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [show shiftCount .W64 (BitVec.ofNat 64 60) = 60 from rfl]
    rfl
  unfold topOf at h
  split at h
  · cases h
    exact shr _
  · split at h
    · rename_i e
      cases h
      subst e
      exact (halves_sound _).trans (shr _)
    · cases h
  · cases h

theorem lookM_sound [Kraken.Labels] {env : Env} {s : Sym} {g : Nat} (h : lookM s = some g) : s.eval env = gSpillOf (env.vars g >>> 60) := by
  unfold lookM at h
  split at h
  · rename_i m g' _
    split at h
    · rename_i hc
      cases h
      obtain ⟨h1, h2⟩ := hc
      obtain ⟨j, hj, h2⟩ := List.any_eq_true.mp h2
      have hj := List.mem_range.mp hj
      rw [of_decide_eq_true h2]
      have hm := topOf_sound (env := env) h1
      let M : BitVec 256 := BitVec.ofLanes .W256 .W64 (fun _ ↦ m.eval env) (by decide)
      have hl : ∀ k < 4, lane64 M k = m.eval env := fun k hk ↦
        lane64_ofLanes .W256 _ (by decide) (j := k) (by simp only [AvxWidth.bits]; omega)
      have hM : VecOk env [m, m, m, m] M := fun k hk ↦ by
        have hk : k < 4 := by omega
        rw [hl k hk]
        interval_cases k <;> rfl
      have hlt : (m.eval env).toNat < 16 := by
        rw [hm, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
        have := (Sym.eval env (.var g)).isLt
        omega
      rw [shuf_spill4 hM hj (hl j hj) hlt, hm]
      rfl
    · cases h
  · cases h

/-! ## The terms are the word's -/

theorem den_lookup (l : List Term) (h : l.all (fun t ↦ t.1 = 0) = true) : den b (l.map fun t ↦ (65, t.2)) = gSpillOf (den b l >>> 60) := by
  have e : ∀ x : BitVec 64, gSpillOf (x >>> 60) = opV 65 x := fun _ ↦ by simp [opV]
  rw [e]
  induction l with
  | nil => exact (opV_zero 65).symm
  | cons t l ih =>
    rw [List.all_cons, Bool.and_eq_true] at h
    rw [List.map_cons, den_cons, den_cons, ih h.2, opV_xor, of_decide_eq_true h.1]
    simp [opV]

theorem add_self_shl (x : BitVec 64) : x + x = x <<< 1 := by
  rw [BitVec.shiftLeft_eq_mul_twoPow, show (BitVec.twoPow 64 1) = 2#64 from rfl]
  bv_omega

theorem nf_sound [Kraken.Labels] {env : Env} {e : Nat → Option (List Term)} (he : ∀ g l, e g = some l → env.vars g = den b l) :
    ∀ {s : Sym} {l : List Term}, nf e s = some l → s.eval env = den b l
  | .lit n, l, h => by
    simp only [nf] at h
    split at h
    · rename_i hn; cases h; subst hn; rfl
    · cases h
  | .var g, l, h => he g l h
  | .bin op w x y, l, h => by
    unfold nf at h
    split at h
    · cases h
    rename_i hw
    have hw : w = .W64 := by simpa using hw
    subst hw
    have pr : ∀ {hb : Bool} {l : List Term}, (match (nf e x).bind plainOf, (nf e y).bind plainOf with
        | some l, some l' => some (prodT hb l l')
        | _, _ => none) = some l → den b l = wd hb (x.eval env) (y.eval env) := by
      intro hb l h
      split at h
      · rename_i p q h1 h2
        cases h
        obtain ⟨l1, h3, h4⟩ := Option.bind_eq_some_iff.mp h1
        obtain ⟨l2, h5, h6⟩ := Option.bind_eq_some_iff.mp h2
        rw [den_prodT, ← plainOf_sound h4, ← plainOf_sound h6, nf_sound he h3, nf_sound he h5]
      · cases h
    have mp : ∀ {k : Nat} {l : List Term}, (nf e x).bind (mapT k) = some l → den b l = opV k (x.eval env) := by
      intro k l h
      obtain ⟨l1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
      rw [mapT_sound h2, nf_sound he h1]
    split at h
    · -- xor
      split at h
      · rename_i l1 l2 h1 h2
        cases h
        rw [den_addT, ← nf_sound he h1, ← nf_sound he h2]
        simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      · cases h
    · rw [pr h]
      simp only [Sym.eval, BinOp.apply, ext_W64]
      rfl
    · rw [pr h]
      simp only [Sym.eval, BinOp.apply, ext_W64]
      rfl
    · split at h
      · rename_i hxy
        subst hxy
        rw [mp h]
        simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
        rw [add_self_shl]
        rfl
      · cases h
    · -- shl
      split at h
      · rename_i n
        split at h
        · rename_i hn
          rw [mp h]
          simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, shiftCount_lit .W64 n hn, opV, hn, ite_true]
        · cases h
      · cases h
    · -- mul
      split at h
      · rename_i n
        split at h
        · rename_i hn
          subst hn
          rw [mp h]
          simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
          show _ = x.eval env <<< 3
          rw [BitVec.shiftLeft_eq_mul_twoPow]
          rfl
        · split at h
          · rename_i hn
            subst hn
            rw [mp h]
            simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
            show _ = x.eval env <<< 1
            rw [BitVec.shiftLeft_eq_mul_twoPow]
            rfl
          · cases h
      · cases h
    · -- shr
      split at h
      · rename_i n
        split at h
        · rename_i hn
          subst hn
          rw [mp h]
          exact topOf_sound (s := .bin .shr .W64 x (.lit 60)) rfl
        · cases h
      · cases h
    · -- or
      split at h
      · rename_i x
        split at h
        · rename_i hb
          subst hb
          rw [halves_sound, nf_sound he h]
        · cases h
      · split at h
        · rename_i g h1
          obtain ⟨l1, h2, h3⟩ := Option.bind_eq_some_iff.mp h
          split at h3
          · rename_i h4
            cases h3
            rw [lookM_sound h1, den_lookup _ h4, ← he g l1 h2]
          · cases h3
        · cases h
    · cases h
  | .ptr _ _, _, h | .label _, _, h | .reg _, _, h | .load _ _ _, _, h | .loadx _ _ _ _, _, h | .retAddr, _, h | .vreg _ _, _, h
  | .tern _ _ _ _ _, _, h | .ite _ _ _, _, h | .un _ _ _, _, h => by simp only [nf] at h; cases h

/-! ## The terms at a cut -/

theorem xorN_append (p q : List Nat) : xorN b (p ++ q) = xorN b p ^^^ xorN b q := by
  induction p with
  | nil => exact (BitVec.zero_xor).symm
  | cons i p ih =>
    show b i ^^^ xorN b (p ++ q) = _
    rw [ih, ← BitVec.xor_assoc]
    rfl

theorem den_expand {D : Nat → List Term} (hD : ∀ i, den b (D i) = b i) (p : List Nat) : den b (expand D p) = xorN b p := by
  rw [expand, den_norm]
  induction p with
  | nil => rfl
  | cons i p ih => rw [List.flatMap_cons, den_append, ih, hD]; rfl

theorem den_expandT {D : Nat → List Term} (hD : ∀ i, den b (D i) = b i) (l : List Term) : den b (expandT D l) = den b l := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    unfold expandT at ih ⊢
    rw [List.foldr_cons, den_cons]
    split
    · rw [den_addT, ih, hD]
      simp [opV, Atom.val]
    · rw [den_ins, ih]

/-- **The ghosts' terms are right after an edge.** -/
theorem stepTab_sound [Kraken.Labels] {env : Env} {D : Nat → List Term} (hD : ∀ i, den b (D i) = b i) {nm : List (Nat × List Nat)}
    {σ : List (Nat × Sym)} {gs : List Nat} {eA eB : Tab} (hA : ∀ g l, look eA g = some l → env.vars g = den b l)
    (h : stepTab D nm σ gs eA = some eB) : ∀ g l, List.lookup g eB = some l → gOf σ env g = den b l := by
  unfold stepTab at h
  induction gs generalizing eB with
  | nil => cases h; intro g l hl; cases hl
  | cons j gs ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨p, ⟨l0, h0, h1⟩, eB', h2, rfl⟩ := h
    have hs : gOf σ env j = den b l0 := nf_sound hA h0
    have hp : p.1 = j ∧ gOf σ env j = den b p.2 := by
      split at h1
      · split at h1
        · rename_i hc
          cases h1
          refine ⟨rfl, hs.trans ?_⟩
          rcases hc with hc | hc
          · exact eq_of_addT hc
          · rw [← den_expandT hD, eq_of_addT hc, den_expand hD, den_plainT]
        · cases h1
      · cases h1
        exact ⟨rfl, hs⟩
    intro g l hl
    rw [List.lookup_cons] at hl
    split at hl
    · rename_i hg
      cases hl
      rw [show g = j from (beq_iff_eq.mp hg).trans hp.1]
      exact hp.2
    · exact ih h2 g l hl

end

end ProverX64V3Clmul.KeccakGkr.RowsSums
