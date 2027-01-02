module

public import ProverX64V3Clmul.KeccakGkr.RowsSums.TermsSpec
public import ProverX64V3Clmul.Runtime.Publish
public import ProverX64V3Clmul.Trace.Common

/-!
# Products of `F192`s in a walk's words

The arithmetic between two cuts of `prove_layer` is sums and products of elements, whose limbs the code has in the frame, in registers and in the lanes of vector registers, as single limbs or as sums of
limbs. This module reads a walk's symbolic word as such a sum.

- `nfA e s`: the terms of the word `s` (`RowsSums.Term`), from the terms `e` of its leaves: loads, registers, lanes (`nfA_sound`);
- `It`, `valE`: a sum of sums of elements and of products of two such sums; `wantT` the terms of its limbs (`den_wantT`);
- `isLimb e its k s`: the check that the word `s` is limb `k` of `its`; `isLimb_sound`; `isLimbD`: where some of the elements have sums of the leaves' limbs as their limbs.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.Round

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.FieldE
open ProverAsm.Field.Lanes (tabV4 shuf_spill4)
open ProverX64V3Clmul.KeccakGkr.RowsSums

@[expose] public section

mutual
/-- The first word `x >>> 60` inside a symbolic word. -/
def topIn : Sym → Option Sym
  | .bin op w a b => match topOf (.bin op w a b) with
    | some _ => some (.bin op w a b)
    | none => match topIn a with
      | some r => some r
      | none => topIn b
  | .un _ _ a => topIn a
  | .ite c a b => match topInB c with
    | some r => some r
    | none => match topIn a with
      | some r => some r
      | none => topIn b
  | _ => none
def topInB : SBool → Option Sym
  | .cmp _ _ a b => match topIn a with
    | some r => some r
    | none => topIn b
  | .not a => topInB a
  | .and a b => match topInB a with
    | some r => some r
    | none => topInB b
  | _ => none
end

/-- The table's lookup by `x >>> 60`: `x`. -/
def lookT (s : Sym) : Option Sym := match topIn s with
  | some m => if (List.range 4).any (fun j ↦ s = shufLaneSym tabV4 [m, m, m, m] j) then topOf m else none
  | none => none

/-- **The terms of a symbolic word**, `e` its leaves'. -/
def nfA (e : Sym → Option (List Term)) : Nat → Sym → Option (List Term)
  | 0, _ => none
  | _ + 1, .lit k => if k = 0 then some [] else e (.lit k)
  | n + 1, .bin op w a b =>
    if w ≠ .W64 then none else match op with
    | .xor => match nfA e n a, nfA e n b with
      | some l, some l' => some (addT l l')
      | _, _ => none
    | .clmul => match (nfA e n a).bind plainOf, (nfA e n b).bind plainOf with
      | some l, some l' => some (prodT false l l')
      | _, _ => none
    | .clmulhi => match (nfA e n a).bind plainOf, (nfA e n b).bind plainOf with
      | some l, some l' => some (prodT true l l')
      | _, _ => none
    | .add => if a = b then (nfA e n a).bind (mapT 1) else none
    | .shl => match b with
      | .lit k => if k < 64 then (nfA e n a).bind (mapT k) else none
      | _ => none
    | .mul => match b with
      | .lit k => if k = 8 then (nfA e n a).bind (mapT 3) else if k = 2 then (nfA e n a).bind (mapT 1) else none
      | _ => none
    | .or => match a with
      | .un .trunc .W32 x => if b = .bin .shl .W64 (.bin .shr .W64 x (.lit 32)) (.lit 32) then nfA e n x else none
      | _ => match lookT (.bin .or .W64 a b) with
        | some x => (nfA e n x).bind fun l ↦ if l.all (fun t ↦ t.1 = 0) then some (l.map fun t ↦ (65, t.2)) else none
        | none => none
    | _ => none
  | _ + 1, s => e s

/-- Leaves with their names: each word is the sum of the limbs of the names. -/
def leavesE (at_ : List (Sym × List Nat)) (s : Sym) : Option (List Term) := (at_.find? fun p ↦ decide (p.1 = s)).map fun p ↦ plainT p.2

/-! ## Sums of products of elements -/

/-- A sum of elements, or the product of two. -/
inductive It
  | s (xs : List Nat)
  | m (xs ys : List Nat)

def It.terms (k : Nat) : It → List Term
  | .s xs => plainT (limbs xs k)
  | .m xs ys => redT xs ys k

def It.val (el : Nat → F192) : It → F192
  | .s xs => sumE el xs
  | .m xs ys => mul (sumE el xs) (sumE el ys)

/-- The sum's value. -/
def valE (el : Nat → F192) (its : List It) : F192 := its.foldr (fun t acc ↦ (t.val el).add acc) ⟨0, 0, 0⟩

/-- The terms of its limb `k`. -/
def wantT (its : List It) (k : Nat) : List Term := its.flatMap (It.terms k)

/-- **The word `s` is limb `k` of the sum `its`.** -/
def isLimb (at_ : List (Sym × List Nat)) (its : List It) (k : Nat) (s : Sym) : Bool := match nfA (leavesE at_) 200 s with
  | some l => decide (addT l (wantT its k) = [])
  | none => false

/-- A term with its limbs replaced by the sums `D`. -/
def subT (D : Nat → List Nat) (t : Term) : List Term := match t.2 with
  | .v i => (plainT (D i)).map fun u ↦ (t.1, u.2)
  | .lo i j => (prodT false (D i) (D j)).map fun u ↦ (t.1, u.2)
  | .hi i j => (prodT true (D i) (D j)).map fun u ↦ (t.1, u.2)

/-- **The word `s` is limb `k` of the sum `its`**, some elements of which have the sums `D` of the leaves' limbs as their limbs. -/
def isLimbD (D : Nat → List Nat) (at_ : List (Sym × List Nat)) (its : List It) (k : Nat) (s : Sym) : Bool := match nfA (leavesE at_) 200 s with
  | some l => decide (addT l (addT ((wantT its k).flatMap (subT D)) []) = [])
  | none => false

end

public section

variable {el : Nat → F192} {b : Nat → BitVec 64}

theorem den_wantT (its : List It) {k : Nat} (hk : k < 3) : den (limbN el) (wantT its k) = limb (valE el its) k := by
  induction its with
  | nil => unfold limb valE; split <;> [rfl; (split <;> rfl)]
  | cons t its ih =>
    show den _ (t.terms k ++ wantT its k) = limb ((t.val el).add (valE el its)) k
    rw [den_append, ih, limb_add]
    congr 1
    cases t with
    | s xs => exact (den_plainT _).trans (xorN_limbs hk xs)
    | m xs ys => exact den_redT xs ys hk

/-- A linear map over plain terms. -/
theorem den_map0 (k : Nat) (l : List Term) (h : ∀ t ∈ l, t.1 = 0) : den b (l.map fun t ↦ (k, t.2)) = opV k (den b l) := by
  induction l with
  | nil => exact (opV_zero k).symm
  | cons t l ih =>
    rw [List.map_cons, den_cons, den_cons, opV_xor, ih fun u hu ↦ h u (List.mem_cons_of_mem _ hu), h t List.mem_cons_self]
    simp [opV]

theorem ins_zero {t : Term} (ht : t.1 = 0) {l : List Term} (h : ∀ u ∈ l, u.1 = 0) : ∀ u ∈ ins t l, u.1 = 0 := by
  induction l with
  | nil => intro u hu; rw [List.mem_singleton.mp hu]; exact ht
  | cons v l ih =>
    intro u hu
    unfold ins at hu
    split at hu
    · exact h u (List.mem_cons_of_mem _ hu)
    · rcases List.mem_cons.mp hu with rfl | hu
      · exact h _ List.mem_cons_self
      · exact ih (fun w hw ↦ h w (List.mem_cons_of_mem _ hw)) u hu

theorem prodT_zero (h : Bool) (p q : List Nat) : ∀ t ∈ prodT h p q, t.1 = 0 := by
  unfold prodT
  have key : ∀ l : List Term, (∀ t ∈ l, t.1 = 0) → ∀ t ∈ l.foldr ins [], t.1 = 0 := by
    intro l
    induction l with
    | nil => intro _ t ht; cases ht
    | cons u l ih => intro hl; exact ins_zero (hl u List.mem_cons_self) (ih fun w hw ↦ hl w (List.mem_cons_of_mem _ hw))
  refine key _ fun t ht ↦ ?_
  obtain ⟨i, -, ht⟩ := List.mem_flatMap.mp ht
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp ht
  rfl

theorem den_subT {D : Nat → List Nat} (hD : ∀ i, b i = xorN b (D i)) (l : List Term) : den b (l.flatMap (subT D)) = den b l := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    rw [List.flatMap_cons, den_append, ih, den_cons]
    congr 1
    unfold subT
    split
    · rename_i i e
      rw [den_map0 _ _ fun u hu ↦ by obtain ⟨j, -, rfl⟩ := List.mem_map.mp hu; rfl, den_plainT, ← hD, e]; rfl
    · rename_i i j e
      rw [den_map0 _ _ (prodT_zero _ _ _), den_prodT, ← hD, ← hD, e]; rfl
    · rename_i i j e
      rw [den_map0 _ _ (prodT_zero _ _ _), den_prodT, ← hD, ← hD, e]; rfl

section
variable [Kraken.Labels] {env : Env}

theorem lookT_sound {s x : Sym} (h : lookT s = some x) : s.eval env = gSpillOf (x.eval env >>> 60) := by
  unfold lookT at h
  split at h
  · rename_i m _
    split at h
    · rename_i h2
      obtain ⟨j, hj, h2⟩ := List.any_eq_true.mp h2
      have hj := List.mem_range.mp hj
      rw [of_decide_eq_true h2]
      have hm := topOf_sound (env := env) h
      let M : BitVec 256 := BitVec.ofLanes .W256 .W64 (fun _ ↦ m.eval env) (by decide)
      have hl : ∀ k < 4, lane64 M k = m.eval env := fun k hk ↦
        lane64_ofLanes .W256 _ (by decide) (j := k) (by simp only [AvxWidth.bits]; omega)
      have hM : VecOk env [m, m, m, m] M := fun k hk ↦ by
        have hk : k < 4 := by omega
        rw [hl k hk]
        interval_cases k <;> rfl
      have hlt : (m.eval env).toNat < 16 := by
        rw [hm, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
        have := (x.eval env).isLt
        omega
      rw [shuf_spill4 hM hj (hl j hj) hlt, hm]
      rfl
    · cases h
  · cases h

theorem nfA_sound {e : Sym → Option (List Term)} (he : ∀ s l, e s = some l → s.eval env = den b l) :
    ∀ {n : Nat} {s : Sym} {l : List Term}, nfA e n s = some l → s.eval env = den b l := by
  intro n
  induction n with
  | zero => intro s l h; simp [nfA] at h
  | succ n ih =>
    intro s l h
    cases s with
    | lit k =>
      simp only [nfA] at h
      split at h
      · rename_i hn; cases h; subst hn; rfl
      · exact he _ _ h
    | bin op w x y =>
      unfold nfA at h
      split at h
      · cases h
      rename_i hw
      have hw : w = .W64 := by simpa using hw
      subst hw
      have pr : ∀ {hb : Bool} {l : List Term}, (match (nfA e n x).bind plainOf, (nfA e n y).bind plainOf with
          | some l, some l' => some (prodT hb l l')
          | _, _ => none) = some l → den b l = wd hb (x.eval env) (y.eval env) := by
        intro hb l h
        split at h
        · rename_i p q h1 h2
          cases h
          obtain ⟨l1, h3, h4⟩ := Option.bind_eq_some_iff.mp h1
          obtain ⟨l2, h5, h6⟩ := Option.bind_eq_some_iff.mp h2
          rw [den_prodT, ← plainOf_sound h4, ← plainOf_sound h6, ih h3, ih h5]
        · cases h
      have mp : ∀ {k : Nat} {l : List Term}, (nfA e n x).bind (mapT k) = some l → den b l = opV k (x.eval env) := by
        intro k l h
        obtain ⟨l1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
        rw [mapT_sound h2, ih h1]
      split at h
      · split at h
        · rename_i l1 l2 h1 h2
          cases h
          rw [den_addT, ← ih h1, ← ih h2]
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
      · split at h
        · rename_i k
          split at h
          · rename_i hn
            rw [mp h]
            simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, shiftCount_lit .W64 k hn, opV, hn, ite_true]
          · cases h
        · cases h
      · split at h
        · rename_i k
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
      · split at h
        · rename_i x'
          split at h
          · rename_i hb
            subst hb
            exact (halves_sound x').trans (ih h)
          · cases h
        · split at h
          · rename_i x' hx
            obtain ⟨l1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
            split at h2
            · rename_i hp
              cases h2
              rw [den_lookup _ hp, lookT_sound hx, ih h1]
            · cases h2
          · cases h
      · cases h
    | _ => exact he _ _ h

theorem leavesE_sound {at_ : List (Sym × List Nat)} (ha : ∀ p ∈ at_, p.1.eval env = xorN b p.2) (s : Sym) (l : List Term) (h : leavesE at_ s = some l) :
    s.eval env = den b l := by
  unfold leavesE at h
  obtain ⟨p, h1, rfl⟩ := Option.map_eq_some_iff.mp h
  have h2 := List.find?_some h1
  rw [den_plainT, ← ha p (List.mem_of_find?_eq_some h1), of_decide_eq_true h2]

/-- **A word that passes `isLimb` is the limb.** -/
theorem isLimb_sound {at_ : List (Sym × List Nat)} (ha : ∀ p ∈ at_, p.1.eval env = xorN (limbN el) p.2) {its : List It} {k : Nat} (hk : k < 3) {s : Sym}
    (h : isLimb at_ its k s = true) : s.eval env = limb (valE el its) k := by
  unfold isLimb at h
  split at h
  · rename_i l hl
    rw [nfA_sound (leavesE_sound ha) hl, eq_of_addT (of_decide_eq_true h), den_wantT its hk]
  · cases h

theorem isLimbD_sound {D : Nat → List Nat} (hD : ∀ i, limbN el i = xorN (limbN el) (D i)) {at_ : List (Sym × List Nat)} (ha : ∀ p ∈ at_, p.1.eval env = xorN (limbN el) p.2) {its : List It}
    {k : Nat} (hk : k < 3) {s : Sym} (h : isLimbD D at_ its k s = true) : s.eval env = limb (valE el its) k := by
  unfold isLimbD at h
  split at h
  · rename_i l hl
    rw [nfA_sound (leavesE_sound ha) hl, eq_of_addT (of_decide_eq_true h), den_addT, den_subT hD, den_wantT its hk]
    exact BitVec.xor_zero
  · cases h

end

end

#guard_axioms isLimbD_sound
#guard_axioms isLimb_sound

end ProverX64V3Clmul.KeccakGkr.ProveLayer.Round
