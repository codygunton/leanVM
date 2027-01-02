module

public import ProverX64V3Clmul.KeccakGkr.RowsSums.TermsSpec

/-!
# A stretch of vector code: its words as sums of terms (x86-64)

`RowsSums/Terms` gives the terms of a symbolic word over a cut's ghosts. Here the atoms of a word are the places of the machine at the stretch's start:
a lane of a vector register, or an aligned word of a region (`Loc`). So no cut has to name the words that it holds.

- `nfA`: a symbolic word's terms, from those of the places (`nfA_sound`); `lookA`: the reduction's table, looked up by a place's top nibble.
-/

namespace ProverX64V3Clmul.Whir.Slots

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Field.Lanes (tabV4)
open ProverAsm.FieldE (gSpillOf)
open ProverX64V3Clmul.KeccakGkr.RowsSums

@[expose] public section

/-- A place: lane `j` of a vector register, or the word at `o` in region `r`. -/
inductive Loc
  | vr (r : RegMm) (j : Nat)
  | mem (r o : Nat)
  deriving DecidableEq, Repr, Lean.ToExpr

/-- The place as the executor's value. -/
def Loc.sym : Loc → Sym
  | .vr r j => .vreg r j
  | .mem r o => .load r o 8

def atomOf : Sym → Option Loc
  | .vreg r j => some (.vr r j)
  | .load r o 8 => some (.mem r o)
  | _ => none

mutual
/-- A word `x >>> 60` inside a symbolic word, `x` a place. -/
def findTopA : Sym → Option (Sym × Loc)
  | .bin op w a b => match (topOf (.bin op w a b)).bind atomOf with
    | some g => some (.bin op w a b, g)
    | _ => match findTopA a with
      | some r => some r
      | none => findTopA b
  | .un _ _ a => findTopA a
  | .ite c a b => match findTopAB c with
    | some r => some r
    | none => match findTopA a with
      | some r => some r
      | none => findTopA b
  | _ => none
def findTopAB : SBool → Option (Sym × Loc)
  | .cmp _ _ a b => match findTopA a with
    | some r => some r
    | none => findTopA b
  | .not a => findTopAB a
  | .and a b => match findTopAB a with
    | some r => some r
    | none => findTopAB b
  | _ => none
end

/-- The table's lookup by `x >>> 60`, `x` a place: the place. -/
def lookA (s : Sym) : Option Loc := match findTopA s with
  | some (m, g) => if topOf m = some g.sym ∧ (List.range 4).any (fun j ↦ s = shufLaneSym tabV4 [m, m, m, m] j) then some g else none
  | none => none

/-- **The terms of a symbolic word**, `e` the places'. -/
def nfA (e : Loc → Option (List Term)) : Sym → Option (List Term)
  | .lit n => if n = 0 then some [] else none
  | .vreg r j => e (.vr r j)
  | .load r o n => if n = 8 then e (.mem r o) else none
  | .bin op w a b =>
    if w ≠ .W64 then none else match op with
    | .xor => match nfA e a, nfA e b with
      | some l, some l' => some (addT l l')
      | _, _ => none
    | .clmul => match (nfA e a).bind plainOf, (nfA e b).bind plainOf with
      | some l, some l' => some (prodT false l l')
      | _, _ => none
    | .clmulhi => match (nfA e a).bind plainOf, (nfA e b).bind plainOf with
      | some l, some l' => some (prodT true l l')
      | _, _ => none
    | .add => if a = b then (nfA e a).bind (mapT 1) else none
    | .shl => match b with
      | .lit n => if n < 64 then (nfA e a).bind (mapT n) else none
      | _ => none
    | .mul => match b with
      | .lit n => if n = 8 then (nfA e a).bind (mapT 3) else if n = 2 then (nfA e a).bind (mapT 1) else none
      | _ => none
    | .shr => match b with
      | .lit n => if n = 60 then (nfA e a).bind (mapT 64) else none
      | _ => none
    | .or => match lookA (.bin .or .W64 a b) with
        | some g => (e g).bind fun l ↦ if l.all (fun t ↦ t.1 = 0) then some (l.map fun t ↦ (65, t.2)) else none
        | none => match a with
          | .un .trunc .W32 x => if b = .bin .shl .W64 (.bin .shr .W64 x (.lit 32)) (.lit 32) then nfA e x else none
          | _ => none
    | _ => none
  | _ => none

end

public section

theorem lookA_sound [Kraken.Labels] {env : Env} {s : Sym} {g : Loc} (h : lookA s = some g) : s.eval env = gSpillOf (g.sym.eval env >>> 60) := by
  unfold lookA at h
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
        have := (g.sym.eval env).isLt
        omega
      rw [ProverAsm.Field.Lanes.shuf_spill4 hM hj (hl j hj) hlt, hm]
      rfl
    · cases h
  · cases h

private theorem join32 (x : BitVec 64) : (x.setWidth 32).setWidth 64 ||| (x >>> 32) <<< 32 = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and]
  by_cases h : i < 32
  · simp [h]
  · simp [h, show 32 + (i - 32) = i by omega]

theorem nfA_sound [Kraken.Labels] {env : Env} {b : Nat → BitVec 64} {e : Loc → Option (List Term)}
    (he : ∀ g l, e g = some l → g.sym.eval env = den b l) : ∀ {s : Sym} {l : List Term}, nfA e s = some l → s.eval env = den b l
  | .lit n, l, h => by
    simp only [nfA] at h
    split at h
    · rename_i hn; cases h; subst hn; rfl
    · cases h
  | .vreg r j, l, h => he (.vr r j) l h
  | .load r o n, l, h => by
    simp only [nfA] at h
    split at h
    · rename_i hn; subst hn; exact he (.mem r o) l h
    · cases h
  | .bin op w x y, l, h => by
    unfold nfA at h
    split at h
    · cases h
    rename_i hw
    have hw : w = .W64 := by simpa using hw
    subst hw
    have pr : ∀ {hb : Bool} {l : List Term}, (match (nfA e x).bind plainOf, (nfA e y).bind plainOf with
        | some l, some l' => some (prodT hb l l')
        | _, _ => none) = some l → den b l = wd hb (x.eval env) (y.eval env) := by
      intro hb l h
      split at h
      · rename_i p q h1 h2
        cases h
        obtain ⟨l1, h3, h4⟩ := Option.bind_eq_some_iff.mp h1
        obtain ⟨l2, h5, h6⟩ := Option.bind_eq_some_iff.mp h2
        rw [den_prodT, ← plainOf_sound h4, ← plainOf_sound h6, nfA_sound he h3, nfA_sound he h5]
      · cases h
    have mp : ∀ {k : Nat} {l : List Term}, (nfA e x).bind (mapT k) = some l → den b l = opV k (x.eval env) := by
      intro k l h
      obtain ⟨l1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
      rw [mapT_sound h2, nfA_sound he h1]
    split at h
    · -- xor
      split at h
      · rename_i l1 l2 h1 h2
        cases h
        rw [den_addT, ← nfA_sound he h1, ← nfA_sound he h2]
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
      · rename_i g h1
        obtain ⟨l1, h2, h3⟩ := Option.bind_eq_some_iff.mp h
        split at h3
        · rename_i h4
          cases h3
          rw [lookA_sound h1, den_lookup _ h4, ← he g l1 h2]
        · cases h3
      · split at h
        · rename_i z
          split at h
          · rename_i hy
            subst hy
            rw [← nfA_sound he h]
            simp only [Sym.eval, BinOp.apply, UnOp.apply, low_W64, ext_W64, shiftCount_lit .W64 32 (by decide)]
            exact join32 _
          · cases h
        · cases h
    · cases h
  | .ptr _ _, _, h | .label _, _, h | .reg _, _, h | .var _, _, h | .loadx _ _ _ _, _, h | .retAddr, _, h
  | .tern _ _ _ _ _, _, h | .ite _ _ _, _, h | .un _ _ _, _, h => by simp only [nfA] at h; cases h

end

end ProverX64V3Clmul.Whir.Slots
