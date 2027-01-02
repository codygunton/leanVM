module

public import ProverX64V3Clmul.Whir.Slots.SegTerms
public import ProverAsm.Bus.X64.Table.Jobs.Words
public import ProverAsm.Bus.X64.Table.Prove.Home
import ProverX64V3Clmul.Whir.Slots.Seg
import ProverAsm.Bus.X64.Kit
import ProverAsm.Heavy

/-!
# The words of a leaf as sums of terms

`Whir.Slots.SegTerms` gives the terms of a word whose table lookups are by the top nibble of a place. Here a lookup is by that of any word, so a walk need not be cut before a reduction.

- `nfB`: a symbolic word's terms, from those of its leaves, which are ghosts, lanes and loads. `nfB_sound`.
- `hasTerms`: a leaf has a word of given terms at an offset of a region. `leaf_terms`. `leaf_vec`: it has an `F192x8` of given elements.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Bind

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Field.Lanes (tabV4)
open ProverAsm.FieldE
open ProverX64V3Clmul.KeccakGkr.RowsSums
open ProverAsm.Bus.X64.BodyKit

set_option Elab.async false

@[expose] public section

mutual
/-- A word `x >>> 60` inside a symbolic word, and `x`. -/
def findTopX : Sym → Option (Sym × Sym)
  | .bin op w a b => match topOf (.bin op w a b) with
    | some g => some (.bin op w a b, g)
    | _ => match findTopX a with
      | some r => some r
      | none => findTopX b
  | .un _ _ a => findTopX a
  | .ite c a b => match findTopXB c with
    | some r => some r
    | none => match findTopX a with
      | some r => some r
      | none => findTopX b
  | _ => none
def findTopXB : SBool → Option (Sym × Sym)
  | .cmp _ _ a b => match findTopX a with
    | some r => some r
    | none => findTopX b
  | .not a => findTopXB a
  | .and a b => match findTopXB a with
    | some r => some r
    | none => findTopXB b
  | _ => none
end

/-- The reduction's table, looked up by `x >>> 60`: `x`. -/
def lookB (s : Sym) : Option Sym := match findTopX s with
  | some (m, g) => if topOf m = some g ∧ (List.range 4).any (fun j ↦ s = shufLaneSym tabV4 [m, m, m, m] j) then some g else none
  | none => none

/-- **The terms of a symbolic word**, `e` those of its leaves. The number bounds the word's depth. -/
def nfB (e : List (Sym × List Term)) : Nat → Sym → Option (List Term)
  | 0, _ => none
  | f + 1, s => match s with
    | .lit n => if n = 0 then some [] else none
    | .vreg r j => List.lookup (.vreg r j) e
    | .load r o n => List.lookup (.load r o n) e
    | .var g => List.lookup (.var g) e
    | .bin op w a b =>
      if w ≠ .W64 then none else match op with
      | .xor => match nfB e f a, nfB e f b with
        | some l, some l' => some (addT l l')
        | _, _ => none
      | .clmul => match (nfB e f a).bind plainOf, (nfB e f b).bind plainOf with
        | some l, some l' => some (prodT false l l')
        | _, _ => none
      | .clmulhi => match (nfB e f a).bind plainOf, (nfB e f b).bind plainOf with
        | some l, some l' => some (prodT true l l')
        | _, _ => none
      | .add => if a = b then (nfB e f a).bind (mapT 1) else none
      | .shl => match b with
        | .lit n => if n < 64 then (nfB e f a).bind (mapT n) else none
        | _ => none
      | .mul => match b with
        | .lit n => if n = 8 then (nfB e f a).bind (mapT 3) else if n = 2 then (nfB e f a).bind (mapT 1) else none
        | _ => none
      | .shr => match b with
        | .lit n => if n = 60 then (nfB e f a).bind (mapT 64) else none
        | _ => none
      | .or => match lookB (.bin .or .W64 a b) with
          | some g => (nfB e f g).bind fun l ↦ if l.all (fun t ↦ t.1 = 0) then some (l.map fun t ↦ (65, t.2)) else none
          | none => match a with
            | .un .trunc .W32 x => if b = .bin .shl .W64 (.bin .shr .W64 x (.lit 32)) (.lit 32) then nfB e f x else none
            | _ => none
      | _ => none
    | _ => none


/-- **The leaf has a word of the terms `t`** at offset `o` of region `r`. -/
def hasTerms (A : Cut2) (S : SState) (e : List (Sym × List Term)) (r o : Nat) (t : List Term) : Bool := match findWrite r o (S.mem ++ S.known) with
  | some (v, 0) => hasWord A S r o v && (match nfB e 200 v with | some l => decide (addT l t = []) | none => false)
  | _ => false

end

public section

theorem lookB_sound [Kraken.Labels] {env : Env} {s : Sym} {g : Sym} (h : lookB s = some g) : s.eval env = gSpillOf (g.eval env >>> 60) := by
  unfold lookB at h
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
        have := (g.eval env).isLt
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

/-- **The terms have the word's value.** -/
theorem nfB_sound [Kraken.Labels] {env : Env} {b : Nat → BitVec 64} {e : List (Sym × List Term)} (he : ∀ p ∈ e, p.1.eval env = den b p.2) :
    ∀ {f : Nat} {s : Sym} {l : List Term}, nfB e f s = some l → s.eval env = den b l
  | 0, _, _, h => by cases h
  | f + 1, s, l, h => by
    have ih := fun {s : Sym} {l : List Term} ↦ nfB_sound he (f := f) (s := s) (l := l)
    have lk : ∀ {s : Sym} {l : List Term}, List.lookup s e = some l → s.eval env = den b l := fun {s l} h ↦ by
      obtain ⟨_, _, rfl, -⟩ := List.lookup_eq_some_iff.mp h
      exact he (s, l) (by simp)
    unfold nfB at h
    split at h
    · split at h
      · rename_i hn; cases h; subst hn; rfl
      · cases h
    · exact lk h
    · exact lk h
    · exact lk h
    · rename_i op w x y
      split at h
      · cases h
      rename_i hw
      have hw : w = .W64 := by simpa using hw
      subst hw
      have pr : ∀ {hb : Bool} {l : List Term}, (match (nfB e f x).bind plainOf, (nfB e f y).bind plainOf with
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
      have mp : ∀ {k : Nat} {l : List Term}, (nfB e f x).bind (mapT k) = some l → den b l = opV k (x.eval env) := by
        intro k l h
        obtain ⟨l1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
        rw [mapT_sound h2, ih h1]
      split at h
      · -- xor
        split at h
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
            rw [lookB_sound h1, den_lookup _ h4, ← ih h2]
          · cases h3
        · split at h
          · rename_i z
            split at h
            · rename_i hy
              subst hy
              rw [← ih h]
              simp only [Sym.eval, BinOp.apply, UnOp.apply, low_W64, ext_W64, shiftCount_lit .W64 32 (by decide)]
              exact join32 _
            · cases h
          · cases h
      · cases h
    · cases h

section
variable [Kraken.Labels] {A : Cut2} {S : SState} {e : List (Sym × List Term)} {d d1 : MachineData} {g : Nat → BitVec 64} {ret : BitVec 64} {b : Nat → BitVec 64}

/-- **A word of given terms at a leaf.** -/
theorem leaf_terms (hm : Match (A.env g d ret) S d1) (he : ∀ p ∈ e, p.1.eval (A.env g d ret) = den b p.2) {r o : Nat} {t : List Term} (h : hasTerms A S e r o t = true) {a : BitVec 64} {n : Nat}
    (hb : (A.regions g)[r]? = some (a, n)) : ProverAsm.Runtime.WordAt d1.dmem (a + BitVec.ofNat 64 o) 8 (den b t).toNat := by
  unfold hasTerms at h
  split at h
  · rw [Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    split at h2
    · rename_i l hl
      rw [← eq_of_addT (of_decide_eq_true h2), ← nfB_sound he hl]
      exact leaf_word hm h1 hb
    · cases h2
  · cases h

/-- **An `F192x8` at a leaf**, lane `l`'s limb `c` of the terms `t l c`. -/
theorem leaf_vec (hm : Match (A.env g d ret) S d1) (he : ∀ p ∈ e, p.1.eval (A.env g d ret) = den b p.2) {r : Nat} {t : Nat → Nat → List Term}
    (h : ((List.range 8).all fun l ↦ (List.range 3).all fun c ↦ hasTerms A S e r (vecO l c) (t l c)) = true) {a : BitVec 64} {n : Nat} (hb : (A.regions g)[r]? = some (a, n)) {f : Nat → F192}
    (hf : ∀ l < 8, ∀ c < 3, den b (t l c) = limb (f l) c) : ProverAsm.Contract.Bus.Callees.X8At d1.dmem a fun l ↦ (f l).toE := by
  refine x8At_iff.mpr ⟨f, fun l hl c hc q hq ↦ ?_, fun _ _ ↦ rfl⟩
  have h1 := leaf_terms hm he (List.all_eq_true.mp (List.all_eq_true.mp h l (List.mem_range.mpr hl)) c (List.mem_range.mpr hc)) hb
  rw [hf l hl c hc] at h1
  rw [BitVec.ofNat_add, ← BitVec.add_assoc]
  exact ByteWord.of h1 rfl q hq

/-- The word of a region that a leaf names by its load. -/
theorem load_at (hwf : (A.env g d ret).WFRo) {r o n : Nat} {a v : BitVec 64} (hb : (A.regions g)[r]? = some (a, n)) (ho : o + 8 ≤ n) (h : ByteWord d.dmem (a + BitVec.ofNat 64 o) 8 v) :
    (Sym.load r o 8).eval (A.env g d ret) = v :=
  (ProverX64V3Clmul.Whir.Slots.load_word hwf hb ho).trans (WAt.word fun t ht ↦ by rw [BitVec.ofNat_add, ← BitVec.add_assoc]; exact h t ht)

end

end

#guard_axioms leaf_vec

end ProverAsm.Bus.X64.Table.Prove.Bind
