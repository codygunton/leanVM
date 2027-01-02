module

public import ProverX64V3Clmul.KeccakGkr.OpenFn.SlotSums

/-!
# The terms of a word with a reduction inside (x86-64)

`RowsSums.nf` knows a lookup in the reduction's table only by the top nibble of a variable. `nfL` takes the top nibble of any word without a lookup, so that one walk can hold a whole reduced product.

- `nfL`, `nfL_sound`: the terms; `hasL`: the check of a symbolic word;
- `limT`, `den_limT`: the terms of a limb of `x * y + z`, by the elements' names.
-/

namespace ProverX64V3Clmul.KeccakGkr.OpenFn

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Field.Lanes (tabV4 shuf_spill4)
open ProverAsm.FieldE (F192 mul gSpillOf)
open ProverX64V3Clmul.KeccakGkr.RowsSums

set_option Elab.async false

@[expose] public section

mutual
/-- A top nibble inside a symbolic word, with the word whose it is. -/
def findG : Sym → Option (Sym × Sym)
  | .bin op w a b => match topOf (.bin op w a b) with
    | some x => some (.bin op w a b, x)
    | none => match findG a with
      | some r => some r
      | none => findG b
  | .un _ _ a => findG a
  | .ite c a b => match findGB c with
    | some r => some r
    | none => match findG a with
      | some r => some r
      | none => findG b
  | _ => none
def findGB : SBool → Option (Sym × Sym)
  | .cmp _ _ a b => match findG a with
    | some r => some r
    | none => findG b
  | .not a => findGB a
  | .and a b => match findGB a with
    | some r => some r
    | none => findGB b
  | _ => none
end

/-- The table's lookup by the top nibble of `x`: `x`. -/
def lookG (s : Sym) : Option Sym := match findG s with
  | some (m, x) => if topOf m = some x ∧ (List.range 4).any (fun j ↦ s = shufLaneSym tabV4 [m, m, m, m] j) then some x else none
  | none => none

/-- **The terms of a symbolic word**, its lookups by words without one. -/
def nfL (e : Nat → Option (List Term)) : Sym → Option (List Term)
  | .bin op w a b =>
    if op = .xor ∧ w = .W64 then match nfL e a, nfL e b with
      | some l, some l' => some (addT l l')
      | _, _ => none
    else if op = .or ∧ w = .W64 then match a with
      | .un .trunc .W32 x => if b = .bin .shl .W64 (.bin .shr .W64 x (.lit 32)) (.lit 32) then nfL e x else none
      | _ => match lookG (.bin .or .W64 a b) with
        | some x => (nf e x).bind fun l ↦ if l.all (fun t ↦ t.1 = 0) then some (l.map fun t ↦ (65, t.2)) else none
        | none => none
    else nf e (.bin op w a b)
  | s => nf e s

/-- The symbolic word `s` has the terms `t`, its lookups by words without one. -/
def hasL (t : List Term) (s : Sym) : Bool := match nfL (look []) s with
  | some l => decide (addT l t = [])
  | none => false

/-- Limb `k` of `x * y + z`, by the elements' names. -/
def limT (xs ys zs : List Nat) (k : Nat) : List Term := redT xs ys k ++ zs.map fun z ↦ (0, .v (3 * z + k))

end

public section

theorem lookG_sound [Kraken.Labels] {env : Env} {s x : Sym} (h : lookG s = some x) : s.eval env = gSpillOf (x.eval env >>> 60) := by
  unfold lookG at h
  split at h
  · rename_i m x' _
    split at h
    · rename_i hc
      cases h
      obtain ⟨h1, h2⟩ := hc
      obtain ⟨j, hj, h2⟩ := List.any_eq_true.mp h2
      have hj := List.mem_range.mp hj
      rw [of_decide_eq_true h2]
      have hm := topOf_sound (env := env) h1
      let M : BitVec 256 := BitVec.ofLanes .W256 .W64 (fun _ ↦ m.eval env) (by decide)
      have hl : ∀ k < 4, lane64 M k = m.eval env := fun k hk ↦ lane64_ofLanes .W256 _ (by decide) (j := k) (by simp only [AvxWidth.bits]; omega)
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

theorem nfL_sound [Kraken.Labels] {env : Env} {b : Nat → BitVec 64} {e : Nat → Option (List Term)} (he : ∀ g l, e g = some l → env.vars g = den b l) : ∀ {s : Sym} {l : List Term}, nfL e s = some l → s.eval env = den b l
  | .bin op w x y, l, h => by
    unfold nfL at h
    split at h
    · next hc =>
      obtain ⟨rfl, rfl⟩ := hc
      split at h
      · next l1 l2 h1 h2 =>
        cases h
        rw [den_addT, ← nfL_sound he h1, ← nfL_sound he h2]
        simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      · cases h
    · split at h
      · next hc =>
        obtain ⟨rfl, rfl⟩ := hc
        split at h
        · next x =>
          split at h
          · next hb =>
            subst hb
            rw [halves_sound, nfL_sound he h]
          · cases h
        · split at h
          · next x' h1 =>
            obtain ⟨l1, h2, h3⟩ := Option.bind_eq_some_iff.mp h
            split at h3
            · next h4 =>
              cases h3
              rw [lookG_sound h1, den_lookup _ h4, ← nf_sound he h2]
            · cases h3
          · cases h
      · exact nf_sound he h
  | .lit _, _, h | .var _, _, h | .ptr _ _, _, h | .label _, _, h | .reg _, _, h | .load _ _ _, _, h | .loadx _ _ _ _, _, h | .retAddr, _, h | .vreg _ _, _, h
  | .tern _ _ _ _ _, _, h | .ite _ _ _, _, h | .un _ _ _, _, h => nf_sound he h

theorem hasL_sound [Kraken.Labels] {env : Env} {f b : Nat → BitVec 64} (he : env.vars = slNv f b) {t : List Term} {s : Sym} (h : hasL t s = true) : s.eval env = den b t := by
  unfold hasL at h
  split at h
  · next l hl => rw [nfL_sound (b := b) (fun g l h ↦ by rw [he]; exact slNv_ok g l h) hl, eq_of_addT (of_decide_eq_true h)]
  · cases h

theorem den_limT {el : Nat → F192} (xs ys zs : List Nat) {k : Nat} (hk : k < 3) : den (limbN el) (limT xs ys zs k) = limb ((mul (sumE el xs) (sumE el ys)).add (sumE el zs)) k := by
  rw [limT, den_append, den_redT _ _ hk, limb_add]
  congr 1
  rw [← xorN_limbs hk, limbs]
  induction zs with
  | nil => rfl
  | cons z zs ih =>
    rw [List.map_cons, den_cons, ih]
    simp [opV, Atom.val, xorN]

end

end ProverX64V3Clmul.KeccakGkr.OpenFn

#guard_axioms ProverX64V3Clmul.KeccakGkr.OpenFn.hasL_sound
