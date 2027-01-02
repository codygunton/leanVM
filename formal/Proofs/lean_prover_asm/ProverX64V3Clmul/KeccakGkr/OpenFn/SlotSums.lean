module

public import ProverX64V3Clmul.KeccakGkr.OpenFn.SlotModel
public import ProverX64V3Clmul.KeccakGkr.OpenFn.RunVec
public import ProverX64V3Clmul.KeccakGkr.RowsSums.Vals
public import ProverAsm.Model.KeccakGkr.Open.Sumcheck
import ProverAsm.Heavy

/-!
# `open`: the sums of a round over the slot (x86-64)

- `slPart a b i z`: the round's two values over the pairs of slots below `i` and the first `z` entries of the next;
- `slStep`: the unreduced sums after one pair of entries, whose words have the terms `slT` (`den_slT`); `slVal`: their reductions' values;
- `rdT`, `eqR`: the terms of a limb of a reduction, and the check of a symbolic word for it (`eqR_sound`); `nib`: a term without the moves of a top nibble; `slNv`: a walk's variables;
- `slot_sums`: the whole sums are the round's two values.
-/

namespace ProverX64V3Clmul.KeccakGkr.OpenFn

open ProverAsm.FieldE (F192 F192Unreduced mulUnreduced)
open ProverAsm.Field.Lanes (red red_asm)
open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Model.KeccakGkr (slotRoundSums slotRoundSums_spec)
open ProverAsm.Model.KeccakGkr.Stage
open ProverX64V3Clmul.KeccakGkr.RowsSums
open LeanVM.Parameters LeanVM.Prover.KeccakGkr

set_option Elab.async false

@[expose] public section

/-- The round's values after entry `z` of the pair `i` of slots. -/
def slAdd (a b : Array E) (i : Nat) (acc : E × E) (z : Nat) : E × E :=
  (acc.1 + a.getD (128 * i + z) 0 * b.getD (128 * i + z) 0, acc.2 + (a.getD (128 * i + z) 0 + a.getD (128 * i + 64 + z) 0) * (b.getD (128 * i + z) 0 + b.getD (128 * i + 64 + z) 0))

/-- **The round's values** over the pairs of slots below `i` and the first `z` entries of the pair `i`. -/
def slPart (a b : Array E) (i z : Nat) : E × E := (List.range z).foldl (slAdd a b i) ((List.range i).foldl (fun acc i ↦ (List.range 64).foldl (slAdd a b i) acc) (0, 0))

/-- The unreduced sums after one pair of entries: `x`, `y` at the even slot, `x'`, `y'` at the odd one. -/
def slStep (s : Sums) (x y x' y' : F192) : Sums := (s.1.xor (mulUnreduced x y), s.2.xor (mulUnreduced (x.add x') (y.add y')))

/-- The values of the sums. -/
def slVal (s : Sums) : E × E := (s.1.reduce.toE, s.2.reduce.toE)

/-- The elements of a walk over one pair of entries. Those from `20` on have the sums' words as their limbs: the names from `60` on. -/
def slEl (s : Sums) (x y x' y' : F192) : Nat → F192
  | 0 => x
  | 1 => y
  | 2 => x'
  | 3 => y'
  | n => ⟨accW s (3 * n - 60), accW s (3 * n - 59), accW s (3 * n - 58)⟩

/-- The terms of the word `i` of the sums after a pair of entries: the elements `0` and `2` are the slices' entries, `1` and `3` the weights'; the names `60 + i` are the words before. -/
def slT (i : Nat) : List Term :=
  let h := decide (i % 2 = 1)
  let k := i % 6 / 2
  if i < 6 then addT (coefT h [0] [1] k) [(0, .v (60 + i))] else addT (coefT h [0, 2] [1, 3] k) [(0, .v (60 + i))]

/-- A walk's variables: from `100` on the named words `b`, else `f`. -/
def slNv (f b : Nat → BitVec 64) (g : Nat) : BitVec 64 := if 100 ≤ g ∧ g < 172 then b (g - 100) else f g

/-- The reduction's table. -/
def tabS : List Sym := [.lit ProverAsm.Field.Lanes.tab0, .lit ProverAsm.Field.Lanes.tab1]

/-- The terms of the reduction of the double word whose low word is the name `2 k`, its high word the next. -/
def rdT (k : Nat) : List Term :=
  let h : List Term := [(0, .v (2 * k + 1))]
  [(0, .v (2 * k))] ++ (h ++ (h.map (fun t ↦ (1, t.2)) ++ (h.map (fun t ↦ (3, t.2)) ++ (h.map (fun t ↦ (4, t.2)) ++ h.map fun t ↦ (65, t.2)))))

/-- The symbolic word `s` has the terms `t`, as it is. -/
def hasT1 (t : List Term) (s : Sym) : Bool := match nf (look []) s with
  | some l => decide (addT l t = [])
  | none => false

/-- A top nibble is its low half. -/
def nibU (o : UnOp) (w : Width) (a : Sym) : Sym := match o, w, a with
  | .trunc, .W32, .bin .shr .W64 x (.lit 60) => .bin .shr .W64 x (.lit 60)
  | _, _, _ => .un o w a

mutual
/-- **The term without the moves of a top nibble by `32` bits.** -/
def nib : Sym → Sym
  | .bin o w a b => .bin o w (nib a) (nib b)
  | .un o w a => nibU o w (nib a)
  | .ite c a b => .ite (nibB c) (nib a) (nib b)
  | s => s
def nibB : SBool → SBool
  | .cmp o w a b => .cmp o w (nib a) (nib b)
  | .not a => .not (nibB a)
  | .and a b => .and (nibB a) (nibB b)
  | b => b
end

/-- The symbolic word `s` has the terms `t`. -/
def hasT (t : List Term) (s : Sym) : Bool := hasT1 t s || hasT1 t (nib s)

end

public section

/-! ## Terms -/

theorem slNv_ok {f b : Nat → BitVec 64} (g : Nat) (l : List Term) (h : look [] g = some l) : slNv f b g = den b l := by
  unfold look at h
  unfold slNv
  split at h
  · next hc =>
    cases h
    rw [ite_eq_left hc, den_cons]
    simp [opV, den, Atom.val]
  · cases h

theorem nibU_eval [Kraken.Labels] {env : Env} (o : UnOp) (w : Width) (a : Sym) : (nibU o w a).eval env = (Sym.un o w a).eval env := by
  unfold nibU
  split
  · next x =>
    have hs : shiftCount .W64 (BitVec.ofNat 64 60) = 60 := rfl
    simp only [Sym.eval, BinOp.apply, UnOp.apply, low_W64, ext_W64, hs]
    apply BitVec.eq_of_toNat_eq
    have : (x.eval env).toNat / 2 ^ 60 < 16 := by have := (x.eval env).isLt; omega
    simp [ext, low, Nat.shiftRight_eq_div_pow]
    omega
  · rfl

mutual
theorem nib_eval [Kraken.Labels] {env : Env} : ∀ s : Sym, (nib s).eval env = s.eval env
  | .bin o w a b => by simp only [nib, Sym.eval, nib_eval a, nib_eval b]
  | .un o w a => by rw [nib, nibU_eval]; simp only [Sym.eval, nib_eval a]
  | .ite c a b => by simp only [nib, Sym.eval, nib_eval a, nib_eval b, nibB_eval c]
  | .lit _ | .reg _ | .var _ | .ptr _ _ | .label _ | .load _ _ _ | .loadx _ _ _ _ | .retAddr | .vreg _ _ | .tern _ _ _ _ _ => rfl
theorem nibB_eval [Kraken.Labels] {env : Env} : ∀ b : SBool, (nibB b).eval env = b.eval env
  | .cmp o w a b => by simp only [nibB, SBool.eval, nib_eval a, nib_eval b]
  | .not a => by simp only [nibB, SBool.eval, nibB_eval a]
  | .and a b => by simp only [nibB, SBool.eval, nibB_eval a, nibB_eval b]
  | .lit _ | .or _ _ | .beq _ _ | .ite _ _ _ | .msb _ _ | .flagCF | .flagZF | .flagSF | .flagOF => rfl
end

theorem hasT1_sound [Kraken.Labels] {env : Env} {f b : Nat → BitVec 64} (he : env.vars = slNv f b) {t : List Term} {s : Sym} (h : hasT1 t s = true) : s.eval env = den b t := by
  unfold hasT1 at h
  split at h
  · next l hl => rw [nf_sound (b := b) (fun g l h ↦ by rw [he]; exact slNv_ok g l h) hl, eq_of_addT (of_decide_eq_true h)]
  · cases h

theorem hasT_sound [Kraken.Labels] {env : Env} {f b : Nat → BitVec 64} (he : env.vars = slNv f b) {t : List Term} {s : Sym} (h : hasT t s = true) : s.eval env = den b t :=
  (Bool.or_eq_true_iff.mp h).elim (hasT1_sound he) fun h ↦ (nib_eval s).symm.trans (hasT1_sound he h)

theorem den_v (b : Nat → BitVec 64) (k i : Nat) : den b [(k, .v i)] = opV k (b i) := BitVec.xor_zero

/-- The reduction's terms have the reduction's value. -/
theorem den_rdT (b : Nat → BitVec 64) (k : Nat) : den b (rdT k) = red (b (2 * k)) (b (2 * k + 1)) := by
  rw [red_asm]
  have e0 : ∀ x : BitVec 64, opV 0 x = x := fun x ↦ by simp [opV]
  simp only [rdT, List.map_cons, List.map_nil, den_append, den_v, e0, add_self_shl]
  have e4 : ∀ x : BitVec 64, opV 4 x = x <<< 1 <<< 3 := fun x ↦ by rw [← BitVec.shiftLeft_add]; rfl
  have e65 : ∀ x : BitVec 64, opV 65 x = ProverAsm.Field.Lanes.spill (x >>> 60) := fun x ↦ rfl
  rw [e4, e65, show ∀ x : BitVec 64, opV 1 x = x <<< 1 from fun _ ↦ rfl, show ∀ x : BitVec 64, opV 3 x = x <<< 3 from fun _ ↦ rfl, BitVec.shiftLeft_xor_distrib]
  ac_rfl

/-- A limb of a reduced sum, by the sums' words. -/
theorem red_acc (s : Sums) {k : Nat} (hk : k < 6) : red (accW s (2 * k)) (accW s (2 * k + 1)) = limb (if k < 3 then s.1.reduce else s.2.reduce) (k % 3) := by
  have e : ∀ p : BitVec 128, ProverAsm.Field.reduce p = red (RowsSums.half false p) (RowsSums.half true p) := ProverAsm.Field.reduce_eq
  unfold accW
  rw [show decide (2 * k % 2 = 1) = false by simp, show decide ((2 * k + 1) % 2 = 1) = true by simp]
  rw [show 2 * k % 6 / 2 = k % 3 by omega, show (2 * k + 1) % 6 / 2 = k % 3  by omega, show (if 2 * k + 1 < 6 then s.1 else s.2) = if 2 * k < 6 then s.1 else s.2 from if_congr (by omega) rfl rfl, ← e]
  rw [ProverAsm.FieldE.F192Unreduced.reduce_eq, ProverAsm.FieldE.F192Unreduced.reduce_eq]
  interval_cases k <;> rfl

/-! ## The round's values -/

theorem slPart_succ (a b : Array E) (i z : Nat) : slPart a b i (z + 1) = slAdd a b i (slPart a b i z) z := by
  unfold slPart
  rw [List.range_succ (n := z), List.foldl_append]
  rfl

theorem slPart_row (a b : Array E) (i : Nat) : slPart a b (i + 1) 0 = slPart a b i 64 := by
  unfold slPart
  rw [List.range_succ (n := i), List.foldl_append, List.range_zero, List.foldl_nil, List.foldl_cons, List.foldl_nil]

/-- **The sums are the round's two values.** -/
theorem slot_sums {st : OpenState} {m : Nat} {a b : Array E} (T : SlotTabs st (m + 1) a b) : slPart a b (2 ^ m) 0 = ((openRound st).headD 0, (openRound st).getD 2 0) := by
  rw [T.st, ← slotRoundSums_spec]
  unfold slotRoundSums slPart
  rw [T.sa, show 64 * 2 ^ (m + 1) / 128 = 2 ^ m by rw [pow_succ]; omega]
  rw [List.range_zero, List.foldl_nil]
  exact congrArg (fun f ↦ (List.range (2 ^ m)).foldl f ((0, 0) : E × E)) (funext fun _ ↦ funext fun _ ↦ congrArg (fun f ↦ (List.range 64).foldl f _) (funext fun _ ↦ funext fun _ ↦ by simp only [slAdd]))

theorem slVal_zero : slVal (⟨0, 0, 0⟩, ⟨0, 0, 0⟩) = (0, 0) := by
  have h : (⟨0, 0, 0⟩ : F192Unreduced).reduce.toE = 0 := by
    have := ProverAsm.FieldE.toE_reduce_xor ⟨0, 0, 0⟩ ⟨0, 0, 0⟩
    rw [show (⟨0, 0, 0⟩ : F192Unreduced).xor ⟨0, 0, 0⟩ = ⟨0, 0, 0⟩ from rfl] at this
    simpa using this
  exact Prod.ext h h

theorem slVal_step (s : Sums) (x y x' y' : E) : slVal (slStep s (lE x) (lE y) (lE x') (lE y')) = ((slVal s).1 + x * y, (slVal s).2 + (x + x') * (y + y')) := by
  have h : ∀ u v : E, (mulUnreduced (lE u) (lE v)).reduce.toE = u * v := fun u v ↦ ProverAsm.FieldE.toE_mul (lE u) (lE v)
  unfold slVal slStep
  dsimp only
  rw [ProverAsm.FieldE.toE_reduce_xor, ProverAsm.FieldE.toE_reduce_xor, ← ofE_add, ← ofE_add, h, h]

theorem accW_zero {i : Nat} : accW (⟨0, 0, 0⟩, ⟨0, 0, 0⟩) i = 0 := by
  unfold accW
  rw [ite_self]
  have h : ∀ k, coef ⟨0, 0, 0⟩ k = 0 := fun k ↦ by unfold coef; split <;> [rfl; (split <;> rfl)]
  rw [h]
  unfold half
  split <;> decide

theorem slEl_acc (s : Sums) (x y x' y' : F192) {i : Nat} (hi : i < 12) : limbN (slEl s x y x' y') (60 + i) = accW s i := by interval_cases i <;> rfl

theorem den_slT (s : Sums) (x y x' y' : F192) {i : Nat} (hi : i < 12) : den (limbN (slEl s x y x' y')) (slT i) = accW (slStep s x y x' y') i := by
  have hk : i % 6 / 2 < 3 := by omega
  have e0 : den (limbN (slEl s x y x' y')) [(0, .v (60 + i))] = accW s i := by
    rw [← slEl_acc s x y x' y' hi]
    simp [den, opV, Atom.val]
  unfold slT
  by_cases h : i < 6
  · simp only [h, ite_true, den_addT, den_coefT _ _ _ hk, e0]
    unfold accW slStep
    simp only [h, ite_true, coef_xor, half_xor, sumE_one]
    exact BitVec.xor_comm _ _
  · simp only [h, ite_false, den_addT, den_coefT _ _ _ hk, e0]
    unfold accW slStep
    simp only [h, ite_false, coef_xor, half_xor, sumE_two]
    exact BitVec.xor_comm _ _

end

end ProverX64V3Clmul.KeccakGkr.OpenFn

#guard_axioms ProverX64V3Clmul.KeccakGkr.OpenFn.slot_sums
#guard_axioms ProverX64V3Clmul.KeccakGkr.OpenFn.slVal_step
