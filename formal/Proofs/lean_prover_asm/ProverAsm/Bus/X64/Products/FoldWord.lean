module

public import ProverAsm.Bus.X64.ProductsInto.Kernel.Norm
public import ProverAsm.Model.Gkr.Products.Model
import ProverAsm.Heavy

/-!
# A limb of `lo + y * (lo + hi)`, by its terms

The code folds a pair of values at a challenge `y`: each limb is the limb of `lo` XOR the reduction of a coefficient of `y * (lo + hi)`. The coefficient is a network of carry-less products
(`Kernel.net`), and the reduction is `lo ^ z ^ z * x^3 ^ spill (hi >> 60)` with `z = hi + hi ^ hi` (`red_asm`), where the lookup is a `vpshufb` of the table `tabV`. The compiler orders the XORs as it
likes, shifts `z` by `<< 3` or `* 8`, and moves some lanes through 32-bit halves (`split32`).

- `foldOk` checks a word by its XOR leaves; `foldOk_eval` is its value. `foldPlusOk` is the same for such a word XOR another one.
- `interp_limb`: the value is the limb of `interp lo hi y`.
-/

namespace ProverAsm.Bus.X64.Products.FoldWord

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Field.Lanes (red spill tabV red_asm shuf_spill)
open ProverAsm.Bus.X64.ProductsInto.Kernel (ops terms sameNet sameNet_eval net net_red lwk cl ch xo zS shr64 shl64 add64 xor64 nib_lt)

@[expose] public section

/-- A word moved through its 32-bit halves: the low half, zero-extended, OR the high half. -/
def split32 (r : Sym) : Sym :=
  .bin .or .W64 (.un .trunc .W32 r) (.bin .shl .W64 (.bin .shr .W64 r (.lit 32)) (.lit 32))

/-- A word moved through its halves, as itself. -/
def unsplit (s : Sym) : Sym :=
  match s with
  | .bin .or .W64 (.un .trunc .W32 r) (.bin .shl .W64 (.bin .shr .W64 r' (.lit 32)) (.lit 32)) =>
    if r = r' then r else s
  | _ => s

/-- **A network whose words are themselves**, where the code moved one of them through its halves. -/
def flat : Sym → Sym
  | .bin op w a b => unsplit (.bin op w (flat a) (flat b))
  | .un op w a => .un op w (flat a)
  | s => s

/-- A word's XOR leaves, through halves. -/
def leaves (w : Sym) : List Sym := (ops w).flatMap fun l => ops (unsplit l)

/-- The list without one `x`. -/
def rm1 (x : Sym) : List Sym → Option (List Sym)
  | [] => none
  | y :: l => if x = y then some l else (rm1 x l).map (y :: ·)

/-- The first `hi + hi`'s `hi`. -/
def addSelf? : List Sym → Option Sym
  | [] => none
  | .bin .add .W64 a b :: l => if a = b then some a else addSelf? l
  | _ :: l => addSelf? l

/-- The leaves' XOR, as a network. -/
def foldXo : List Sym → Sym
  | [] => .lit 0
  | [x] => x
  | x :: l => xo x (foldXo l)

/-- The first `ite`'s condition. -/
def firstIte : Sym → Option SBool
  | .ite c _ _ => some c
  | .bin _ _ a b => (firstIte a).orElse fun _ => firstIte b
  | .un _ _ a => firstIte a
  | _ => none

/-- A lookup's mask lane, from its first byte's test. -/
def maskOf (s : Sym) : Option Sym :=
  match firstIte s with
  | some (.cmp _ _ (.un _ _ x) _) => some x
  | _ => none

/-- **A lookup of `tabV`** by the nibble of a network equal to `hi` (`Kernel.net k ch Y D`). -/
def shufOk (s : Sym) (k : Nat) (Y D : Nat → Sym) : Bool :=
  match maskOf s with
  | some x =>
    (s == shufLaneSym tabV [x, x] 0 || s == shufLaneSym tabV [x, x] 1) &&
      match unsplit x with
      | .bin .shr .W64 h (.lit 60) => sameNet (flat h) (net k ch Y D)
      | _ => false
  | none => false

/-- **The leaves of a limb of the fold**: ghost `lv` XOR the reduction of coefficient `k` of `Y·D`. -/
def foldOkL (ls : List Sym) (lv k : Nat) (Y D : Nat → Sym) : Bool :=
  match addSelf? ls with
  | none => false
  | some h =>
    sameNet (flat h) (net k ch Y D) &&
    match rm1 (.var lv) ls with
    | none => false
    | some l1 => match rm1 (.bin .add .W64 h h) l1 with
      | none => false
      | some l2 =>
        match (rm1 (.bin .shl .W64 (zS h) (.lit 3)) l2).orElse fun _ => rm1 (.bin .mul .W64 (zS h) (.lit 8)) l2 with
        | none => false
        | some l3 => match l3.find? (fun s => shufOk s k Y D) with
          | none => false
          | some sh => match rm1 sh l3 with
            | none => false
            | some l4 => sameNet (flat (foldXo l4)) (xo (net k cl Y D) (net k ch Y D))

/-- **A limb of the fold** (`foldOkL`). -/
def foldOk (w : Sym) (lv k : Nat) (Y D : Nat → Sym) : Bool := foldOkL (leaves w) lv k Y D

/-- The list `l` without the leaves `xs`. -/
def rmAll : List Sym → List Sym → Option (List Sym)
  | [], l => some l
  | x :: xs, l => (rm1 x l).bind (rmAll xs)

/-- **A limb of the fold XOR the word `a`**. -/
def foldPlusOk (w a : Sym) (lv k : Nat) (Y D : Nat → Sym) : Bool :=
  match rmAll (leaves a) (leaves w) with
  | some l => foldOkL l lv k Y D
  | none => false

end

public section

section
variable [Kraken.Labels] {env : Env}

/-- The leaves' XOR. -/
def xsum (env : Env) (l : List Sym) : BitVec 64 := l.foldr (fun s acc => s.eval env ^^^ acc) 0#64

theorem xsum_append (l l' : List Sym) : xsum env (l ++ l') = xsum env l ^^^ xsum env l' := by
  induction l with
  | nil => simp [xsum]
  | cons t l ih =>
    simp only [List.cons_append, xsum, List.foldr_cons] at ih ⊢
    rw [ih, BitVec.xor_assoc]

omit [Kraken.Labels] in
theorem lwk_add {m : Nat} (hm : m < 3) (x y : LeanVM.Parameters.E) : lwk m (x + y) = lwk m x ^^^ lwk m y := by
  match m, hm with
  | 0, _ => exact ProverAsm.Field.Lanes.k_add _ _
  | 1, _ => exact ProverAsm.Field.Lanes.k_add _ _
  | 2, _ => exact ProverAsm.Field.Lanes.k_add _ _

theorem ops_xsum : (s : Sym) → xsum env (ops s) = s.eval env
  | .bin op w a b => by
    by_cases h : op = .xor ∧ w = .W64
    · obtain ⟨rfl, rfl⟩ := h
      simp only [ops, and_self, ite_true, xsum_append, ops_xsum a, ops_xsum b, Sym.eval, xor64]
    · simp only [ops, h, ite_false]; simp [xsum]
  | .lit _ | .reg _ | .var _ | .ptr _ _ | .label _ | .load _ _ _ | .loadx _ _ _ _ | .retAddr
  | .vreg _ _ | .un _ _ _ | .tern _ _ _ _ _ | .ite _ _ _ => by simp [ops, xsum]

omit [Kraken.Labels] in
theorem split32_val (r : BitVec 64) :
    BinOp.apply .or .W64 (UnOp.apply .trunc .W32 r) (BinOp.apply .shl .W64 (BinOp.apply .shr .W64 r
      (BitVec.ofNat 64 32)) (BitVec.ofNat 64 32)) = r := by
  rw [shr64 _ (by decide), shl64 _ (by decide)]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BinOp.apply, UnOp.apply, low, ext, Width.bits, BitVec.getLsbD_setWidth, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
  by_cases h : i < 32
  · simp [h, hi]
  · have e : 32 + (i - 32) = i := by omega
    simp [h, hi, e]

theorem unsplit_eval (s : Sym) : (unsplit s).eval env = s.eval env := by
  unfold unsplit
  split
  · split
    · rename_i r r' h
      subst h
      simp only [Sym.eval]
      exact (split32_val _).symm
    · rfl
  · rfl

theorem flat_eval : (s : Sym) → (flat s).eval env = s.eval env
  | .bin op w a b => by
    rw [flat, unsplit_eval]
    simp only [Sym.eval, flat_eval a, flat_eval b]
  | .un op w a => by simp only [flat, Sym.eval, flat_eval a]
  | .lit _ | .reg _ | .var _ | .ptr _ _ | .label _ | .load _ _ _ | .loadx _ _ _ _ | .retAddr
  | .vreg _ _ | .tern _ _ _ _ _ | .ite _ _ _ => by simp only [flat]

theorem leaves_xsum (w : Sym) : xsum env (leaves w) = w.eval env := by
  rw [← ops_xsum w, leaves]
  generalize ops w = l
  induction l with
  | nil => rfl
  | cons y l ih =>
    rw [List.flatMap_cons, xsum_append, ih, ops_xsum, unsplit_eval]
    rfl

theorem rm1_xsum {x : Sym} : ∀ {l l' : List Sym}, rm1 x l = some l' → xsum env l = x.eval env ^^^ xsum env l'
  | [], _, h => by simp [rm1] at h
  | y :: l, l', h => by
    simp only [rm1] at h
    split at h
    · rename_i hxy
      subst hxy
      cases h
      rfl
    · obtain ⟨l'', h1, rfl⟩ := Option.map_eq_some_iff.mp h
      have := rm1_xsum h1
      simp only [xsum, List.foldr_cons] at this ⊢
      rw [this, ← BitVec.xor_assoc, BitVec.xor_comm (y.eval env), BitVec.xor_assoc]

theorem foldXo_eval : ∀ l : List Sym, l ≠ [] → (foldXo l).eval env = xsum env l
  | [], h => absurd rfl h
  | [x], _ => by simp [foldXo, xsum]
  | x :: y :: l, _ => by
    show (Sym.bin .xor .W64 x (foldXo (y :: l))).eval env = _
    simp only [Sym.eval, xor64]
    rw [foldXo_eval (y :: l) (List.cons_ne_nil _ _)]
    rfl

/-- **A lookup's value**: `spill` of the nibble of `hi`. -/
theorem shufOk_eval {s : Sym} {k : Nat} {Y D : Nat → Sym} (h : shufOk s k Y D = true) :
    s.eval env = spill ((net k ch Y D).eval env >>> 60) := by
  unfold shufOk at h
  split at h
  · rename_i x _
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨hs, hx⟩ := h
    split at hx
    · rename_i hn hu
      have hxv : x.eval env = (net k ch Y D).eval env >>> 60 := by
        rw [← unsplit_eval x, hu, ← sameNet_eval (env := env) hx, flat_eval]
        simp only [Sym.eval]
        exact shr64 _ (by decide)
      let m : BitVec 128 := BitVec.ofLanes .W128 .W64 (fun q => (vlaneAt [x, x] q.val).eval env) (by decide)
      have hm : VecOk env [x, x] m := fun q hq =>
        lane64_ofLanes .W128 _ (by decide) (j := q) (by simp only [AvxWidth.bits]; omega)
      have hv : ∀ j < 2, lane64 m j = x.eval env := fun j hj => by
        rw [hm j (by omega)]
        match j, hj with
        | 0, _ => rfl
        | 1, _ => rfl
      rcases hs with rfl | rfl
      · rw [shuf_spill hm (by decide) (hv 0 (by decide)) (by rw [hxv]; exact nib_lt _), hxv]
      · rw [shuf_spill hm (by decide) (hv 1 (by decide)) (by rw [hxv]; exact nib_lt _), hxv]
    · cases hx
  · cases h

/-- The leaves of a limb of the fold XOR to ghost `lv` XOR the reduction of the networks' values. -/
theorem foldOkL_eval {ls : List Sym} {lv k : Nat} {Y D : Nat → Sym} (h : foldOkL ls lv k Y D = true) :
    xsum env ls = env.vars lv ^^^ red ((net k cl Y D).eval env) ((net k ch Y D).eval env) := by
  dsimp only [foldOkL] at h
  split at h
  · cases h
  · rename_i hh _
    simp only [Bool.and_eq_true] at h
    obtain ⟨hH, h⟩ := h
    split at h
    · cases h
    · rename_i l1 h1
      split at h
      · cases h
      · rename_i l2 h2
        split at h
        · cases h
        · rename_i l3 h3
          split at h
          · cases h
          · rename_i sh hsh
            split at h
            · cases h
            · rename_i l4 h4
              have hsh' : shufOk sh k Y D = true := List.find?_some (p := fun s => shufOk s k Y D) hsh
              have hshv := shufOk_eval (env := env) hsh'
              have hl4 : l4 ≠ [] := by
                rintro rfl
                simp [sameNet, foldXo, flat, terms] at h
              have hrest := sameNet_eval (env := env) h
              rw [flat_eval, foldXo_eval l4 hl4] at hrest
              have hhv := sameNet_eval (env := env) hH
              rw [flat_eval] at hhv
              have hz : xsum env l2 = (BinOp.apply .shl .W64 ((zS hh).eval env) (BitVec.ofNat 64 3)) ^^^ xsum env l3 := by
                cases e : rm1 (.bin .shl .W64 (zS hh) (.lit 3)) l2 with
                | some l3' =>
                  rw [e] at h3
                  cases h3
                  exact rm1_xsum e
                | none =>
                  rw [e] at h3
                  rw [rm1_xsum h3]
                  simp only [Sym.eval]
                  rw [show ∀ x : BitVec 64, BinOp.apply .mul .W64 x (BitVec.ofNat 64 8) = x <<< 3 from fun x => by
                    simp only [BinOp.apply, low_W64, ext_W64]; rw [BitVec.shiftLeft_eq_mul_twoPow]; rfl,
                    shl64 _ (by decide)]
              rw [rm1_xsum h1, rm1_xsum h2, hz, rm1_xsum h4, hshv, hrest, red_asm]
              simp only [Sym.eval, xo, zS, xor64, add64, shl64 _ (show 3 < 64 by decide), hhv]
              generalize (net k cl Y D).eval env = lo
              generalize (net k ch Y D).eval env = hi
              rw [BitVec.xor_comm hi (hi + hi)]
              ac_rfl

/-- **A limb of the fold** is ghost `lv` XOR the reduction of the networks' values. -/
theorem foldOk_eval {w : Sym} {lv k : Nat} {Y D : Nat → Sym} (h : foldOk w lv k Y D = true) :
    w.eval env = env.vars lv ^^^ red ((net k cl Y D).eval env) ((net k ch Y D).eval env) := by
  rw [← leaves_xsum, foldOkL_eval h]

theorem rmAll_xsum : ∀ {xs l l' : List Sym}, rmAll xs l = some l' → xsum env l = xsum env xs ^^^ xsum env l'
  | [], _, _, h => by cases h; simp [xsum]
  | x :: xs, l, l', h => by
    obtain ⟨l1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    rw [rm1_xsum h1, rmAll_xsum h2, ← BitVec.xor_assoc]
    rfl

/-- **A limb of the fold XOR the word `a`.** -/
theorem foldPlusOk_eval {w a : Sym} {lv k : Nat} {Y D : Nat → Sym} (h : foldPlusOk w a lv k Y D = true) :
    w.eval env = a.eval env ^^^ (env.vars lv ^^^ red ((net k cl Y D).eval env) ((net k ch Y D).eval env)) := by
  unfold foldPlusOk at h
  split at h
  · rename_i l hl
    rw [← leaves_xsum w, rmAll_xsum hl, leaves_xsum, foldOkL_eval h]
  · cases h

/-- **Limb `k` of `interp lo hi y = lo + y * (lo + hi)`**, from the limbs of `y` and of `lo + hi`. -/
theorem interp_limb {k : Nat} (hk : k < 3) {Y D : Nat → Sym} {lo hi y : LeanVM.Parameters.E} (hY : ∀ m < 3, (Y m).eval env = lwk m y) (hD : ∀ m < 3, (D m).eval env = lwk m lo ^^^ lwk m hi) :
    lwk k lo ^^^ red ((net k cl Y D).eval env) ((net k ch Y D).eval env) = lwk k (ProverAsm.Model.Gkr.interp lo hi y) := by
  rw [net_red hk hY (Y := lo + hi) fun m hm ↦ by rw [hD m hm, lwk_add hm], ProverAsm.Model.Gkr.interp, lwk_add hk]

end

end

end ProverAsm.Bus.X64.Products.FoldWord
