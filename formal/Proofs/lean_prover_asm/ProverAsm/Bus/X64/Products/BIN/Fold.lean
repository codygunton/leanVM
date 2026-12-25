module

public import ProverAsm.Bus.X64.Products.BIN.Cuts
public import ProverAsm.Bus.X64.ProductsInto.Kernel.Norm

/-!
# The binary layer's fold, by its terms

After the challenge `y` (ghosts 178 to 180) the code stores each tree's value `interp lo hi y =
lo + y·(lo + hi)` at `2944 + 24 t`, limb by limb: the limb of `lo` XOR the reduction of a
coefficient of `y·(lo + hi)`, its XOR network of carry-less products (`Kernel.net`) and the
reduction `lo ^ z ^ z·x^3 ^ spill (hi >> 60)` (`red_asm`, `z = hi + hi ^ hi`), the lookup a
`vpshufb` of the table `tabV` by the high word's nibble. The compiler orders the XORs as it likes,
computes some high words twice (in vector and scalar registers), shifts `z` by `<< 3` or `* 8`, and
moves some lanes through 32-bit halves (`split32`). `foldOk` checks a stored word by its XOR leaves:
the limb's ghost, `hi + hi`, `z << 3` (or `z * 8`), the lookup (`shufOk`, its mask the nibble of a
network equal to `hi`), and the rest the products of `lo`'s and `hi`'s networks, which cancel
against `Kernel.net`'s (`sameNet`). `foldOk_eval`: such a word is the limb XOR the reduction.
-/

namespace ProverAsm.Bus.X64.Products.BIN

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Field.Lanes (red spill tabV red_asm shuf_spill)
open ProverAsm.Bus.X64.ProductsInto.Kernel (ops terms sameNet sameNet_eval net cl ch xo zS shr64 shl64 add64 xor64
  nib_lt)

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
      | .bin .shr .W64 h (.lit 60) => sameNet h (net k ch Y D)
      | _ => false
  | none => false

/-- **A stored limb of the fold**: ghost `lv` XOR the reduction of coefficient `k` of `Y·D`. -/
def foldOk (w : Sym) (lv k : Nat) (Y D : Nat → Sym) : Bool :=
  let ls := leaves w
  match addSelf? ls with
  | none => false
  | some h =>
    sameNet h (net k ch Y D) &&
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
            | some l4 => sameNet (foldXo l4) (xo (net k cl Y D) (net k ch Y D))

/-- The challenge's limbs, ghosts 178 to 180. -/
def yS (m : Nat) : Sym := .var (178 + m)

/-- Tree `t`'s nodes' sum, limb `m`: the right node's XOR the left's. -/
def dS (t m : Nat) : Sym := xo (.var (163 + 6 * t + m)) (.var (160 + 6 * t + m))

/-- **The fold's nine limbs** at `2944` in a leaf's memory: limb `m` of tree `t` (`q = 3 t + m`) a word
of `foldOk` with the left node's limb (ghost `160 + 6 t + m`) and coefficient `m` of `y·(lo + hi)`. -/
def foldsOk (S : SState) : Bool :=
  (List.range 9).all fun q => match findWrite 8 (2944 + 8 * q) S.mem with
    | some (v, 0) => (List.range 8).all (fun i => findWrite 8 (2944 + 8 * q + i) S.mem == some (v, i)) &&
        foldOk v (160 + 6 * (q / 3) + q % 3) (q % 3) yS (dS (q / 3))
    | _ => false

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
        rw [← unsplit_eval x, hu, ← sameNet_eval (env := env) hx]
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

/-- **A stored limb of the fold** is ghost `lv` XOR the reduction of the networks' values. -/
theorem foldOk_eval {w : Sym} {lv k : Nat} {Y D : Nat → Sym} (h : foldOk w lv k Y D = true) :
    w.eval env = env.vars lv ^^^ red ((net k cl Y D).eval env) ((net k ch Y D).eval env) := by
  dsimp only [foldOk] at h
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
                simp [sameNet, foldXo, terms] at h
              have hrest := sameNet_eval (env := env) h
              rw [foldXo_eval l4 hl4] at hrest
              have hhv := sameNet_eval (env := env) hH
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
              rw [← leaves_xsum, rm1_xsum h1, rm1_xsum h2, hz, rm1_xsum h4, hshv, hrest, red_asm]
              simp only [Sym.eval, xo, zS, xor64, add64, shl64 _ (show 3 < 64 by decide), hhv]
              generalize (net k cl Y D).eval env = lo
              generalize (net k ch Y D).eval env = hi
              rw [BitVec.xor_comm hi (hi + hi)]
              ac_rfl

omit [Kraken.Labels] in
/-- `foldsOk`'s words. -/
theorem foldsOk_word {S : SState} (h : foldsOk S = true) {q : Nat} (hq : q < 9) :
    ∃ v, (∀ i < 8, findWrite 8 (2944 + 8 * q + i) S.mem = some (v, i)) ∧
      foldOk v (160 + 6 * (q / 3) + q % 3) (q % 3) yS (dS (q / 3)) = true := by
  have hq' := List.all_eq_true.mp h q (List.mem_range.mpr hq)
  split at hq'
  · rename_i v _
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at hq'
    exact ⟨v, hq'.1, hq'.2⟩
  · cases hq'

end

end

end ProverAsm.Bus.X64.Products.BIN
