module

public import ProverAsm.Bus.X64.Products.Closure.KitMsg
public import ProverAsm.Bus.X64.Products.Closure.KitLanes
public import Elf.X64.Sym.Cfg.Cut
public import ProverAsm.Keccak.X64.HashMany.Lanes

/-!
# `vertical::fold`'s task: the fold kernel's words, by their terms

The fold kernel (`fz` to `fk`) folds two staged groups by the challenge: lane `l` of vector `c`
of a group `a` becomes `a[c] + r·(a[c] + a[4 + c])`, a field product reduced, plus `a[c]`. The walk
leaves each output word as one term: the XOR of `a[c]`'s limb and the reduction (`red`) of the
product's low and high networks, its XORs flattened in the code's order.

`foldOk T A x y k j` checks such a term `T` without unfolding its order: its XOR leaves are,
up to order, `A`, the reduction's fixed parts over the high network `H` (the table's lookup of `H`'s
nibble, `z << 3`, `H + H`, `H`'s own leaves, `z = (H + H) ^ H`) and a low network; `H` and the low
network are coefficient `k`'s networks of the product of `x` and `y` (`sameNet`, `isZero`). Then
`T`'s value is `A`'s XOR limb `k` of `X·Y` (`foldOk_eval`).

`fkOk σ` checks the 192 words the edge to `fk` gives (ghosts 200 to 391, `outW`'s layout), each
against its source in the staged groups at 5632 and 7168 and the challenge's ghosts 60 to 83
(`srcOf`); `fkOk_group`: their group is `foldPairs` of the two groups.
-/

namespace ProverAsm.Bus.X64.VFold

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Field.Lanes
open ProverAsm.Model.Gkr
open ProverAsm.Bus.X64.ProductsInto.Kernel
open ProverAsm.Bus.X64.Products.Closure (groupOf laneOf lwk_add)
open ProverAsm.Keccak.X64.HashMany (xorLeaves eval_xorLeaves)

@[expose] public section

/-- `.LCPI400_1` as the kernel loads it (region 6): four words. -/
def tblL : List Sym := (List.range 4).map fun i => .load 6 (8 * i) 8

/-- Lane `j` of the table's lookup of `H`'s top nibble (`vpsrlq $60`, `vpshufb`). -/
def spillT (H : Sym) (j : Nat) : Sym := shufLaneSym tblL ([H, H, H, H].map shr60) j

/-- The high network of a reduction's `z << 3`. -/
def hOf : Sym → Option Sym
  | .bin .shl .W64 (.bin .xor .W64 (.bin .add .W64 h h') h'') (.lit 3) =>
    if h == h' && h == h'' then some h else none
  | _ => none

/-- `L` without one of each of `ss`, if it has them. -/
def takeOut : List Sym → List Sym → Option (List Sym)
  | [], L => some L
  | s :: ss, L => if L.elem s then takeOut ss (L.erase s) else none

/-- The terms of a list of networks. -/
def termsL : List Sym → Option (List Term)
  | [] => some []
  | s :: l => match terms s, termsL l with
    | some a, some b => some (a ++ b)
    | _, _ => none

/-- The reduction's leaves other than its low network: the table's lookup (lane `j`), `z << 3`,
`H + H`, `H`'s leaves. -/
def redFixed (H : Sym) (j : Nat) : List Sym :=
  [spillT H j, .bin .shl .W64 (zS H) (.lit 3), .bin .add .W64 H H] ++ xorLeaves H

/-- `T` is `A` XOR the reduction of coefficient `k` of `x·y`'s networks, lane `j` of the lookup. -/
def foldOk (T A : Sym) (x y : Nat → Sym) (k j : Nat) : Bool :=
  match (xorLeaves T).findSome? hOf with
  | some H =>
    sameNet H (net k ch x y) &&
    match takeOut (A :: redFixed H j) (xorLeaves T) with
    | some R => match termsL R, terms (net k cl x y) with
      | some l, some l' => isZero (l ++ l')
      | _, _ => false
    | none => false
  | none => false

/-! ## The output's sources -/

/-- Output word `(v, k, j)`'s source: the group's offset (5632 or 7168, block `v`'s parity), the
block its lane comes from, the lane within the block, and the lane `l` of the vector. -/
def srcBase (v : Nat) : Nat := 5632 + 1536 * (v % 2)

/-- The source lane: vector `v / 2` of the output is the even (`v / 2 < 4`) or odd lanes. -/
def srcLane (v j : Nat) : Nat := 2 * j + v / 2 / 4

/-- The source block: vector `c = v / 2 % 4`'s block of lane `l`. -/
def srcBlk (v j : Nat) : Nat := 2 * (v / 2 % 4) + srcLane v j / 4

/-- Limb `m` of the source lane of output word `(v, _, j)`, `d` blocks on (`8` for `a[4 + c]`). -/
def srcLd (v j m d : Nat) : Sym :=
  .load 8 (srcBase v + 8 * (12 * (srcBlk v j + d) + 4 * m + srcLane v j % 4)) 8

/-- Limb `m` of the challenge's lane `l` (ghosts 60 to 83). -/
def chV (l m : Nat) : Sym := .var (60 + 12 * (l / 4) + 4 * m + l % 4)

/-- Block `v` of the fold's words (ghosts `200 + 12 v` on): each its source's fold. -/
def fkOkV (σ : List (Nat × Sym)) (v : Nat) : Bool :=
  (List.range 3).all fun k => (List.range 4).all fun j =>
    foldOk (sv σ (200 + (12 * v + 4 * k + j))) (srcLd v j k 0) (chV (srcLane v j))
      (fun m => xo (srcLd v j m 0) (srcLd v j m 8)) k (srcLane v j % 4)

/-- The 192 words of the fold (ghosts 200 to 391), block by block (a check per block keeps the
kernel's memory down). -/
def fkOk (σ : List (Nat × Sym)) : Bool := (List.range 16).all (fkOkV σ)

/-- The values' XOR. -/
def xs [Kraken.Labels] (env : Env) (l : List Sym) : BitVec 64 := (l.map (·.eval env)).foldr (· ^^^ ·) 0

end

public section

variable [Kraken.Labels] {env : Env}

/-! ## XORs of leaves -/

theorem xs_cons (s : Sym) (l : List Sym) : xs env (s :: l) = s.eval env ^^^ xs env l := rfl

theorem xs_append (l l' : List Sym) : xs env (l ++ l') = xs env l ^^^ xs env l' := by
  induction l with
  | nil => simp [xs]
  | cons t l ih => rw [List.cons_append, xs_cons, xs_cons, ih, BitVec.xor_assoc]

theorem ops_eval (s : Sym) : s.eval env = xs env (xorLeaves s) := eval_xorLeaves env s

theorem xs_perm {l l' : List Sym} (h : l.Perm l') : xs env l = xs env l' := by
  induction h with
  | nil => rfl
  | cons x _ ih => rw [xs_cons, xs_cons, ih]
  | swap x y l =>
    rw [xs_cons, xs_cons, xs_cons, xs_cons, ← BitVec.xor_assoc, ← BitVec.xor_assoc, BitVec.xor_comm (y.eval env)]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

omit [Kraken.Labels] in
theorem takeOut_perm : ∀ {ss L R : List Sym}, takeOut ss L = some R → L.Perm (ss ++ R)
  | [], L, R, h => by cases h; exact List.Perm.refl _
  | s :: ss, L, R, h => by
    unfold takeOut at h
    split at h
    · rename_i hs
      have hm : s ∈ L := List.elem_iff.mp hs
      exact (List.perm_cons_erase hm).trans (.cons s (takeOut_perm h))
    · cases h

theorem termsL_eval : ∀ {l : List Sym} {t : List Term}, termsL l = some t → xs env l = den env t
  | [], t, h => by cases h; rfl
  | s :: l, t, h => by
    unfold termsL at h
    split at h
    · rename_i a b ha hb
      cases h
      rw [xs_cons, den_append, terms_eval s ha, termsL_eval hb]
    · cases h

/-! ## The table's lookup -/

/-- The table's words: `.LCPI400_1`'s, the reduction's nibbles twice. -/
@[expose] def TblOk (env : Env) : Prop := ∀ i < 4, env.load 6 (8 * i) 8 = BitVec.ofNat 64 (if i % 2 = 0 then tab0 else tab1)

theorem tblL_ok (ht : TblOk env) : VecOk env tblL tabVec4 := by
  intro j hj
  have e : ∀ i < 4, (vlaneAt tblL i).eval env = BitVec.ofNat 64 (if i % 2 = 0 then tab0 else tab1) :=
    fun i hi => by
      rw [← ht i hi]
      simp [tblL, vlaneAt, List.getD_eq_getElem?_getD, hi, Sym.eval]
  match j, hj with
  | 0, _ => rw [e 0 (by decide)]; show lane64 tabVec4 0 = BitVec.ofNat 64 tab0; decide
  | 1, _ => rw [e 1 (by decide)]; show lane64 tabVec4 1 = BitVec.ofNat 64 tab1; decide
  | 2, _ => rw [e 2 (by decide)]; show lane64 tabVec4 2 = BitVec.ofNat 64 tab0; decide
  | 3, _ => rw [e 3 (by decide)]; show lane64 tabVec4 3 = BitVec.ofNat 64 tab1; decide
  | n + 4, h => exact absurd h (by omega)

/-- **The lookup of `H`'s nibble** is `spill` of it. -/
theorem spillT_eval (ht : TblOk env) (H : Sym) {j : Nat} (hj : j < 4) :
    (spillT H j).eval env = spill (H.eval env >>> 60) := by
  let his := [H, H, H, H]
  let m : BitVec 256 := BitVec.ofLanes .W256 .W64
    (fun k => (vlaneAt (his.map shr60) k.val).eval env) (by decide)
  have hm : VecOk env (his.map shr60) m := fun k hk =>
    lane64_ofLanes .W256 _ (by decide) (j := k) (by simp only [AvxWidth.bits]; omega)
  have hv : lane64 m j = H.eval env >>> 60 := by
    rw [hm j (by omega), vlaneAt_map _ (by simp [his]; omega)]
    have : vlaneAt his j = H := by
      match j, hj with
      | 0, _ | 1, _ | 2, _ | 3, _ => rfl
    rw [this]
    exact shr64 _ (by decide)
  have hsp := shuf_spill4 hm hj hv (nib_lt _)
  have h1 := vecOk_shuffleBytesSym (w := .W256) (tblL_ok ht) hm j (by simp only [AvxWidth.bits]; omega)
  have h2 := vecOk_shuffleBytesSym (w := .W256) (tabV4_ok env) hm j (by simp only [AvxWidth.bits]; omega)
  have l1 : vlaneAt (mkLanes (vlanes .W256) (shufLaneSym tblL (his.map shr60))) j =
      shufLaneSym tblL (his.map shr60) j := by simp [vlaneAt, mkLanes, vlanes, hj]
  have l2 : vlaneAt (mkLanes (vlanes .W256) (shufLaneSym tabV4 (his.map shr60))) j =
      shufLaneSym tabV4 (his.map shr60) j := by simp [vlaneAt, mkLanes, vlanes, hj]
  rw [l1] at h1
  rw [l2] at h2
  show (shufLaneSym tblL (his.map shr60) j).eval env = _
  rw [← h1, h2, hsp]

/-! ## A folded word -/

theorem redFixed_xs (ht : TblOk env) (H : Sym) {j : Nat} (hj : j < 4) :
    xs env (redFixed H j) = spill (H.eval env >>> 60) ^^^ (((H.eval env + H.eval env) ^^^ H.eval env) <<< 3) ^^^
      (H.eval env + H.eval env) ^^^ H.eval env := by
  rw [redFixed, List.cons_append, List.cons_append, List.cons_append, xs_cons, xs_cons, xs_cons, List.nil_append,
    ← ops_eval,
    spillT_eval ht H hj]
  simp only [zS, Sym.eval, xor64, add64, shl64 _ (show 3 < 64 by decide)]
  ac_rfl

/-- **A folded word's value**: `A`'s XOR limb `k` of `X·Y`, `x`, `y` the limbs of `X`, `Y`. -/
theorem foldOk_eval (ht : TblOk env) {T A : Sym} {x y : Nat → Sym} {k j : Nat} (hk : k < 3) (hj : j < 4)
    (h : foldOk T A x y k j = true) {X Y : E}
    (hx : ∀ m < 3, (x m).eval env = lwk m X) (hy : ∀ m < 3, (y m).eval env = lwk m Y) :
    T.eval env = A.eval env ^^^ lwk k (X * Y) := by
  unfold foldOk at h
  split at h
  · rename_i H _
    simp only [Bool.and_eq_true] at h
    obtain ⟨hhi, h⟩ := h
    split at h
    · rename_i R hR
      split at h
      · rename_i l l' hl hl'
        have hz := isZero_den (env := env) h
        rw [den_append] at hz
        have hlo : xs env R = (net k cl x y).eval env := by
          rw [termsL_eval hl, terms_eval _ hl']
          have := congrArg (· ^^^ den env l') hz
          simpa only [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero, BitVec.zero_xor] using this
        have hH : H.eval env = (net k ch x y).eval env := sameNet_eval hhi
        rw [ops_eval T, xs_perm (takeOut_perm hR), List.cons_append, xs_cons, xs_append,
          redFixed_xs ht H hj, hlo, ← net_red hk hx hy, ← hH, red_asm]
        ac_rfl
      · cases h
    · cases h
  · cases h

/-! ## The fold's words -/

omit [Kraken.Labels] in
theorem lwk_laneOf (w : Fin 3 → Fin 4 → BitVec 64) (m : Fin 3) (i : Fin 4) : lwk m.val (laneOf w i) = w m i := by
  match m with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => rfl

omit [Kraken.Labels] in
theorem laneOf_lwk (x : E) : laneOf (fun m _ => lwk m.val x) 0 = x := by
  cases x
  rfl

/-- The staged groups' words in the environment: `wa` at 5632, `wb` at 7168. -/
@[expose] def GrpOk (env : Env) (o : Nat) (w : Fin 16 → Fin 3 → Fin 4 → BitVec 64) : Prop :=
  ∀ (v : Fin 16) (m : Fin 3) (i : Fin 4), env.load 8 (o + 8 * (12 * v.val + 4 * m.val + i.val)) 8 = w v m i

/-- The challenge's ghosts: limb `m` of lane `l`. -/
@[expose] def ChOk (env : Env) (r : E) : Prop := ∀ l < 8, ∀ m < 3, (chV l m).eval env = lwk m r

/-- A group's lane `l` of vector `c`, folded by `r`: `a[c] + r·(a[c] + a[4 + c])`. -/
@[expose] def foldL (r : E) (a : Vertical.Group) (c l : Nat) : E :=
  if h : c < 4 ∧ l < 8 then
    a ⟨c, by omega⟩ ⟨l, h.2⟩ + r * (a ⟨c, by omega⟩ ⟨l, h.2⟩ + a ⟨c + 4, by omega⟩ ⟨l, h.2⟩)
  else 0

omit [Kraken.Labels] in
theorem grp_word {o : Nat} {w : Fin 16 → Fin 3 → Fin 4 → BitVec 64} (h : GrpOk env o w) {c l m : Nat}
    (hc : c < 8) (hl : l < 8) (hm : m < 3) :
    env.load 8 (o + 8 * (12 * (2 * c + l / 4) + 4 * m + l % 4)) 8 = lwk m (groupOf w ⟨c, hc⟩ ⟨l, hl⟩) := by
  rw [show groupOf w ⟨c, hc⟩ ⟨l, hl⟩ = laneOf (w ⟨2 * c + l / 4, by omega⟩) ⟨l % 4, by omega⟩ from rfl,
    lwk_laneOf _ ⟨m, hm⟩]
  exact h ⟨2 * c + l / 4, by omega⟩ ⟨m, hm⟩ ⟨l % 4, by omega⟩

/-- **A word of the fold**: output word `(v, k, j)` is limb `k` of its source lane folded. -/
theorem fkOk_word (ht : TblOk env) {σ : List (Nat × Sym)} (h : fkOk σ = true) {r : E} (hr : ChOk env r)
    {wa wb : Fin 16 → Fin 3 → Fin 4 → BitVec 64} (ha : GrpOk env 5632 wa) (hb : GrpOk env 7168 wb)
    {v k j : Nat} (hv : v < 16) (hk : k < 3) (hj : j < 4) :
    (sv σ (200 + (12 * v + 4 * k + j))).eval env =
      lwk k (foldL r (groupOf (if v % 2 = 0 then wa else wb)) (v / 2 % 4) (srcLane v j)) := by
  have hf := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h v (List.mem_range.mpr hv))
    k (List.mem_range.mpr hk)) j (List.mem_range.mpr hj)
  have hl : srcLane v j < 8 := by unfold srcLane; omega
  have hc : v / 2 % 4 < 4 := by omega
  let a := groupOf (if v % 2 = 0 then wa else wb)
  have hld : ∀ m < 3, ∀ d, (hd : d < 2) → (srcLd v j m (8 * d)).eval env =
      lwk m (a ⟨v / 2 % 4 + 4 * d, by omega⟩ ⟨srcLane v j, hl⟩) := by
    intro m hm d hd
    have e : srcBase v + 8 * (12 * (srcBlk v j + 8 * d) + 4 * m + srcLane v j % 4) =
        srcBase v + 8 * (12 * (2 * (v / 2 % 4 + 4 * d) + srcLane v j / 4) + 4 * m + srcLane v j % 4) := by
      unfold srcBlk; omega
    show env.load 8 _ 8 = _
    rw [e]
    by_cases hs : v % 2 = 0
    · have : srcBase v = 5632 := by unfold srcBase; omega
      rw [this]
      show _ = lwk m (groupOf (if v % 2 = 0 then wa else wb) _ _)
      simp only [hs, ↓reduceIte]
      exact grp_word ha (by omega) hl hm
    · have : srcBase v = 7168 := by unfold srcBase; omega
      rw [this]
      show _ = lwk m (groupOf (if v % 2 = 0 then wa else wb) _ _)
      simp only [hs, ↓reduceIte]
      exact grp_word hb (by omega) hl hm
  have e0 := hld k hk 0 (by decide)
  simp only [Nat.mul_zero, Nat.add_zero] at e0
  rw [foldOk_eval ht hk (by omega) hf (X := r)
    (Y := a ⟨v / 2 % 4, by omega⟩ ⟨srcLane v j, hl⟩ + a ⟨v / 2 % 4 + 4, by omega⟩ ⟨srcLane v j, hl⟩)
    (fun m hm => hr _ hl m hm) (fun m hm => ?_), e0, ← lwk_add]
  · unfold foldL
    simp only [hc, hl, and_self, ↓reduceDIte]
    rfl
  · have e8 := hld m hm 1 (by decide)
    have e0' := hld m hm 0 (by decide)
    simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one] at e8 e0'
    simp only [xo, Sym.eval, xor64, e0', e8, lwk_add]

/-- **The fold's group**: the 192 words' group is `foldPairs` of the staged groups. -/
theorem fkOk_group (ht : TblOk env) {σ : List (Nat × Sym)} (h : fkOk σ = true) {r : E} (hr : ChOk env r)
    {wa wb : Fin 16 → Fin 3 → Fin 4 → BitVec 64} (ha : GrpOk env 5632 wa) (hb : GrpOk env 7168 wb) :
    groupOf (fun v k j => (sv σ (200 + (12 * v.val + 4 * k.val + j.val))).eval env) =
      Vertical.foldPairs (groupOf wa) (groupOf wb) (Vertical.splat r) := by
  funext J p
  have hJ := J.isLt
  have hp := p.isLt
  show laneOf (fun k j => (sv σ (200 + (12 * (2 * J.val + p.val / 4) + 4 * k.val + j.val))).eval env)
    ⟨p.val % 4, by omega⟩ = _
  have hw : ∀ (k : Fin 3) (j : Fin 4),
      (sv σ (200 + (12 * (2 * J.val + p.val / 4) + 4 * k.val + j.val))).eval env =
        lwk k.val (foldL r (groupOf (if p.val < 4 then wa else wb)) (J.val % 4) (2 * j.val + J.val / 4)) := by
    intro k j
    rw [fkOk_word ht h hr ha hb (by omega) k.isLt j.isLt]
    have e1 : (2 * J.val + p.val / 4) % 2 = 0 ↔ p.val < 4 := by omega
    have e2 : (2 * J.val + p.val / 4) / 2 % 4 = J.val % 4 := by omega
    have e3 : srcLane (2 * J.val + p.val / 4) j.val = 2 * j.val + J.val / 4 := by unfold srcLane; omega
    rw [e2, e3]
    by_cases hp4 : p.val < 4
    · simp only [e1.mpr hp4, hp4, ↓reduceIte]
    · simp only [show ¬(2 * J.val + p.val / 4) % 2 = 0 from fun h => hp4 (e1.mp h), hp4, ↓reduceIte]
  rw [show (fun (k : Fin 3) (j : Fin 4) => (sv σ (200 + (12 * (2 * J.val + p.val / 4) + 4 * k.val + j.val))).eval env) =
      fun k j => lwk k.val (foldL r (groupOf (if p.val < 4 then wa else wb)) (J.val % 4) (2 * j.val + J.val / 4))
    from funext fun k => funext fun j => hw k j]
  refine (laneOf_lwk _).trans ?_
  simp only [Vertical.foldPairs, Vertical.evenOdd, Vertical.vmul, Vertical.splat, Pi.add_apply, foldL]
  have hc : J.val % 4 < 4 ∧ 2 * (p.val % 4) + J.val / 4 < 8 := by omega
  simp only [hc, and_self, ↓reduceDIte]
  by_cases hJ4 : J.val < 4 <;> by_cases hp4 : p.val < 4 <;> simp only [hJ4, hp4, ↓reduceIte, ↓reduceDIte] <;>
    congr 3 <;>
    first | omega | (congr 1 <;> apply Fin.ext <;> dsimp only <;> omega)

end

end ProverAsm.Bus.X64.VFold
