module

public import Elf.X64.Sym.Walk

/-!
# Refuting a walk's leaf from facts on its values

A leaf of a symbolic walk carries the branch conditions taken on its way (`Leaf.conds`). Decision 14 (c) asks that
every internal panic be proved dead: the leaf into a panic is not reached, because its conditions contradict facts
the composition knows at the cut the walk starts from (a length, a count, a bound of the model).

`Facts`: bounds `lo ≤ x ≤ hi` (`iv`), orders `x < y` (`lt`) and `x ≤ y` (`le`) on symbolic values, as numbers.
`Facts.refine` adds what a condition known to hold says of a value (`x < n`, `n < x`, `x = n` and their
conjunctions), `Facts.ev` evaluates a condition from the facts when they decide it (`ev_sound`), and
`Facts.refutes F cs` refines `F` with the conditions `cs` in turn, then finds one that fails (`not_condsOk`). The
kernel checks `refutes` on a walk's literal leaves in the walk's module; the composition proves `Facts.Ok` at the
cut.
-/

namespace NativeRustcX64.Sym

@[expose] public section

/-- Facts on symbolic values, as numbers: `lo ≤ x ≤ hi` for `(x, lo, hi) ∈ iv`, `x < y` for `(x, y) ∈ lt`,
`x ≤ y` for `(x, y) ∈ le`. -/
structure Facts where
  iv : List (Sym × Nat × Nat) := []
  lt : List (Sym × Sym) := []
  le : List (Sym × Sym) := []
  /-- `(r, off, stride, cnt, n, lo, hi)`: for `i < cnt`, `lo ≤ load r (off + stride i) n ≤ hi` (an array's
  field, as every placement's tag). -/
  arr : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat) := []

variable [Kraken.Labels]

/-- The facts hold in `env`. -/
def Facts.Ok (F : Facts) (env : Env) : Prop :=
  (∀ q ∈ F.iv, q.2.1 ≤ (q.1.eval env).toNat ∧ (q.1.eval env).toNat ≤ q.2.2) ∧
    (∀ q ∈ F.lt, (q.1.eval env).toNat < (q.2.eval env).toNat) ∧
    (∀ q ∈ F.le, (q.1.eval env).toNat ≤ (q.2.eval env).toNat) ∧
    ∀ q ∈ F.arr, ∀ i < q.2.2.2.1, q.2.2.2.2.2.1 ≤ ((Sym.load q.1 (q.2.1 + q.2.2.1 * i) q.2.2.2.2.1).eval env).toNat ∧
      ((Sym.load q.1 (q.2.1 + q.2.2.1 * i) q.2.2.2.2.1).eval env).toNat ≤ q.2.2.2.2.2.2

/-- `x &&& x` is `x` (`testq %r, %r`). -/
def Facts.nrm : Sym → Sym
  | .bin .and .W64 a b => if a = b then a else .bin .and .W64 a b
  | x => x

/-- Two bounds' intersection. -/
def Facts.meet : Option (Nat × Nat) → Nat × Nat → Option (Nat × Nat)
  | none, q => some q
  | some (l, u), q => some (max l q.1, min u q.2)

/-- The bounds of `iv` on `x`, intersected. -/
def Facts.ivLook (F : Facts) (x : Sym) : Option (Nat × Nat) :=
  F.iv.foldl (fun acc q ↦ if q.1 = x then Facts.meet acc q.2 else acc) none

/-- A literal's bounds, else `ivLook`'s. -/
def Facts.ivLeaf (F : Facts) : Sym → Option (Nat × Nat)
  | .lit n => if n < 2 ^ 64 then some (n, n) else none
  | x => F.ivLook x

/-- The bounds of a sum, from the summands': when no pair wraps or every pair does. -/
def addB : Option (Nat × Nat) → Option (Nat × Nat) → Option (Nat × Nat)
  | some (la, ua), some (lb, ub) =>
    if ua + ub < 2 ^ 64 then some (la + lb, ua + ub)
    else if 2 ^ 64 ≤ la + lb ∧ ua + ub < 2 ^ 65 then some (la + lb - 2 ^ 64, ua + ub - 2 ^ 64) else none
  | _, _ => none

/-- The bounds of a difference: when no pair borrows. -/
def subB : Option (Nat × Nat) → Option (Nat × Nat) → Option (Nat × Nat)
  | some (la, ua), some (lb, ub) => if ub ≤ la then some (la - ub, ua - lb) else none
  | _, _ => none

/-- The bounds of a value: a 64-bit sum or difference from its operands' (`ivLeaf`), else `ivLeaf`. -/
def Facts.ivArith (F : Facts) : Sym → Option (Nat × Nat)
  | .bin .add .W64 a b => addB (F.ivLeaf a) (F.ivLeaf b)
  | .bin .sub .W64 a b => subB (F.ivLeaf a) (F.ivLeaf b)
  | x => F.ivLeaf x

/-- `x` as `k · b`: `a + a · 2` is `3 a`, `a · m` is `m a`. -/
def scaled1 : Sym → Sym × Nat
  | .bin .add .W64 a (.bin .mul .W64 a' (.lit 2)) => if a = a' then (a, 3) else (.bin .add .W64 a (.bin .mul .W64 a' (.lit 2)), 1)
  | x => (x, 1)

/-- `x` as `k · b`, one product by a literal on top of `scaled1`. -/
def scaled : Sym → Sym × Nat
  | .bin .mul .W64 a (.lit m) => if m < 2 ^ 64 then ((scaled1 a).1, (scaled1 a).2 * m) else (.bin .mul .W64 a (.lit m), 1)
  | x => scaled1 x

/-- An array fact's bounds on `loadx r off idx n`, `idx` a multiple `stride · b` of an index `b < cnt`. -/
def Facts.ivArr (F : Facts) (r off : Nat) (idx : Sym) (n : Nat) : Option (Nat × Nat) :=
  (F.arr.find? fun q ↦ q.1 = r && q.2.1 = off && q.2.2.1 = (scaled idx).2 && q.2.2.2.2.1 = n).bind fun q ↦
    match F.ivArith (scaled idx).1 with
    | some (_, u) => if u < q.2.2.2.1 ∧ q.2.2.1 * u < 2 ^ 64 then some (q.2.2.2.2.2.1, q.2.2.2.2.2.2) else none
    | none => none

/-- The bounds the facts give `x`: an indexed load's from an array fact, else `ivArith`'s. -/
def Facts.ivOf (F : Facts) : Sym → Option (Nat × Nat)
  | .loadx r off idx n => F.ivArr r off idx n
  | x => F.ivArith x

/-- `x < y` decided from the facts. -/
def Facts.ult (F : Facts) (x y : Sym) : Option Bool :=
  if F.lt.contains (x, y) then some true
  else if F.lt.contains (y, x) || F.le.contains (y, x) then some false
  else match F.ivOf x, F.ivOf y with
    | some (lx, ux), some (ly, uy) => if ux < ly then some true else if uy ≤ lx then some false else none
    | _, _ => none

/-- `x = y` decided from the facts. -/
def Facts.eq (F : Facts) (x y : Sym) : Option Bool :=
  if F.lt.contains (x, y) || F.lt.contains (y, x) then some false
  else match F.ivOf x, F.ivOf y with
    | some (lx, ux), some (ly, uy) => if ux < ly || uy < lx then some false
        else if lx = ux && ly = uy && lx = ly then some true else none
    | _, _ => none

/-- `testb $1, a` then `je`: the byte `a` is `1`, so the test is not zero. -/
def Facts.tag (F : Facts) (x y : Sym) : Option Bool :=
  match x, y with
  | .bin .and .W8 a (.lit 1), .lit 0 => if F.ivOf a = some (1, 1) then some false else none
  | _, _ => none

/-- Conjunction of decided values. -/
def andO : Option Bool → Option Bool → Option Bool
  | some false, _ => some false
  | _, some false => some false
  | some true, some true => some true
  | _, _ => none

/-- Disjunction of decided values. -/
def orO : Option Bool → Option Bool → Option Bool
  | some true, _ => some true
  | _, some true => some true
  | some false, some false => some false
  | _, _ => none

/-- A condition's value, when the facts decide it. -/
def Facts.ev (F : Facts) : SBool → Option Bool
  | .lit b => some b
  | .not c => (F.ev c).map (!·)
  | .and a b => andO (F.ev a) (F.ev b)
  | .or a b => orO (F.ev a) (F.ev b)
  | .cmp op w x y =>
    if op = .ult ∧ w = .W64 then F.ult (nrm x) (nrm y)
    else if op = .eq ∧ w = .W64 then F.eq (nrm x) (nrm y)
    else if op = .eq ∧ w = .W8 then F.tag x y else none
  | _ => none

/-- A bound added. -/
def Facts.addIv (F : Facts) (x : Sym) (l u : Nat) : Facts := { F with iv := (x, l, u) :: F.iv }

/-- What `x < y` having the value `b` says, `y` or `x` a literal. -/
def Facts.refUlt (F : Facts) (x y : Sym) (b : Bool) : Facts :=
  match y with
  | .lit n => if n < 2 ^ 64 then (if b then F.addIv (nrm x) 0 (n - 1) else F.addIv (nrm x) n (2 ^ 64 - 1)) else F
  | _ => match x with
    | .lit n => if n < 2 ^ 64 then (if b then F.addIv (nrm y) (n + 1) (2 ^ 64 - 1) else F.addIv (nrm y) 0 n)
      else F
    | _ => F

/-- What `x = n` holding says. -/
def Facts.refEq (F : Facts) (x y : Sym) : Facts :=
  match y with
  | .lit n => if n < 2 ^ 64 then F.addIv (nrm x) n n else F
  | _ => F

/-- The facts with what the condition `c` having the value `b` says. -/
def Facts.refine (F : Facts) : SBool → Bool → Facts
  | .cmp op w x y, b =>
    if op = .ult ∧ w = .W64 then F.refUlt x y b
    else if op = .eq ∧ w = .W64 ∧ b = true then F.refEq x y else F
  | .not c, b => F.refine c (!b)
  | .and a c, b => if b then (F.refine a true).refine c true else F
  | .or a c, b => if b then F else (F.refine a false).refine c false
  | _, _ => F

/-- The facts refined by the conditions `cs` in turn. -/
def Facts.refineAll (F : Facts) (cs : List (SBool × Bool)) : Facts :=
  cs.foldl (fun G c ↦ G.refine c.1 c.2) F

/-- `x > y` (`ja` taken after `cmp y, x`: `¬(x < y) ∧ x ≠ y`) fails when `x ≤ y` is a fact. -/
def Facts.gtFails (F : Facts) : SBool × Bool → Bool
  | (.and (.not (.cmp .ult .W64 x y)) (.not (.cmp .eq .W64 x' y')), true) =>
    x == x' && y == y' && F.le.contains (nrm x, nrm y)
  | _ => false

/-- The bounds on some value are empty: the facts cannot hold. -/
def Facts.incons (F : Facts) : Bool :=
  F.iv.any fun q ↦ match F.ivLook q.1 with
    | some (l, u) => u < l
    | none => false

/-- Under the facts refined by the conditions `cs`, their bounds are empty or one of them fails. -/
def Facts.refutes (F : Facts) (cs : List (SBool × Bool)) : Bool :=
  (F.refineAll cs).incons ||
    cs.any fun c ↦ (F.refineAll cs).ev c.1 == some !c.2 || (F.refineAll cs).gtFails c

/-- No leaf of `lv` at one of the stops `P` survives the facts. -/
def Facts.deadIn (F : Facts) (P : List Nat) (lv : List Leaf) : Bool :=
  lv.all fun lf ↦ match lf.stop with
    | .at i => !P.contains i || F.refutes lf.conds
    | _ => true

section
variable {F : Facts} {env : Env}

theorem Facts.nrm_eval (x : Sym) : (Facts.nrm x).eval env = x.eval env := by
  unfold Facts.nrm
  split
  · rename_i a b
    split
    · subst_vars
      simp [Sym.eval, BinOp.apply, ext, low, Width.bits]
    · rfl
  · rfl

omit [Kraken.Labels] in
theorem Facts.meet_sound {v : Nat} {acc : Option (Nat × Nat)} {q : Nat × Nat}
    (hacc : ∀ a b, acc = some (a, b) → a ≤ v ∧ v ≤ b) (hq : q.1 ≤ v ∧ v ≤ q.2) :
    ∀ a b, Facts.meet acc q = some (a, b) → a ≤ v ∧ v ≤ b := by
  intro a b he
  cases acc with
  | none => cases he; exact hq
  | some p =>
    obtain ⟨l, u⟩ := p
    cases he
    obtain ⟨h1, h2⟩ := hacc l u rfl
    exact ⟨Nat.max_le.mpr ⟨h1, hq.1⟩, Nat.le_min.mpr ⟨h2, hq.2⟩⟩

theorem Facts.ivLook_sound (h : F.Ok env) {x : Sym} {lo hi : Nat} (hx : F.ivLook x = some (lo, hi)) :
    lo ≤ (x.eval env).toNat ∧ (x.eval env).toNat ≤ hi := by
  unfold Facts.ivLook at hx
  suffices H : ∀ (l : List (Sym × Nat × Nat)), (∀ q ∈ l, q ∈ F.iv) → ∀ acc : Option (Nat × Nat),
      (∀ a b, acc = some (a, b) → a ≤ (x.eval env).toNat ∧ (x.eval env).toNat ≤ b) →
      ∀ a b, l.foldl (fun acc q ↦ if q.1 = x then Facts.meet acc q.2 else acc) acc = some (a, b) →
        a ≤ (x.eval env).toNat ∧ (x.eval env).toNat ≤ b from
    H F.iv (fun _ h ↦ h) none (fun _ _ h ↦ by cases h) lo hi hx
  intro l
  induction l with
  | nil => intro _ acc hacc a b he; exact hacc a b he
  | cons q l ih =>
    intro hl acc hacc a b he
    refine ih (fun q' hq' ↦ hl q' (List.mem_cons_of_mem _ hq')) _ ?_ a b he
    intro a' b' he'
    by_cases e : q.1 = x
    · simp only [e, ↓reduceIte] at he'
      have := h.1 q (hl q (List.mem_cons_self ..))
      rw [e] at this
      exact Facts.meet_sound hacc this a' b' he'
    · simp only [e, ↓reduceIte] at he'
      exact hacc a' b' he'

theorem add_lit_eval (a : Sym) (c : Nat) :
    (Sym.bin .add .W64 a (.lit c)).eval env = a.eval env + BitVec.ofNat 64 c := by
  simp [Sym.eval, BinOp.apply, ext, low, Width.bits]

theorem Facts.ivLeaf_sound (h : F.Ok env) {x : Sym} {lo hi : Nat} (hx : F.ivLeaf x = some (lo, hi)) :
    lo ≤ (x.eval env).toNat ∧ (x.eval env).toNat ≤ hi := by
  unfold Facts.ivLeaf at hx
  split at hx
  · rename_i n
    by_cases hn : n < 2 ^ 64
    · simp only [hn, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hx
      obtain ⟨rfl, rfl⟩ := hx
      simp only [Sym.eval, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
      exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    · simp only [hn, ↓reduceIte, reduceCtorEq] at hx
  · exact Facts.ivLook_sound h hx

omit [Kraken.Labels] in
theorem addB_sound {x y : BitVec 64} {oa ob : Option (Nat × Nat)} {lo hi : Nat}
    (ha : ∀ l u, oa = some (l, u) → l ≤ x.toNat ∧ x.toNat ≤ u)
    (hb : ∀ l u, ob = some (l, u) → l ≤ y.toNat ∧ y.toNat ≤ u) (h : addB oa ob = some (lo, hi)) :
    lo ≤ (x + y).toNat ∧ (x + y).toNat ≤ hi := by
  unfold addB at h
  split at h
  · rename_i la ua lb ub
    obtain ⟨h1, h2⟩ := ha la ua rfl
    obtain ⟨h3, h4⟩ := hb lb ub rfl
    rw [BitVec.toNat_add]
    have hx := x.isLt
    have hy := y.isLt
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    · split at h
      · rename_i hc
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hc1, hc2⟩ := hc
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      · cases h
  · cases h

omit [Kraken.Labels] in
theorem subB_sound {x y : BitVec 64} {oa ob : Option (Nat × Nat)} {lo hi : Nat}
    (ha : ∀ l u, oa = some (l, u) → l ≤ x.toNat ∧ x.toNat ≤ u)
    (hb : ∀ l u, ob = some (l, u) → l ≤ y.toNat ∧ y.toNat ≤ u) (h : subB oa ob = some (lo, hi)) :
    lo ≤ (x - y).toNat ∧ (x - y).toNat ≤ hi := by
  unfold subB at h
  split at h
  · rename_i la ua lb ub
    obtain ⟨h1, h2⟩ := ha la ua rfl
    obtain ⟨h3, h4⟩ := hb lb ub rfl
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]
      omega
    · cases h
  · cases h

theorem Facts.ivArith_sound (h : F.Ok env) {x : Sym} {lo hi : Nat} (hx : F.ivArith x = some (lo, hi)) :
    lo ≤ (x.eval env).toNat ∧ (x.eval env).toNat ≤ hi := by
  unfold Facts.ivArith at hx
  split at hx
  · rename_i a b
    have e : (Sym.bin .add .W64 a b).eval env = a.eval env + b.eval env := by
      simp [Sym.eval, BinOp.apply, ext, low, Width.bits]
    rw [e]
    exact addB_sound (fun l u hl ↦ F.ivLeaf_sound h hl) (fun l u hl ↦ F.ivLeaf_sound h hl) hx
  · rename_i a b
    have e : (Sym.bin .sub .W64 a b).eval env = a.eval env - b.eval env := by
      simp [Sym.eval, BinOp.apply, ext, low, Width.bits]
    rw [e]
    exact subB_sound (fun l u hl ↦ F.ivLeaf_sound h hl) (fun l u hl ↦ F.ivLeaf_sound h hl) hx
  · exact F.ivLeaf_sound h hx

theorem mul_lit_eval (a : Sym) (m : Nat) :
    ((Sym.bin .mul .W64 a (.lit m)).eval env).toNat = ((a.eval env).toNat * (m % 2 ^ 64)) % 2 ^ 64 := by
  have e : (Sym.bin .mul .W64 a (.lit m)).eval env = a.eval env * BitVec.ofNat 64 m := by
    simp [Sym.eval, BinOp.apply, ext, low, Width.bits]
  rw [e, BitVec.toNat_mul, BitVec.toNat_ofNat]

theorem scaled1_sound (x : Sym) :
    (x.eval env).toNat = ((scaled1 x).2 * ((scaled1 x).1.eval env).toNat) % 2 ^ 64 := by
  unfold scaled1
  split
  · rename_i a a'
    split
    · rename_i e
      subst e
      show _ = (3 * (a.eval env).toNat) % 2 ^ 64
      have e2 : (Sym.bin .add .W64 a (.bin .mul .W64 a (.lit 2))).eval env =
          a.eval env + (Sym.bin .mul .W64 a (.lit 2)).eval env := by
        simp [Sym.eval, BinOp.apply, ext, low, Width.bits]
      rw [e2, BitVec.toNat_add, mul_lit_eval, Nat.add_mod_mod]
      congr 1
      have : (2 : Nat) % 2 ^ 64 = 2 := rfl
      rw [this]
      omega
    · simp only [Nat.one_mul]
      exact (Nat.mod_eq_of_lt (BitVec.isLt _)).symm
  · simp only [Nat.one_mul]
    exact (Nat.mod_eq_of_lt (BitVec.isLt _)).symm

theorem scaled_sound (x : Sym) :
    (x.eval env).toNat = ((scaled x).2 * ((scaled x).1.eval env).toNat) % 2 ^ 64 := by
  unfold scaled
  split
  · rename_i a m
    split
    · rename_i hm
      show _ = ((scaled1 a).2 * m * ((scaled1 a).1.eval env).toNat) % 2 ^ 64
      rw [mul_lit_eval, Nat.mod_eq_of_lt hm, scaled1_sound (env := env) a, Nat.mod_mul_mod]
      congr 1
      rw [Nat.mul_assoc, Nat.mul_comm _ m, ← Nat.mul_assoc]
    · simp only [Nat.one_mul]
      exact (Nat.mod_eq_of_lt (BitVec.isLt _)).symm
  · exact scaled1_sound x

theorem Facts.ivOf_sound (h : F.Ok env) {x : Sym} {lo hi : Nat} (hx : F.ivOf x = some (lo, hi)) :
    lo ≤ (x.eval env).toNat ∧ (x.eval env).toNat ≤ hi := by
  unfold Facts.ivOf at hx
  split at hx
  · rename_i r off idx n
    unfold Facts.ivArr at hx
    obtain ⟨q, hq, hx⟩ := Option.bind_eq_some_iff.mp hx
    have hmem := List.mem_of_find?_eq_some hq
    have hp := List.find?_some hq
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    obtain ⟨⟨⟨hr, ho⟩, hs⟩, hn⟩ := hp
    split at hx
    · rename_i l u hb
      split at hx
      · rename_i hc
        simp only [Option.some.injEq, Prod.mk.injEq] at hx
        obtain ⟨rfl, rfl⟩ := hx
        obtain ⟨-, hbu⟩ := F.ivArith_sound h hb
        have hidx := scaled_sound (env := env) idx
        rw [← hs, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hbu) hc.2)] at hidx
        have := h.2.2.2 q hmem ((scaled idx).1.eval env).toNat (Nat.lt_of_le_of_lt hbu hc.1)
        have e : (Sym.loadx r off idx n).eval env =
            (Sym.load q.1 (q.2.1 + q.2.2.1 * ((scaled idx).1.eval env).toNat) q.2.2.2.2.1).eval env := by
          show env.load r (off + (idx.eval env).toNat) n = env.load _ _ _
          rw [hidx, hr, ho, hn]
        rw [e]
        exact this
      · cases hx
    · cases hx
  · exact F.ivArith_sound h hx

theorem Facts.lt_sound (h : F.Ok env) {x y : Sym} (hl : F.lt.contains (x, y) = true) :
    (x.eval env).toNat < (y.eval env).toNat :=
  h.2.1 (x, y) (List.contains_iff_mem.mp hl)

theorem Facts.le_sound (h : F.Ok env) {x y : Sym} (hl : F.le.contains (x, y) = true) :
    (x.eval env).toNat ≤ (y.eval env).toNat :=
  h.2.2.1 (x, y) (List.contains_iff_mem.mp hl)

theorem Facts.ult_sound (h : F.Ok env) {x y : Sym} {b : Bool} (he : F.ult x y = some b) :
    decide ((x.eval env).toNat < (y.eval env).toNat) = b := by
  unfold Facts.ult at he
  split at he
  · rename_i h1
    cases he
    exact decide_eq_true (F.lt_sound h h1)
  split at he
  · rename_i h2
    cases he
    rcases Bool.or_eq_true_iff.mp h2 with h2 | h2
    · have := F.lt_sound h h2
      exact decide_eq_false (by omega)
    · have := F.le_sound h h2
      exact decide_eq_false (by omega)
  split at he
  · rename_i lx ux ly uy hX hY
    obtain ⟨hx1, hx2⟩ := F.ivOf_sound h hX
    obtain ⟨hy1, hy2⟩ := F.ivOf_sound h hY
    split at he
    · cases he
      exact decide_eq_true (by omega)
    split at he
    · cases he
      exact decide_eq_false (by omega)
    cases he
  · cases he

theorem Facts.eq_sound (h : F.Ok env) {x y : Sym} {b : Bool} (he : F.eq x y = some b) :
    decide ((x.eval env).toNat = (y.eval env).toNat) = b := by
  unfold Facts.eq at he
  split at he
  · rename_i h1
    cases he
    rcases Bool.or_eq_true_iff.mp h1 with hl | hl
    · have := F.lt_sound h hl
      exact decide_eq_false (by omega)
    · have := F.lt_sound h hl
      exact decide_eq_false (by omega)
  split at he
  · rename_i lx ux ly uy hX hY
    obtain ⟨hx1, hx2⟩ := F.ivOf_sound h hX
    obtain ⟨hy1, hy2⟩ := F.ivOf_sound h hY
    split at he
    · rename_i c1
      cases he
      rcases Bool.or_eq_true_iff.mp c1 with c | c
      · have := of_decide_eq_true c
        exact decide_eq_false (by omega)
      · have := of_decide_eq_true c
        exact decide_eq_false (by omega)
    split at he
    · rename_i c2
      cases he
      simp only [Bool.and_eq_true, decide_eq_true_eq] at c2
      exact decide_eq_true (by omega)
    cases he
  · cases he

theorem Facts.tag_sound (h : F.Ok env) {x y : Sym} {b : Bool} (he : F.tag x y = some b) :
    CmpOp.apply .eq .W8 (x.eval env) (y.eval env) = b := by
  unfold Facts.tag at he
  split at he
  · rename_i a
    by_cases ha : F.ivOf a = some (1, 1)
    · simp only [ha, ↓reduceIte, Option.some.injEq] at he
      subst he
      obtain ⟨h1, h2⟩ := F.ivOf_sound h ha
      have hv : a.eval env = 1#64 := BitVec.eq_of_toNat_eq (by
        rw [show (1#64).toNat = 1 from rfl]
        omega)
      show CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (a.eval env) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) = false
      rw [hv]
      decide
    · simp only [ha, ↓reduceIte, reduceCtorEq] at he
  · cases he

omit [Kraken.Labels] in
theorem andO_sound {x y b : Bool} {oa ob : Option Bool} (ha : ∀ v, oa = some v → x = v)
    (hb : ∀ v, ob = some v → y = v) (h : andO oa ob = some b) : (x && y) = b := by
  revert ha hb h
  rcases oa with _ | ⟨_ | _⟩ <;> rcases ob with _ | ⟨_ | _⟩ <;> cases x <;> cases y <;> cases b <;> decide

omit [Kraken.Labels] in
theorem orO_sound {x y b : Bool} {oa ob : Option Bool} (ha : ∀ v, oa = some v → x = v)
    (hb : ∀ v, ob = some v → y = v) (h : orO oa ob = some b) : (x || y) = b := by
  revert ha hb h
  rcases oa with _ | ⟨_ | _⟩ <;> rcases ob with _ | ⟨_ | _⟩ <;> cases x <;> cases y <;> cases b <;> decide

omit [Kraken.Labels] in
theorem cmp_ult_eval (x y : BitVec 64) :
    CmpOp.apply .ult .W64 x y = decide (x.toNat < y.toNat) := by
  show BitVec.ult (low .W64 x) (low .W64 y) = _
  simp only [low, Width.bits, BitVec.setWidth_eq]
  rfl

omit [Kraken.Labels] in
theorem cmp_eq_eval (x y : BitVec 64) :
    CmpOp.apply .eq .W64 x y = decide (x.toNat = y.toNat) := by
  show (low .W64 x == low .W64 y) = _
  simp only [low, Width.bits, BitVec.setWidth_eq]
  by_cases e : x = y
  · subst e
    simp
  · have : x.toNat ≠ y.toNat := fun h' ↦ e (BitVec.eq_of_toNat_eq h')
    simp [e, this]

theorem Facts.ev_sound (h : F.Ok env) : ∀ (c : SBool) {b : Bool}, F.ev c = some b → c.eval env = b
  | .lit b', b, he => by cases he; rfl
  | .not c, b, he => by
    unfold Facts.ev at he
    obtain ⟨b', hb', rfl⟩ := Option.map_eq_some_iff.mp he
    show (!c.eval env) = !b'
    rw [Facts.ev_sound h c hb']
  | .and a c, b, he => by
    unfold Facts.ev at he
    exact andO_sound (fun v hv ↦ Facts.ev_sound h a hv) (fun v hv ↦ Facts.ev_sound h c hv) he
  | .or a c, b, he => by
    unfold Facts.ev at he
    exact orO_sound (fun v hv ↦ Facts.ev_sound h a hv) (fun v hv ↦ Facts.ev_sound h c hv) he
  | .cmp op w x y, b, he => by
    unfold Facts.ev at he
    show op.apply w (x.eval env) (y.eval env) = b
    by_cases hw : op = .ult ∧ w = .W64
    · obtain ⟨rfl, rfl⟩ := hw
      simp only [and_self, ↓reduceIte] at he
      have := F.ult_sound h he
      rw [Facts.nrm_eval, Facts.nrm_eval] at this
      rw [cmp_ult_eval, this]
    simp only [hw, ↓reduceIte] at he
    by_cases hw' : op = .eq ∧ w = .W64
    · obtain ⟨rfl, rfl⟩ := hw'
      simp only [and_self, ↓reduceIte] at he
      have := F.eq_sound h he
      rw [Facts.nrm_eval, Facts.nrm_eval] at this
      rw [cmp_eq_eval, this]
    simp only [hw', ↓reduceIte] at he
    by_cases hw'' : op = .eq ∧ w = .W8
    · obtain ⟨rfl, rfl⟩ := hw''
      simp only [and_self, ↓reduceIte] at he
      exact F.tag_sound h he
    simp only [hw'', ↓reduceIte, reduceCtorEq] at he
  | .beq _ _, _, he => by simp [Facts.ev] at he
  | .ite _ _ _, _, he => by simp [Facts.ev] at he
  | .msb _ _, _, he => by simp [Facts.ev] at he
  | .flagCF, _, he => by simp [Facts.ev] at he
  | .flagZF, _, he => by simp [Facts.ev] at he
  | .flagSF, _, he => by simp [Facts.ev] at he
  | .flagOF, _, he => by simp [Facts.ev] at he

theorem Facts.addIv_ok (h : F.Ok env) {x : Sym} {l u : Nat}
    (hx : l ≤ (x.eval env).toNat ∧ (x.eval env).toNat ≤ u) : (F.addIv x l u).Ok env :=
  ⟨fun q hq ↦ (List.mem_cons.mp hq).elim (fun e ↦ e ▸ hx) (h.1 q), h.2⟩

theorem Facts.refUlt_ok (h : F.Ok env) {x y : Sym} {b : Bool}
    (hc : decide ((x.eval env).toNat < (y.eval env).toNat) = b) : (F.refUlt x y b).Ok env := by
  have hxl := (x.eval env).isLt
  have hyl := (y.eval env).isLt
  unfold Facts.refUlt
  split
  · rename_i n
    by_cases hn : n < 2 ^ 64
    · simp only [hn, ↓reduceIte]
      have hy : (Sym.eval env (.lit n)).toNat = n := by
        simp only [Sym.eval, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
      rw [hy] at hc
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        refine Facts.addIv_ok h ?_
        rw [Facts.nrm_eval]
        have := of_decide_eq_false hc
        exact ⟨by omega, Nat.le_sub_one_of_lt hxl⟩
      · simp only [↓reduceIte]
        refine Facts.addIv_ok h ?_
        rw [Facts.nrm_eval]
        have := of_decide_eq_true hc
        exact ⟨Nat.zero_le _, by omega⟩
    · simp only [hn, ↓reduceIte]
      exact h
  · split
    · rename_i n
      by_cases hn : n < 2 ^ 64
      · simp only [hn, ↓reduceIte]
        have hx : (Sym.eval env (.lit n)).toNat = n := by
          simp only [Sym.eval, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
        rw [hx] at hc
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte]
          refine Facts.addIv_ok h ?_
          rw [Facts.nrm_eval]
          have := of_decide_eq_false hc
          exact ⟨Nat.zero_le _, by omega⟩
        · simp only [↓reduceIte]
          refine Facts.addIv_ok h ?_
          rw [Facts.nrm_eval]
          have := of_decide_eq_true hc
          exact ⟨by omega, Nat.le_sub_one_of_lt hyl⟩
      · simp only [hn, ↓reduceIte]
        exact h
    · exact h

theorem Facts.refEq_ok (h : F.Ok env) {x y : Sym} (hc : (x.eval env).toNat = (y.eval env).toNat) :
    (F.refEq x y).Ok env := by
  unfold Facts.refEq
  split
  · rename_i n
    by_cases hn : n < 2 ^ 64
    · simp only [hn, ↓reduceIte]
      refine Facts.addIv_ok h ?_
      rw [Facts.nrm_eval, hc]
      simp only [Sym.eval, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
      exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    · simp only [hn, ↓reduceIte]
      exact h
  · exact h

theorem Facts.refine_ok : ∀ (F : Facts) (c : SBool) (b : Bool), F.Ok env → c.eval env = b → (F.refine c b).Ok env
  | F, .cmp op w x y, b, h, hc => by
    unfold Facts.refine
    by_cases hw : op = .ult ∧ w = .W64
    · obtain ⟨rfl, rfl⟩ := hw
      simp only [and_self, ↓reduceIte]
      have hc' : CmpOp.apply .ult .W64 (x.eval env) (y.eval env) = b := hc
      rw [cmp_ult_eval] at hc'
      exact Facts.refUlt_ok h hc'
    simp only [hw, ↓reduceIte]
    by_cases hw' : op = .eq ∧ w = .W64 ∧ b = true
    · obtain ⟨rfl, rfl, rfl⟩ := hw'
      simp only [and_self, ↓reduceIte]
      have hc' : CmpOp.apply .eq .W64 (x.eval env) (y.eval env) = true := hc
      rw [cmp_eq_eval] at hc'
      exact Facts.refEq_ok h (of_decide_eq_true hc')
    simp only [hw', ↓reduceIte]
    exact h
  | F, .not c, b, h, hc => by
    unfold Facts.refine
    refine Facts.refine_ok F c (!b) h ?_
    have hc' : (!c.eval env) = b := hc
    rw [← hc', Bool.not_not]
  | F, .and a c, b, h, hc => by
    unfold Facts.refine
    cases b
    · exact h
    · have hc' : (a.eval env && c.eval env) = true := hc
      obtain ⟨ha, hc2⟩ := Bool.and_eq_true_iff.mp hc'
      exact Facts.refine_ok _ c _ (Facts.refine_ok F a _ h ha) hc2
  | F, .or a c, b, h, hc => by
    unfold Facts.refine
    cases b
    · have hc' : (a.eval env || c.eval env) = false := hc
      obtain ⟨ha, hc2⟩ := Bool.or_eq_false_iff.mp hc'
      exact Facts.refine_ok _ c _ (Facts.refine_ok F a _ h ha) hc2
    · exact h
  | F, .lit _, _, h, _ => h
  | F, .beq _ _, _, h, _ => h
  | F, .ite _ _ _, _, h, _ => h
  | F, .msb _ _, _, h, _ => h
  | F, .flagCF, _, h, _ => h
  | F, .flagZF, _, h, _ => h
  | F, .flagSF, _, h, _ => h
  | F, .flagOF, _, h, _ => h

theorem Facts.refineAll_ok : ∀ (F : Facts) (cs : List (SBool × Bool)), F.Ok env → CondsOk env cs →
    (F.refineAll cs).Ok env
  | _, [], h, _ => h
  | F, c :: cs, h, hc => Facts.refineAll_ok (F.refine c.1 c.2) cs (Facts.refine_ok F c.1 c.2 h hc.1) hc.2

theorem Facts.gtFails_sound (h : F.Ok env) {c : SBool × Bool} (hg : F.gtFails c = true) : c.1.eval env ≠ c.2 := by
  unfold Facts.gtFails at hg
  split at hg
  · rename_i x y x' y'
    simp only [Bool.and_eq_true, beq_iff_eq] at hg
    obtain ⟨⟨rfl, rfl⟩, hl⟩ := hg
    have hle := F.le_sound h hl
    rw [Facts.nrm_eval, Facts.nrm_eval] at hle
    show (!(CmpOp.apply .ult .W64 (x.eval env) (y.eval env)) && !(CmpOp.apply .eq .W64 (x.eval env) (y.eval env)))
      ≠ true
    rw [cmp_ult_eval, cmp_eq_eval]
    by_cases e : (x.eval env).toNat = (y.eval env).toNat
    · simp [e]
    · have : (x.eval env).toNat < (y.eval env).toNat := by omega
      simp [this]
  · cases hg

theorem Facts.incons_false {G : Facts} (h : G.Ok env) (hi : G.incons = true) : False := by
  obtain ⟨q, -, hq⟩ := List.any_eq_true.mp hi
  split at hq
  · rename_i l u hl
    obtain ⟨h1, h2⟩ := G.ivLook_sound h hl
    have := of_decide_eq_true hq
    omega
  · cases hq

/-- **A refuted leaf is not reached**: under the facts, its conditions do not all hold. -/
theorem Facts.not_condsOk (h : F.Ok env) {cs : List (SBool × Bool)} (hr : F.refutes cs = true) :
    ¬CondsOk env cs := fun hc ↦ by
  have hF := Facts.refineAll_ok F cs h hc
  rcases Bool.or_eq_true_iff.mp hr with hi | hr
  · exact Facts.incons_false hF hi
  obtain ⟨c, hc', hev⟩ := List.any_eq_true.mp hr
  have h2 := mem_of_allOf hc hc'
  rcases Bool.or_eq_true_iff.mp hev with hev | hev
  · have := Facts.ev_sound hF c.1 (eq_of_beq hev)
    rw [this] at h2
    cases hb : c.2 <;> simp [hb] at h2
  · exact Facts.gtFails_sound hF hev h2

/-- **No leaf at a stop of `P` is reached** from a walk whose leaves `deadIn` checks, under the facts. -/
theorem Facts.dead {P : List Nat} {lv : List Leaf} (hd : F.deadIn P lv = true) (h : F.Ok env) {lf : Leaf}
    (hlf : lf ∈ lv) {i : Nat} (hst : lf.stop = .at i) (hi : i ∈ P) : ¬CondsOk env lf.conds := by
  have := List.all_eq_true.mp hd lf hlf
  rw [hst] at this
  simp only [Bool.or_eq_true, Bool.not_eq_true'] at this
  rcases this with h' | h'
  · exact absurd hi (by simpa using h')
  · exact Facts.not_condsOk h h'

end

end

end NativeRustcX64.Sym
