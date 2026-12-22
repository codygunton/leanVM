module

public import Elf.X64.Sym.LinSound
public import ProverAsm.Field.Clmul

/-!
# Symbolic values up to `xor`'s laws and the carry-less product's (x86-64)

rustc inlines `F192`'s product (`x86_64::mul_unreduced`, `x86_64::reduce`) at every site, and at
each it orders the `xor`s, the operands of a commutative product and the lane moves its own way:
the symbolic values of two sites of one product differ as terms. `canon` brings a 64-bit value to
one form: its `xor` summands (`nf`), each a monomial, with

- the carry-less products (`clmul`, `clmulhi`) distributed over the `xor`s of their operands, the
  operands of each product ordered (`clmul_comm`);
- shifts by a literal below `64` distributed over the `xor`s, two shifts the same way composed;
  `x + x` a shift by one, `x * 2^j` by `j`;
- `trunc₃₂ x | (x >>> 32) << 32` read as `x`;
- every other operation kept, its operands brought to the form;

the summands that occur twice cancelled, the rest ordered by a
structural key (`key`). `eval_canon`: the form has the value's value. So `canon a = canon b`
(`xeq`) proves `a` and `b` equal in every environment (`eval_eq_of_xeq`).
-/

namespace ProverX64V3Clmul.XorCanon

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-! ## The order -/

/-- A mix of two keys. -/
def mix (a b : Nat) : Nat := (a * 1000003 + b + 1) % 2305843009213693951

/-- Tags of the operations. -/
def binTag : BinOp → Nat
  | .add => 0 | .sub => 1 | .and => 2 | .or => 3 | .xor => 4 | .mul => 5 | .mulhi => 6 | .bts => 7
  | .shl => 8 | .shr => 9 | .sar => 10 | .rol => 11 | .ror => 12 | .merge => 13 | .clmul => 14
  | .clmulhi => 15 | .pdep => 16 | .pext => 17 | .bzhi => 18

def unTag : UnOp → Nat
  | .trunc => 0 | .not => 1 | .neg => 2 | .bswap => 3 | .zext w => 4 + w.bits | .sext w => 200 + w.bits
  | .bytes t n => 400 + 16 * t + n | .popcnt => 5 | .clz => 6 | .ctz => 7 | .bsr => 8

def cmpTag : CmpOp → Nat
  | .eq => 0 | .ult => 1 | .addC => 2 | .addV => 3 | .subV => 4 | .incV => 5 | .decV => 6
  | .negV => 7 | .mulC => 8 | .bit => 9 | .adcC c => if c then 10 else 11
  | .adcV c => if c then 12 else 13 | .sbbC c => if c then 14 else 15 | .sbbV c => if c then 16 else 17

mutual
/-- A structural key of a value: equal values have equal keys. -/
def key : Sym → Nat
  | .lit n => mix 1 (n)
  | .reg r => mix 2 (r.idx)
  | .var i => mix 3 (i)
  | .ptr r o => mix (mix 4 (r)) o.toNat
  | .label l => mix 5 l.length
  | .load r o n => mix (mix (mix 6 (r)) (o)) (n)
  | .loadx r o i n => mix (mix (mix (mix 7 (r)) (o)) (key i)) (n)
  | .retAddr => 8
  | .vreg _ j => mix 9 j
  | .bin op w a b => mix (mix (mix (mix 10 (binTag op)) (w.bits))
      (key a)) (key b)
  | .un op w a => mix (mix (mix 11 (unTag op)) (w.bits)) (key a)
  | .tern _ w a b c => mix (mix (mix (mix 12 (w.bits)) (key a)) (key b)) (key c)
  | .ite c a b => mix (mix (mix 13 (keyB c)) (key a)) (key b)
/-- A structural key of a condition. -/
def keyB : SBool → Nat
  | .lit b => mix 20 (if b then 1 else 0)
  | .not b => mix 21 (keyB b)
  | .and b c => mix (mix 22 (keyB b)) (keyB c)
  | .or b c => mix (mix 23 (keyB b)) (keyB c)
  | .beq b c => mix (mix 24 (keyB b)) (keyB c)
  | .ite c a b => mix (mix (mix 25 (keyB c)) (keyB a)) (keyB b)
  | .cmp op w a b => mix (mix (mix (mix 26 (cmpTag op)) (w.bits))
      (key a)) (key b)
  | .msb w a => mix (mix 27 (w.bits)) (key a)
  | .flagCF => 28
  | .flagZF => 29
  | .flagSF => 30
  | .flagOF => 31
end

/-! ## Sums of monomials -/

/-- `x` in the list `l` once more: removed if it is there, else added. -/
def toggle (x : Sym) : List Sym → List Sym
  | [] => [x]
  | y :: l => if x = y then l else y :: toggle x l

/-- The summands, each that occurs twice cancelled. -/
def cancel (l : List Sym) : List Sym := l.foldl (fun acc s ↦ toggle s acc) []

/-- Insert by key. -/
def insertK (x : Sym) : List Sym → List Sym
  | [] => [x]
  | y :: l => if key x ≤ key y then x :: y :: l else y :: insertK x l

/-- The `xor` of a list of values, right to left. -/
def build : List Sym → Sym
  | [] => .lit 0
  | [x] => x
  | x :: l => .bin .xor .W64 x (build l)

/-- The summands as one value: their `xor`, in key order. -/
def rebuild (l : List Sym) : Sym := build ((cancel l).foldr insertK [])

/-- A product of two monomials, its operands in key order. -/
def prodM (op : BinOp) (x y : Sym) : Sym :=
  if key x ≤ key y then .bin op .W64 x y else .bin op .W64 y x

/-- A monomial shifted left by `k < 64`: two shifts composed, none past the word. -/
def shlM (k : Nat) : Sym → Option Sym
  | .bin .shl .W64 x (.lit j) =>
    if j < 64 then (if j + k < 64 then some (.bin .shl .W64 x (.lit (j + k))) else none)
    else some (.bin .shl .W64 (.bin .shl .W64 x (.lit j)) (.lit k))
  | x => some (.bin .shl .W64 x (.lit k))

/-- A monomial shifted right by `k < 64`. -/
def shrM (k : Nat) : Sym → Option Sym
  | .bin .shr .W64 x (.lit j) =>
    if j < 64 then (if j + k < 64 then some (.bin .shr .W64 x (.lit (j + k))) else none)
    else some (.bin .shr .W64 (.bin .shr .W64 x (.lit j)) (.lit k))
  | x => some (.bin .shr .W64 x (.lit k))

mutual
/-- **The summands of a value**, each a monomial in the form. -/
def nf : Sym → List Sym
  | .bin .xor .W64 a b => nf a ++ nf b
  | .bin .clmul .W64 a b =>
    let xs := cancel (nf a)
    let ys := cancel (nf b)
    xs.flatMap fun x ↦ ys.map fun y ↦ prodM .clmul x y
  | .bin .clmulhi .W64 a b =>
    let xs := cancel (nf a)
    let ys := cancel (nf b)
    xs.flatMap fun x ↦ ys.map fun y ↦ prodM .clmulhi x y
  | .bin .shl .W64 a (.lit k) =>
    if k < 64 then (cancel (nf a)).filterMap (shlM k) else [.bin .shl .W64 (rebuild (nf a)) (.lit k)]
  | .bin .shr .W64 a (.lit k) =>
    if k < 64 then (cancel (nf a)).filterMap (shrM k) else [.bin .shr .W64 (rebuild (nf a)) (.lit k)]
  | .bin .add .W64 a b =>
    let ca := rebuild (nf a)
    if ca = rebuild (nf b) then (cancel (nf a)).filterMap (shlM 1) else [.bin .add .W64 ca (rebuild (nf b))]
  | .bin .mul .W64 a (.lit n) =>
    if n = 2 ^ n.log2 ∧ n.log2 < 64 then (cancel (nf a)).filterMap (shlM n.log2)
    else [.bin .mul .W64 (rebuild (nf a)) (.lit n)]
  | .bin .or .W64 (.un .trunc .W32 a) (.bin .shl .W64 (.bin .shr .W64 b (.lit 32)) (.lit 32)) =>
    let ca := rebuild (nf a)
    if ca = rebuild (nf b) then nf a
    else [.bin .or .W64 (.un .trunc .W32 ca) (.bin .shl .W64 (.bin .shr .W64 (rebuild (nf b)) (.lit 32)) (.lit 32))]
  | .lit n => if n % 2 ^ 64 = 0 then [] else [.lit n]
  | .bin op w a b => [.bin op w (rebuild (nf a)) (rebuild (nf b))]
  | .un op w a => [.un op w (rebuild (nf a))]
  | .tern op w a b c => [.tern op w (rebuild (nf a)) (rebuild (nf b)) (rebuild (nf c))]
  | .ite c a b => [.ite (canonB c) (rebuild (nf a)) (rebuild (nf b))]
  | .loadx r o i n => [.loadx r o (rebuild (nf i)) n]
  | s => [s]
/-- A condition, its values in the form. -/
def canonB : SBool → SBool
  | .not b => .not (canonB b)
  | .and b c => .and (canonB b) (canonB c)
  | .or b c => .or (canonB b) (canonB c)
  | .beq b c => .beq (canonB b) (canonB c)
  | .ite c a b => .ite (canonB c) (canonB a) (canonB b)
  | .cmp op w a b => .cmp op w (rebuild (nf a)) (rebuild (nf b))
  | .msb w a => .msb w (rebuild (nf a))
  | b => b
end

/-- **The form of a value**: its summands' `xor`. -/
def canon (s : Sym) : Sym := rebuild (nf s)

/-- **Two values with one form.** -/
def xeq (a b : Sym) : Bool := canon a == canon b

end

/-! ## Soundness -/

public section

open NativeRustcX64.Sym.Lin (xor_apply or_apply shl_apply shr_apply)

variable [Kraken.Labels] (env : Env)

/-- The `xor` of a list's values. -/
@[expose] def xsum (l : List Sym) : BitVec 64 := l.foldr (fun s acc ↦ s.eval env ^^^ acc) 0

omit [Kraken.Labels] in
theorem bv_xor_left_comm (a b c : BitVec 64) : a ^^^ (b ^^^ c) = b ^^^ (a ^^^ c) := by
  rw [← BitVec.xor_assoc, BitVec.xor_comm a b, BitVec.xor_assoc]

theorem xsum_nil : xsum env [] = 0 := rfl
theorem xsum_cons (x : Sym) (l : List Sym) : xsum env (x :: l) = x.eval env ^^^ xsum env l := rfl

theorem xsum_append (l1 l2 : List Sym) : xsum env (l1 ++ l2) = xsum env l1 ^^^ xsum env l2 := by
  induction l1 with
  | nil => simp [xsum]
  | cons x l ih => rw [List.cons_append, xsum_cons, xsum_cons, ih, BitVec.xor_assoc]

theorem xsum_toggle (x : Sym) (l : List Sym) : xsum env (toggle x l) = x.eval env ^^^ xsum env l := by
  induction l with
  | nil => simp [toggle, xsum]
  | cons y l ih =>
    unfold toggle
    split
    · rename_i h; subst h
      rw [xsum_cons, ← BitVec.xor_assoc, BitVec.xor_self]
      simp
    · rw [xsum_cons, xsum_cons, ih, bv_xor_left_comm]

theorem xsum_cancel (l : List Sym) : xsum env (cancel l) = xsum env l := by
  have h : ∀ (l R : List Sym), xsum env (l.foldl (fun acc s ↦ toggle s acc) R) = xsum env R ^^^ xsum env l := by
    intro l
    induction l with
    | nil => intro R; simp [xsum]
    | cons x l ih =>
      intro R
      rw [List.foldl_cons, ih, xsum_toggle, xsum_cons, bv_xor_left_comm, BitVec.xor_assoc]
  rw [cancel, h, xsum_nil]
  simp

theorem xsum_insertK (x : Sym) (l : List Sym) : xsum env (insertK x l) = x.eval env ^^^ xsum env l := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    unfold insertK
    split
    · rfl
    · rw [xsum_cons, ih, xsum_cons, bv_xor_left_comm]

theorem xsum_sort (l : List Sym) : xsum env (l.foldr insertK []) = xsum env l := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.foldr_cons, xsum_insertK, ih, xsum_cons]

theorem eval_build (l : List Sym) : (build l).eval env = xsum env l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases l with
    | nil => simp [build, xsum]
    | cons y l =>
      show BinOp.apply .xor .W64 (x.eval env) (build (y :: l) |>.eval env) = _
      rw [xor_apply, ih]
      rfl

theorem eval_rebuild (l : List Sym) : (rebuild l).eval env = xsum env l := by
  rw [rebuild, eval_build, xsum_sort, xsum_cancel]

theorem xsum_single (x : Sym) : xsum env [x] = x.eval env := by simp [xsum]

/-! ### The operations on words -/

omit [Kraken.Labels] in
theorem shl_shl (x : BitVec 64) (j k : Nat) : x <<< j <<< k = x <<< (j + k) := by
  rw [BitVec.shiftLeft_add]

omit [Kraken.Labels] in
theorem shl_ge (x : BitVec 64) {m : Nat} (h : 64 ≤ m) : x <<< m = 0 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  obtain ⟨c, rfl⟩ : ∃ c, m = 64 + c := ⟨m - 64, by omega⟩
  rw [Nat.pow_add, show x.toNat * (2 ^ 64 * 2 ^ c) = x.toNat * 2 ^ c * 2 ^ 64 by ring]
  simp

omit [Kraken.Labels] in
theorem shr_shr (x : BitVec 64) (j k : Nat) : x >>> j >>> k = x >>> (j + k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_add]

omit [Kraken.Labels] in
theorem shr_ge (x : BitVec 64) {m : Nat} (h : 64 ≤ m) : x >>> m = 0 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have := x.isLt
  have : 2 ^ 64 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) h
  exact Nat.div_eq_of_lt (by omega)

theorem eval_shl (x : Sym) {k : Nat} (hk : k < 64) :
    (Sym.bin .shl .W64 x (.lit k)).eval env = x.eval env <<< k := shl_apply _ hk

theorem eval_shr (x : Sym) {k : Nat} (hk : k < 64) :
    (Sym.bin .shr .W64 x (.lit k)).eval env = x.eval env >>> k := shr_apply _ hk

theorem shlM_spec {k : Nat} (hk : k < 64) (x : Sym) :
    ((shlM k x).map (·.eval env)).getD 0 = x.eval env <<< k := by
  unfold shlM
  split
  · rename_i y j
    by_cases hj : j < 64
    · rw [eval_shl env y hj]
      by_cases hjk : j + k < 64
      · simp only [hj, hjk, ↓reduceIte, Option.map_some, Option.getD_some, eval_shl env y hjk, shl_shl]
      · simp only [hj, hjk, ↓reduceIte, ↓reduceIte, Option.map_none, Option.getD_none, shl_shl,
          shl_ge _ (show 64 ≤ j + k by omega)]
    · simp only [hj, ↓reduceIte, Option.map_some, Option.getD_some, eval_shl env _ hk]
  · simp only [Option.map_some, Option.getD_some, eval_shl env _ hk]

theorem shrM_spec {k : Nat} (hk : k < 64) (x : Sym) :
    ((shrM k x).map (·.eval env)).getD 0 = x.eval env >>> k := by
  unfold shrM
  split
  · rename_i y j
    by_cases hj : j < 64
    · rw [eval_shr env y hj]
      by_cases hjk : j + k < 64
      · simp only [hj, hjk, ↓reduceIte, Option.map_some, Option.getD_some, eval_shr env y hjk, shr_shr]
      · simp only [hj, hjk, ↓reduceIte, ↓reduceIte, Option.map_none, Option.getD_none, shr_shr,
          shr_ge _ (show 64 ≤ j + k by omega)]
    · simp only [hj, ↓reduceIte, Option.map_some, Option.getD_some, eval_shr env _ hk]
  · simp only [Option.map_some, Option.getD_some, eval_shr env _ hk]

/-- A map of the summands that distributes over `xor`. -/
theorem xsum_filterMap {f : Sym → Option Sym} {g : BitVec 64 → BitVec 64}
    (hg : ∀ a b, g (a ^^^ b) = g a ^^^ g b) (h0 : g 0 = 0)
    (hf : ∀ x, ((f x).map (·.eval env)).getD 0 = g (x.eval env)) (l : List Sym) :
    xsum env (l.filterMap f) = g (xsum env l) := by
  induction l with
  | nil => exact h0.symm
  | cons x l ih =>
    rw [xsum_cons, hg, ← ih, ← hf x, List.filterMap_cons]
    cases f x with
    | none => simp
    | some y => simp [xsum_cons]

/-- A product of the summands, bilinear. -/
theorem xsum_prod {f : BitVec 64 → BitVec 64 → BitVec 64}
    (hl : ∀ a b c, f (a ^^^ b) c = f a c ^^^ f b c) (hr : ∀ a b c, f a (b ^^^ c) = f a b ^^^ f a c)
    (hl0 : ∀ c, f 0 c = 0) (hr0 : ∀ a, f a 0 = 0) {g : Sym → Sym → Sym}
    (hg : ∀ x y, (g x y).eval env = f (x.eval env) (y.eval env)) (xs ys : List Sym) :
    xsum env (xs.flatMap fun x ↦ ys.map fun y ↦ g x y) = f (xsum env xs) (xsum env ys) := by
  induction xs with
  | nil => exact (hl0 _).symm
  | cons x xs ih =>
    rw [List.flatMap_cons, xsum_append, ih, xsum_cons, hl]
    congr 1
    clear ih
    induction ys with
    | nil => exact (hr0 _).symm
    | cons y ys ih => rw [List.map_cons, xsum_cons, ih, hg, xsum_cons, hr]

omit [Kraken.Labels] in
theorem clmul_apply (x y : BitVec 64) :
    BinOp.apply .clmul .W64 x y = (BitVec.clmul x y).setWidth 64 := by
  simp only [BinOp.apply, ext_W64, Width.bits]

omit [Kraken.Labels] in
theorem clmulhi_apply (x y : BitVec 64) :
    BinOp.apply .clmulhi .W64 x y = (BitVec.clmul x y >>> 64).setWidth 64 := by
  simp only [BinOp.apply, ext_W64, Width.bits]

theorem eval_prodM (op : BinOp) (hop : op = .clmul ∨ op = .clmulhi) (x y : Sym) :
    (prodM op x y).eval env = BinOp.apply op .W64 (x.eval env) (y.eval env) := by
  unfold prodM
  split
  · rfl
  · show BinOp.apply op .W64 (y.eval env) (x.eval env) = _
    rcases hop with rfl | rfl
    · rw [clmul_apply, clmul_apply, ProverAsm.Field.clmul_comm]
    · rw [clmulhi_apply, clmulhi_apply, ProverAsm.Field.clmul_comm]

theorem xsum_clmul (op : BinOp) (hop : op = .clmul ∨ op = .clmulhi) (xs ys : List Sym) :
    xsum env (xs.flatMap fun x ↦ ys.map fun y ↦ prodM op x y) =
      BinOp.apply op .W64 (xsum env xs) (xsum env ys) := by
  rcases hop with rfl | rfl
  · refine xsum_prod env (f := BinOp.apply .clmul .W64) (fun a b c ↦ ?_) (fun a b c ↦ ?_) (fun c ↦ ?_)
      (fun a ↦ ?_) (fun x y ↦ eval_prodM env _ (.inl rfl) x y) xs ys
    · simp only [clmul_apply, ProverAsm.Field.xor_clmul, BitVec.setWidth_xor]
    · simp only [clmul_apply, ProverAsm.Field.clmul_xor, BitVec.setWidth_xor]
    · rw [clmul_apply, show (0 : BitVec 64) = 0#64 from rfl, ProverAsm.Field.zero_clmul]; rfl
    · rw [clmul_apply, show (0 : BitVec 64) = 0#64 from rfl, ProverAsm.Field.clmul_zero]; rfl
  · refine xsum_prod env (f := BinOp.apply .clmulhi .W64) (fun a b c ↦ ?_) (fun a b c ↦ ?_) (fun c ↦ ?_)
      (fun a ↦ ?_) (fun x y ↦ eval_prodM env _ (.inr rfl) x y) xs ys
    · simp only [clmulhi_apply, ProverAsm.Field.xor_clmul, BitVec.ushiftRight_xor_distrib,
        BitVec.setWidth_xor]
    · simp only [clmulhi_apply, ProverAsm.Field.clmul_xor, BitVec.ushiftRight_xor_distrib,
        BitVec.setWidth_xor]
    · rw [clmulhi_apply, show (0 : BitVec 64) = 0#64 from rfl, ProverAsm.Field.zero_clmul]; rfl
    · rw [clmulhi_apply, show (0 : BitVec 64) = 0#64 from rfl, ProverAsm.Field.clmul_zero]; rfl

omit [Kraken.Labels] in
theorem add_self (x : BitVec 64) : x + x = x <<< 1 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

omit [Kraken.Labels] in
theorem mul_two_pow (x : BitVec 64) (j : Nat) : x * BitVec.ofNat 64 (2 ^ j) = x <<< j := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_twoPow]

omit [Kraken.Labels] in
theorem trunc_or (x : BitVec 64) :
    BinOp.apply .or .W64 (UnOp.apply .trunc .W32 x)
      (BinOp.apply .shl .W64 (BinOp.apply .shr .W64 x (BitVec.ofNat 64 32)) (BitVec.ofNat 64 32)) = x := by
  rw [shl_apply _ (by decide), shr_apply _ (by decide), or_apply]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UnOp.apply, ext, low, Width.bits, BitVec.getLsbD_or, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
  by_cases h : i < 32
  · simp [h, hi]
  · simp only [h, hi]
    simp [show 32 + (i - 32) = i by omega]

omit [Kraken.Labels] in
theorem ofNat_zero_of {n : Nat} (h : n % 2 ^ 64 = 0) : BitVec.ofNat 64 n = 0 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, h]; rfl

omit [Kraken.Labels] in
theorem zero_shl (k : Nat) : (0 : BitVec 64) <<< k = 0 := by
  apply BitVec.eq_of_toNat_eq
  simp

/-! ### The form -/

/-- **The summands' `xor` is the value**, and a condition's form has its value. -/
theorem xsum_nf : ∀ s : Sym, xsum env (nf s) = s.eval env := by
  apply nf.induct (motive_2 := fun b ↦ (canonB b).eval env = b.eval env)
  · -- xor
    intro a b iha ihb
    rw [nf.eq_def]; dsimp only
    rw [xsum_append, iha, ihb]; exact (xor_apply _ _).symm
  · -- clmul
    intro a b iha ihb
    rw [nf.eq_def]; dsimp only
    rw [xsum_clmul env _ (.inl rfl), xsum_cancel, xsum_cancel, iha, ihb]; rfl
  · -- clmulhi
    intro a b iha ihb
    rw [nf.eq_def]; dsimp only
    rw [xsum_clmul env _ (.inr rfl), xsum_cancel, xsum_cancel, iha, ihb]; rfl
  · -- shl, k < 64
    intro a k hk iha
    rw [nf.eq_def]; dsimp only
    rw [ite_eq_left_of_eq_true _ _ (eq_true hk), xsum_filterMap env (g := (· <<< k)) (fun x y ↦ BitVec.shiftLeft_xor_distrib x y k)
      (by simp) (shlM_spec env hk), xsum_cancel, iha]
    exact (eval_shl env a hk).symm
  · -- shl, k ≥ 64
    intro a k hk iha
    rw [nf.eq_def]; dsimp only
    rw [ite_eq_right_of_eq_false _ _ (eq_false hk), xsum_single]
    show BinOp.apply .shl .W64 _ _ = BinOp.apply .shl .W64 _ _
    rw [eval_rebuild, iha]
  · -- shr, k < 64
    intro a k hk iha
    rw [nf.eq_def]; dsimp only
    rw [ite_eq_left_of_eq_true _ _ (eq_true hk), xsum_filterMap env (g := (· >>> k)) (fun x y ↦ BitVec.ushiftRight_xor_distrib x y k)
      (by simp) (shrM_spec env hk), xsum_cancel, iha]
    exact (eval_shr env a hk).symm
  · -- shr, k ≥ 64
    intro a k hk iha
    rw [nf.eq_def]; dsimp only
    rw [ite_eq_right_of_eq_false _ _ (eq_false hk), xsum_single]
    show BinOp.apply .shr .W64 _ _ = BinOp.apply .shr .W64 _ _
    rw [eval_rebuild, iha]
  · -- add, the same twice
    intro a b ca h0 iha ihb
    have h : rebuild (nf a) = rebuild (nf b) := h0
    clear_value ca
    have hab : a.eval env = b.eval env := by rw [← iha, ← eval_rebuild, h, eval_rebuild, ihb]
    rw [nf.eq_def]; dsimp only
    rw [ite_eq_left_of_eq_true _ _ (eq_true h), xsum_filterMap env (g := (· <<< 1)) (fun x y ↦ BitVec.shiftLeft_xor_distrib x y 1)
      (by simp) (shlM_spec env (by decide)), xsum_cancel, iha]
    show _ = BinOp.apply .add .W64 _ _
    rw [NativeRustcX64.Sym.Lin.add_apply, ← hab, add_self]
  · -- add
    intro a b ca h0 iha ihb
    have h : ¬ rebuild (nf a) = rebuild (nf b) := h0
    clear_value ca
    rw [nf.eq_def]; dsimp only
    rw [ite_eq_right_of_eq_false _ _ (eq_false h), xsum_single]
    show BinOp.apply .add .W64 _ _ = BinOp.apply .add .W64 _ _
    rw [eval_rebuild, eval_rebuild, iha, ihb]
  · -- mul by a power of two
    intro a n hn iha
    rw [nf.eq_def]; dsimp only
    rw [ite_eq_left_of_eq_true _ _ (eq_true hn), xsum_filterMap env (g := (· <<< n.log2))
      (fun x y ↦ BitVec.shiftLeft_xor_distrib x y _) (zero_shl _) (shlM_spec env hn.2), xsum_cancel, iha]
    show _ = BinOp.apply .mul .W64 _ (BitVec.ofNat 64 n)
    rw [NativeRustcX64.Sym.Lin.mul_apply]
    conv => rhs; rw [hn.1]
    rw [mul_two_pow]
  · -- mul
    intro a n hn iha
    rw [nf.eq_def]; dsimp only
    rw [ite_eq_right_of_eq_false _ _ (eq_false hn), xsum_single]
    show BinOp.apply .mul .W64 _ _ = BinOp.apply .mul .W64 _ _
    rw [eval_rebuild, iha]
  · -- a word from its halves
    intro a b ca h0 iha ihb
    have h : rebuild (nf a) = rebuild (nf b) := h0
    clear_value ca
    have hab : a.eval env = b.eval env := by rw [← iha, ← eval_rebuild, h, eval_rebuild, ihb]
    rw [nf.eq_8]
    rw [ite_eq_left_of_eq_true _ _ (eq_true h), iha]
    show _ = BinOp.apply .or .W64 (UnOp.apply .trunc .W32 (a.eval env))
      (BinOp.apply .shl .W64 (BinOp.apply .shr .W64 (b.eval env) (BitVec.ofNat 64 32)) (BitVec.ofNat 64 32))
    rw [← hab, trunc_or]
  · -- or
    intro a b ca h0 iha ihb
    have h : ¬ rebuild (nf a) = rebuild (nf b) := h0
    clear_value ca
    rw [nf.eq_8]
    rw [ite_eq_right_of_eq_false _ _ (eq_false h), xsum_single]
    show BinOp.apply .or .W64 (UnOp.apply .trunc .W32 _) (BinOp.apply .shl .W64 (BinOp.apply .shr .W64 _ _) _) =
      BinOp.apply .or .W64 (UnOp.apply .trunc .W32 _) (BinOp.apply .shl .W64 (BinOp.apply .shr .W64 _ _) _)
    rw [eval_rebuild, eval_rebuild, iha, ihb]
  · -- zero
    intro n hn
    rw [nf.eq_def]; dsimp only
    rw [ite_eq_left_of_eq_true _ _ (eq_true hn)]
    exact (ofNat_zero_of hn).symm
  · -- a literal
    intro n hn
    rw [nf.eq_def]; dsimp only
    rw [ite_eq_right_of_eq_false _ _ (eq_false hn), xsum_single]
  · -- another binary operation
    intro op w a b h1 h2 h3 h4 h5 h6 h7 h8 iha ihb
    have e : nf (.bin op w a b) = [.bin op w (rebuild (nf a)) (rebuild (nf b))] :=
      nf.eq_10 op w a b h1 h2 h3 h4 h5 h6 h7 h8
    rw [e, xsum_single]
    show BinOp.apply op w _ _ = BinOp.apply op w _ _
    rw [eval_rebuild, eval_rebuild, iha, ihb]
  · intro op w a iha
    rw [nf.eq_def]; dsimp only
    rw [xsum_single]
    show UnOp.apply op w _ = UnOp.apply op w _
    rw [eval_rebuild, iha]
  · intro op w a b c iha ihb ihc
    rw [nf.eq_def]; dsimp only
    rw [xsum_single]
    show TernOp.apply op w _ _ _ = TernOp.apply op w _ _ _
    rw [eval_rebuild, eval_rebuild, eval_rebuild, iha, ihb, ihc]
  · intro c a b ihc iha ihb
    rw [nf.eq_def]; dsimp only
    rw [xsum_single]
    show (if (canonB c).eval env then _ else _) = (if c.eval env then _ else _)
    rw [ihc, eval_rebuild, eval_rebuild, iha, ihb]
  · intro r o i n ihi
    rw [nf.eq_def]; dsimp only
    rw [xsum_single]
    show env.load r (o + ((rebuild (nf i)).eval env).toNat) n = env.load r (o + (i.eval env).toNat) n
    rw [eval_rebuild, ihi]
  · -- any other value
    intro s h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
    have e : nf s = [s] := nf.eq_15 s h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
    rw [e, xsum_single]
  -- the conditions
  · intro b ih
    show (!(canonB b).eval env) = !b.eval env
    rw [ih]
  · intro b c ihb ihc
    show ((canonB b).eval env && (canonB c).eval env) = (b.eval env && c.eval env)
    rw [ihb, ihc]
  · intro b c ihb ihc
    show ((canonB b).eval env || (canonB c).eval env) = (b.eval env || c.eval env)
    rw [ihb, ihc]
  · intro b c ihb ihc
    show ((canonB b).eval env == (canonB c).eval env) = (b.eval env == c.eval env)
    rw [ihb, ihc]
  · intro c a b ihc iha ihb
    show (if (canonB c).eval env then (canonB a).eval env else (canonB b).eval env) =
      (if c.eval env then a.eval env else b.eval env)
    rw [ihc, iha, ihb]
  · intro op w a b iha ihb
    show CmpOp.apply op w ((rebuild (nf a)).eval env) ((rebuild (nf b)).eval env) = CmpOp.apply op w _ _
    rw [eval_rebuild, eval_rebuild, iha, ihb]
  · intro w a iha
    show (low w ((rebuild (nf a)).eval env)).msb = (low w (a.eval env)).msb
    rw [eval_rebuild, iha]
  · intro b h1 h2 h3 h4 h5 h6 h7
    have e : canonB b = b := canonB.eq_8 b h1 h2 h3 h4 h5 h6 h7
    rw [e]

/-- **The form has the value's value.** -/
theorem eval_canon (s : Sym) : (canon s).eval env = s.eval env := by
  rw [canon, eval_rebuild, xsum_nf]

/-- **One form, one value.** -/
theorem eval_eq_of_xeq {a b : Sym} (h : xeq a b = true) : a.eval env = b.eval env := by
  rw [xeq, beq_iff_eq] at h
  rw [← eval_canon env a, h, eval_canon]

end

end ProverX64V3Clmul.XorCanon
