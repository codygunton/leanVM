module

public import ProverX64V3Clmul.Whir.ChunkWalk.Words
public import ProverAsm.Model.Whir.Recursive.Fold

/-!
# The kernels of WHIR's folds, in symbolic words

A walk gives a product's words as XORs of carry-less products in the order the compiler chose. `acEq` compares two symbolic words up to that order, so one form of
each kernel serves every copy of the code:

- `acEq`, `acEq_eval`: equal up to the order of XORs, also below the other operations.
- `net`, `net_red`: the coefficients of `r · d`, before the reduction, and that their reduction is the product.
- `outV`, `outG`, `outA`, with their `_eval`: the reduction plus another word, as the vector code and as the scalar code compute it.
- `sh4`: the table's lookup by the nibbles of four words.
- `unj`, `unjD`: the dword moves (`vpshufd`, `vpblendd`) that move whole words. `stored`, `stored_get`: the bytes that a walk wrote are those of given words.
- `interp_limb`: a fold's limbs.
-/

namespace ProverX64V3Clmul.Whir.Kernels

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters ProverX64V3Clmul.Whir.ChunkWalk
open ProverAsm.Field.Lanes (lw0 lw1 lw2 red pl ph spill red_asm tabV tabV4 mul_c0 mul_c1 mul_c2)
open ProverAsm.Model.Whir.Recursive (interp)

@[expose] public section

/-! ## Words up to the order of XORs -/

/-- The terms of a XOR. -/
def xAtoms : Sym → List Sym
  | .bin .xor .W64 a b => xAtoms a ++ xAtoms b
  | a => [a]

/-- The list without its first element that meets `p`. -/
def takeOne (p : Sym → Bool) : List Sym → Option (List Sym)
  | [] => none
  | b :: l => if p b then some l else (takeOne p l).map (b :: ·)

/-- The two lists are the same up to order, elements compared by `eq`. -/
def permBy (eq : Sym → Sym → Bool) : List Sym → List Sym → Bool
  | [], m => m.isEmpty
  | a :: l, m => match takeOne (eq a) m with
    | some m' => permBy eq l m'
    | none => false

/-- Equal, or one operation on operands that `eq` finds equal. -/
def atomEq (eq : Sym → Sym → Bool) (x y : Sym) : Bool :=
  x == y || match x, y with
    | .bin o w a b, .bin o' w' a' b' => o == o' && decide (w = w') && eq a a' && eq b b'
    | _, _ => false

/-- **Equal up to the order of XORs**, to the depth `n` of nested operations. -/
def acEq : Nat → Sym → Sym → Bool
  | 0, a, b => a == b
  | n + 1, a, b => permBy (atomEq (acEq n)) (xAtoms a) (xAtoms b)

/-! ## The forms of the kernels -/

def xo (a b : Sym) : Sym := .bin .xor .W64 a b
def cl (a b : Sym) : Sym := .bin .clmul .W64 a b
def ch (a b : Sym) : Sym := .bin .clmulhi .W64 a b

/-- **Coefficient `l` of a product**, `f` the low or the high word of a carry-less product. -/
def net (l : Nat) (f : Sym → Sym → Sym) (r d : Nat → Sym) : Sym :=
  if l = 0 then xo (xo (f (r 0) (d 0)) (f (r 1) (d 1))) (xo (f (r 2) (d 2)) (f (xo (r 1) (r 2)) (xo (d 1) (d 2))))
  else if l = 1 then xo (f (r 0) (d 0)) (xo (f (xo (r 0) (r 1)) (xo (d 0) (d 1))) (f (xo (r 1) (r 2)) (xo (d 1) (d 2))))
  else xo (f (r 0) (d 0)) (xo (f (r 1) (d 1)) (f (xo (r 0) (r 2)) (xo (d 0) (d 2))))

/-- **A reduction plus the word `x`**, as the vector code computes it: `sh` is the table's lookup. -/
def outV (sh lo h x : Sym) : Sym := xo x (xo (xo lo sh) (xo (.bin .shl .W64 (zS h) (.lit 3)) (zS h)))

/-- **The same in the scalar registers**, `h2` twice `h`. -/
def outH (h2 sh lo h x : Sym) : Sym := xo x (xo (xo lo sh) (xo (.bin .mul .W64 (xo h2 h) (.lit 8)) (xo h2 h)))

/-- The scalar code that doubles by a scaled index, and the one that adds. -/
def outG (sh lo h x : Sym) : Sym := outH (.bin .mul .W64 h (.lit 2)) sh lo h x
def outA (sh lo h x : Sym) : Sym := outH (.bin .add .W64 h h) sh lo h x

/-- The lookup by the nibbles of `hs`, in a 256-bit register. -/
def sh4 (hs : List Sym) (j : Nat) : Sym := shufLaneSym tabV4 (hs.map shr60) j

/-! ## Moves of dwords -/

/-- **A word that moves of its two dwords put together again.** -/
def unj : Sym → Sym
  | .bin .or .W64 (.un .trunc .W32 a) (.bin .shl .W64 (.bin .shr .W64 b (.lit 32)) (.lit 32)) =>
    if unj a == unj b then unj a else .bin .or .W64 (.un .trunc .W32 a) (.bin .shl .W64 (.bin .shr .W64 b (.lit 32)) (.lit 32))
  | s => s

/-- The same below the other operations. -/
def unjD : Sym → Sym
  | .bin op w a b => unj (.bin op w (unjD a) (unjD b))
  | .un op w a => .un op w (unjD a)
  | s => s

/-- **The first `n` bytes of region `r` are written**, word `j` with `f j`. -/
def stored (S : SState) (r n : Nat) (f : Nat → Sym) : Bool :=
  (List.range n).all fun i ↦ match findWrite r i S.mem with
    | some (v, t) => unj v == f (i / 8) && t == i % 8
    | none => false

end

public section

section ac
variable [Kraken.Labels] {env : Env}

/-- The XOR of the values. -/
@[expose] def xsum (env : Env) (l : List Sym) : BitVec 64 := l.foldr (fun a s ↦ a.eval env ^^^ s) 0

theorem xsum_append (l m : List Sym) : xsum env (l ++ m) = xsum env l ^^^ xsum env m := by
  induction l with
  | nil => exact (BitVec.zero_xor).symm
  | cons a l ih =>
    show _ ^^^ xsum env (l ++ m) = (_ ^^^ xsum env l) ^^^ _
    rw [ih, BitVec.xor_assoc]

theorem xsum_one (a : Sym) : xsum env [a] = a.eval env := BitVec.xor_zero

theorem xAtoms_eval (a : Sym) : xsum env (xAtoms a) = a.eval env := by
  fun_induction xAtoms a with
  | case1 a b iha ihb => rw [xsum_append, iha, ihb]; exact (xor64 _ _).symm
  | case2 a => exact xsum_one a

theorem takeOne_sum {p : Sym → Bool} : ∀ {l m : List Sym}, takeOne p l = some m → ∃ b, p b = true ∧ xsum env l = b.eval env ^^^ xsum env m
  | [], _, h => by cases h
  | b :: l, m, h => by
    unfold takeOne at h
    split at h
    · rename_i hb
      cases h
      exact ⟨b, hb, rfl⟩
    · obtain ⟨m', h', rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨c, hc, e⟩ := takeOne_sum h'
      refine ⟨c, hc, ?_⟩
      show _ ^^^ xsum env l = _ ^^^ (_ ^^^ xsum env m')
      rw [e]; ac_rfl

theorem permBy_sum {eq : Sym → Sym → Bool} (heq : ∀ a b, eq a b = true → a.eval env = b.eval env) :
    ∀ {l m : List Sym}, permBy eq l m = true → xsum env l = xsum env m
  | [], m, h => by rw [List.isEmpty_iff.mp h]
  | a :: l, m, h => by
    unfold permBy at h
    split at h
    · rename_i m' hm
      obtain ⟨b, hb, e⟩ := takeOne_sum (env := env) hm
      show _ ^^^ xsum env l = _
      rw [permBy_sum heq h, e, heq _ _ hb]
    · cases h

theorem atomEq_eval {eq : Sym → Sym → Bool} (heq : ∀ a b, eq a b = true → a.eval env = b.eval env) {x y : Sym} (h : atomEq eq x y = true) :
    x.eval env = y.eval env := by
  unfold atomEq at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · rw [beq_iff_eq.mp h]
  · split at h
    · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨⟨⟨rfl, rfl⟩, h1⟩, h2⟩ := h
      simp only [Sym.eval]
      rw [heq _ _ h1, heq _ _ h2]
    · cases h

/-- **Words that are equal up to the order of XORs have one value.** -/
theorem acEq_eval : ∀ (n : Nat) (a b : Sym), acEq n a b = true → a.eval env = b.eval env
  | 0, a, b, h => by rw [beq_iff_eq.mp (show (a == b) = true from h)]
  | n + 1, a, b, h => by
    rw [← xAtoms_eval a, ← xAtoms_eval b]
    exact permBy_sum (fun a b h ↦ atomEq_eval (acEq_eval n) h) h

/-! ## The product and its reduction -/

/-- **The reduction of a product's coefficients is the product.** -/
theorem net_red {r d : Nat → Sym} {R D : E} (hr : ∀ l < 3, (r l).eval env = limb R l) (hd : ∀ l < 3, (d l).eval env = limb D l) {l : Nat} (hl : l < 3) :
    red ((net l cl r d).eval env) ((net l ch r d).eval env) = limb (R * D) l := by
  have r0 := hr 0 (by decide)
  have r1 := hr 1 (by decide)
  have r2 := hr 2 (by decide)
  have d0 := hd 0 (by decide)
  have d1 := hd 1 (by decide)
  have d2 := hd 2 (by decide)
  rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2) with rfl | rfl | rfl
  · simp only [net, cl, ch, xo, ite_true, Sym.eval, xor64, clmul64, clmulhi64, r0, r1, r2, d0, d1, d2]
    show _ = lw0 (R * D)
    rw [mul_c0]
    simp only [limb, ite_true, Nat.one_ne_zero, ite_false, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide]
    congr 1 <;> ac_rfl
  · simp only [net, cl, ch, xo, ite_true, Nat.one_ne_zero, ite_false, Sym.eval, xor64, clmul64, clmulhi64, r0, r1, r2, d0, d1, d2]
    show _ = lw1 (R * D)
    rw [mul_c1]
    simp only [limb, ite_true, Nat.one_ne_zero, ite_false, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide]
    congr 1 <;> ac_rfl
  · simp only [net, cl, ch, xo, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ite_false, Sym.eval, xor64, clmul64, clmulhi64, r0, r1, r2, d0, d1, d2]
    show _ = lw2 (R * D)
    rw [mul_c2]
    simp only [limb, ite_true, Nat.one_ne_zero, ite_false, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide]
    congr 1 <;> ac_rfl

theorem outV_eval {sh lo h x : Sym} (hs : sh.eval env = spill (h.eval env >>> 60)) :
    (outV sh lo h x).eval env = x.eval env ^^^ red (lo.eval env) (h.eval env) := by
  simp only [outV, xo, zS, Sym.eval, xor64, add64, shl64 _ (show 3 < 64 by decide), hs]
  rw [red_asm]
  ac_rfl

omit [Kraken.Labels] in
theorem mul2 (x : BitVec 64) : x * BitVec.ofNat 64 2 = x + x := by bv_omega

theorem outH_eval {h2 sh lo h x : Sym} (h2e : h2.eval env = h.eval env + h.eval env) (hs : sh.eval env = spill (h.eval env >>> 60)) :
    (outH h2 sh lo h x).eval env = x.eval env ^^^ red (lo.eval env) (h.eval env) := by
  simp only [outH, xo, Sym.eval, xor64, mul8, hs, h2e]
  rw [red_asm]
  ac_rfl

theorem outG_eval {sh lo h x : Sym} (hs : sh.eval env = spill (h.eval env >>> 60)) :
    (outG sh lo h x).eval env = x.eval env ^^^ red (lo.eval env) (h.eval env) :=
  outH_eval ((mul64 _ _).trans (mul2 _)) hs

theorem outA_eval {sh lo h x : Sym} (hs : sh.eval env = spill (h.eval env >>> 60)) :
    (outA sh lo h x).eval env = x.eval env ^^^ red (lo.eval env) (h.eval env) := outH_eval (add64 _ _) hs

theorem sh4_eval {h0 h1 h2 h3 : Sym} {j : Nat} (hj : j < 4) :
    (sh4 [h0, h1, h2, h3] j).eval env = spill (([h0, h1, h2, h3].getD j (.lit 0)).eval env >>> 60) := by
  have e : ∀ j < 4, (vlaneAt ([h0, h1, h2, h3].map shr60) j).eval env = ([h0, h1, h2, h3].getD j (.lit 0)).eval env >>> 60 := fun j hj ↦ by
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> exact shr60_eval _
  rw [sh4, shuf_at4 (fun j hj ↦ by rw [e j hj]; exact nib_lt _) hj, e j hj]

/-! ## Bytes that a walk wrote -/

theorem unj_eval (s : Sym) : (unj s).eval env = s.eval env := by
  fun_induction unj s with
  | case1 a b h iha ihb =>
    have e : b.eval env = a.eval env := by rw [← iha, ← ihb, beq_iff_eq.mp h]
    rw [iha]
    simp only [Sym.eval, e, or64, shl64 _ (show 32 < 64 by decide), shr64 _ (show 32 < 64 by decide)]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [UnOp.apply, low, ext, Width.bits, BitVec.getLsbD_or, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    by_cases h : i < 32
    · simp [h, hi]
    · simp [h, hi, show 32 + (i - 32) = i by omega]
  | case2 => rfl
  | case3 => rfl

theorem unjD_eval (s : Sym) : (unjD s).eval env = s.eval env := by
  fun_induction unjD s with
  | case1 op w a b iha ihb => rw [unj_eval]; simp only [Sym.eval, iha, ihb]
  | case2 op w a iha => simp only [Sym.eval, iha]
  | case3 => rfl

/-- **The bytes of a region that a walk wrote.** -/
theorem stored_get {S : SState} {m : MachineData} (hm : Match env S m) {r n N : Nat} {f : Nat → Sym} (h : stored S r n f = true) {b : BitVec 64}
    (hb : env.regions[r]? = some (b, N)) (hN : n ≤ N) {i : Nat} (hi : i < n) :
    m.dmem.get? (b + BitVec.ofNat 64 i) = some (byteOf ((f (i / 8)).eval env) (i % 8)) := by
  have h := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  rw [hm.mem r b N hb i (by omega)]
  unfold memByte
  revert h
  cases findWrite r i S.mem with
  | none => intro h; cases h
  | some p =>
    intro h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    simp only
    rw [← h.1, unj_eval, h.2]

end ac

/-- **A fold's limbs.** -/
theorem interp_limb (a b r : E) (l : Nat) : limb (interp a b r) l = limb a l ^^^ limb (r * (a + b)) l := limb_add _ _ _

end

end ProverX64V3Clmul.Whir.Kernels
