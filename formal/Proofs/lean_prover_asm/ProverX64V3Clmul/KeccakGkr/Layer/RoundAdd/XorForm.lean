module

public import Elf.X64.Sym
public import ProverAsm.Field.Clmul
public import ProverAsm.Model.KeccakGkr.Clmul.Words

/-!
# Equal values by xor forms of carry-less products

The vector kernels' lanes are `xor`s of carry-less products (`clmul`, the low word, and
`clmulhi`, the high word) of the loaded words and of such products: Karatsuba's products of sums,
a reduction's product of a product. Both products are linear in each factor and symmetric, so a
value is a `xor` of products of atoms (`form`; `checkA`'s `atoms` are kept whole, so that a run's
shared intermediate values need not be expanded again): `form` distributes the products over the `xor`s and
cancels equal terms (`toggle`, up to the order of a product's factors, `teq`). `check a b`: the
forms of `a` and `b` cancel, so the values agree in every environment (`eval_eq_of_check`). It
turns a symbolic run's lanes, in the order the compiler computes them, into the model's, in its
own.
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd.XorForm

open NativeRustcX64 NativeRustcX64.Sym BinaryField
open ProverAsm.Field (toPoly_clmul eq_of_toPoly_eq clmul_comm)
open ProverAsm.Model.KeccakGkr.Clmul (toPoly_xor' toPoly_zero')

@[expose] public section

/-- The products whose factors commute. -/
def isMul : BinOp → Bool
  | .clmul | .clmulhi => true
  | _ => false

/-- Equal terms, up to the order of a product's factors. -/
def teq : Sym → Sym → Bool
  | .bin o .W64 a b, .bin o' .W64 c d =>
    if isMul o then o == o' && ((teq a c && teq b d) || (teq a d && teq b c))
    else decide (Sym.bin o .W64 a b = Sym.bin o' .W64 c d)
  | s, t => decide (s = t)

/-- A value as the `xor` of its terms. -/
abbrev Form := List Sym

/-- `t` added to a form: cancelled with an equal term, else added. -/
def toggle (t : Sym) : Form → Form
  | [] => [t]
  | u :: f => if teq t u then f else u :: toggle t f

/-- The `xor` of two forms. -/
def xorF (f g : Form) : Form := g.foldl (fun acc t ↦ toggle t acc) f

/-- The product `o` of two forms, distributed. -/
def mulF (o : BinOp) (f g : Form) : Form :=
  f.foldl (fun acc t ↦ g.foldl (fun acc u ↦ toggle (.bin o .W64 t u) acc) acc) []

/-- **A value's form**, the terms in `atoms` kept whole: `xor`s and products distributed, zero the
empty form; a word rebuilt from its two dwords (`join32` of `halfLane`s, as `vpshufd` leaves a whole
qword) is the word. -/
def form (atoms : List Sym) : Sym → Form
  | .lit 0 => []
  | .bin .xor .W64 a b =>
    xorF (if a ∈ atoms then [a] else form atoms a) (if b ∈ atoms then [b] else form atoms b)
  | .bin .clmul .W64 a b =>
    mulF .clmul (if a ∈ atoms then [a] else form atoms a) (if b ∈ atoms then [b] else form atoms b)
  | .bin .clmulhi .W64 a b =>
    mulF .clmulhi (if a ∈ atoms then [a] else form atoms a)
      (if b ∈ atoms then [b] else form atoms b)
  | .bin .or .W64 (.un .trunc .W32 a) (.bin .shl .W64 (.bin .shr .W64 b (.lit 32)) (.lit 32)) =>
    if a = b then (if a ∈ atoms then [a] else form atoms a)
    else [.bin .or .W64 (.un .trunc .W32 a) (.bin .shl .W64 (.bin .shr .W64 b (.lit 32)) (.lit 32))]
  | s => [s]

/-- A value's form, itself an atom when it is one. -/
def formTop (atoms : List Sym) (s : Sym) : Form := if s ∈ atoms then [s] else form atoms s

/-- **The check**, the terms in `atoms` kept whole: the two forms cancel. -/
def checkA (atoms : List Sym) (a b : Sym) : Bool :=
  (xorF (formTop atoms a) (formTop atoms b)).isEmpty

/-- **The check**: the two forms cancel. -/
def check (a b : Sym) : Bool := checkA [] a b

/-! ## Soundness -/


theorem clmul_xor_left (x y z : BitVec 64) :
    BitVec.clmul (x ^^^ y) z = BitVec.clmul x z ^^^ BitVec.clmul y z :=
  eq_of_toPoly_eq (by rw [toPoly_clmul, toPoly_xor', toPoly_xor', toPoly_clmul, toPoly_clmul, add_mul])

theorem clmul_zero_left (z : BitVec 64) : BitVec.clmul 0#64 z = 0#128 :=
  eq_of_toPoly_eq (by rw [toPoly_clmul, toPoly_zero', toPoly_zero', zero_mul])

theorem apply_mul_comm {o : BinOp} (ho : isMul o = true) (x y : BitVec 64) :
    o.apply .W64 x y = o.apply .W64 y x := by
  cases o <;> simp_all [isMul, BinOp.apply, clmul_comm x y]

theorem apply_mul_xor_left {o : BinOp} (ho : isMul o = true) (x y z : BitVec 64) :
    o.apply .W64 (x ^^^ y) z = o.apply .W64 x z ^^^ o.apply .W64 y z := by
  cases o <;> simp_all [isMul, BinOp.apply, ext, clmul_xor_left, BitVec.setWidth_xor,
    BitVec.ushiftRight_xor_distrib]

theorem apply_mul_zero_left {o : BinOp} (ho : isMul o = true) (z : BitVec 64) :
    o.apply .W64 0#64 z = 0#64 := by
  cases o <;> simp_all [isMul, BinOp.apply, ext, clmul_zero_left]

theorem apply_xor64 (x y : BitVec 64) : BinOp.apply .xor .W64 x y = x ^^^ y := rfl

/-- A word's two dwords joined again are the word. -/
theorem join_halves (x : BitVec 64) :
    BinOp.apply .or .W64 (UnOp.apply .trunc .W32 x)
      (BinOp.apply .shl .W64 (BinOp.apply .shr .W64 x (BitVec.ofNat 64 32)) (BitVec.ofNat 64 32)) =
      x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BinOp.apply, UnOp.apply, ext, low, Width.bits, shiftCount, shiftMask]
  have h32 : (BitVec.setWidth 8 (BitVec.ofNat 64 32)).toNat &&& 0x3f = 32 := by decide
  rw [h32]
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    hi, decide_true, Bool.true_and]
  by_cases h : i < 32
  · simp [h]
  · simp only [h, decide_false, Bool.false_and, Bool.false_or, Bool.not_false, Bool.true_and]
    simp only [show i - 32 < 64 by omega, decide_true, Bool.true_and]
    change (BitVec.setWidth 64 x >>> 32).getLsbD (i - 32) = _
    rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,
      show 32 + (i - 32) = i by omega]
    simp [hi]

variable [Kraken.Labels] (env : Env)

/-- A form's value. -/
def fval (f : Form) : BitVec 64 := f.foldr (fun t acc ↦ t.eval env ^^^ acc) 0

theorem eval_of_teq : ∀ {s t : Sym}, teq s t = true → s.eval env = t.eval env
  | .bin o .W64 a b, .bin o' .W64 c d, h => by
    unfold teq at h
    split_ifs at h with ho
    · simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at h
      obtain ⟨rfl, (⟨h1, h2⟩ | ⟨h1, h2⟩)⟩ := h
      · simp only [Sym.eval, eval_of_teq h1, eval_of_teq h2]
      · simp only [Sym.eval, eval_of_teq h1, eval_of_teq h2]
        exact apply_mul_comm ho _ _
    · rw [of_decide_eq_true h]
  | .lit _, _, h | .reg _, _, h | .var _, _, h | .ptr _ _, _, h | .label _, _, h
  | .load _ _ _, _, h | .loadx _ _ _ _, _, h | .retAddr, _, h | .vreg _ _, _, h
  | .un _ _ _, _, h | .tern _ _ _ _ _, _, h | .ite _ _ _, _, h => by
    unfold teq at h; rw [of_decide_eq_true h]
  | .bin _ .W8 _ _, _, h | .bin _ .W16 _ _, _, h | .bin _ .W32 _ _, _, h => by
    unfold teq at h; rw [of_decide_eq_true h]
  | .bin _ .W64 _ _, .lit _, h | .bin _ .W64 _ _, .reg _, h | .bin _ .W64 _ _, .var _, h
  | .bin _ .W64 _ _, .ptr _ _, h | .bin _ .W64 _ _, .label _, h | .bin _ .W64 _ _, .load _ _ _, h
  | .bin _ .W64 _ _, .loadx _ _ _ _, h | .bin _ .W64 _ _, .retAddr, h
  | .bin _ .W64 _ _, .vreg _ _, h | .bin _ .W64 _ _, .un _ _ _, h
  | .bin _ .W64 _ _, .tern _ _ _ _ _, h | .bin _ .W64 _ _, .ite _ _ _, h
  | .bin _ .W64 _ _, .bin _ .W8 _ _, h | .bin _ .W64 _ _, .bin _ .W16 _ _, h
  | .bin _ .W64 _ _, .bin _ .W32 _ _, h => by
    unfold teq at h; rw [of_decide_eq_true h]

theorem fval_cons (t : Sym) (f : Form) : fval env (t :: f) = t.eval env ^^^ fval env f := rfl

theorem fval_toggle (t : Sym) : ∀ f, fval env (toggle t f) = t.eval env ^^^ fval env f
  | [] => by simp [toggle, fval]
  | u :: f => by
    unfold toggle
    split_ifs with h
    · rw [fval_cons, eval_of_teq env h, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
    · rw [fval_cons, fval_cons, fval_toggle t f, ← BitVec.xor_assoc, ← BitVec.xor_assoc,
        BitVec.xor_comm (u.eval env)]

theorem fval_xorF (f g : Form) : fval env (xorF f g) = fval env f ^^^ fval env g := by
  induction g generalizing f with
  | nil => simp [xorF, fval]
  | cons t g ih =>
    rw [xorF, List.foldl_cons, ← xorF, ih, fval_toggle, fval_cons, ← BitVec.xor_assoc,
      BitVec.xor_comm (t.eval env), BitVec.xor_assoc]

theorem fval_mulF {o : BinOp} (ho : isMul o = true) (f g : Form) :
    fval env (mulF o f g) = o.apply .W64 (fval env f) (fval env g) := by
  have inner : ∀ (t : Sym) (g acc : Form),
      fval env (g.foldl (fun acc u ↦ toggle (.bin o .W64 t u) acc) acc) =
        fval env acc ^^^ o.apply .W64 (t.eval env) (fval env g) := by
    intro t g
    induction g with
    | nil =>
      intro acc
      simp only [List.foldl_nil]
      rw [show fval env [] = 0#64 from rfl, apply_mul_comm ho, apply_mul_zero_left ho,
        BitVec.xor_zero]
    | cons u g ih =>
      intro acc
      rw [List.foldl_cons, ih, fval_toggle, fval_cons, Sym.eval,
        apply_mul_comm ho (t.eval env) (u.eval env ^^^ fval env g), apply_mul_xor_left ho,
        apply_mul_comm ho (u.eval env), apply_mul_comm ho (fval env g)]
      ac_rfl
  have outer : ∀ (f acc : Form),
      fval env (f.foldl (fun acc t ↦ g.foldl (fun acc u ↦ toggle (.bin o .W64 t u) acc) acc) acc) =
        fval env acc ^^^ o.apply .W64 (fval env f) (fval env g) := by
    intro f
    induction f with
    | nil =>
      intro acc
      rw [List.foldl_nil, show fval env [] = 0#64 from rfl, apply_mul_zero_left ho,
        BitVec.xor_zero]
    | cons t f ih =>
      intro acc
      rw [List.foldl_cons, ih, inner, fval_cons, apply_mul_xor_left ho, BitVec.xor_assoc]
  rw [mulF, outer, show fval env [] = 0#64 from rfl, BitVec.zero_xor]

theorem fval_single (s : Sym) : fval env [s] = s.eval env := by
  rw [fval_cons, show fval env [] = 0#64 from rfl, BitVec.xor_zero]

/-- **A value's form has its value.** -/
theorem fval_form (atoms : List Sym) (s : Sym) : fval env (form atoms s) = s.eval env := by
  have top : ∀ x, fval env (form atoms x) = x.eval env →
      fval env (if x ∈ atoms then [x] else form atoms x) = x.eval env := fun x h ↦ by
    split
    · exact fval_single env x
    · exact h
  induction s using form.induct atoms with
  | case1 => rfl
  | case2 a b iha ihb => rw [form, fval_xorF, top a iha, top b ihb]; rfl
  | case3 a b iha ihb => rw [form, fval_mulF env rfl, top a iha, top b ihb]; rfl
  | case4 a b iha ihb => rw [form, fval_mulF env rfl, top a iha, top b ihb]; rfl
  | case5 b hb =>
    simp only [form, hb, ↓reduceIte]
    rw [fval_single, Sym.eval, Sym.eval, Sym.eval, Sym.eval, Sym.eval, Sym.eval]
    exact (join_halves _).symm
  | case6 b hb ih =>
    simp only [form, hb, ↓reduceIte]
    rw [ih, Sym.eval, Sym.eval, Sym.eval, Sym.eval, Sym.eval, Sym.eval]
    exact (join_halves _).symm
  | case7 a b h =>
    simp only [form, h, ↓reduceIte]
    exact fval_single env _
  | case8 s h1 h2 h3 h4 h5 =>
    rw [form.eq_6 atoms s h1 h2 h3 h4 h5]
    exact fval_single env s

theorem fval_formTop (atoms : List Sym) (s : Sym) : fval env (formTop atoms s) = s.eval env := by
  unfold formTop
  split
  · exact fval_single env s
  · exact fval_form env atoms s

/-- **A successful check makes the values equal.** -/
theorem eval_eq_of_checkA {atoms : List Sym} {a b : Sym} (h : checkA atoms a b = true) :
    a.eval env = b.eval env := by
  have h0 : fval env (xorF (formTop atoms a) (formTop atoms b)) = 0#64 := by
    rw [List.isEmpty_iff.1 h]; rfl
  rw [fval_xorF, fval_formTop, fval_formTop] at h0
  have := congrArg (· ^^^ b.eval env) h0
  simpa only [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero, BitVec.zero_xor] using this

/-- **A successful check makes the values equal.** -/
theorem eval_eq_of_check {a b : Sym} (h : check a b = true) : a.eval env = b.eval env :=
  eval_eq_of_checkA env h

end

end ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd.XorForm
