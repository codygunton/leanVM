module

public import ProverX64V3Clmul.Field.Powers.Mul
public import ProverAsm.Bus.X64.BodyKit.Walk
import ProverAsm.Bus.X64.BodyKit.Arith
import ProverAsm.Field.Clmul
import ProverAsm.FieldE.Equiv
import ProverAsm.Heavy

/-!
# Symbolic values that are equal up to the order of sums

The code of a product in the field adds the same carry-less products in another order at each place. `xeq n s t` decides that two symbolic values are equal as sums by `xor` (the order, and terms that occur twice, do
not matter), at each level, with the two factors of a carry-less product in any order. `n` bounds the depth.

- `xeq_eval`: such values have the same value.
- `m0`, `m1`, `m2`: the double words of a product of two elements, `eval_m`. `rdA`, `rdB`: a reduction in a vector register and in a general one, `eval_rdA`, `eval_rdB`.
- `twoX`, `regX`, `wordX`: a register or a word at a leaf has such a value.
-/

namespace ProverAsm.Bus.X64.BodyKit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.FieldE
open ProverX64V3Clmul.Field.Powers (xr cl zS tableLanes lo64 hi64 lo64_xor hi64_xor eval_cl_lo eval_cl_hi eval_xr eval_zS mul8_eq reduce_asm vecOk_table toNat_shr60_lt lane64_pair_zero lane64_pair_one)

@[expose] public section

/-- The terms of a sum, before `acc`. A word put together from its halves, as `vpshufd` leaves it, is the word. -/
def ats : Sym → List Sym → List Sym
  | .bin .xor .W64 a b, acc => ats a (ats b acc)
  | .lit 0, acc => acc
  | .bin .or .W64 (.un .trunc .W32 x) (.bin .shl .W64 (.bin .shr .W64 y (.lit 32)) (.lit 32)), acc =>
    if x = y then ats x acc else .bin .or .W64 (.un .trunc .W32 x) (.bin .shl .W64 (.bin .shr .W64 y (.lit 32)) (.lit 32)) :: acc
  | s, acc => s :: acc

/-- The list without its first element that is `a`'s equal, if there is one. -/
def del (eq : Sym → Sym → Bool) (a : Sym) : List Sym → Option (List Sym)
  | [] => none
  | b :: l => if eq a b then some l else (del eq a l).map (b :: ·)

/-- The terms that are left when equal ones cancel. -/
def symd (eq : Sym → Sym → Bool) : List Sym → List Sym → List Sym
  | [], acc => acc
  | a :: l, acc => match del eq a acc with
    | some acc => symd eq l acc
    | none => symd eq l (a :: acc)

mutual
/-- Equal booleans, `eq` for the values in them. -/
def sbq (eq : Sym → Sym → Bool) : SBool → SBool → Bool
  | .lit a, .lit b => a == b
  | .not a, .not b => sbq eq a b
  | .and a b, .and c d => sbq eq a c && sbq eq b d
  | .or a b, .or c d => sbq eq a c && sbq eq b d
  | .cmp op w a b, .cmp op' w' c d => decide (op = op') && decide (w = w') && eq a c && eq b d
  | _, _ => false
end

/-- Equal terms, `eq` for the values in them. -/
def teq (eq : Sym → Sym → Bool) : Sym → Sym → Bool
  | .lit a, .lit b => Nat.beq a b
  | .var a, .var b => Nat.beq a b
  | .bin op w a b, .bin op' w' c d =>
    decide (op = op') && decide (w = w') && ((eq a c && eq b d) || (decide (w = .W64) && (decide (op = .clmul) || decide (op = .clmulhi)) && eq a d && eq b c))
  | .un op w a, .un op' w' b => decide (op = op') && decide (w = w') && eq a b
  | .tern op w a b c, .tern op' w' a' b' c' => decide (op = op') && decide (w = w') && eq a a' && eq b b' && eq c c'
  | .ite c a b, .ite c' a' b' => sbq eq c c' && eq a a' && eq b b'
  | _, _ => false

/-- **Equal as sums**, to the depth `n`. -/
def xeq : Nat → Sym → Sym → Bool
  | 0, _, _ => false
  | n + 1, s, t => (symd (teq (xeq n)) (ats s (ats t [])) []).isEmpty

/-- The sum of a list. -/
def xsum (env : Env) [Kraken.Labels] (l : List Sym) : BitVec 64 := l.foldr (fun s x ↦ s.eval env ^^^ x) 0#64

end

public section

section
variable [Kraken.Labels] {env : Env} {eq : Sym → Sym → Bool}

/-- The word from its halves. -/
theorem halves_eval (x : Sym) : (Sym.bin .or .W64 (.un .trunc .W32 x) (.bin .shl .W64 (.bin .shr .W64 x (.lit 32)) (.lit 32))).eval env = x.eval env := by
  have hs : shiftCount .W64 (BitVec.ofNat 64 32) = 32 := rfl
  have h (v : BitVec 64) : BitVec.setWidth 64 v = v := BitVec.setWidth_eq v
  simp only [Sym.eval, BinOp.apply, UnOp.apply, hs]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [ext, low, BitVec.getLsbD_or, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft, Width.bits]
  by_cases h : i < 32
  · simp [h, hi]
  · simp only [h, hi]
    simp [show 32 + (i - 32) = i by omega, show i - 32 < 64 by omega]

theorem ats_sum (s : Sym) (acc : List Sym) : xsum env (ats s acc) = s.eval env ^^^ xsum env acc := by
  fun_induction ats s acc with
  | case1 => rename_i a b _ ih1 ih2; rw [ih2, ih1, ← BitVec.xor_assoc]; exact congrArg (· ^^^ _) (eval_xr env a b).symm
  | case2 => exact BitVec.zero_xor.symm
  | case3 => rename_i ih; rw [ih, halves_eval]
  | case4 => rfl
  | case5 => rfl

theorem del_sum (h : ∀ a b, eq a b = true → a.eval env = b.eval env) {a : Sym} : ∀ {l l' : List Sym}, del eq a l = some l' → xsum env l = a.eval env ^^^ xsum env l'
  | [], _, e => by cases e
  | b :: l, l', e => by
    unfold del at e
    split at e
    · rename_i hb
      obtain rfl := Option.some.inj e
      exact congrArg (· ^^^ _) (h a b hb).symm
    · obtain ⟨l1, h1, rfl⟩ := Option.map_eq_some_iff.mp e
      show b.eval env ^^^ xsum env l = a.eval env ^^^ (b.eval env ^^^ xsum env l1)
      rw [del_sum h h1]
      ac_rfl

theorem symd_sum (h : ∀ a b, eq a b = true → a.eval env = b.eval env) : ∀ (l acc : List Sym), xsum env (symd eq l acc) = xsum env l ^^^ xsum env acc
  | [], _ => BitVec.zero_xor.symm
  | a :: l, acc => by
    unfold symd
    show _ = a.eval env ^^^ xsum env l ^^^ xsum env acc
    split
    · rename_i acc' e
      rw [symd_sum h l acc', del_sum h e, BitVec.xor_comm (a.eval env) (xsum env l), BitVec.xor_assoc, ← BitVec.xor_assoc (a.eval env), BitVec.xor_self, BitVec.zero_xor]
    · rw [symd_sum h l (a :: acc)]
      show _ ^^^ (a.eval env ^^^ xsum env acc) = _
      ac_rfl

theorem sbq_eval (h : ∀ a b, eq a b = true → a.eval env = b.eval env) (a b : SBool) (e : sbq eq a b = true) : a.eval env = b.eval env := by
  fun_induction sbq eq a b with
  | case1 a b => rw [beq_iff_eq.mp e]
  | case2 a b ih => simp only [SBool.eval, ih e]
  | case3 a b c d ih1 ih2 => simp only [Bool.and_eq_true] at e; simp only [SBool.eval, ih1 e.1, ih2 e.2]
  | case4 a b c d ih1 ih2 => simp only [Bool.and_eq_true] at e; simp only [SBool.eval, ih1 e.1, ih2 e.2]
  | case5 op w a b op' w' c d =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at e
    obtain ⟨⟨⟨rfl, rfl⟩, e1⟩, e2⟩ := e
    simp only [SBool.eval, h _ _ e1, h _ _ e2]
  | case6 => cases e

include env in
theorem clmul_swap (op : BinOp) (ho : op = .clmul ∨ op = .clmulhi) (x y : BitVec 64) : op.apply .W64 x y = op.apply .W64 y x := by
  let env : Env := { env with vars := fun i ↦ if i = 0 then x else y }
  rcases ho with rfl | rfl
  · exact (eval_cl_lo env (.var 0) (.var 1)).trans ((congrArg _ (ProverAsm.Field.clmul_comm _ _)).trans (eval_cl_lo env (.var 1) (.var 0)).symm)
  · exact (eval_cl_hi env (.var 0) (.var 1)).trans ((congrArg _ (ProverAsm.Field.clmul_comm _ _)).trans (eval_cl_hi env (.var 1) (.var 0)).symm)

theorem teq_eval (h : ∀ a b, eq a b = true → a.eval env = b.eval env) (a b : Sym) (e : teq eq a b = true) : a.eval env = b.eval env := by
  unfold teq at e
  split at e
  · rw [Nat.eq_of_beq_eq_true e]
  · rw [Nat.eq_of_beq_eq_true e]
  · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at e
    obtain ⟨⟨rfl, rfl⟩, ⟨e1, e2⟩ | ⟨⟨⟨rfl, ho⟩, e1⟩, e2⟩⟩ := e
    · simp only [Sym.eval, h _ _ e1, h _ _ e2]
    · simp only [Sym.eval, h _ _ e1, h _ _ e2]
      exact clmul_swap (env := env) _ ho _ _
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at e
    obtain ⟨⟨rfl, rfl⟩, e1⟩ := e
    simp only [Sym.eval, h _ _ e1]
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at e
    obtain ⟨⟨⟨⟨rfl, rfl⟩, e1⟩, e2⟩, e3⟩ := e
    simp only [Sym.eval, h _ _ e1, h _ _ e2, h _ _ e3]
  · simp only [Bool.and_eq_true] at e
    obtain ⟨⟨e1, e2⟩, e3⟩ := e
    simp only [Sym.eval, sbq_eval h _ _ e1, h _ _ e2, h _ _ e3]
  · cases e

/-- **Values that are equal as sums are equal.** -/
theorem xeq_eval : ∀ (n : Nat) (s t : Sym), xeq n s t = true → s.eval env = t.eval env
  | 0, _, _, e => by cases e
  | n + 1, s, t, e => by
    have h := symd_sum (teq_eval (xeq_eval n)) (ats s (ats t [])) []
    rw [List.isEmpty_iff.mp e, ats_sum, ats_sum] at h
    have h : 0#64 = s.eval env ^^^ (t.eval env ^^^ 0#64) ^^^ 0#64 := h
    rw [BitVec.xor_zero, BitVec.xor_zero] at h
    exact BitVec.xor_eq_zero_iff.mp h.symm

end

end

/-! ## Products and reductions -/

@[expose] public section

/-- The double words of the product of the elements with the limbs `a` and `b`, low (`.clmul`) or high (`.clmulhi`). -/
def m0 (op : BinOp) (a b : Nat → Sym) : Sym := xr (xr (cl op (a 0) (b 0)) (cl op (xr (a 1) (a 2)) (xr (b 1) (b 2)))) (xr (cl op (a 1) (b 1)) (cl op (a 2) (b 2)))
def m1 (op : BinOp) (a b : Nat → Sym) : Sym := xr (xr (cl op (a 0) (b 0)) (cl op (xr (a 1) (a 2)) (xr (b 1) (b 2)))) (cl op (xr (a 0) (a 1)) (xr (b 0) (b 1)))
def m2 (op : BinOp) (a b : Nat → Sym) : Sym := xr (xr (cl op (a 0) (b 0)) (cl op (a 1) (b 1))) (cl op (xr (a 0) (a 2)) (xr (b 0) (b 2)))

/-- The looked up word for the high word `h`, in a vector register with the high words `h` and `h'`, in lane `j`. -/
def spX (h h' : Sym) (j : Nat) : Sym := shufLaneSym tableLanes [.bin .shr .W64 h (.lit 60), .bin .shr .W64 h' (.lit 60)] j

/-- The index that `vpshufd` copies to both lanes. -/
def maskX (h : Sym) : Sym := .bin .or .W64 (.un .trunc .W32 (.bin .shr .W64 h (.lit 60))) (.bin .shl .W64 (.bin .shr .W64 (.bin .shr .W64 h (.lit 60)) (.lit 32)) (.lit 32))

/-- The looked up word, by such an index. -/
def tqX (h : Sym) : Sym := shufLaneSym tableLanes [maskX h, maskX h] 0

/-- A reduction with the looked up word `t`, the shift by three as the vector registers have it and as the general ones do. -/
def rdA (l h t : Sym) : Sym := xr (xr (xr l t) (.bin .shl .W64 (zS h) (.lit 3))) (zS h)
def rdB (l h t : Sym) : Sym := xr (xr (xr l t) (.bin .mul .W64 (zS h) (.lit 8))) (zS h)

end

public section

section
variable [Kraken.Labels] (env : Env)

/-- The element with such limbs. -/
@[expose] def elt (a : Nat → Sym) : F192 := ⟨(a 0).eval env, (a 1).eval env, (a 2).eval env⟩

theorem eval_m_lo (a b : Nat → Sym) : (m0 .clmul a b).eval env = lo64 (mulUnreduced (elt env a) (elt env b)).d0 ∧ (m1 .clmul a b).eval env = lo64 (mulUnreduced (elt env a) (elt env b)).d1 ∧
    (m2 .clmul a b).eval env = lo64 (mulUnreduced (elt env a) (elt env b)).d2 := by
  simp only [m0, m1, m2, elt, eval_xr, eval_cl_lo, mulUnreduced_eq, lo64_xor]
  exact ⟨by ac_rfl, trivial, trivial⟩

theorem eval_m_hi (a b : Nat → Sym) : (m0 .clmulhi a b).eval env = hi64 (mulUnreduced (elt env a) (elt env b)).d0 ∧ (m1 .clmulhi a b).eval env = hi64 (mulUnreduced (elt env a) (elt env b)).d1 ∧
    (m2 .clmulhi a b).eval env = hi64 (mulUnreduced (elt env a) (elt env b)).d2 := by
  simp only [m0, m1, m2, elt, eval_xr, eval_cl_hi, mulUnreduced_eq, hi64_xor]
  exact ⟨by ac_rfl, trivial, trivial⟩

theorem shr60X (h : Sym) : (Sym.bin .shr .W64 h (.lit 60)).eval env = h.eval env >>> 60 := shr64 _ (by decide)

theorem eval_spX (h h' : Sym) : (spX h h' 0).eval env = gSpillOf (h.eval env >>> 60) ∧ (spX h h' 1).eval env = gSpillOf (h'.eval env >>> 60) := by
  have hM : VecOk env [.bin .shr .W64 h (.lit 60), .bin .shr .W64 h' (.lit 60)] (n := 128) (pair (h.eval env >>> 60) (h'.eval env >>> 60)) := by
    intro k hk
    match k, hk with
    | 0, _ => rw [lane64_pair_zero]; exact (shr60X env h).symm
    | 1, _ => rw [lane64_pair_one]; exact (shr60X env h').symm
    | k + 2, hk => omega
  have key : ∀ j < 2, (spX h h' j).eval env = lane64 (pair (gSpillOf (h.eval env >>> 60)) (gSpillOf (h'.eval env >>> 60))) j := fun j hj ↦ by
    have h := vecOk_shuffleBytesSym (w := .W128) (vecOk_table env) hM j (by simp [AvxWidth.bits]; omega)
    rw [vlaneAt_mkLanes, ite_eq_left (by simp [vlanes]; omega)] at h
    rw [spX, ← h, shuffleBytes_gSpill _ _ (toNat_shr60_lt _) (toNat_shr60_lt _)]
  exact ⟨(key 0 (by decide)).trans (lane64_pair_zero _ _), (key 1 (by decide)).trans (lane64_pair_one _ _)⟩

theorem eval_maskX (h : Sym) : (maskX h).eval env = h.eval env >>> 60 := by
  have e := ProverX64V3Clmul.Field.Powers.eval_maskB { env with vars := fun _ ↦ h.eval env }
  exact e

theorem eval_tqX (h : Sym) : (tqX h).eval env = gSpillOf (h.eval env >>> 60) := by
  have hM : VecOk env [maskX h, maskX h] (n := 128) (pair (h.eval env >>> 60) (h.eval env >>> 60)) := by
    intro k hk
    match k, hk with
    | 0, _ => rw [lane64_pair_zero]; exact (eval_maskX env h).symm
    | 1, _ => rw [lane64_pair_one]; exact (eval_maskX env h).symm
    | k + 2, hk => omega
  have e := vecOk_shuffleBytesSym (w := .W128) (vecOk_table env) hM 0 (by simp [AvxWidth.bits])
  rw [vlaneAt_mkLanes, ite_eq_left (by simp [vlanes])] at e
  rw [tqX, ← e, shuffleBytes_gSpill _ _ (toNat_shr60_lt _) (toNat_shr60_lt _)]
  exact lane64_pair_zero _ _

theorem eval_rdA {l h t : Sym} (ht : t.eval env = gSpillOf (h.eval env >>> 60)) : (rdA l h t).eval env = ProverAsm.Field.reduceHalves (l.eval env) (h.eval env) := by
  have e : (Sym.bin .shl .W64 (zS h) (.lit 3)).eval env = (zS h).eval env <<< 3 := shl64 _ (by decide)
  rw [← reduce_asm, rdA, eval_xr, eval_xr, eval_xr, ht, e, eval_zS]

theorem eval_rdB {l h t : Sym} (ht : t.eval env = gSpillOf (h.eval env >>> 60)) : (rdB l h t).eval env = ProverAsm.Field.reduceHalves (l.eval env) (h.eval env) := by
  have e : (Sym.bin .mul .W64 (zS h) (.lit 8)).eval env = (zS h).eval env <<< 3 := (mul64 _ _).trans (mul8_eq _)
  rw [← reduce_asm, rdB, eval_xr, eval_xr, eval_xr, ht, e, eval_zS]

end

end

/-! ## At a leaf -/

@[expose] public section

/-- The register `r` has the lanes `a` and `b`, and zeros above. -/
def twoX (n : Nat) (S : SState) (r : RegMm) (a b : Sym) : Bool := match S.vreg r with
  | some ls => xeq n (vlaneAt ls 0) a && xeq n (vlaneAt ls 1) b && (List.range 8).all fun j ↦ decide (j < 2) || (match vlaneAt ls j with | .lit 0 => true | _ => false)
  | none => false

/-- The register `r` has the value `a`. -/
def regX (n : Nat) (S : SState) (r : Reg64) (a : Sym) : Bool := match S.reg r with
  | some s => xeq n s a
  | none => false

/-- The word at offset `o` of the frame has the value `a`. -/
def wordX (n : Nat) (A : Cut2) (S : SState) (o : Nat) (a : Sym) : Bool := match findWrite 0 (o + 8) (S.mem ++ S.known) with
  | some (v, _) => hasWord A S 0 (o + 8) v && xeq n v a
  | none => false

/-- The register `r` has the words `x` and `y`, and zeros above. -/
def V2 (m : MachineData) (r : RegMm) (x y : BitVec 64) : Prop := ∀ j, 64 * j < 512 → lane64 (m.zmms.get512 r) j = ([x, y] : List (BitVec 64)).getD j 0

end

public section

theorem twoX_of [Kraken.Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m) {n : Nat} {r : RegMm} {a b : Sym} (h : twoX n S r a b = true) : V2 m r (a.eval env) (b.eval env) := fun j hj ↦ by
  unfold twoX at h
  split at h
  · rename_i ls hl
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h0, h1⟩, h2⟩ := h
    rw [hm.vregs r ls hl j hj]
    match j, hj with
    | 0, _ => exact xeq_eval _ _ _ h0
    | 1, _ => exact xeq_eval _ _ _ h1
    | j + 2, hj =>
      have h3 := (h2 (j + 2) (by omega)).resolve_left (by omega)
      split at h3
      · rename_i e; rw [e]; rfl
      · cases h3
  · cases h

theorem regX_of [Kraken.Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m) {n : Nat} {r : Reg64} {a : Sym} (h : regX n S r a = true) : reg m r = a.eval env := by
  unfold regX at h
  split at h
  · rename_i s hs
    exact (hm.regs r s hs).trans (xeq_eval _ _ _ h)
  · cases h

theorem V2.vecOk [Kraken.Labels] {env : Env} {a b : Sym} {m : MachineData} {r : RegMm} {x y : BitVec 64} (h : V2 m r x y) (ha : a.eval env = x) (hb : b.eval env = y) : VecOk env [a, b] (m.zmms.get512 r) := fun j hj ↦ by
  rw [h j hj]
  match j with
  | 0 => exact ha.symm
  | 1 => exact hb.symm
  | j + 2 => rfl

section
variable [LocalArea] [Host] {rt : Runtime} {S : Nat} {σ : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : ProverAsm.Statement.Commit.X64.Scratches} {blocks : List (BitVec 64 × Nat)}
  {rw W : List (BitVec 64 × Nat)} {m0 : MachineData} {k : Nat} {A : Cut2} {g : Nat → BitVec 64} {st st' : MachineState} {rs : List (BitVec 64 × Nat)}

theorem wordX_of (H : Home rt S σ T pool wp tb cell sc blocks rw W m0) (hrs : A.regions g = frameReg m0 :: rs) {lf : Leaf} (hl : lf.Holds (A.envAt k g st.data) k st') {n o : Nat} {a : Sym}
    (h : wordX n A lf.S o a = true) : ProverAsm.Runtime.WordAt st'.data.dmem (gf m0 o) 8 (a.eval (A.envAt k g st.data)).toNat := by
  unfold wordX at h
  split at h
  · simp only [Bool.and_eq_true] at h
    have := tmpl_word H hrs hl h.1
    rwa [xeq_eval _ _ _ h.2] at this
  · cases h

end

end

#guard_axioms xeq_eval
#guard_axioms wordX_of

end ProverAsm.Bus.X64.BodyKit
