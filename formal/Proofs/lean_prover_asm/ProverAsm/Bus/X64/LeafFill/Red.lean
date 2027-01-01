module

public import ProverAsm.Bus.X64.LeafFill.Cuts
public import ProverX64V3Clmul.Pool.GPowers.SeedModel
import ProverX64V3Clmul.Pool.GPowers.Seed

/-!
# `LeafBlock::fill`: the field operations as the executor writes them

- `redOk w ext lo hi sh`: up to the order of its `xor`s, `w` is `ext`'s sum and the reduction of the words `lo`, `hi`,
  `sh` the table's lane for the top nibble of `hi`; its value (`red_eval`).
- `prodS a b`, `sqS b`: a word's product and square in `g_pow`; their values (`prodS_eval`, `sqS_eval`).
-/

namespace ProverAsm.Bus.X64.LeafFill

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Field.Lanes
open ProverX64V3Clmul.Pool.GPowers (mulAsm sqAsm sqV mulHi)

@[expose] public section

def xo (a b : Sym) : Sym := .bin .xor .W64 a b
def shr60 (h : Sym) : Sym := .bin .shr .W64 h (.lit 60)
def lo64 (a b : Sym) : Sym := .bin .clmul .W64 a b
def hi64 (a b : Sym) : Sym := .bin .clmulhi .W64 a b

/-- A word as the join of its halves (a move of dwords). -/
def joinS (h : Sym) : Sym :=
  .bin .or .W64 (.un .trunc .W32 h) (.bin .shl .W64 (.bin .shr .W64 h (.lit 32)) (.lit 32))

/-- The operands of nested 64-bit `xor`s, a word joined from its halves as the word. -/
def xl : Sym → List Sym
  | .bin .xor .W64 a b => xl a ++ xl b
  | .bin .or .W64 (.un .trunc .W32 h) (.bin .shl .W64 (.bin .shr .W64 h' (.lit 32)) (.lit 32)) =>
    if h' = h then xl h else [.bin .or .W64 (.un .trunc .W32 h) (.bin .shl .W64 (.bin .shr .W64 h' (.lit 32)) (.lit 32))]
  | s => [s]
termination_by structural s => s

/-- The `xor` of the values of `l`. -/
def xe [Kraken.Labels] (env : Env) (l : List Sym) : BitVec 64 := (l.map (·.eval env)).foldr (· ^^^ ·) 0#64

/-- **The reduction of `lo` and `hi`, and `ext`'s sum.** With `z = hi ^ 2 hi` it is `lo ^ z ^ 8 z ^ sh`. -/
def redOk (w : Sym) (ext : List Sym) (lo hi sh : Sym) : Bool :=
  [add hi hi, mulL hi 2].any fun d => [xo d hi, xo hi d].any fun z => [shlL z 3, mulL z 8].any fun t =>
    (xl w).isPerm ((ext ++ [lo, hi, d, t, sh]).flatMap xl)

/-- The table's lane `j`, looked up by the top nibbles of `his`. -/
def nib (tab : List Sym) (his : List Sym) (j : Nat) : Sym := shufLaneSym tab (his.map shr60) j

/-- **The product of two words**, reduced by the carry-less product of its high word by `27`. -/
def prodS (a b : Sym) : Sym :=
  let i := joinS (hi64 (hi64 a b) (.lit 27))
  xo (xo (lo64 a b) (lo64 (hi64 a b) (.lit 27))) (shufLaneSym tabG [i, i] 0)

/-- **The square of a word.** -/
def sqS (b : Sym) : Sym :=
  let hi : Sym := .bin .pdep .W64 (.bin .shr .W64 b (.lit 32)) (.lit maskN)
  let v := xo (.bin .or .W64 (.bin .shr .W64 hi (.lit 60)) (.bin .shr .W64 hi (.lit 61))) hi
  xo (xo (xo (shlL v 4) (mulL v 8)) (xo (add v v) (.bin .pdep .W64 b (.lit maskN)))) v

/-- The exponent's halves (52, 53) shifted right by one, and the loop's tests: the rest is `0`, the exponent is even. -/
def expLo : Sym := .tern .shrd .W64 (.var 52) (.var 53) (.lit 1)
def expHi : Sym := .bin .shr .W64 (.var 53) (.lit 1)
def exp0 : SBool := .cmp .eq .W64 (.bin .or .W64 expLo expHi) (.lit 0)
def even : SBool := .cmp .eq .W8 (.bin .and .W8 (.var 52) (.lit 1)) (.lit 0)

end

public section

section
variable [Kraken.Labels] {env : Env}

theorem xe_append (l1 l2 : List Sym) : xe env (l1 ++ l2) = xe env l1 ^^^ xe env l2 := by
  induction l1 with
  | nil => simp [xe]
  | cons a l ih =>
    have h : ∀ l, xe env (a :: l) = a.eval env ^^^ xe env l := fun _ ↦ rfl
    rw [List.cons_append, h, h, ih, BitVec.xor_assoc]

theorem joinS_eval (h : Sym) : (joinS h).eval env = h.eval env := ProverX64V3Clmul.Pool.GPowers.join_apply _

theorem xl_eval (s : Sym) : xe env (xl s) = s.eval env := by
  induction s using xl.induct with
  | case1 a b iha ihb =>
    rw [xl, xe_append, iha, ihb]
    simp [Sym.eval, BinOp.apply, low, ext]
  | case2 h ih =>
    rw [xl, ite_eq_left rfl, ih]
    exact (joinS_eval _).symm
  | case3 h h' e => rw [xl, ite_eq_right e]; simp [xe]
  | case4 s h1 h2 => rw [xl] <;> first | exact h1 | exact h2 | simp [xe]

theorem xe_flat (l : List Sym) : xe env (l.flatMap xl) = xe env l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, xe_append, xl_eval, ih]
    rfl

theorem xe_perm {l1 l2 : List Sym} (h : l1.Perm l2) : xe env l1 = xe env l2 := by
  unfold xe
  have : LeftCommutative (α := BitVec 64) (β := BitVec 64) (· ^^^ ·) := ⟨fun a b c ↦ xor_lc a b c⟩
  exact (h.map _).foldr_eq _

omit [Kraken.Labels] in
theorem shl3_8 (x : BitVec 64) : x * 8#64 = x <<< 3 := ProverX64V3Clmul.Pool.GPowers.mul8_eq x

theorem red_eval {w lo hi sh : Sym} {ext : List Sym} (h : redOk w ext lo hi sh = true)
    (hs : sh.eval env = spill (hi.eval env >>> 60)) : w.eval env = xe env ext ^^^ red (lo.eval env) (hi.eval env) := by
  simp only [redOk, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, List.isPerm_iff] at h
  have two : ∀ x : BitVec 64, x * 2#64 = x + x := fun x ↦ by bv_omega
  have key : ∀ {d z t : Sym}, d.eval env = hi.eval env + hi.eval env → z.eval env = hi.eval env ^^^ d.eval env →
      t.eval env = z.eval env <<< 3 → (xl w).Perm ((ext ++ [lo, hi, d, t, sh]).flatMap xl) →
      w.eval env = xe env ext ^^^ red (lo.eval env) (hi.eval env) := fun hd hz ht hp ↦ by
    rw [← xl_eval w, xe_perm hp, xe_flat, xe_append]
    congr 1
    simp only [xe, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, BitVec.xor_zero, red_asm, hs, ht, hz, hd]
    ac_rfl
  have hd1 : (add hi hi).eval env = hi.eval env + hi.eval env := by simp [add, Sym.eval, BinOp.apply, low]
  have hd2 : (mulL hi 2).eval env = hi.eval env + hi.eval env := by
    simp [mulL, Sym.eval, BinOp.apply, low, two]
  have hz1 : ∀ d, (xo d hi).eval env = hi.eval env ^^^ d.eval env := fun d ↦ by
    simp [xo, Sym.eval, BinOp.apply, low, BitVec.xor_comm]
  have hz2 : ∀ d, (xo hi d).eval env = hi.eval env ^^^ d.eval env := fun d ↦ by
    simp [xo, Sym.eval, BinOp.apply, low]
  have ht1 : ∀ z, (shlL z 3).eval env = z.eval env <<< 3 := fun z ↦ by
    simp only [shlL, Sym.eval, BinOp.apply, low_W64, ext_W64]; rfl
  have ht2 : ∀ z, (mulL z 8).eval env = z.eval env <<< 3 := fun z ↦ by
    simp only [mulL, Sym.eval, BinOp.apply, low_W64, ext_W64]; exact shl3_8 _
  rcases h with ((h | h) | (h | h)) | ((h | h) | (h | h))
  · exact key hd1 (hz1 _) (ht1 _) h
  · exact key hd1 (hz1 _) (ht2 _) h
  · exact key hd1 (hz2 _) (ht1 _) h
  · exact key hd1 (hz2 _) (ht2 _) h
  · exact key hd2 (hz1 _) (ht1 _) h
  · exact key hd2 (hz1 _) (ht2 _) h
  · exact key hd2 (hz2 _) (ht1 _) h
  · exact key hd2 (hz2 _) (ht2 _) h

omit [Kraken.Labels] in
theorem nib_lt (x : BitVec 64) : (x >>> 60).toNat < 16 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega

theorem shr60_eval (h : Sym) : (shr60 h).eval env = h.eval env >>> 60 := by
  simp only [shr60, Sym.eval, BinOp.apply, low_W64, ext_W64]; rfl

/-- **The table's lane is the spill.** -/
theorem nib4_eval {his : List Sym} {j : Nat} (hj : j < 4) {h : Sym} (hh : his[j]? = some h) :
    (nib tabV4 his j).eval env = spill (h.eval env >>> 60) := by
  let lm := his.map shr60
  let m : BitVec 256 := BitVec.ofLanes .W256 .W64 (fun k ↦ (vlaneAt lm k.val).eval env) (by decide)
  have hm : VecOk env lm m := fun k hk ↦ lane64_ofLanes .W256 _ (by decide) (j := k) (by simp only [AvxWidth.bits]; omega)
  have hv : (vlaneAt lm j).eval env = h.eval env >>> 60 := by
    simp only [vlaneAt, lm, List.getD_eq_getElem?_getD, List.getElem?_map, hh, Option.map_some, Option.getD_some, shr60_eval]
  exact shuf_spill4 hm hj ((hm j (by omega)).trans hv) (nib_lt _)

theorem shuf2_eval {lm : List Sym} {j : Nat} (hj : j < 2) {x : BitVec 64} (hx : (vlaneAt lm j).eval env = x)
    (h16 : x.toNat < 16) : (shufLaneSym tabV lm j).eval env = spill x := by
  let m : BitVec 128 := BitVec.ofLanes .W128 .W64 (fun k ↦ (vlaneAt lm k.val).eval env) (by decide)
  have hm : VecOk env lm m := fun k hk ↦ lane64_ofLanes .W128 _ (by decide) (j := k) (by simp only [AvxWidth.bits]; omega)
  exact shuf_spill hm hj ((hm j (by omega)).trans hx) h16

theorem nib2_eval {his : List Sym} {j : Nat} (hj : j < 2) {h : Sym} (hh : his[j]? = some h) :
    (nib tabV his j).eval env = spill (h.eval env >>> 60) := by
  refine shuf2_eval hj ?_ (nib_lt _)
  simp only [vlaneAt, List.getD_eq_getElem?_getD, List.getElem?_map, hh, Option.map_some, Option.getD_some, shr60_eval]

theorem lo64_eval (a b : Sym) : (lo64 a b).eval env = pl (a.eval env) (b.eval env) := by
  simp [lo64, Sym.eval, BinOp.apply, pl]

theorem hi64_eval (a b : Sym) : (hi64 a b).eval env = ph (a.eval env) (b.eval env) := by
  simp [hi64, Sym.eval, BinOp.apply, ph]

/-- The word product's table as a vector. -/
def tabVecG : BitVec 128 := BitVec.ofNat 128 (tabG0 + tabG1 * 2 ^ 64)

omit [Kraken.Labels] in
theorem tabG_byte : ∀ c : Fin 16,
    lane64 (tabVecG.shuffleBytes (BitVec.ofLanes .W128 .W64 (fun _ ↦ BitVec.ofNat 64 c.val) (by decide))) 0 =
      BitVec.ofNat 64 (ProverX64V3Clmul.Pool.GPowers.spillByte c.val) := by decide +kernel

theorem tabG_ok (env : Env) : VecOk env tabG tabVecG := by
  intro j hj
  match j, hj with
  | 0, _ => show lane64 tabVecG 0 = BitVec.ofNat 64 tabG0; decide
  | 1, _ => show lane64 tabVecG 1 = BitVec.ofNat 64 tabG1; decide
  | n + 2, h => exact absurd h (by omega)

/-- **The word product's table**, looked up by a word below `16`. -/
theorem shufG_eval {i : Sym} {x : BitVec 64} (hx : i.eval env = x) (h16 : x.toNat < 16) :
    (shufLaneSym tabG [i, i] 0).eval env = BitVec.ofNat 64 (ProverX64V3Clmul.Pool.GPowers.spillByte x.toNat) := by
  let m : BitVec 128 := BitVec.ofLanes .W128 .W64 (fun _ ↦ x) (by decide)
  have hm : VecOk env [i, i] m := fun k hk ↦ by
    refine (lane64_ofLanes .W128 _ (by decide) (j := k) (by simp only [AvxWidth.bits]; omega)).trans ?_
    match k, hk with
    | 0, _ => exact hx.symm
    | 1, _ => exact hx.symm
    | n + 2, h => exact absurd h (by omega)
  have h := vecOk_shuffleBytesSym (w := .W128) (tabG_ok env) hm 0 (by decide)
  have hlj : vlaneAt (mkLanes (vlanes .W128) (shufLaneSym tabG [i, i])) 0 = shufLaneSym tabG [i, i] 0 := by
    simp [vlaneAt, mkLanes, vlanes]
  rw [hlj] at h
  rw [← h]
  have hb := tabG_byte ⟨x.toNat, h16⟩
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq] at hb
  exact hb

/-- **The word product.** -/
theorem prodS_eval (a b : Sym) : (prodS a b).eval env = ProverAsm.FieldE.mul64 (a.eval env) (b.eval env) := by
  rw [← ProverX64V3Clmul.Pool.GPowers.mulAsm_eq, mulAsm]
  have hlt := ProverX64V3Clmul.Pool.GPowers.mulHi_tailHigh_lt (a.eval env) (b.eval env)
  have h27 : (hi64 (hi64 a b) (.lit 27)).eval env = (BitVec.clmul (mulHi (a.eval env) (b.eval env)) 27#64 >>> 64).setWidth 64 := by
    rw [hi64_eval, hi64_eval]; rfl
  have hs := shufG_eval (env := env) ((joinS_eval _).trans h27) hlt
  have hx : ∀ x y : Sym, (xo x y).eval env = x.eval env ^^^ y.eval env := fun x y ↦ by
    simp [xo, Sym.eval, BinOp.apply, low]
  rw [prodS, hx, hx, hs, lo64_eval, lo64_eval, hi64_eval]
  rfl

/-- **The word square.** -/
theorem sqS_eval (b : Sym) : (sqS b).eval env = ProverAsm.FieldE.square64 (b.eval env) := by
  rw [← ProverX64V3Clmul.Pool.GPowers.sqAsm_eq]
  have hm : BitVec.ofNat 64 6148914691236517205 = ProverAsm.FieldE.evenBits := rfl
  have s32 : shiftCount .W64 (BitVec.ofNat 64 32) = 32 := rfl
  have s60 : shiftCount .W64 (BitVec.ofNat 64 60) = 60 := rfl
  have s61 : shiftCount .W64 (BitVec.ofNat 64 61) = 61 := rfl
  have s4 : shiftCount .W64 (BitVec.ofNat 64 4) = 4 := rfl
  simp only [sqS, xo, shlL, mulL, add, maskN, Sym.eval, BinOp.apply, low_W64, ext_W64, s32, s60, s61, s4, hm, sqAsm, sqV]
  rfl

/-- The exponent `e` halved, and the loop's tests. -/
theorem exp_eval {e : Nat} (he : e < 2 ^ 64) (h52 : env.vars 52 = BitVec.ofNat 64 e) (h53 : env.vars 53 = 0) :
    expLo.eval env = BitVec.ofNat 64 (e / 2) ∧ expHi.eval env = 0 ∧
    exp0.eval env = decide (e / 2 = 0) ∧ even.eval env = decide (e % 2 = 0) := by
  have e1 : expLo.eval env = BitVec.ofNat 64 (e / 2) := by
    show TernOp.apply .shrd .W64 (env.vars 52) (env.vars 53) (BitVec.ofNat 64 1) = _
    rw [h52, h53]
    show TernOp.apply .shrd .W64 (BitVec.ofNat 64 e) 0#64 (BitVec.ofNat 64 1) = _
    rw [ProverX64V3Clmul.Pool.GPowers.shrd_zero, ProverX64V3Clmul.Pool.GPowers.half_apply e he]
  have e2 : expHi.eval env = 0 := by
    show BinOp.apply .shr .W64 (env.vars 53) (BitVec.ofNat 64 1) = _
    rw [h53]
    rfl
  refine ⟨e1, e2, ?_, ?_⟩
  · show CmpOp.apply .eq .W64 (BinOp.apply .or .W64 (expLo.eval env) (expHi.eval env)) (BitVec.ofNat 64 0) = _
    rw [e1, e2]
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64]
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj]
    simp only [BitVec.toNat_or, BitVec.toNat_ofNat, Width.bits]
    rw [show BitVec.toNat (0 : BitVec 64) = 0 from rfl, Nat.or_zero]
    omega
  · show CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (env.vars 52) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) = _
    rw [h52]
    exact ProverX64V3Clmul.Pool.GPowers.bit0_apply e

end

end

end ProverAsm.Bus.X64.LeafFill
