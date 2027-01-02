module

public import ProverX64V3Clmul.KeccakGkr.OpenFn.Round.RowsJob
public import ProverX64V3Clmul.KeccakGkr.RowsSums.SlotKit
public import ProverX64V3Clmul.KeccakGkr.OpenFn.Vars
public import ProverX64V3Clmul.Field.Powers.Exec
public import ProverAsm.Field.F192Lanes
public import ProverAsm.Bus.X64.ProductsInto.Facts
import ProverAsm.Heavy

/-!
# The slots' sums in registers, and their reduction (x86-64)

- `sumWd`: the twelve words of two sums that are not reduced, and where a slot has them (`slot_word`);
- `accN`: the sums of the first slots, which the code adds up before it reduces them;
- `fA`, `fB`: a lane of the code's reduction, in its two orders, and its value (`fA_eval`, `fB_eval`);
- `uE_limbs`: an element's words from its sum's;
- `es_of`, `RowsDone.es`: elements in memory, and the rows that a dispatch leaves, as a list.
-/

namespace ProverX64V3Clmul.KeccakGkr.OpenFn

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.FieldE
open ProverX64V3Clmul.Field.Powers (gSpillLo gSpillHi)
open ProverX64V3Clmul.KeccakGkr.RowsSums
open LeanVM.Parameters
open ProverAsm.Statement.Bus (EsAt)

set_option Elab.async false

@[expose] public section

/-- Word `i` of an unreduced sum: the low and the high word of each coefficient. -/
def unW (u : F192Unreduced) (i : Nat) : BitVec 64 :=
  let p := if i < 2 then u.d0 else if i < 4 then u.d1 else u.d2
  if i % 2 = 0 then p.setWidth 64 else (p >>> 64).setWidth 64

/-- Word `i` of two sums. -/
def sumWd (s : Sums) (i : Nat) : BitVec 64 := if i < 6 then unW s.1 i else unW s.2 (i - 6)

/-- Two sums, added. -/
def xorP (s t : Sums) : Sums := (s.1.xor t.1, s.2.xor t.2)

/-- The sums of the first `j` slots. -/
noncomputable def accN (d : DataMem) (E : RsEnv) : Nat → Sums
  | 0 => (unredZero, unredZero)
  | j + 1 => xorP (accN d E j) (slotAcc d (slotAddr E j))

/-- The reduction's table, and the nibble above a word. -/
def spTab : List Sym := [.lit gSpillLo, .lit gSpillHi]
def s60 (h : Sym) : Sym := .bin .shr .W64 h (.lit 60)
def xoS (a b : Sym) : Sym := .bin .xor .W64 a b
def zRed (h : Sym) : Sym := xoS (.bin .add .W64 h h) h
/-- Lane `j` of a reduction of the words `lo` and `hi`, whose nibble is lane `j` of `lm`, in the code's two orders. -/
def fA (lo hi : Sym) (lm : List Sym) (j : Nat) : Sym := xoS (xoS (xoS (.bin .shl .W64 (zRed hi) (.lit 3)) lo) (zRed hi)) (shufLaneSym spTab lm j)
def fB (lo hi : Sym) (lm : List Sym) (j : Nat) : Sym := xoS (xoS (xoS lo (.bin .shl .W64 (zRed hi) (.lit 3))) (zRed hi)) (shufLaneSym spTab lm j)

end

public section

theorem unW_xor (u v : F192Unreduced) (i : Nat) : unW (u.xor v) i = unW u i ^^^ unW v i := by
  unfold unW F192Unreduced.xor
  split <;> [skip; split] <;> split <;> simp [BitVec.setWidth_xor, BitVec.ushiftRight_xor_distrib]

theorem sumW_xor (s t : Sums) (i : Nat) : sumWd (xorP s t) i = sumWd s i ^^^ sumWd t i := by
  unfold sumWd xorP
  split <;> exact unW_xor _ _ _

theorem unW_zero (i : Nat) : unW unredZero i = 0 := by
  unfold unW unredZero
  split <;> [skip; split] <;> split <;> simp

theorem sumW_zero (i : Nat) : sumWd (unredZero, unredZero) i = 0 := by
  unfold sumWd
  split <;> exact unW_zero _

theorem xorP_zero (s : Sums) : xorP s (unredZero, unredZero) = s := by
  obtain ⟨⟨a, b, c⟩, ⟨e, f, g⟩⟩ := s
  simp [xorP, F192Unreduced.xor, unredZero]

/-- **The sums of all slots are the sum of their sums.** -/
theorem accN_sums (d : DataMem) (E : RsEnv) : ∀ T, sumsE (accN d E T) = ((List.range T).map fun w ↦ sumsE (slotAcc d (slotAddr E w))).sum
  | 0 => by simp only [accN, sumsE_zero]; rfl
  | T + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, ← accN_sums d E T]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, accN]
    show (uE _, uE _) = (uE _ + uE _, uE _ + uE _)
    rw [show (xorP (accN d E T) (slotAcc d (slotAddr E T))).1 = _ from rfl, show (xorP (accN d E T) (slotAcc d (slotAddr E T))).2 = _ from rfl]
    exact Prod.ext (uE_xor _ _) (uE_xor _ _)

/-- The words of an unreduced sum in memory. -/
theorem unred_word {d : DataMem} {a : BitVec 64} (hm : ∀ i < 48, (d.get? (a + BitVec.ofNat 64 i)).isSome) {i : Nat} (hi : i < 6) : WordAt d (a + BitVec.ofNat 64 (8 * i)) 8 (unW (unredAt d a) i).toNat := by
  refine wordAt_of_digits (BitVec.isLt _) fun t ht ↦ ?_
  rw [Prove.add_add_ofNat, unredAt_byte hm (by omega)]
  refine congrArg some ?_
  generalize unredAt d a = u
  have key : ∀ p : BitVec 128, UInt8.ofNat (p.toNat / 256 ^ t) = UInt8.ofNat ((p.setWidth 64).toNat / 256 ^ t) ∧ UInt8.ofNat (p.toNat / 256 ^ (8 + t)) = UInt8.ofNat (((p >>> 64).setWidth 64).toNat / 256 ^ t) := fun p ↦ by
    have hp := p.isLt
    constructor
    · apply UInt8.toNat_inj.mp
      rw [UInt8.toNat_ofNat', UInt8.toNat_ofNat', BitVec.toNat_setWidth]
      interval_cases t <;> omega
    · apply UInt8.toNat_inj.mp
      rw [UInt8.toNat_ofNat', UInt8.toNat_ofNat', BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_add, ← Nat.div_div_eq_div_mul]
      interval_cases t <;> omega
  unfold unredByte unW
  interval_cases i <;> simp only [show ∀ n, 8 * n + t = t + 8 * n from fun n ↦ Nat.add_comm _ _]
  · have : t % 16 = t := by omega
    simp [show t < 16 by omega, this, (key u.d0).1]
  · have : (t + 8) % 16 = 8 + t := by omega
    simp [show t + 8 < 16 by omega, this, (key u.d0).2]
  · have : (t + 16) % 16 = t := by omega
    simp [show t + 16 < 32 by omega, this, (key u.d1).1]
  · have : (t + 24) % 16 = 8 + t := by omega
    simp [show ¬t + 24 < 16 by omega, show t + 24 < 32 by omega, this, (key u.d1).2]
  · have : (t + 32) % 16 = t := by omega
    simp [show ¬t + 32 < 16 by omega, this, (key u.d2).1]
  · have : (t + 40) % 16 = 8 + t := by omega
    simp [show ¬t + 40 < 16 by omega, show ¬t + 40 < 32 by omega, this, (key u.d2).2]

/-- **The words of a full slot's sums.** -/
theorem slot_word {d : DataMem} {a : BitVec 64} (hm : ∀ i < 128, (d.get? (a + BitVec.ofNat 64 i)).isSome) {i : Nat} (hi : i < 12) :
    WordAt d (a + BitVec.ofNat 64 (8 + 8 * i)) 8 (sumWd (unredAt d (a + 8#64), unredAt d (a + 56#64)) i).toNat := by
  have h1 : ∀ o, o + 48 ≤ 128 → ∀ i < 48, (d.get? (a + BitVec.ofNat 64 o + BitVec.ofNat 64 i)).isSome := fun o ho i hi ↦ by rw [Prove.add_add_ofNat]; exact hm _ (by omega)
  unfold sumWd
  split
  · have := unred_word (h1 8 (by decide)) (i := i) (by assumption)
    rw [Prove.add_add_ofNat] at this
    exact this
  · have := unred_word (h1 56 (by decide)) (i := i - 6) (by omega)
    rw [Prove.add_add_ofNat, show 56 + 8 * (i - 6) = 8 + 8 * i by omega] at this
    exact this

/-! ## Elements -/

/-- **Elements in memory**, from the claims' contract's form. -/
theorem es_of {d : DataMem} {a : BitVec 64} {xs : List LeanVM.Parameters.E} {f : ℕ → F192} (hn : NoWrap a (24 * xs.length)) (h : F192sAt d a xs.length f) (hf : ∀ j < xs.length, f j = ProverAsm.Mle.F192.ofE (xs.getD j 0)) : EsAt d a xs := by
  refine ⟨hn, fun i hi ↦ ?_⟩
  have hl : (xs.flatMap LeanVM.Parameters.E.toBytes).length = 24 * xs.length := ProverAsm.Bus.X64.LayoutTables.esBytes_length xs
  have hk : i / 24 < xs.length := by omega
  have ht : i % 24 < 24 := Nat.mod_lt _ (by decide)
  have e : i = 24 * (i / 24) + i % 24 := by omega
  have h1 := h (i / 24) hk (i % 24) ht
  rw [← e] at h1
  rw [h1]
  have h2 : (xs.flatMap LeanVM.Parameters.E.toBytes)[i] = (xs[i / 24]'hk).toBytes[i % 24]'(by rw [ProverAsm.Bus.X64.ProductsInto.E.toBytes_length]; exact ht) := by
    have := ProverAsm.Bus.X64.BalanceCallees.FoldHalves.flatMap_toBytes_getElem xs hk ht
    simp only [← e] at this
    exact this
  rw [h2, hf _ hk, show xs.getD (i / 24) 0 = xs[i / 24]'hk by simp [List.getD, List.getElem?_eq_getElem hk]]
  generalize xs[i / 24]'hk = y
  refine congrArg some ?_
  have h3 : ∀ q < 3, ∀ o < 8, y.toBytes[8 * q + o]? = some (f192Byte (ProverAsm.Mle.F192.ofE y) (8 * q + o)) := fun q hq o ho ↦ by
    rw [f192Byte_limb _ hq ho, ProverAsm.Bus.X64.ProductsInto.E.toBytes_getElem? y hq ho]
    interval_cases q <;> rfl
  have h4 := h3 (i % 24 / 8) (by omega) (i % 24 % 8) (by omega)
  rw [show 8 * (i % 24 / 8) + i % 24 % 8 = i % 24 by omega, List.getElem?_eq_getElem (by rw [ProverAsm.Bus.X64.ProductsInto.E.toBytes_length]; exact ht)] at h4
  exact (Option.some.inj h4).symm

/-- **The rows after the dispatch**, as a list of elements. -/
theorem RowsDone.es {E : RsEnv} {src : RowSrc} {T n : Nat} {d : DataMem} {xs : List LeanVM.Parameters.E} (D : RowsDone E src T n d) (hl : xs.length = 4 * n) (hn : NoWrap E.rowsP (96 * n)) (hx : ∀ t < n, ∀ j : Fin 4, src.row t j = ProverAsm.Mle.F192.ofE (xs.getD (4 * t + j.val) 0)) :
    EsAt d E.rowsP xs := by
  unfold NoWrap at hn
  refine es_of (f := fun j ↦ src.row (j / 4) ⟨j % 4, Nat.mod_lt _ (by decide)⟩) (by rw [hl]; unfold NoWrap; omega) (fun j hj i hi ↦ ?_) fun j hj ↦ ?_
  · rw [hl] at hj
    have hlt : 24 * j + i < 96 * n := by omega
    have e : (E.rowsP + BitVec.ofNat 64 (24 * j + i) - E.rowsP).toNat = 24 * j + i := by rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have h := D.rows (E.rowsP + BitVec.ofNat 64 (24 * j + i)) (show (_ - E.rowsP).toNat < _ by rw [e]; exact hlt)
    refine h.trans (congrArg some ?_)
    unfold rowsVal
    rw [e]
    unfold rowByte
    have e1 : (24 * j + i) / 96 = j / 4 := by omega
    have e2 : (24 * j + i) % 96 / 24 % 4 = j % 4 := by omega
    have e3 : (24 * j + i) % 96 % 24 = i := by omega
    simp only [e1, e2, e3]
  · rw [hl] at hj
    refine (hx (j / 4) (by omega) ⟨j % 4, Nat.mod_lt _ (by decide)⟩).trans ?_
    simp only [Nat.div_add_mod]

/-! ## The reduction -/

theorem spTab_eq : spTab = ProverAsm.Field.Lanes.tabV := by decide +kernel

/-- The table's lookup of a nibble. -/
theorem shuf_eval [Kraken.Labels] {env : Env} {lm : List Sym} {j : Nat} (hj : j < 2) {h : BitVec 64} (hl : (vlaneAt lm j).eval env = h >>> 60) : (shufLaneSym spTab lm j).eval env = ProverAsm.Field.Lanes.spill (h >>> 60) := by
  have hv : VecOk env lm (BitVec.ofLanes .W128 .W64 (fun k ↦ (vlaneAt lm k.val).eval env) (by decide)) := fun k hk ↦ lane64_ofLanes .W128 _ (by decide) (j := k) (by have : AvxWidth.W128.bits = 128 := rfl; omega)
  rw [spTab_eq]
  refine ProverAsm.Field.Lanes.shuf_spill hv hj ((hv j (by have : AvxWidth.W128.bits = 128 := rfl; omega)).trans hl) ?_
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have := h.isLt
  omega

/-- The code's expression is the reduction. -/
theorem red_code (lo hi : BitVec 64) : ((lo ^^^ ((hi + hi) ^^^ hi) <<< 3) ^^^ ((hi + hi) ^^^ hi)) ^^^ ProverAsm.Field.Lanes.spill (hi >>> 60) = ProverAsm.Field.reduceHalves lo hi := by
  have h2 : hi + hi = hi <<< 1 := by
    rw [BitVec.shiftLeft_eq_mul_twoPow, show BitVec.twoPow 64 1 = 2#64 by decide]
    bv_omega
  have s3 : hi >>> 60 >>> 3 = hi >>> 63 := by rw [← BitVec.shiftRight_add]
  have s1 : hi >>> 60 >>> 1 = hi >>> 61 := by rw [← BitVec.shiftRight_add]
  simp only [ProverAsm.Field.Lanes.spill, ProverAsm.Field.reduceHalves, h2, s1, s3, BitVec.shiftLeft_xor_distrib, ← BitVec.shiftLeft_add]
  ac_rfl

theorem fB_eval [Kraken.Labels] {env : Env} {lo hi : Sym} {lm : List Sym} {j : Nat} (hj : j < 2) (hl : (vlaneAt lm j).eval env = hi.eval env >>> 60) : (fB lo hi lm j).eval env = ProverAsm.Field.reduceHalves (lo.eval env) (hi.eval env) := by
  rw [← red_code, ← shuf_eval hj hl]
  simp only [fB, zRed, xoS, Sym.eval, xor_ap, ProverX64V3Clmul.Trace.add_apply]
  rw [show ∀ x : BitVec 64, BinOp.apply .shl .W64 x (BitVec.ofNat 64 3) = x <<< 3 from fun x ↦ by simp [BinOp.apply, NativeRustcX64.Sym.low, NativeRustcX64.Sym.ext, NativeRustcX64.Sym.shiftCount]; rfl]

theorem fA_eval [Kraken.Labels] {env : Env} {lo hi : Sym} {lm : List Sym} {j : Nat} (hj : j < 2) (hl : (vlaneAt lm j).eval env = hi.eval env >>> 60) : (fA lo hi lm j).eval env = ProverAsm.Field.reduceHalves (lo.eval env) (hi.eval env) := by
  rw [← fB_eval (lm := lm) (j := j) hj hl]
  simp only [fA, fB, xoS, Sym.eval, xor_ap]
  ac_rfl

/-- The nibble of a word. -/
theorem s60_eval [Kraken.Labels] {env : Env} (h : Sym) : (s60 h).eval env = h.eval env >>> 60 := by
  simp [s60, Sym.eval, BinOp.apply, NativeRustcX64.Sym.low, NativeRustcX64.Sym.ext, NativeRustcX64.Sym.shiftCount]
  rfl

theorem t60_eval [Kraken.Labels] {env : Env} (h : Sym) : (Sym.un .trunc .W32 (s60 h)).eval env = h.eval env >>> 60 := by
  rw [ev_un, s60_eval]
  generalize h.eval env = x
  simp only [UnOp.apply, NativeRustcX64.Sym.low, NativeRustcX64.Sym.ext, Width.bits]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have := x.isLt
  omega

/-- **An element's words from its sum's.** -/
theorem uE_limbs (u : F192Unreduced) : (uE u).c0.lane.toBitVec = ProverAsm.Field.reduceHalves (unW u 0) (unW u 1) ∧ (uE u).c1.lane.toBitVec = ProverAsm.Field.reduceHalves (unW u 2) (unW u 3) ∧
    (uE u).c2.lane.toBitVec = ProverAsm.Field.reduceHalves (unW u 4) (unW u 5) := by
  have h : ∀ p : BitVec 128, ProverAsm.Field.reduce p = ProverAsm.Field.reduceHalves (p.setWidth 64) ((p >>> 64).setWidth 64) := fun p ↦ by rw [reduce_eq_lanes, ProverAsm.Field.lane_zero, ProverAsm.Field.lane_one]
  have e : ProverAsm.Mle.F192.ofE (uE u) = u.reduce := rfl
  rw [F192Unreduced.reduce_eq, h, h, h] at e
  exact ⟨congrArg F192.c0 e, congrArg F192.c1 e, congrArg F192.c2 e⟩

end

#guard_axioms uE_limbs
#guard_axioms slot_word
#guard_axioms fA_eval

end ProverX64V3Clmul.KeccakGkr.OpenFn
