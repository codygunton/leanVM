module

public import ProverAsm.Bus.X64.Balance.Runs.Kit
public import ProverAsm.Bus.X64.Balance.Cuts
import ProverAsm.Bus.X64.LayoutOf.DyingNext.Kit
import ProverAsm.Heavy

/-!
# The nine levels of `leaf::prove_balance` (directives 1195 to 1584): the templates

Three times, for the leaves, the products of four and the products of sixteen, the code allocates a buffer for each side. Allocation `j` is that of level `j / 3` of side `j % 3`. `src j` is the template from which its size
is computed, `back j` that at its return, `got j` that where the buffer is known: the answer, or `8` for an empty buffer.

The ghosts: `15` the number of `LeafBlock`s, `16` their address, `18 + l` the number of leaves of side `l`, `21 + j` the address of buffer `j`.

- `num_eval`, `cap_eval`, `len_eval`, `size_eval`: the values of the symbols, for fewer than `2^40` leaves.
- `walk_src`, `walk_back`, `walk_end`: what each leaf of the walks is.
-/

namespace ProverAsm.Bus.X64.Balance.CutState

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Whir.Rec.Kit
open ProverAsm.Contract.Bus.Rows
open ProverAsm.Bus.X64.LayoutOf.DyingNext (cmp_eq add_eq mul_eq sub_eq and_eq)

@[expose] public section

/-- The elements of level `k`, for `n` leaves. -/
def numN : Nat → Nat → Nat
  | 0, n => n
  | 1, n => (n + 3) / 4
  | _, n => (n + 15) / 16

/-- The capacity of its buffer: a multiple of four. -/
def capN (k n : Nat) : Nat := (numN k n + 3) / 4 * 4

/-- The number of leaves of side `l`. -/
def lvL (l : Nat) : Sym := .var (18 + l)

/-- `1` if the last group is full. -/
def fullS (k l : Nat) : Sym := .ite (.cmp .ult .W64 (if k = 1 then .bin .and .W32 (if l = 2 then lvL l else .un .trunc .W32 (lvL l)) (.lit 3) else .bin .and .W32 (lvL l) (.lit 15)) (.lit 1)) (.lit 1) (.lit 0)

def numS : Nat → Nat → Sym
  | 0, l => lvL l
  | k + 1, l => .bin .sub .W64 (.bin .sub .W64 (.bin .shr .W64 (lvL l) (.lit (2 * (k + 1)))) (.lit 18446744073709551615)) (fullS (k + 1) l)

def capS (k l : Nat) : Sym := .bin .and .W64 (.bin .add .W64 (numS k l) (.lit 3)) (.lit (if k = 0 then 18446744073709551612 else if k = 1 then 9223372036854775804 else 4611686018427387900))

/-- The length that the code stores: the lesser of the number and the capacity. -/
def lenS (k l : Nat) : Sym := if k = 0 then .ite (.cmp .ult .W64 (numS k l) (capS k l)) (numS k l) (capS k l) else .ite (.not (.cmp .ult .W64 (numS k l) (capS k l))) (capS k l) (numS k l)

/-- The buffer's bytes. -/
def sizeS (k l : Nat) : Sym := .bin .add .W64 (.bin .mul .W64 (capS k l) (.lit 8)) (.bin .mul .W64 (.bin .mul .W64 (capS k l) (.lit 8)) (.lit 2))

/-- The three words of a `Vec` at `o`: buffer `3 k + l`. -/
def vecW (o k l : Nat) : List Write := [fw o (capS k l), fw (o + 8) (.var (21 + (3 * k + l))), fw (o + 16) (lenS k l)]

def levTmpl (i : Nat) (regs : List (Reg64 × Sym)) (words : List Write) (ret : Nat) : Cut2 where
  i := i
  rs := [(17, 2536)]
  regs := (.rsp, .ptr 0 8) :: regs
  words := words
  ret := ret

/-- The words that the stretch reads: the sides' numbers of leaves, the number and the address of the `LeafBlock`s. -/
def levW0 : List Write := [fw 1112 (lvL 0), fw 1120 (lvL 1), fw 1128 (lvL 2), fw 16 (.var 15), fw 656 (.var 16)]

/-- The `Vec`s of the first `n` levels, at their places. -/
def levDone (n : Nat) : List Write := (List.range n).flatMap fun k ↦ (List.range 3).flatMap fun l ↦ vecW (levOff k + 24 * l) k l

/-- The words when `j` buffers are stored: the levels that are whole, then those of the next level at `272`. -/
def levWords (j : Nat) : List Write := levW0 ++ [fw 64 (lvL 2)] ++ levDone (j / 3) ++ (List.range (j % 3)).flatMap fun l ↦ vecW (272 + 24 * l) (j / 3) l

/-- The registers that the code keeps across allocation `j`. -/
def levRegs : Nat → List (Reg64 × Sym)
  | 0 => [(.r13, capS 0 0), (.r12, lvL 0), (.r15, lvL 1), (.rbx, .lit 384307168202282325)]
  | 1 => [(.rbp, capS 0 1), (.r12, lvL 0), (.r15, lvL 1), (.rbx, .lit 384307168202282325)]
  | 2 => [(.rbp, capS 0 2), (.r12, lvL 0), (.r15, lvL 1)]
  | 3 => [(.rbx, capS 1 0), (.r13, numS 1 0), (.r12, lvL 0), (.r15, lvL 1)]
  | 4 => [(.rbx, capS 1 1), (.rbp, numS 1 1), (.r12, lvL 0), (.r15, lvL 1)]
  | 5 => [(.rbx, capS 1 2), (.rbp, numS 1 2), (.r12, lvL 0), (.r15, lvL 1)]
  | 6 => [(.rbx, capS 2 0), (.r13, numS 2 0), (.r15, lvL 1)]
  | 7 => [(.rbx, capS 2 1), (.r12, numS 2 1)]
  | _ => [(.rbx, capS 2 2), (.r12, numS 2 2)]

/-- The return of allocation `j`. -/
def levRet (j : Nat) : Nat := [1216, 1241, 1281, 1357, 1390, 1432, 1476, 1508, 1550].getD j 0

/-- Buffer `j` is in RAX. -/
def got (j : Nat) : Cut2 := levTmpl ([1222, 1251, 1318, 1363, 1396, 1439, 1482, 1513, 1567].getD j 0) ((.rax, .var (21 + j)) :: (if j = 3 ∨ j = 4 then [(.rcx, .lit 9223372036854775804)] else []) ++ levRegs j) (levWords j) (levRet (j + 1))

/-- The return of allocation `j`. A refusal goes to the level's call of `handle_error`. -/
def back (j : Nat) : Cut2 := levTmpl (levRet j) ((.rax, .var (21 + j)) :: levRegs j) (levWords j) ([1273, 1424, 1542].getD (j / 3) 0)

def src : Nat → Cut2
  | 0 => levTmpl 1195 [] levW0 (levRet 0)
  | j + 1 => got j

/-- **The levels have their buffers** (directive 1584). -/
def levEnd : Cut2 := levTmpl 1584 [(.r12, .var 16), (.rax, .bin .mul .W64 (.var 15) (.lit 88)), (.r13, .bin .add .W64 (.var 16) (.bin .mul .W64 (.var 15) (.lit 88)))] (levW0 ++ levDone 3) 0

/-- The cuts of this stretch: the returns, where a buffer is known, the exits of a capacity overflow. -/
def levCutsR : List Nat := [1216, 1222, 1241, 1251, 1281, 1318, 1357, 1363, 1390, 1396, 1432, 1439, 1476, 1482, 1508, 1513, 1550, 1567, 1584, 1204, 1265, 1348, 1416, 1467, 1534]

/-- What the stretch writes: the word of a return address, `64` and `136`, the `Vec`s at `272` and the levels'. By offsets in region 0. -/
def levLim : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 72, 80), (0, 144, 152), (0, 280, 344), (0, 744, 816), (0, 904, 976), (0, 984, 1056)]

/-- The symbol is not `0` (`b`) or is `0`, by a test of the code. -/
def tested (v : Sym) (b : Bool) (lf : Leaf) : Bool := lf.conds.contains (.cmp .eq .W64 (.bin .and .W64 v v) (.lit 0), !b) || lf.conds.contains (.not (.cmp .eq .W64 (.bin .and .W64 v v) (.lit 0)), b)

def frameOk (lf : Leaf) : Bool := lf.S.reg .rsp == some (.ptr 0 8) && writesWithin lf.S levLim

/-- The leaves of a walk from `src j`: the size is `0`, or the call, or a capacity overflow. -/
def skipLf (j : Nat) (lf : Leaf) : Bool := edgeWith (src j) (got j) (21 + j) (.lit 8) lf && tested (sizeS (j / 3) (j % 3)) false lf && frameOk lf

def callLf (j : Nat) (lf : Leaf) : Bool := callTo (src j) (back j) (21 + j) rustAllocLabel [] lf && tested (sizeS (j / 3) (j % 3)) true lf && lf.S.reg .rdi == some (sizeS (j / 3) (j % 3)) && lf.S.reg .rsi == some (.lit 8) && writesWithin lf.S levLim

def overLf (j : Nat) (lf : Leaf) : Bool :=
  let lt := SBool.cmp .ult .W64 (capS (j / 3) (j % 3)) (.lit 384307168202282325)
  let eq := SBool.cmp .eq .W64 (capS (j / 3) (j % 3)) (.lit 384307168202282325)
  (lf.conds.contains (.or lt eq, false) || lf.conds.contains (.and (.not lt) (.not eq), true)) && (match lf.stop with | .at _ => true | _ => false)

/-- The leaves of a walk from `back j`: the buffer is new, or the allocation was refused. -/
def newLf (j : Nat) (lf : Leaf) : Bool := edgeTo (back j) (got j) (22 + j) lf && tested (.var (21 + j)) true lf && frameOk lf

def nullLf (j : Nat) (lf : Leaf) : Bool := lf.stop == .call rawVecHandleErrorLabel (back j).ret && tested (.var (21 + j)) false lf && lf.S.reg .rdi == some (.lit 8)

/-- Each leaf of the walk from `A` is as `p` says. -/
def leavesOk (A : Cut2) (p : Leaf → Bool) : Bool := match run balanceCode jumpTargets levCutsR A.i A.S with
  | some lv => lv.all p
  | none => false

/-- The template has only words of the frame. -/
def wordsOk (A : Cut2) : Bool := A.words.all fun w ↦ w.r == 0 && w.n == 8 && Nat.ble 8 w.off

end

public section

theorem leavesOk_run {A : Cut2} {p : Leaf → Bool} (h : leavesOk A p = true) : ∃ lv, run balanceCode jumpTargets levCutsR A.i A.S = some lv ∧ ∀ lf ∈ lv, p lf = true := by
  unfold leavesOk at h
  split at h
  · rename_i lv hw
    exact ⟨lv, hw, List.all_eq_true.mp h⟩
  · cases h

theorem walk_src : ∀ j < 9, leavesOk (src j) (fun lf ↦ skipLf j lf || callLf j lf || overLf j lf) = true := by decide +kernel

theorem walk_back : ∀ j < 9, leavesOk (back j) (fun lf ↦ newLf j lf || nullLf j lf) = true := by decide +kernel

theorem walk_end : leavesOk (got 8) (fun lf ↦ edgeTo (got 8) levEnd 30 lf && frameOk lf) = true := by decide +kernel

theorem src_ret : ∀ j < 9, (src j).ret = (back j).i ∧ (back j).i = (back j).i - 1 + 1 ∧ ((back j).i - 1, some rustAllocLabel) ∈ callsIn balanceCode 0 balanceCode.length := by decide +kernel

theorem one_of {i : Nat} {regs : List (Reg64 × Sym)} {words : List Write} {ret : Nat} (h : wordsOk (levTmpl i regs words ret) = true) : OneRegion (levTmpl i regs words ret) 2456 64 where
  rs := rfl
  vregs := rfl
  mod := rfl
  bounds := ⟨[], rfl, fun _ h ↦ absurd h List.not_mem_nil⟩
  aliases := rfl
  labels := rfl
  words w hw := by
    have := List.all_eq_true.mp h w hw
    simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at this
    exact ⟨this.1.1, this.1.2, this.2⟩

theorem one_got : ∀ j < 9, OneRegion (got j) 2456 64 := fun j hj ↦ one_of ((by decide +kernel : ∀ j < 9, wordsOk (got j) = true) j hj)

theorem one_back : ∀ j < 9, OneRegion (back j) 2456 64 := fun j hj ↦ one_of ((by decide +kernel : ∀ j < 9, wordsOk (back j) = true) j hj)

theorem one_src : ∀ j < 9, OneRegion (src j) 2456 64
  | 0, _ => one_of (by decide +kernel)
  | j + 1, h => one_got j (by omega)

theorem one_end : OneRegion levEnd 2456 64 := one_of (by decide +kernel)

/-! ## The values -/

theorem numN_le (k n : Nat) : numN k n ≤ n + 1 := by
  unfold numN
  split <;> omega

theorem numN_cap (k n : Nat) : numN k n ≤ capN k n ∧ capN k n ≤ n + 4 := by
  have := numN_le k n
  unfold capN
  omega

private theorem ult_eq (x y : BitVec 64) : CmpOp.apply .ult .W64 x y = decide (x.toNat < y.toNat) := by
  simp [CmpOp.apply, BitVec.ult]

/-- The mask that clears the two low bits, below `2^m`. -/
private theorem and_hi {x c : BitVec 64} {m : Nat} (hc : ∀ i < 64, c.getLsbD i = decide (2 ≤ i ∧ i < m)) (hx : x.toNat < 2 ^ m) : (x &&& c).toNat = x.toNat / 4 * 4 := by
  have e : x &&& c = (x >>> 2) <<< 2 := by
    refine BitVec.eq_of_getLsbD_eq fun i hi ↦ ?_
    rw [BitVec.getLsbD_and, hc i hi, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    by_cases h2 : i < 2
    · simp [h2, show ¬ 2 ≤ i by omega]
    · by_cases hm : i < m
      · simp [hi, h2, hm, show 2 ≤ i by omega, show 2 + (i - 2) = i by omega]
      · have : x.getLsbD i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))
        simp [hm, h2, show 2 + (i - 2) = i by omega, this]
  have := x.isLt
  rw [e, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  exact Nat.mod_eq_of_lt (by omega)

private theorem low_mod (x : BitVec 64) : (BinOp.apply .and .W32 x (BitVec.ofNat 64 3)).toNat = x.toNat % 4 ∧ (BinOp.apply .and .W32 x (BitVec.ofNat 64 15)).toNat = x.toNat % 16 := by
  constructor
  · simp [BinOp.apply, ext, low, Width.bits]
    rw [show (3 : Nat) = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  · simp [BinOp.apply, ext, low, Width.bits]
    rw [show (15 : Nat) = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega

private theorem trunc_mod (x : BitVec 64) : (UnOp.apply .trunc .W32 x).toNat = x.toNat % 2 ^ 32 := by
  simp [UnOp.apply, ext, low, Width.bits]
  omega

private theorem shr_div (x : BitVec 64) {s : Nat} (hs : shiftCount .W64 (BitVec.ofNat 64 s) = s) : (BinOp.apply .shr .W64 x (BitVec.ofNat 64 s)).toNat = x.toNat / 2 ^ s := by
  simp [BinOp.apply, ext, low, Width.bits, Nat.shiftRight_eq_div_pow, hs]

section
variable [Kraken.Labels] {env : Env} {k l : Nat} (hx : (env.vars (18 + l)).toNat < 2 ^ 40)
include hx

omit hx in
theorem full_eval (hk : k = 1 ∨ k = 2) : ((fullS k l).eval env).toNat = if (env.vars (18 + l)).toNat % 2 ^ (2 * k) = 0 then 1 else 0 := by
  have key : ∀ (z : BitVec 64) (r : Nat), z.toNat = r → ((if CmpOp.apply .ult .W64 z (BitVec.ofNat 64 1) = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0).toNat = if r = 0 then 1 else 0) := fun z r h ↦ by
    rw [ult_eq, h]
    by_cases h0 : r = 0 <;> simp [h0]
  rcases hk with rfl | rfl
  · by_cases hl : l = 2
    · simp only [fullS, hl, ite_true, lvL, Sym.eval, SBool.eval]
      exact key _ _ (low_mod _).1
    · simp only [fullS, hl, ite_true, ite_false, lvL, Sym.eval, SBool.eval]
      refine key _ _ ((low_mod _).1.trans ?_)
      rw [trunc_mod]
      omega
  · simp only [fullS, lvL, Sym.eval, SBool.eval, show ¬ (2 : Nat) = 1 by decide, ite_false]
    exact key _ _ (low_mod _).2

theorem num_eval (hk : k < 3) : ((numS k l).eval env).toNat = numN k (env.vars (18 + l)).toNat := by
  have key : ∀ s, (s = 1 ∨ s = 2) → (BinOp.apply .sub .W64 (BinOp.apply .sub .W64 (BinOp.apply .shr .W64 (env.vars (18 + l)) (BitVec.ofNat 64 (2 * s))) (BitVec.ofNat 64 18446744073709551615)) ((fullS s l).eval env)).toNat =
      (env.vars (18 + l)).toNat / 2 ^ (2 * s) + 1 - if (env.vars (18 + l)).toNat % 2 ^ (2 * s) = 0 then 1 else 0 := fun s hs ↦ by
    have h1 := shr_div (env.vars (18 + l)) (s := 2 * s) (by rcases hs with rfl | rfl <;> decide)
    have h2 := full_eval (env := env) (l := l) hs
    have h3 : (env.vars (18 + l)).toNat / 2 ^ (2 * s) ≤ (env.vars (18 + l)).toNat := Nat.div_le_self _ _
    rw [sub_eq, sub_eq, BitVec.toNat_sub, BitVec.toNat_sub, h1, h2]
    generalize (env.vars (18 + l)).toNat / 2 ^ (2 * s) = x at h3 ⊢
    split <;> simp only [BitVec.toNat_ofNat] <;> omega
  match k, hk with
  | 0, _ => rfl
  | 1, _ =>
    refine (key 1 (.inl rfl)).trans ?_
    simp only [numN]
    split <;> omega
  | 2, _ =>
    refine (key 2 (.inr rfl)).trans ?_
    simp only [numN]
    split <;> omega

theorem cap_eval (hk : k < 3) : ((capS k l).eval env).toNat = capN k (env.vars (18 + l)).toNat := by
  have hn := num_eval hx hk
  have hle := numN_le k (env.vars (18 + l)).toNat
  have h3 : ((numS k l).eval env + BitVec.ofNat 64 3).toNat = numN k (env.vars (18 + l)).toNat + 3 := by
    rw [BitVec.toNat_add, hn, BitVec.toNat_ofNat]
    omega
  unfold capN
  rw [← h3]
  simp only [capS, Sym.eval, add_eq, and_eq]
  match k, hk with
  | 0, _ => exact and_hi (m := 64) (by decide) (by omega)
  | 1, _ => exact and_hi (m := 63) (by decide) (by omega)
  | 2, _ => exact and_hi (m := 62) (by decide) (by omega)

theorem len_eval (hk : k < 3) : ((lenS k l).eval env).toNat = numN k (env.vars (18 + l)).toNat := by
  have h1 := num_eval hx hk
  have h2 := cap_eval hx hk
  have h3 := (numN_cap k (env.vars (18 + l)).toNat).1
  unfold lenS
  split
  · simp only [Sym.eval, SBool.eval, ult_eq, h1, h2, decide_eq_true_eq]
    split <;> omega
  · simp only [Sym.eval, SBool.eval, ult_eq, h1, h2, Bool.not_eq_true', decide_eq_false_iff_not]
    split <;> omega

theorem size_eval (hk : k < 3) : ((sizeS k l).eval env).toNat = 24 * capN k (env.vars (18 + l)).toNat := by
  have h2 := cap_eval hx hk
  have h3 := (numN_cap k (env.vars (18 + l)).toNat).2
  simp only [sizeS, Sym.eval, add_eq, mul_eq, BitVec.toNat_add, BitVec.toNat_mul, h2, BitVec.toNat_ofNat]
  omega

/-- **No capacity overflow.** -/
theorem no_over (hk : k < 3) : (SBool.cmp .ult .W64 (capS k l) (.lit 384307168202282325)).eval env = true := by
  have h2 := cap_eval hx hk
  have h3 := (numN_cap k (env.vars (18 + l)).toNat).2
  simp only [SBool.eval, Sym.eval, ult_eq, h2, decide_eq_true_eq, BitVec.toNat_ofNat]
  omega

end

/-- What a test says. -/
theorem tested_eval [Kraken.Labels] {env : Env} {v : Sym} {b : Bool} {lf : Leaf} (h : tested v b lf = true) (hc : CondsOk env lf.conds) : decide (v.eval env ≠ 0) = b := by
  simp only [tested, Bool.or_eq_true] at h
  rcases h with h | h
  all_goals
    have h' := mem_of_allOf hc (List.contains_iff_mem.mp h)
    simp only [SBool.eval, Sym.eval, ProverAsm.Bus.X64.LayoutOf.DyingNext.and_self, cmp_eq] at h'
    revert h'
    cases b <;> simp

/-- A capacity overflow does not happen. -/
theorem over_false [Kraken.Labels] {env : Env} {j : Nat} {lf : Leaf} (hj : j < 9) (hx : (env.vars (18 + j % 3)).toNat < 2 ^ 40) (h : overLf j lf = true) (hc : CondsOk env lf.conds) : False := by
  have h0 := no_over hx (k := j / 3) (l := j % 3) (by omega)
  simp only [overLf, Bool.and_eq_true, Bool.or_eq_true] at h
  rcases h.1 with h | h
  all_goals
    have h' := mem_of_allOf hc (List.contains_iff_mem.mp h)
    rw [SBool.eval] at h'
  · rw [h0] at h'
    cases h'
  · rw [SBool.eval, h0] at h'
    cases h'

#guard_axioms walk_src
#guard_axioms size_eval

end

end ProverAsm.Bus.X64.Balance.CutState
