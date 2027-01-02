module

public import ProverX64V3Clmul.Whir.FoldMsg.Stage.Walks
public import ProverX64V3Clmul.Whir.Slots.Kit
public import ProverX64V3Clmul.Whir.Slots.Vals
public import ProverX64V3Clmul.KeccakGkr.RowsSums.Stage
import all ProverX64V3Clmul.Whir.FoldMsg.Stage.Walks
import ProverAsm.Heavy
public meta import ProverX64V3Clmul.KeccakGkr.RowsSums.Edge

/-!
# `fold_and_msg_lsb`'s inner closure: what the kernel checks of the walks (x86-64)

- `S…`: a half's leaf states, `w…` its walks for both halves; `g…` the ghosts that the edges set and `k…` the edges' checks;
- `netV`, `outP`, `storeO`, and `netS`, `storeM` for a single pair: the words of a block are the kernels' forms.
-/

namespace ProverX64V3Clmul.Whir.FoldMsg.Stage

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.Kernels ProverX64V3Clmul.Whir.Slots
open ProverX64V3Clmul.KeccakGkr.RowsSums (edgeC mkσG)
open ProverX64V3Clmul.Whir.Closure0Closure02
open ProverX64V3Clmul.Whir.ChunkWalk (sh2 shN)

set_option Elab.async false

public section

@[expose] section

def jt : List (Nat × Nat) := jumpTable Closure0Closure02.code

noncomputable def SV (h : Bool) : SState := if h then wV1.S0 else wV0.S0
noncomputable def SP (h : Bool) : SState := if h then wP1.S0 else wP0.S0
noncomputable def SO (h : Bool) : SState := if h then wO1.S0 else wO0.S0
noncomputable def ST0 (h : Bool) : SState := if h then wT1.S0 else wT0.S0
noncomputable def ST1 (h : Bool) : SState := if h then wT1.S1 else wT0.S1
noncomputable def SS (h : Bool) : SState := if h then wS1.S0 else wS0.S0
noncomputable def SM (h : Bool) : SState := if h then wM1.S0 else wM0.S0

/-- The cut after a half. -/
def cNX (h : Bool) : Cut2 := if h then cX else cN

/-! ## The ghosts that the edges set -/

def regS (S : SState) (r : Reg64) : Sym := (S.reg r).getD (.lit 0)

/-- A half's first block. -/
def first (h : Bool) : List (Nat × Sym) := [(55, .lit 0), (56, inA h), (57, oA h), (59, endS h)]
noncomputable def gV (h : Bool) : List (Nat × Sym) := mkσG 100 (cP h) (SV h)
noncomputable def gP (h : Bool) : List (Nat × Sym) := mkσG 100 (cO h) (SP h)
def gO : List (Nat × Sym) := [(55, add (.lit 192) (.var 55)), (56, add (.var 56) (.lit 384)), (57, add (.var 57) (.lit 192))]
noncomputable def gT (h : Bool) : List (Nat × Sym) :=
  [(56, add (regS (ST1 h) .rax) (.lit (2 ^ 64 - 40))), (57, add (regS (ST1 h) .rcx) (.lit (2 ^ 64 - 16))), (58, .lit 0), (62, regS (ST1 h) .rax), (64, regS (ST1 h) .rcx),
    (65, regS (ST1 h) (stopR h))]
noncomputable def gS (h : Bool) : List (Nat × Sym) := mkσG 100 (cM h) (SS h)
def gM : List (Nat × Sym) := [(56, add (.var 56) (.lit 48)), (57, add (.var 57) (.lit 24)), (58, add (.lit 24) (.var 58))]

def dirtyO (n : Nat) : List (Nat × Nat × Nat) := [(0, 0, 824), (7, 0, n)]

/-- The last pairs, the smaller of two counts. -/
def minT (h : Bool) : Sym := mns (.bin .and .W32 (.bin .shr .W32 (.un .trunc .W32 lenS) (.lit 1)) (.lit 7)) (low7 h)
/-- The blocks end at the block after the one at the ghost `55`. -/
def lastO : SBool := .not (.cmp .eq .W64 (.var 59) (add (.lit 192) (.var 55)))
def lastM : SBool := .not (.cmp .eq .W64 (.var 65) (add (.lit 24) (.var 58)))

end

/-! ## The walks of both halves -/

theorem rV (h : Bool) : run code jt cuts (cV h).i (cV h).S = some [⟨[], SV h, .at (cP h).i⟩] := by cases h <;> [exact wV0; exact wV1]
theorem rP (h : Bool) : run code jt cuts (cP h).i (cP h).S = some [⟨[], SP h, .at (cO h).i⟩] := by cases h <;> [exact wP0; exact wP1]
theorem rO (h : Bool) : run code jt cuts (cO h).i (cO h).S = some [⟨[(lastO, true)], SO h, .at (cV h).i⟩, ⟨[(lastO, false)], SO h, .at (cT h).i⟩] := by
  cases h <;> [exact wO0; exact wO1]
theorem rT (h : Bool) : run code jt cuts (cT h).i (cT h).S = some [⟨[(isZero (minT h), true)], ST0 h, .at (cNX h).i⟩, ⟨[(isZero (minT h), false)], ST1 h, .at (cS h).i⟩] := by
  cases h <;> [exact wT0; exact wT1]
theorem rS (h : Bool) : run code jt cuts (cS h).i (cS h).S = some [⟨[], SS h, .at (cM h).i⟩] := by cases h <;> [exact wS0; exact wS1]
theorem rM (h : Bool) : run code jt cuts (cM h).i (cM h).S = some [⟨[(lastM, true)], SM h, .at (cS h).i⟩, ⟨[(lastM, false)], SM h, .at (cNX h).i⟩] := by
  cases h <;> [exact wM0; exact wM1]

/-! ## The edges -/

theorem kE : edgeC (first false) cE (cV false) 6 wE.S4 dirtyF dirtyF (cV false).aliases = true := by decide +kernel
theorem kET : edgeC [] cE (cT false) 6 wE.S3 dirtyF dirtyF [] = true := by decide +kernel
theorem kN : edgeC (first true) cN (cV true) 6 wN.S3 dirtyF dirtyF (cV true).aliases = true := by decide +kernel
theorem kNT : edgeC [] cN (cT true) 6 wN.S2 dirtyF dirtyF [] = true := by decide +kernel
theorem kV : ∀ h, edgeC (gV h) (cV h) (cP h) 8 (SV h) dirtyF dirtyF [] = true := by decide +kernel
theorem kP : ∀ h, edgeC (gP h) (cP h) (cO h) 8 (SP h) dirtyF dirtyF [] = true := by decide +kernel
theorem kOV : ∀ h, edgeC gO (cO h) (cV h) 6 (SO h) (dirtyO 192) dirtyF (cV h).aliases = true := by decide +kernel
theorem kOT : ∀ h, edgeC gO (cO h) (cT h) 6 (SO h) (dirtyO 192) dirtyF [] = true := by decide +kernel
theorem kTX : ∀ h, edgeC [] (cT h) (cNX h) 6 (ST0 h) dirtyF dirtyF [] = true := by decide +kernel
theorem kTS : ∀ h, edgeC (gT h) (cT h) (cS h) 6 (ST1 h) dirtyF dirtyF (cS h).aliases = true := by decide +kernel
theorem kS : ∀ h, edgeC (gS h) (cS h) (cM h) 8 (SS h) dirtyF dirtyF [] = true := by decide +kernel
theorem kMS : ∀ h, edgeC gM (cM h) (cS h) 6 (SM h) (dirtyO 24) dirtyF (cS h).aliases = true := by decide +kernel
theorem kMX : ∀ h, edgeC gM (cM h) (cNX h) 6 (SM h) (dirtyO 24) dirtyF [] = true := by decide +kernel

/-! ## The words -/

/-- Limb `l` of `r`, and of the sum of the inputs `2 e` and `2 e + 1` at region `6`. -/
@[expose] def rL (l : Nat) : Sym := .var (35 + l)
@[expose] def dL (e l : Nat) : Sym := xo (.load 6 (48 * e + 8 * l) 8) (.load 6 (48 * e + 24 + 8 * l) 8)

/-- A product by a ghost has it first: the code has one the other way round. -/
@[expose] def turn : Sym → Sym
  | .bin .xor .W64 a b => .bin .xor .W64 (turn a) (turn b)
  | .bin .clmul .W64 a (.var j) => .bin .clmul .W64 (.var j) a
  | .bin .clmulhi .W64 a (.var j) => .bin .clmulhi .W64 (.var j) a
  | s => s

/-- **The block's words are the products' coefficients.** -/
theorem netV : ∀ h, ∀ e < 8, ∀ l < 3, acEq 3 (turn (sv (gV h) (150 + 6 * e + 2 * l))) (net l cl rL (dL e)) = true ∧
    acEq 3 (turn (sv (gV h) (150 + 6 * e + 2 * l + 1))) (net l ch rL (dL e)) = true := by decide +kernel

/-- **The block's outputs are the reductions plus the first inputs.** -/
theorem outP : ∀ h, ∀ e < 8, ∀ l < 3, acEq 3 (sv (gP h) (200 + 3 * e + l))
    (outV (sh4 [pS (4 * (e / 4)) l 1, pS (4 * (e / 4) + 1) l 1, pS (4 * (e / 4) + 2) l 1, pS (4 * (e / 4) + 3) l 1] (e % 4)) (pS e l 0) (pS e l 1)
      (xS (2 * e) l)) = true := by decide +kernel

/-- **The pair's words are the product's coefficients.** -/
theorem netS : ∀ h, ∀ l < 3, acEq 3 (sv (gS h) (150 + 2 * l)) (net l cl rL (dL 0)) = true ∧
    acEq 3 (sv (gS h) (150 + 2 * l + 1)) (net l ch rL (dL 0)) = true := by decide +kernel

/-- The pair's code has no product the other way round. -/
theorem turn_id : ∀ h, ∀ j, 150 ≤ j → j < 156 → turn (sv (gS h) j) = sv (gS h) j := by
  have : ∀ h, ∀ i < 6, turn (sv (gS h) (150 + i)) = sv (gS h) (150 + i) := by decide +kernel
  intro h j h1 h2
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h1
  exact this h i (by omega)

/-- **The first inputs' limbs.** -/
theorem loadV : ∀ h, ∀ e < 8, ∀ l < 3, sv (gV h) (100 + 3 * (2 * e) + l) = .load 6 (48 * e + 8 * l) 8 := by decide +kernel
theorem loadS : ∀ h, ∀ l < 3, sv (gS h) (100 + l) = .load 6 (8 * l) 8 := by decide +kernel

/-- **What a block writes.** -/
theorem storeO : ∀ h, stored (SO h) 7 192 (fun j ↦ oS (j / 3) (j % 3)) = true := by decide +kernel

/-- The pair's output: the two halves double a word in two ways. -/
@[expose] def outM (h : Bool) (l : Nat) : Sym :=
  if l = 2 then (if h then outA else outG) (shN (qS 2 1)) (qS 2 0) (qS 2 1) (xS 0 2) else outV (sh2 [qS 0 1, qS 1 1] l) (qS l 0) (qS l 1) (xS 0 l)

/-- **What a pair writes.** -/
theorem storeM : ∀ h, ∀ i < 24, (match findWrite 7 i (SM h).mem with | some (v, t) => acEq 4 v (outM h (i / 8)) && t == i % 8 | none => false) = true := by
  decide +kernel

/-- The edges give no ghost below `55`; those into a block's or a pair's code none below `100`. -/
theorem low55 : ∀ h, ((first h).all (fun p ↦ decide (55 ≤ p.1)) && gO.all (fun p ↦ decide (55 ≤ p.1)) && (gT h).all (fun p ↦ decide (55 ≤ p.1)) && gM.all (fun p ↦ decide (55 ≤ p.1))) = true := by decide +kernel
theorem lowG : (∀ h, (gV h).all (fun p ↦ decide (100 ≤ p.1)) = true) ∧ (∀ h, (gP h).all (fun p ↦ decide (200 ≤ p.1)) = true) ∧ ∀ h, (gS h).all (fun p ↦ decide (100 ≤ p.1)) = true := by
  decide +kernel

/-- The code's ways to compute the last pairs' places. -/
@[expose] def half' (h : Bool) : Sym := if h then .bin .shr .W64 (.bin .bzhi .W64 lenS (.lit 59)) (.lit 4) else .bin .bzhi .W64 halfS (.bin .merge .W8 (.reg .rax) (.lit 55))
@[expose] def tailX (h : Bool) : Sym := add (.lit 40) (add (xA h) (add (shl (x3 (half' h)) 7) (mul (x3 (.var 33)) 8)))
@[expose] def tailO (h : Bool) : Sym := add (.lit 16) (add (oA h) (shl (x3 (blocksS h)) 6))
theorem tailR : ∀ h, regS (ST1 h) .rax = tailX h ∧ regS (ST1 h) .rcx = tailO h ∧ regS (ST1 h) (stopR h) = x3 (.bin .shl .W32 (minT h) (.lit 3)) := by decide +kernel

/-- **The tail jump**: the caller's registers and `adjacent_dots`' arguments. -/
theorem endR : ([Reg64.rbx, .rbp, .r12, .r13, .r14, .r15].all fun q ↦ wX.S0.reg q == some (.var q.idx)) = true ∧ wX.S0.reg .rsp = some (.ptr 0 824) ∧
    wX.S0.reg .rdi = some (.var 5) ∧ wX.S0.reg .rsi = some (.var 3) ∧ wX.S0.reg .rdx = some (.var 2) ∧ wX.S0.reg .rcx = some (.var 8) ∧
      wX.S0.reg .r8 = some (.var 9) ∧ writesWithin wX.S0 dirtyF = true := by decide +kernel

end

end ProverX64V3Clmul.Whir.FoldMsg.Stage
