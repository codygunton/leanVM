module

public import ProverX64V3Clmul.Whir.FoldMsg.Task.Walks
public import ProverX64V3Clmul.Whir.Slots.Kit
public import ProverX64V3Clmul.Whir.Slots.Vals
public import ProverX64V3Clmul.Whir.RoundMsg.Contract
public import ProverX64V3Clmul.KeccakGkr.RowsSums.Stage
import all ProverX64V3Clmul.Whir.FoldMsg.Task.Walks

/-!
# `fold_and_msg_lsb`'s chunk closure: what the kernel checks of the walks (x86-64)

`S…` are the leaf states of a text that the code has twice, `r…` its walks; `g…` the ghosts that the edges set and `k…` the edges' checks, `c…` those of the calls. The values of the
ghosts are in `vL`, `vC`, `vH`, `vI`; `lineOk` is a line of a loop.
-/

namespace ProverX64V3Clmul.Whir.FoldMsg.Task

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.Slots
open ProverX64V3Clmul.KeccakGkr.RowsSums (edgeC mkσG)
open ProverX64V3Clmul.Whir.FoldAndMsgLsbClosure0
open ProverX64V3Clmul.Whir.RoundMsg (dotsSym)

set_option Elab.async false

public section

@[expose] section

def jt : List (Nat × Nat) := jumpTable FoldAndMsgLsbClosure0.code

/-- The inner closure's symbol. -/
def stageSym : Label := "_RNCNCNvNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul4whir16fold_and_msg_lsb00B7_"

noncomputable def SC (h : Bool) : SState := if h then wC1.S0 else wC0.S0
noncomputable def SH0 (h : Bool) : SState := if h then wH1.S0 else wH0.S0
noncomputable def SH1 (h : Bool) : SState := if h then wH1.S1 else wH0.S1
noncomputable def SJ (h : Bool) : SState := if h then wJ1.S0 else wJ0.S0
noncomputable def SI (h : Bool) : SState := if h then wI1.S0 else wI0.S0

/-- The number of stages. -/
def totS : Sym := .bin .shr .W64 (.bin .add .W64 (.var 8) (.lit 255)) (.lit 8)
/-- The stage's elements, `256` or those left. -/
def leftS : Sym := .bin .sub .W64 (.var 8) (.var 65)
def cntS : Sym := .ite (.not (.cmp .ult .W64 leftS (.lit 256))) (.lit 256) leftS
/-- The rest's whole lines. -/
def linesS : Sym := .bin .and .W64 (.var 76) (.lit 18446744073709551552)
def noLine : SBool := .cmp .eq .W64 linesS (.lit 0)
/-- The flag is not set. -/
def plainS : SBool := .cmp .eq .W8 (.un (.bytes 0 1) .W64 (.var 36)) (.lit 0)
/-- A line is not the last. -/
def moreS : SBool := .cmp .ult .W64 (.bin .add .W64 (.lit 64) (.reg .rsi)) (.reg .rax)

/-! ## The ghosts that the edges set -/

noncomputable def gL0 : List (Nat × Sym) := mkσG 55 cL wE.S1
noncomputable def gCC (h : Bool) : List (Nat × Sym) := mkσG 55 (cC h) (if h then wL.S3 else wL.S2)
noncomputable def gH0 : List (Nat × Sym) := mkσG 55 (cH false) wR1.S1
noncomputable def gH1 : List (Nat × Sym) := mkσG 55 (cH true) wK0.S1
noncomputable def gHJ (h : Bool) : List (Nat × Sym) := mkσG 55 (cJ h) (SH0 h)
noncomputable def gHI (h : Bool) : List (Nat × Sym) := mkσG 55 (cI h) (SH1 h)
noncomputable def gAL : List (Nat × Sym) := mkσG 55 cL wA.S0
noncomputable def gAF : List (Nat × Sym) := mkσG 55 cF wA.S0

/-- The cut before the `memcpy` that starts a copy, its leaf there, and the ghosts of the cut after it. -/
def cB (h : Bool) : Cut2 := if h then cK false else cR true
noncomputable def SB (h : Bool) : SState := if h then wK0.S1 else wR1.S1
noncomputable def gH (h : Bool) : List (Nat × Sym) := if h then gH1 else gH0

/-- A call's results: a stage's sums. -/
def resW : List (Nat × Nat × Nat) := (List.range 12).map fun i ↦ (0, 320 + 8 * i, 120 + i)
/-- Where the callee writes: the sums, and the buffers. -/
def outL (h : Bool) : List (Nat × Nat × Nat) := [(0, 320, if h then 12704 else 416)]
/-- The return address that a call pushes. -/
def dirtyR : List (Nat × Nat × Nat) := [(0, 0, 24)]
def dirtyO : List (Nat × Nat × Nat) := [(0, 0, 12752), (5, 0, 96)]

/-- The bytes below the three pushed words that a call of `memcpy` may write. -/
def dirtyM : List (Nat × Nat × Nat) := [(0, 0, 16)]

/-! ## The values of the ghosts -/

def add (a b : Sym) : Sym := .bin .add .W64 a b
def mul (a : Sym) (n : Nat) : Sym := .bin .mul .W64 a (.lit n)
def x3 (a : Sym) : Sym := add a (mul a 2)
/-- The first byte of the line of `a`. -/
def lineS (a : Sym) : Sym := .bin .and .W64 a (.lit 18446744073709551552)
/-- The bytes of a stage, counted from the words left. -/
def byteS : Sym := x3 (.bin .shl .W32 (.ite (.cmp .ult .W64 (.var 60) (.lit 256)) (.var 60) (.lit 256)) (.lit 3))
def elS : Sym := add baseS (.var 65)
def offB : Sym := add (mul (.var 65) 8) (mul (mul (.var 65) 8) 2)
def vC (h : Bool) : List (Nat × Sym) :=
  [(73, cntS), (59, add elS elS), (56, add (add cntS elS) (add cntS elS))] ++ if h then
    [(71, mns byteS (add (.var 64) (lineS (.var 63)))), (72, mns byteS (add (.var 62) (lineS (.var 61))))] else [(57, add (.var 2) offB), (58, add (.var 9) offB)]

/-- The place of a copy, and its bytes. -/
def dS (h : Bool) : Sym := if h then add (.var 9) (mul (.var 78) 8) else add (.var 2) (mul (x3 (.var 65)) 8)
def bS (h : Bool) : Sym := if h then .var 75 else x3 (.bin .shl .W64 (.var 73) (.lit 3))
/-- Those before the first line. -/
def fstS (h : Bool) : Sym := mns (bS h) (.bin .sub .W64 (lineS (add (.lit 56) (dS h))) (dS h))
/-- The offset of a stage's elements in region `0`. -/
def bufO (h : Bool) : Nat := if h then 6560 else 416
def vH (h : Bool) : List (Nat × Sym) :=
  [(74, fstS h), (76, .bin .sub .W64 (bS h) (fstS h)), (79, dS h)] ++ if h then [] else [(75, bS false), (77, add (.var 73) (.var 65)), (78, x3 (.var 65))]
def frS (h : Bool) : Sym := .var (if h then 72 else 71)
def vI (h : Bool) : List (Nat × Sym) :=
  [(102, add (.var (if h then 69 else 70)) (frS h)), (103, add (frS h) (.ptr 0 (bufO h + 32 : Nat))), (104, add (frS h) (.var (if h then 68 else 67))), (105, linesS)]
/-- The bytes of a copy before the rest. -/
def orS : Sym := .bin .or .W64 (.var 105) (.var 74)

def negS (n : Nat) (a : Nat) : Sym := add (.lit (2 ^ 64 - n)) (.var a)
def upS (n : Nat) (a : Nat) : Sym := add (.lit n) (.var a)
def vL0 : List (Nat × Sym) :=
  [(60, .var 8), (61, add (.var 9) (.lit 56)), (62, .un .neg .W64 (.var 9)), (63, add (.var 2) (.lit 56)), (64, .un .neg .W64 (.var 2)), (65, .lit 0), (66, totS),
    (67, add (.var 2) (.lit 32)), (68, add (.var 9) (.lit 32)), (69, .var 9), (70, .var 2)]
def leftN : Sym := .bin .sub .W64 (.var 66) (.lit 1)
def vAL : List (Nat × Sym) :=
  [(60, negS 256 60), (61, upS 6144 61), (62, negS 6144 62), (63, upS 6144 63), (64, negS 6144 64), (65, upS 256 65), (66, leftN), (67, upS 6144 67), (68, upS 6144 68), (69, upS 6144 69),
    (70, upS 6144 70)]

/-- A line's leaf: the next line's offset, the other registers kept, the line written. -/
def lineOk (S : SState) : Bool :=
  decide (S.reg .rsi = some (.bin .add .W64 (.lit 64) (.reg .rsi))) &&
    ([Reg64.rax, .rcx, .rdx, .rbx, .rsp, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15].all fun q ↦ decide (S.reg q = some (.reg q))) && writesWithin S [(0, 0, 64)] &&
    (List.range 64).all fun i ↦ decide (findWrite 0 i S.mem = some (.load 1 (8 * (i / 8)) 8, i % 8))

end

/-! ## The walks of a text that the code has twice -/

theorem rC (h : Bool) : run code jt cuts (cC h).i (cC h).S = some [⟨[], SC h, .call stageSym (cR h).i⟩] := by cases h <;> [exact wC0; exact wC1]
theorem rH (h : Bool) : run code jt cuts (cH h).i (cH h).S = some [⟨[(noLine, true)], SH0 h, .at (cJ h).i⟩, ⟨[(noLine, false)], SH1 h, .at (cI h).i⟩] := by
  cases h <;> [exact wH0; exact wH1]
theorem rJ (h : Bool) : run code jt cuts (cJ h).i (cJ h).S = some [⟨[], SJ h, .call "memcpy" (cK h).i⟩] := by cases h <;> [exact wJ0; exact wJ1]
theorem rI (h : Bool) : run code jt cuts (lineI h) (sLine h) = some [⟨[(moreS, true)], SI h, .at (lineI h)⟩, ⟨[(moreS, false)], SI h, .at (lineO h)⟩] := by
  cases h <;> [exact wI0; exact wI1]

/-! ## The edges -/

theorem kEL : edgeC gL0 cE cL 5 wE.S1 dirtyF dirtyF [] = true := by decide +kernel
theorem kLC : ∀ h, edgeC (gCC h) cL (cC h) 5 (if h then wL.S3 else wL.S2) dirtyL dirtyL [] = true := by decide +kernel
theorem cCR : ∀ h, callOk2 [] [] resW (cC h) (cR h) 5 (SC h) dirtyR (outL h) [] = true := by decide +kernel
theorem kRA : edgeC [] (cR false) cA 5 wR0.S0 dirtyL dirtyL [] = true := by decide +kernel
theorem cBH : ∀ h, callOk2 (gH h) [] [] (cB h) (cH h) 5 (SB h) dirtyL dirtyM [] = true := by decide +kernel
theorem kHJ : ∀ h, edgeC (gHJ h) (cH h) (cJ h) 5 (SH0 h) dirtyL dirtyL [] = true := by decide +kernel
theorem kHI : ∀ h, edgeC (gHI h) (cH h) (cI h) 5 (SH1 h) dirtyL dirtyL [] = true := by decide +kernel
theorem cJK : ∀ h, callOk2 [] [] [] (cJ h) (cK h) 5 (SJ h) dirtyL dirtyM [] = true := by decide +kernel
theorem kKA : edgeC [] (cK true) cA 5 wK1.S0 dirtyL dirtyL [] = true := by decide +kernel
theorem kAL : edgeC gAL cA cL 5 wA.S0 dirtyL dirtyL [] = true := by decide +kernel
theorem kAF : edgeC gAF cA cF 5 wA.S0 dirtyL dirtyL cF.aliases = true := by decide +kernel
theorem kX : exitOk fsz cF.toCut wF.S0 (.var 16) dirtyO = true := by decide +kernel
theorem wI_ok : ∀ h, lineOk (SI h) = true := by decide +kernel

/-- The cuts' dirty bytes stay in the next cut's. -/
theorem cov : (∀ h, ((cC h).dirty ++ dirtyR ++ outL h).all (covered [] (exOf [] resW) (cC h) (cR h)) = true) ∧
    (∀ h, ((cB h).dirty ++ dirtyL ++ dirtyM).all (covered (gH h) (exOf [] []) (cB h) (cH h)) = true) ∧
      ∀ h, ((cJ h).dirty ++ dirtyL ++ dirtyM).all (covered [] (exOf [] []) (cJ h) (cK h)) = true := by decide +kernel

/-! ## The ghosts' values -/

theorem vL0_ok : valsC gL0 vL0 = true ∧ accC gL0 80 (fun _ ↦ .lit 0) = true := by decide +kernel
theorem vC_ok : ∀ h, valsC (gCC h) (vC h) = true := by decide +kernel
theorem vH_ok : ∀ h, valsC (gH h) (vH h) = true := by decide +kernel
theorem vI_ok : ∀ h, valsC (gHI h) (vI h) = true ∧ valsC (gHJ h) [(105, linesS)] = true := by decide +kernel
theorem vA_ok : valsC gAL vAL = true ∧ accC gAL 80 (fun i ↦ .bin .xor .W64 (.var (80 + i)) (.var (120 + i))) = true ∧
    accC gAF 80 (fun i ↦ .bin .xor .W64 (.var (80 + i)) (.var (120 + i))) = true := by decide +kernel

/-- No ghost below `55` changes, and an edge changes only the ghosts that it names. -/
theorem lows : [gL0, gCC false, gCC true, gH false, gH true, gHJ false, gHJ true, gHI false, gHI true, gAL, gAF].all (fun σ ↦ σ.all fun p ↦ decide (55 ≤ p.1)) = true := by decide +kernel
theorem only : (∀ h, (gCC h).all (fun p ↦ decide (p.1 ∈ (vC h).map (·.1))) = true) ∧ (∀ h, (gH h).all (fun p ↦ decide (p.1 ∈ (vH h).map (·.1))) = true) ∧
    (∀ h, (gHI h).all (fun p ↦ decide (102 ≤ p.1)) = true) ∧ ∀ h, (gHJ h).all (fun p ↦ decide (102 ≤ p.1)) = true := by decide +kernel

/-! ## The calls' arguments -/

theorem regsC_ok : ∀ h, (SC h).reg .rsp = some (.ptr 0 0) ∧ (SC h).reg .rdi = some (.ptr 0 320) ∧ (SC h).reg .rsi = some (.ptr 0 280) ∧ (SC h).reg .rcx = some (.var 73) ∧
    (SC h).reg .r9 = some (.var 73) ∧ (SC h).reg .rdx = some (if h then .ptr 0 416 else .var 57) ∧ (SC h).reg .r8 = some (if h then .ptr 0 6560 else .var 58) := by decide +kernel
theorem regsB_ok : ∀ h, (SB h).reg .rsp = some (.ptr 0 16) ∧ (SB h).reg .rdi = some (dS h) ∧ (SB h).reg .rsi = some (.ptr 0 (bufO h)) ∧ (SB h).reg .rdx = some (fstS h) := by decide +kernel
theorem regsJ_ok : ∀ h, (SJ h).reg .rsp = some (.ptr 0 16) ∧ (SJ h).reg .rdi = some (add orS (.var 79)) ∧ (SJ h).reg .rsi = some (add (.lit (bufO h - 24)) (add (.ptr 0 24) orS)) ∧
    (SJ h).reg .rdx = some (.bin .and .W32 (.var 76) (.lit 56)) := by decide +kernel
/-- The environment and the range that the inner closure finds on the stack. -/
theorem argW_ok : ∀ h, ((cC h).words.take 2 ++ keepW.drop 6).all (wordOk [] [] (cC h).toCut (cC h).toCut (SC h)) = true := by decide +kernel
/-- The sums that the function leaves. -/
theorem sumsF_ok : (List.range 12).all (fun i ↦ wordOk [] [] cF.toCut cF.toCut wF.S0 ⟨5, 8 * i, 8, .var (80 + i)⟩) = true := by decide +kernel

end

end ProverX64V3Clmul.Whir.FoldMsg.Task
