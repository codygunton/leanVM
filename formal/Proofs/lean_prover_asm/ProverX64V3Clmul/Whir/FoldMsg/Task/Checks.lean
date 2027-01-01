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

/-- A call's results: a stage's sums. -/
def resW : List (Nat × Nat × Nat) := (List.range 12).map fun i ↦ (0, 320 + 8 * i, 120 + i)
/-- Where the callee writes: the sums, and the buffers. -/
def outL (h : Bool) : List (Nat × Nat × Nat) := [(0, 320, if h then 12704 else 416)]
/-- The return address that a call pushes. -/
def dirtyR : List (Nat × Nat × Nat) := [(0, 0, 24)]
def dirtyO : List (Nat × Nat × Nat) := [(0, 0, 12752), (5, 0, 96)]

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
theorem cRH : callOk2 gH0 [] [] (cR true) (cH false) 5 wR1.S1 dirtyL [] [] = true := by decide +kernel
theorem kHJ : ∀ h, edgeC (gHJ h) (cH h) (cJ h) 5 (SH0 h) dirtyL dirtyL [] = true := by decide +kernel
theorem kHI : ∀ h, edgeC (gHI h) (cH h) (cI h) 5 (SH1 h) dirtyL dirtyL [] = true := by decide +kernel
theorem cJK : ∀ h, callOk2 [] [] [] (cJ h) (cK h) 5 (SJ h) dirtyL [] [] = true := by decide +kernel
theorem cKH : callOk2 gH1 [] [] (cK false) (cH true) 5 wK0.S1 dirtyL [] [] = true := by decide +kernel
theorem kKA : edgeC [] (cK true) cA 5 wK1.S0 dirtyL dirtyL [] = true := by decide +kernel
theorem kAL : edgeC gAL cA cL 5 wA.S0 dirtyL dirtyL [] = true := by decide +kernel
theorem kAF : edgeC gAF cA cF 5 wA.S0 dirtyL dirtyL cF.aliases = true := by decide +kernel
theorem kX : exitOk fsz cF.toCut wF.S0 (.var 16) dirtyO = true := by decide +kernel
theorem wI_ok : ∀ h, lineOk (SI h) = true := by decide +kernel

/-- The cuts' dirty bytes stay in the next cut's. -/
theorem cov : (∀ h, ((cC h).dirty ++ dirtyR ++ outL h).all (covered [] (exOf [] resW) (cC h) (cR h)) = true) ∧
    ((cR true).dirty ++ dirtyL ++ []).all (covered gH0 (exOf [] []) (cR true) (cH false)) = true ∧
      (∀ h, ((cJ h).dirty ++ dirtyL ++ []).all (covered [] (exOf [] []) (cJ h) (cK h)) = true) ∧
        ((cK false).dirty ++ dirtyL ++ []).all (covered gH1 (exOf [] []) (cK false) (cH true)) = true := by decide +kernel

end

end ProverX64V3Clmul.Whir.FoldMsg.Task
