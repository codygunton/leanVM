module

public import ProverAsm.Runtime.X64.Eprint.WriterWalk
public meta import ProverAsm.Runtime.X64.Eprint.WriterWalk
public import ProverAsm.Runtime.X64.Fmt.NumCode
public meta import ProverAsm.Runtime.X64.Fmt.NumCode
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `<usize as Display>::fmt` for any writer: the walks

`Fmt/NumCode.lean` has the function's cuts for the text that it writes. Here only the place of the digits counts. Regions: `0` the frame, 48
bytes below the entry's RSP and the return address, the digits at `12` to `32`; read only, `1` the table of the pairs of digits and at the
entry `2` the number. `var 20` is the number and `var 21` what is left of it.

`L a` is the loop's head and `T a` the code after the loop, with `20 - a` digits written. `okL` and `okT` are what their leaves have.
-/

namespace ProverAsm.Runtime.Eprint.NumTo

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Eprint.Wr ProverAsm.Runtime.Hrk
open ProverX64V3Clmul.Runtime.FmtUsize
open ProverAsm.Runtime.X64.Fmt.Num (fUsize rE z16 isZ)
open ProverAsm.Runtime.X64.Fmt.Disp (padIntSym)

set_option Elab.async false

@[expose] public section

/-- A cut's state. -/
def cut (szs : List Nat) (regs : List (Reg64 × Sym)) (bds : List (Sym × Nat)) : SState := cutS 48 0 (200 :: szs) regs [(fmtDigitsLabel, 1)] bds [] []

/-- The registers of the body. -/
def body : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.rbp, .ptr 0 40), (.rdi, .ptr 1 0), (.r8, .var 20)]

/-- The first pair of a round. -/
def i1 : Sym := .bin .shr .W32 (.bin .mul .W32 (rE fUsize) (.lit 5243)) (.lit 19)

/-- The second pair. -/
def i2 : Sym := z16 (.bin .sub .W32 (rE fUsize) (.bin .mul .W32 i1 (.lit 100)))

/-- The pair after the loop. -/
def iU : Sym := z16 (.bin .sub .W32 (.var 21) (.bin .mul .W32 fUsize.uQ (.lit 100)))

/-- The registers that the function leaves. -/
def same (S : SState) : Bool := [.r12, .r13, .r14, .r15].all fun r ↦ decide (S.reg r = some (.reg r))

/-- A leaf of the loop's head: the head again, or the code after the loop, with four digits less to write. -/
def okL (a : Nat) (lf : Leaf) : Bool :=
  same lf.S && decide (lf.S.reg .rsi = some (.reg .rsi)) && decide (lf.S.reg .rsp = some (.ptr 0 8)) && decide (lf.S.reg .rbp = some (.ptr 0 40)) && decide (lf.S.reg .r8 = some (.var 20)) &&
    decide (lf.S.reg .rdi = some (.ptr 1 0)) && decide (lf.S.reg .rax = some (.lit (a - 4))) &&
      (decide (lf.conds = [(fUsize.loopC, true)]) && decide (lf.stop = .at 14) && decide (lf.S.reg .rcx = some fUsize.qE) &&
          decide (lf.S.reg .r9 = some (.lit 3777893186295716171)) ||
        decide (lf.conds = [(fUsize.loopC, false)]) && decide (lf.stop = .at 35) && decide (lf.S.reg .rdx = some fUsize.qE))

/-- A leaf of the code after the loop: the call of `pad_integral`, the text at the end of the digits; where all the digits are written, `a` is
`0`, the leaves for one more digit need not have this. -/
def okT (a : Nat) (lf : Leaf) : Bool :=
  same lf.S && decide (lf.stop = .call padIntSym 70) && decide (lf.S.reg .rsp = some (.ptr 0 0)) && decide (lf.S.reg .rdi = some (.reg .rsi)) &&
    decide (lf.S.reg .rsi = some (.lit 1)) && decide (lf.S.reg .rcx = some (.lit 0)) &&
      ((List.range 21).any (fun j ↦ decide (lf.S.reg .r8 = some (.ptr 0 (12 + j : Nat))) && decide (lf.S.reg .r9 = some (.lit (20 - j)))) ||
        decide (a = 0) && lf.conds.any fun c ↦ c == (fUsize.tC, false) || c == (isZ fUsize 20, true) || c == (isZ fUsize 21, false))

/-- A walk's leaves have `φ` and write the frame's digits and below only. -/
def okW (φ : Leaf → Bool) (j : Nat) : Option (List Leaf) → Bool
  | some lv => rets j lv && lv.all fun lf ↦ φ lf && writesWithin lf.S (limS [(0, 32)] [])
  | none => false

def L (a : Nat) : Option (List Leaf) :=
  run code jumpTargets [14, 35] 14 (cut [] (body ++ [(.rax, .lit a), (.rcx, .var 21), (.r9, .lit 3777893186295716171)]) [(i1, 100), (i2, 100)])

def T (a : Nat) : Option (List Leaf) := run code jumpTargets [] 35 (cut [] (body ++ [(.rax, .lit a), (.rdx, .var 21)]) [(iU, 100), (.bin .and .W32 (.var 21) (.lit 15), 16), (.bin .and .W32 fUsize.uQ (.lit 15), 16)])

sym_walk w0 := run code jumpTargets [14, 35] 0 (cut [8] [(.rsp, .ptr 0 48), (.rdi, .ptr 2 0)] [])
sym_walk w70 := run code jumpTargets [] 70 (cut [] [(.rsp, .ptr 0 8)] [])

theorem ckL : ∀ a ∈ [20, 16, 12, 8, 4], okW (okL a) 0 (L a) = true := by decide +kernel
theorem ckT : ∀ a ∈ [20, 16, 12, 8, 4, 0], okW (okT a) 70 (T a) = true := by decide +kernel

end

end ProverAsm.Runtime.Eprint.NumTo
