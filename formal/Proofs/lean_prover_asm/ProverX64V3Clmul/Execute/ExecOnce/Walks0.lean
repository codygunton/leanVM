module

public import ProverX64V3Clmul.Execute.ExecOnce.Cuts
public import ProverX64V3Clmul.Execute.ExecOnce.Jt
public meta import ProverX64V3Clmul.Execute.ExecOnce.Jt
public meta import ProverX64V3Clmul.Execute.ExecOnce.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteExecuteOnce
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.WalkCmd

/-!
# `execute_once` (x86-64): the walks of part P0 from its cuts (`ExecOnce.Cuts`)
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce

set_option Elab.async false

sym_walk wEnt := run code jt cuts0 entry.i entry.S
sym_walk wHeadI := run code jt cuts0 headI.i headI.S
sym_walk wHeadJ := run code jt cuts0 headJ.i headJ.S
sym_walk wCmp := run code jt cuts0 cmp.i cmp.S
sym_walk wFmt := run code jt cuts0 fmt.i fmt.S
sym_walk wErrNew := run code jt cuts0 errNew.i errNew.S
sym_walk wErrRet := run code jt cuts0 errRet.i errRet.S
sym_walk wRet := run code jt cuts0 ret.i ret.S

@[expose] public section

/-- The frame's range a leaf writes. -/
def lim0 : List (Nat × Nat × Nat) := [(0, 0, frameSize)]

/-- Entry `i`'s base with `i` the value `v`. -/
def iBase (v : Sym) : Sym :=
  .bin .add .W64 (.var Reg64.rdx.idx)
    (.bin .add .W64 (.bin .shl .W64 v (.lit 4)) (.bin .mul .W64 (.bin .shl .W64 v (.lit 4)) (.lit 2)))

/-- `x + c`. -/
def addc (x : Sym) (c : Nat) : Sym := .bin .add .W64 x (.lit c)

/-- Into the outer loop at `i = 1`. -/
def σI1 : List (Nat × Sym) := [(23, .lit 1), (24, .lit 48), (25, iBase (.lit 1))]

/-- The outer loop's next stream. -/
def σINext : List (Nat × Sym) :=
  [(23, addc (.var 23) 1), (24, addc (.var 24) 48), (25, iBase (addc (.var 23) 1))]

/-- Into the inner loop at `j = 0`. -/
def σJ0 : List (Nat × Sym) :=
  [(26, .lit 0), (27, .bin .add .W64 (.var Reg64.rdx.idx) (.lit 0)), (28, .load 10 16 8)]

/-- The inner loop's next stream. -/
def σJNext : List (Nat × Sym) :=
  [(26, addc (.var 26) 48), (27, .bin .add .W64 (.var Reg64.rdx.idx) (addc (.var 26) 48))]

end

public section

/-! ## The leaves at the next cut -/

/-- `main_frame`, from the entry on. -/
@[expose] def σMf : List (Nat × Sym) := [(30, .load 2 120 4)]

theorem ok_ent :
    edgeOk2 [(29, .lit 6)] entry errNew 10 wEnt.S0 lim0 = true ∧
    edgeOk2 σMf entry ok 10 wEnt.S1 lim0 = true ∧
    edgeOk2 (σMf ++ σI1) entry headI 10 wEnt.S2 lim0 = true := by
  decide +kernel

theorem cov_ent :
    (entry.dirty ++ lim0).all (covered [(29, .lit 6)] [] entry errNew) = true ∧
    (entry.dirty ++ lim0).all (covered σMf [] entry ok) = true ∧
    (entry.dirty ++ lim0).all (covered (σMf ++ σI1) [] entry headI) = true ∧
    writesWithin wEnt.S0 lim0 = true ∧ writesWithin wEnt.S1 lim0 = true ∧
    writesWithin wEnt.S2 lim0 = true := by
  decide +kernel

theorem ok_headI : edgeOk2 σJ0 headI headJ 11 wHeadI.S1 lim0 = true := by
  decide +kernel

theorem ok_headJ :
    edgeOk2 [] headJ ok 10 wHeadJ.S0 lim0 = true ∧
    edgeOk2 σINext headJ headI 10 wHeadJ.S0 lim0 = true ∧
    edgeOk2 σJNext headJ headJ 11 wHeadJ.S1 lim0 = true ∧
    callOk2 [] [(.rax, 29)] [] headJ cmp 12 wHeadJ.S2 lim0 [] [] = true := by
  decide +kernel

theorem ok_cmp :
    edgeOk2 [] cmp ok 10 wCmp.S0 lim0 = true ∧
    edgeOk2 σINext cmp headI 10 wCmp.S0 lim0 = true ∧
    edgeOk2 σJNext cmp headJ 11 wCmp.S1 lim0 = true ∧
    callOk2 [] [] [] cmp fmt 10 wCmp.S2 lim0 [(0, 1504, 1528)] [] = true := by
  decide +kernel

theorem ok_fmt : edgeOk2 [(29, .lit 5)] fmt errNew 10 wFmt.S0 lim0 = true := by
  decide +kernel

theorem ok_errNew : callOk2 [] [] [] errNew errRet 10 wErrNew.S0 lim0 [(1, 8, 112)] [] = true ∧
    (errNew.dirty ++ lim0 ++ [(1, 8, 112)]).all (covered [] [] errNew errRet) = true ∧
    wErrNew.S0.reg .rsp = some (.ptr 0 0) := by
  decide +kernel

/-- The leaf before the return writes the frame and the result's first word. -/
@[expose] def limR : List (Nat × Nat × Nat) := [(0, 0, frameSize), (1, 0, 8)]

theorem ok_errRet : edgeOk2 [] errRet ret 10 wErrRet.S0 limR = true ∧
    (errRet.dirty ++ limR).all (covered [] [] errRet ret) = true ∧
    (∀ i < 8, findWrite 1 (0 + i) wErrRet.S0.mem = some (.lit 18446744073709551614, i)) := by
  decide +kernel

theorem ok_ret : exitOk frameSize ret.toCut wRet.S0 (.var 16) lim0 = true := by
  decide +kernel

/-! ## The calls' arguments -/

/-- `fmt`'s leaf writes only the fault's tag at `1496`. -/
theorem fmt_writes : writesWithin wFmt.S0 [(0, 1496, 1500)] = true := by decide +kernel

theorem bcmp_rsp : wHeadJ.S2.reg .rsp = some (.ptr 0 0) := by decide +kernel
theorem bcmp_rdi : wHeadJ.S2.reg .rdi = some (.load 11 8 8) := by decide +kernel
theorem bcmp_rsi : wHeadJ.S2.reg .rsi = some (.load 10 8 8) := by decide +kernel
theorem bcmp_rdx : wHeadJ.S2.reg .rdx = some (.var 28) := by decide +kernel

/-- Entry `i`'s address as the walk forms it before `format_inner` (directive 72): `48 i` past the
witness, `(i + 2 i) << 4`. -/
@[expose] def entI : Sym :=
  .bin .add .W64 (.bin .shl .W64 (.bin .add .W64 (.var 23) (.bin .mul .W64 (.var 23) (.lit 2))) (.lit 4))
    (.var Reg64.rdx.idx)

/-- `format_inner`'s call from `cmp`: RDI the `String` at `1504`, RSI the template, RDX the one
argument at `808` (entry `i`'s address, then `<String as Display>::fmt`), the leaf's writes covered. -/
theorem fmt_call :
    wCmp.S2.reg .rsp = some (.ptr 0 0) ∧ wCmp.S2.reg .rdi = some (.ptr 0 1504) ∧
    wCmp.S2.reg .rsi = some (.label ".Lanon.fa7bb112913a791c48da4d7d7df50f96.467") ∧
    wCmp.S2.reg .rdx = some (.ptr 0 808) ∧
    (∀ i < 8, findWrite 0 (808 + i) wCmp.S2.mem = some (entI, i)) ∧
    (∀ i < 8, findWrite 0 (816 + i) wCmp.S2.mem = some (.label
      "_RNvXsq_NtCsgFX3jaOk65H_5alloc6stringNtB5_6StringNtNtCskADBYZwJmSU_4core3fmt7Display3fmt.294",
      i)) ∧
    (cmp.dirty ++ lim0 ++ [(0, 1504, 1528)]).all (covered [] (exOf [] []) cmp fmt) = true := by
  decide +kernel

/-- `ExecError::new`'s call from `errNew`: RDI the error one word into the result, RCX the fault at
`1496`, RSI the program, EDX `0`; the leaf writes only the return address. -/
theorem errNew_call :
    wErrNew.S0.reg .rdi = some (.ptr 1 8) ∧ wErrNew.S0.reg .rcx = some (.ptr 0 1496) ∧
    wErrNew.S0.reg .rsi = some (.ptr 2 0) ∧ wErrNew.S0.reg .rdx = some (.lit 0) ∧
    writesWithin wErrNew.S0 [(0, 0, 8)] = true := by
  decide +kernel

end

end ProverX64V3Clmul.Execute.ExecOnce
