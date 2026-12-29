module

public import ProverX64V3Clmul.Pool.GPowers.Trampoline
public meta import ProverX64V3Clmul.Pool.Basic
public meta import ProverX64V3Clmul.Pool.GPowers.Fill
public import Bridge.ProverX64V3Clmul.Code.Witness.SplitStackClosure3Closure0
public meta import Bridge.ProverX64V3Clmul.Code.Witness.SplitStackClosure3Closure0

/-!
# The pad tail's trampoline, run by the symbolic executor (x86-64)

The trampoline of `split_stack`'s pad tail (`SplitStackClosure3Closure0`), its blocks:
- `b0`, `b1`: the prologue (five pushes), `start ≥ stop` to the epilogue (`L10`, `b13`), then `stop` to RBX, `start`
  to R14, the environment's word `e` to R15 and `memset`'s address (its GOT slot) to R12, and a jump to the task
  loop (`L2`, `b4`); run in the environment of the frame (region 0, the 40 bytes below RSP and the return address),
  the environment's word (region 1, at RDI) and `memset`'s GOT slot (region 2);
- the task's head (`b4`, `b5`, then `b6` and `b7` or `b9`, then `b10`): the view's width `w`, its length `n`, the task
  count `⌈n / w⌉` by a 64- or 32-bit `div` (followed by `step_div`, between the slices the executor runs), the
  chunk's first slot `w t` and the slots left `n - w t`; run in the environment of the word at `e + 8` (region 0) and
  the view (region 1), read-only;
- the call (`b11`): `memset(base + 8 w t, 0, 8 min (n - w t) w)` through R12; run in the environment of the view
  (region 0) and the return address's slot (region 1);
- the loop's end (`b12`, `L9`, `b3`): the next task, or the epilogue (`b13`).
-/

namespace ProverAsm.Layout.X64.Build.Jobs.PadTail

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool ProverX64V3Clmul.Witness.SplitStackClosure3Closure0
open ProverX64V3Clmul.Pool.GPowers (keepsAll noneS)

@[expose] public section

/-- At the entry: region 0 the frame (RSP at its offset 40), region 1 the word at RDI, region 2 `memset`'s GOT slot,
which holds `memset`'s address; both read-only. -/
def entryS : SState :=
  (initRo [1, 2] [48, 8, 8] [(.rsp, .ptr 0 40), (.rdi, .ptr 1 0)] [] []
      [(.label "memset@GOTPCREL", 2, 0)]).withKnownBytes
    2 0 8 (.label "memset")

/-- At the task loop's head: region 0 the word at `e + 8` (R15 is `e`), region 1 the view at it. -/
def headS : SState :=
  initRo [0, 1] [8, 24] [(.r15, .ptr 0 (-8))] [] [] [(.load 0 0 8, 1, 0)]

/-- After `div`: RAX and RDX the environment's variables `0` (quotient) and `1` (remainder). -/
def divS (S : SState) : SState :=
  ((S.setReg .rax (some (.var 0))).setReg .rdx (some (.var 1))).setFlags unknownFlags

/-- At the call: region 0 the view (R8), read-only, region 1 the return address's slot, 8 bytes below RSP; R12 `memset`.
-/
def callS : SState := initRo [0] [24, 8] [(.r8, .ptr 0 0), (.rsp, .ptr 1 8), (.r12, .label "memset")]

/-- The view's width, length and base, and the view's address (`headS`). -/
def wS : Sym := .load 1 8 8
def nS : Sym := .load 1 16 8
def viewS : Sym := .load 0 0 8

/-- The task count `q + 1 - [r = 0]` from the quotient and the remainder. -/
def cntS : Sym :=
  .bin .sub .W64 (.bin .sub .W64 (.var 0) (.lit 18446744073709551615))
    (.ite (.cmp .ult .W64 (.var 1) (.lit 1)) (.lit 1) (.lit 0))

/-- The chunk's first slot `w t`. -/
def offS : Sym := .bin .mul .W64 wS (.reg .r14)

/-- The registers the head keeps, each its atom. -/
def headKept : List Reg64 := [.rbx, .rbp, .r12, .r13, .r14, .rsp]

/-- The prologue's pushes, from the frame's offset 0: RAX, RBX, R12, R14, R15. -/
def pushes : List Write :=
  [⟨0, 0, 8, .reg .rax⟩, ⟨0, 8, 8, .reg .rbx⟩, ⟨0, 16, 8, .reg .r12⟩, ⟨0, 24, 8, .reg .r14⟩,
    ⟨0, 32, 8, .reg .r15⟩]

/-- At the epilogue: region 0 the frame (RSP at its offset 0). -/
def exitS : SState := init [48] [(.rsp, .ptr 0 0)]

end

set_option Elab.async false

sym_part p0 := exec b0 entryS
sym_part p1 := exec b1 p0.out
sym_part h4 := exec b4 headS
sym_part h5 := exec b5 h4.out
sym_part h6a := exec (slice b6 0 2) h5.out
sym_part h6b := exec (slice b6 3 4) (divS h6a.out)
sym_part h7 := exec b7 h6b.out
sym_part h10a := exec b10 h7.out
sym_part h9a := exec (slice b9 0 3) h5.out
sym_part h9b := exec (slice b9 4 4) (divS h9a.out)
sym_part h10b := exec b10 h9b.out
sym_part c11 := exec b11 callS
sym_part n12 := exec b12 noneS
sym_part n3 := exec b3 noneS
sym_part x13 := exec b13 exitS

public section

theorem p0_exit : p0.exit = .cond (.not (.cmp .ult .W64 (.reg .rsi) (.reg .rdx))) label_10 := by decide +kernel

theorem p1_out : p1.exit = .jump label_2 ∧ p1.out.reg .rbx = some (.reg .rdx) ∧
    p1.out.reg .r14 = some (.reg .rsi) ∧ p1.out.reg .r15 = some (.load 1 0 8) ∧
    p1.out.reg .r12 = some (.label "memset") ∧ p1.out.reg .rsp = some (.ptr 0 0) ∧
    keepsAll p1.out [.rbp, .r13] = true ∧ p1.out.mem = pushes := by decide +kernel

theorem h4_exit : h4.exit = .cond (.cmp .eq .W64 (.bin .and .W64 wS wS) (.lit 0)) label_11 := by decide +kernel

theorem h5_exit :
    h5.exit = .cond (.cmp .eq .W64 (.bin .shr .W64 (.bin .or .W64 nS wS) (.lit 32)) (.lit 0)) label_4 := by
  decide +kernel

theorem h6a_regs : h6a.exit = .fall ∧ h6a.out.reg .rax = some nS ∧ h6a.out.reg .rdx = some (.lit 0) ∧
    h6a.out.reg .rcx = some wS := by decide +kernel

theorem h6b_exit : h6b.exit = .cond (.not (.cmp .ult .W64 (.reg .r14) cntS)) label_9 := by decide +kernel

theorem h7_exit : h7.exit = .jump label_7 := by decide +kernel

theorem h9a_regs : h9a.exit = .fall ∧ h9a.out.reg .rax = some (.un .trunc .W32 nS) ∧
    h9a.out.reg .rdx = some (.lit 0) ∧ h9a.out.reg .rcx = some wS := by decide +kernel

theorem h9b_exit : h9b.exit = .cond (.not (.cmp .ult .W64 (.reg .r14) cntS)) label_9 := by decide +kernel

theorem h10a_out : h10a.exit = .cond (.cmp .eq .W64 nS offS) label_9 ∧ h10a.out.reg .rcx = some wS ∧
    h10a.out.reg .rsi = some (.bin .sub .W64 nS offS) ∧ h10a.out.reg .rdi = some offS ∧
    h10a.out.reg .r8 = some viewS ∧ h10a.out.reg .r15 = some (.ptr 0 (-8)) ∧
    keepsAll h10a.out headKept = true ∧ h10a.out.mem = [] := by decide +kernel

theorem h10b_out : h10b.exit = .cond (.cmp .eq .W64 nS offS) label_9 ∧ h10b.out.reg .rcx = some wS ∧
    h10b.out.reg .rsi = some (.bin .sub .W64 nS offS) ∧ h10b.out.reg .rdi = some offS ∧
    h10b.out.reg .r8 = some viewS ∧ h10b.out.reg .r15 = some (.ptr 0 (-8)) ∧
    keepsAll h10b.out headKept = true ∧ h10b.out.mem = [] := by decide +kernel

theorem c11_out : c11.exit = .call "memset" ∧
    c11.out.reg .rdi = some (.bin .add .W64 (.load 0 0 8) (.bin .shl .W64 (.reg .rdi) (.lit 3))) ∧
    c11.out.reg .rsi = some (.lit 0) ∧
    c11.out.reg .rdx = some (.bin .shl .W64
      (.ite (.cmp .ult .W64 (.reg .rsi) (.reg .rcx)) (.reg .rsi) (.reg .rcx)) (.lit 3)) ∧
    c11.out.reg .rsp = some (.ptr 1 0) ∧ c11.out.reg .r12 = some (.label "memset") ∧
    keepsAll c11.out [.rbx, .rbp, .r13, .r14, .r15] = true ∧
    c11.out.mem = [⟨1, 0, 8, .retAddr⟩] := by decide +kernel

theorem n12_out : n12.exit = .jump label_9 ∧ n12.out.mem = [] ∧
    keepsAll n12.out [.rbx, .rbp, .r12, .r13, .r14, .r15, .rsp] = true := by decide +kernel

theorem n3_out : n3.exit = .cond (.cmp .eq .W64 (.reg .rbx) (.bin .add .W64 (.reg .r14) (.lit 1))) label_10 ∧
    n3.out.reg .r14 = some (.bin .add .W64 (.reg .r14) (.lit 1)) ∧
    keepsAll n3.out [.rbx, .rbp, .r12, .r13, .r15, .rsp] = true ∧ n3.out.mem = [] := by decide +kernel

theorem x13_out : x13.exit = .ret (.load 0 40 8) ∧ x13.out.reg .rbx = some (.load 0 8 8) ∧
    x13.out.reg .r12 = some (.load 0 16 8) ∧ x13.out.reg .r14 = some (.load 0 24 8) ∧
    x13.out.reg .r15 = some (.load 0 32 8) ∧ x13.out.reg .rsp = some (.ptr 0 48) ∧
    keepsAll x13.out [.rbp, .r13] = true ∧ x13.out.mem = [] := by decide +kernel

end

end ProverAsm.Layout.X64.Build.Jobs.PadTail
