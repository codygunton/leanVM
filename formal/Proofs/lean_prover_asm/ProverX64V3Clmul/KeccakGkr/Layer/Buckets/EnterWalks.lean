module

public import ProverX64V3Clmul.KeccakGkr.Layer.Buckets.Calls
public import ProverX64V3Clmul.KeccakGkr.Layer.Buckets.RowWalksState
public meta import ProverX64V3Clmul.KeccakGkr.Layer.Buckets.RowWalksState
public meta import ProverX64V3Clmul.KeccakGkr.Layer.Buckets.Calls
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverPartClosure1
import ProverAsm.Heavy
public meta import ProverAsm.Heavy

/-!
# The claim's entry and return, run by the symbolic executor (x86-64)

Region `0` is the frame with the word below it, `10760` bytes from `F - 8`: a call's return address goes there.

- `uEn` (`0 → 20`): the pushes, the frame, the call of `__tls_get_addr`. `uSl` (`20 → 39`, `75`): the worker's slot, empty or not.
- `uC1`, `uC2`, `uC3`: the calls of `calloc`; `uN1`, `uN2`, `uN3`: what follows each, and the way to `handle_error` (`uF1`, `uF2`, `uF3`) when it failed. `uN3` writes the slot.
- `uMk` (`75 → 84`): the masks. `uRt` (`1869`): the epilogue.
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.Buckets

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.KeccakGkr.ProverPartClosure1

@[expose] public section

/-- RSP after the pushes, its alignment and each `subq`, and at the call. -/
def fr1 : Sym := .bin .sub .W64 (.bin .and .W64 (.ptr 1 0) (.lit 18446744073709551584)) (.lit 4064)
def fr2 : Sym := .bin .sub .W64 fr1 (.lit 4096)
def fr3 : Sym := .bin .sub .W64 fr2 (.lit 2592)
def fr4 : Sym := .bin .sub .W64 fr3 (.lit 8)

/-- At the entry: region `0` the frame, `1` the pushes and the return address, `2` the closure's two words (RDI). -/
def enS : SState := initRo [2] [10760, 56, 16] [(.rsp, .ptr 1 48), (.rdi, .ptr 2 0)] [] []
  [(fr1, 0, 6696), (fr2, 0, 2600), (fr3, 0, 8), (fr4, 0, 0)]

/-- The worker's slot: `slots + (WORKER_ID << 7)`. -/
def slotA : Sym := .bin .add .W64 (.load 1 0 8) (.bin .shl .W64 (.bin .mul .W64 (.load 2 0 8) (.load 1 8 8)) (.lit 7))

/-- At `20`: the frame, the view (RBX), the worker's number, the closure's words (R15), the word of `run`, the slot. -/
def slS : SState := initRo [1, 2, 3, 4, 5] [10760, 24, 8, 16, 8, 72] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0), (.r15, .ptr 3 0)] [] []
  [(.bin .add .W64 (.reg .rax) (.label workerIdDtpoffLabel), 2, 0), (.load 3 8 8, 4, -16), (slotA, 5, 0)]

/-- At a call of `calloc`: the frame, the GOT slot. -/
def caS : SState := (initRo [1] [10760, 8] [(.rsp, .ptr 0 8)] [] [] [(.label "calloc@GOTPCREL", 1, 0)]).withKnownBytes 1 0 8 (.label "calloc")

/-- The frame alone; and from RSP, `32`-aligned, with the slot (RBX). -/
def fmS : SState := init [10760] [(.rsp, .ptr 0 8)]
def wsS : SState := init [10752, 72] [(.rsp, .ptr 0 0), (.rbx, .ptr 1 0)] [] [alignFact 0 32]

/-- At the epilogue: the pushes and the return address (RBP). -/
def rtS : SState := initRo [0] [56] [(.rbp, .ptr 0 40)] [] [] []

/-- The saved registers' places above `RBP - 40`. -/
def savedW : List (Nat × Reg64) := [(0, .rbx), (8, .r12), (16, .r13), (24, .r14), (32, .r15), (40, .rbp)]

/-- At `75`: the frame, the two words. -/
def mkT : Tp where
  f0 := 7648
  ns := [6, 11]

end

set_option Elab.async false

sym_walk uEn := run code jumps [] 0 enS
sym_walk uSl := run code jumps [39, 75, 1869, 1956] 20 slS
sym_walk uC1 := run code jumps [] 39 caS
sym_walk uN1 := run code jumps [1970, 45] 43 fmS
sym_walk uC2 := run code jumps [] 45 caS
sym_walk uN2 := run code jumps [1974, 51] 49 fmS
sym_walk uC3 := run code jumps [] 51 caS
sym_walk uN3 := run code jumps [1979, 62] 60 fmS
sym_walk uWs := run code jumps [75, 1869] 62 wsS
sym_walk uF1 := run code jumps [] 1970 fmS
sym_walk uF2 := run code jumps [] 1974 fmS
sym_walk uF3 := run code jumps [] 1979 fmS
sym_walk uMk := run code jumps [84] 75 mkT.tpl.S
sym_walk uRt := run code jumps [] 1869 rtS

public section

theorem en_regs : uEn.S0.reg .rsp = some fr4 ∧ uEn.S0.reg .rbp = some (.ptr 1 40) ∧ uEn.S0.reg .rbx = some (.load 2 0 8) ∧ uEn.S0.reg .rdi = some (.label workerIdTlsIndexLabel) ∧
    uEn.S0.reg .r12 = some (.reg .rdx) ∧ uEn.S0.reg .r14 = some (.reg .rsi) ∧ uEn.S0.reg .r15 = some (.ptr 2 0) ∧ writesWithin uEn.S0 [(0, 0, 10760), (1, 0, 48)] = true ∧
    ∀ p ∈ savedW, ∀ i < 8, findWrite 1 (p.1 + i) uEn.S0.mem = some (.reg p.2, i) := by heavy_decide

theorem sl_regs : ∀ S ∈ [uSl.S1, uSl.S2], S.mem = [] ∧ S.reg .rsp = some (.ptr 0 8) ∧ S.reg .rbx = some slotA ∧ S.reg .r13 = some (.load 4 0 8) ∧
    ∀ r ∈ [Reg64.rbp, .r12, .r14], S.reg r = some (.reg r) := by heavy_decide

/-- The frame's words at the calls of `calloc`, from RSP. -/
theorem ca_regs : (∀ S ∈ [uC1.S0, uC2.S0, uC3.S0], S.reg .rsp = some (.ptr 0 0) ∧ S.reg .rsi = some (.lit 1) ∧ writesWithin S [(0, 0, 8), (0, 7656, 7704)] = true ∧
      ∀ r ∈ [Reg64.rbp, .rbx, .r12, .r13, .r14], S.reg r = some (.reg r)) ∧
    uC1.S0.reg .rdi = some (.lit 307200) ∧ uC2.S0.reg .rdi = some (.lit 36864) ∧ uC3.S0.reg .rdi = some (.lit 73728) ∧
    uC2.S0.reg .r15 = some (.reg .rax) ∧ (loadSym uC3.S0.mem 0 7656 8 = .lit 1 ∧ loadSym uC3.S0.mem 0 7664 8 = .reg .r15 ∧ loadSym uC3.S0.mem 0 7672 8 = .lit 1 ∧
      loadSym uC3.S0.mem 0 7680 8 = .lit 1 ∧ loadSym uC3.S0.mem 0 7688 8 = .reg .rax ∧ loadSym uC3.S0.mem 0 7696 8 = .lit 1) := by heavy_decide

theorem cn_regs : ∀ S ∈ [uN1.S0, uN2.S0, uN3.S0], S.mem = [] ∧ S.reg .rsp = some (.ptr 0 8) ∧ ∀ r ∈ allRegs, r ≠ .rsp → S.reg r = some (.reg r) := by heavy_decide

theorem cf_regs : (∀ S ∈ [uF1.S0, uF2.S0], S.reg .rdi = some (.lit 16)) ∧ uF3.S0.reg .rdi = some (.lit 8) := by heavy_decide

theorem ws_regs : uWs.S0.reg .rsp = some (.ptr 0 0) ∧ writesWithin uWs.S0 [(0, 1280, 1328), (1, 0, 72)] = true ∧
    (∀ r ∈ allRegs, r ≠ .rsp → r ≠ .rbx → uWs.S0.reg r = some (.reg r)) ∧ uWs.S0.reg .rbx = some (.ptr 1 0) ∧
    (∀ j < 6, loadSym uWs.S0.mem 1 (8 * j) 8 = .load 0 (7648 + 8 * j) 8) ∧
    loadSym uWs.S0.mem 1 48 8 = .lit 1536 ∧ loadSym uWs.S0.mem 1 56 8 = .reg .rax ∧ loadSym uWs.S0.mem 1 64 8 = .lit 1536 := by heavy_decide

theorem mk_regs : keepBut uMk.S0 [.rdx] = true ∧ uMk.S0.reg .rdx = some (.lit 1) ∧ writesWithin uMk.S0 [(0, 8, 24), (0, 296, 304), (0, 7584, 7648)] = true ∧
    loadSym uMk.S0.mem 0 8 8 = .reg .r13 ∧ loadSym uMk.S0.mem 0 16 8 = .reg .rbx ∧ loadSym uMk.S0.mem 0 296 8 = .reg .r12 ∧
    ∀ j < 4, loadSym uMk.S0.mem 0 (7584 + 8 * j) 8 = .lit 0xff00ff00ff00ff00 ∧ loadSym uMk.S0.mem 0 (7616 + 8 * j) 8 = .lit 0x00ff00ff00ff00ff := by heavy_decide

theorem rt_regs : uRt.S0.mem = [] ∧ uRt.S0.reg .rsp = some (.ptr 0 56) ∧ ∀ p ∈ savedW, uRt.S0.reg p.2 = some (.load 0 p.1 8) := by heavy_decide

end

end ProverX64V3Clmul.KeccakGkr.Layer.Buckets
