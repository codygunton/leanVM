module

public import ProverX64V3Clmul.Runtime.DispKit.OpenDisp
public import ProverX64V3Clmul.Ntt.DeepMsg.Site
public import Bridge.ProverX64V3Clmul.Code.Ntt.DeepPassWithMessage
public import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.DeepPassWithMessage
public meta import ProverX64V3Clmul.Runtime.DispKit.Pub
public meta import ProverX64V3Clmul.Runtime.DispKit.Lock
public meta import ProverX64V3Clmul.Runtime.DispKit.JoinWalk
public meta import Elf.X64.Sym.WalkCmd
import ProverAsm.Heavy

/-!
# `DeepPass::with_message`: the walks

Region `0` is the frame with the calls' slot: 304 bytes, the return address at 296, RSP at 16 after the prologue.

- `wEnter`: from the entry to the call of `__tls_get_addr` (it returns to 56). Region `1` is the pass's record.
- `wHead`: from there, `IN_TASK` is set, and the code goes to the inline call (181) or to `POOL`'s test (72).
- `wOpen`: from 72 to the store that opens the dispatch (100). `wUnlock`: from the end of the wait (131) to 188, the
  locks free and `IN_TASK` clear.
- `wInline`: from 181 to the closure. `wClear`: from its return (186) to 188.
- `wLeave`: from 188 to the caller.
-/

namespace ProverX64V3Clmul.Ntt.WithMessage

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Contract.Commit ProverAsm.Contract.Commit.TransformJobs
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.Ntt.DeepPassWithMessage (code)

set_option Elab.async false

@[expose] public section

/-- The jumps, each with its target. -/
def jtW : List (Nat × Nat) :=
  [(23, 28), (27, 30), (57, 225), (62, 230), (67, 181), (71, 181), (74, 233), (82, 236), (86, 243), (91, 250),
    (105, 262), (109, 196), (119, 115), (124, 131), (130, 126), (136, 269), (140, 276), (145, 282), (151, 156),
    (155, 312), (160, 293), (162, 168), (167, 318), (173, 303), (175, 186), (180, 291), (200, 206), (205, 110),
    (209, 202), (212, 202), (217, 202), (224, 202), (232, 63), (235, 75), (242, 87), (249, 92), (261, 291), (268, 291),
    (275, 141), (281, 146), (301, 163), (302, 168), (310, 186), (311, 176), (315, 156), (317, 156), (321, 168),
    (323, 168), (325, 327), (358, 354), (363, 336), (368, 364), (369, 336)]

/-- The closure's label. -/
def closureLabel : Label := (transformVtables.lookup withMessageVtableLabel).getD ""

/-- `IN_TASK`'s address after `__tls_get_addr`. -/
def itS : Sym := .bin .add .W64 (.reg .rax) (.label inTaskDtpoffLabel)

/-- The log of the number of tasks: the record's word at 56, in R14, as the shift takes it. -/
def logS : Sym := .bin .and .W32 (.reg .r14) (.lit 63)

/-- The number of tasks. -/
def nS : Sym := .bin .shl .W64 (.lit 1) logS

/-- One task alone. -/
def oneS : SBool := .cmp .eq .W32 logS (.lit 0)

/-- **The site's numbers.** The lock's address is in the frame (code `16`), and so is the "was panicking" flag (code
`12`). RBP holds `IN_TASK`'s address. -/
def site : DispSite where
  head := 56
  inl := 181
  back := 113
  tback := 186
  clear := 186
  done := 188
  fsz := 304
  itS := itS
  nS := nS
  data := 128
  vt := withMessageVtableLabel
  tramp := closureLabel
  slots := [(28, 4, .zero), (32, 8, .lock)]
  hslots := []
  callRegs := [(.rbp, .it)]
  outRegs := []
  headRegs := []
  itO := 0
  itRegs := [.rbp]
  nC := .reg .r15
  nt := some oneS

/-- From the entry: RSP at the return address, no output record. -/
def enterS : SState :=
  initRo [1] [304, 80] [(.rsp, .ptr 0 296), (.rdi, .ptr 1 0), (.rdx, .lit 0)] [] [alignFact 0 16]

sym_walk wEnter := run code jtW [] 0 enterS

sym_walk wHead := run code jtW [181, 72, 225, 230] 56 site.headS

/-- The slow paths of the lock and of the release. -/
def slow : List Nat := [176, 233, 236, 243, 250, 262, 269, 276, 282, 293, 303, 312, 318]

sym_walk wOpen := run code jtW (100 :: slow) 72 (lockS 304)

sym_walk wUnlock := run code jtW (188 :: slow) 131 (unS 304 0 32 .r14 [.rbp])

sym_walk wInline := run code jtW [] 181 (init [304] [(.rsp, .ptr 0 16)])

/-- At the closure's return: the frame, and `IN_TASK`'s byte, whose address is in RBP. -/
def clearS : SState := initRo [] [304, 1] [(.rsp, .ptr 0 16), (.rbp, .ptr 1 0)]

sym_walk wClear := run code jtW [188] 186 clearS

sym_walk wLeave := run code jtW [] 188 (init [304] [(.rsp, .ptr 0 16)])

end

end ProverX64V3Clmul.Ntt.WithMessage
