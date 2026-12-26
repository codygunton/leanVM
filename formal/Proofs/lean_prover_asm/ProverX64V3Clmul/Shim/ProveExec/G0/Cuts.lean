module

public import Elf.X64.Sym.Cfg.Got
public import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Got
public meta import Elf.X64.Sym.Cfg.Call2
public import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution
public meta import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution
public import ProverX64V3Clmul.Shim.ProveExec.Frame
public meta import ProverX64V3Clmul.Shim.ProveExec.Frame
public import ProverAsm.Bus.X64.LayoutTables.Leaf

/-!
# `cpu::prove_execution`'s entry and its unconstrained reads' exit: the cuts (B2.7, piece G0)

From the entry (directive 0) to the `layout_of` fragment's start (`.LBB325_13`, directive 69, assembly line 100307:
`unconstrained_reads` empty), or, with unconstrained reads, `Err(UnconstrainedReads)` and the drop of the rest of
`exec` and of `keccak_blocks`, to the shared epilogue (`.LBB325_12`, directive 60) and the return (68). The same
drop tail (`.LBB325_2`, 25, and `.LBB325_3`, 28) is the `layout_of` fragment's `Err` exit's (piece G1e, from 113).

Its calls, each with the directive it returns to:

| directive | callee | back at |
| --- | --- | --- |
| 27 | `free` through the GOT, `keccak_blocks`' buffer (capacity not `0`) | 28 |
| 39 | `free` through R13 (the GOT slot's word), a memory page (the loop at `.LBB325_5`, 36) | 40 |
| 47 | `free` through the GOT, the pages' buffer (capacity not `0`) | 48 |
| 55 | `free` through the GOT, the unconstrained reads' buffer (none moved out, capacity not `0`) | 56 |
| 59 | `drop_glue::<Trace>` on `exec.trace` (`exec + 56`) | 60 |

Region `0` is the frame, `2952` bytes from ghost `17`: the callees' return slot, the 2888-byte frame, the six
pushes and the return address; frame slot `o(%rsp)` is region offset `o + 8` past the prologue. Region `1` is the
result (RDI, 296 bytes), `2` the run (RDX, 296 bytes), `3` `keccak_blocks`' `Vec` (RCX, 24 bytes), `4` `free`'s GOT
slot. In the pages' loop region `5` is the page's word of the pages' buffer, `8 i` bytes from it (ghosts `21`, the
buffer, and `22`, `i`).

Ghosts past the entry's: `20` the unconstrained reads' length (R15), `21` the pages' buffer, `22` the loop's
index, `23` the pages' count.
-/

namespace ProverX64V3Clmul.Shim.ProveExec.G0

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Shim.ProveExec (frameSize)
open ProverX64V3Clmul.Prove.CpuProveExecution (code)

set_option Elab.async false

@[expose] public section

/-- The jumps G0's walks take (`jumpTable code` restricted to directives `0` to `117`). -/
def jt : List (Nat × Nat) :=
  [(14, 69), (24, 28), (32, 42), (41, 36), (45, 48), (50, 56), (53, 56), (106, 118), (116, 25), (117, 28)]

/-- The pushed callee-saved registers (RBX at `2888(%rsp)` to RBP at `2928`) and the return address. -/
def keepWords : List Write :=
  [⟨0, 2896, 8, .var Reg64.rbx.idx⟩, ⟨0, 2904, 8, .var Reg64.r12.idx⟩,
    ⟨0, 2912, 8, .var Reg64.r13.idx⟩, ⟨0, 2920, 8, .var Reg64.r14.idx⟩,
    ⟨0, 2928, 8, .var Reg64.r15.idx⟩, ⟨0, 2936, 8, .var Reg64.rbp.idx⟩, ⟨0, 2944, 8, .var 16⟩]

/-- `free`'s GOT slot's word. -/
def gotW : List Write := [⟨4, 0, 8, .label "free"⟩]

/-- `&exec.unconstrained_reads` at `144(%rsp)` and `exec` at `192(%rsp)`. -/
def execW : List Write := [⟨0, 152, 8, .ptr 2 32⟩, ⟨0, 200, 8, .ptr 2 0⟩]

/-- The entry: the frame, the result, the run, `keccak_blocks`' `Vec`, `free`'s GOT slot; the call of `free`
returns to directive 28. -/
def entry : Cut2 :=
  Cut2.entryGot frameSize [(Reg64.rdi.idx, 296), (Reg64.rdx.idx, 296), (Reg64.rcx.idx, 24)] ["free"] 28

/-- A cut past the prologue: the regions (and `extra`), `free`'s GOT slot a label region, the pushed registers,
the return address and the GOT slot's word, `execW`. -/
def mk (i : Nat) (regs : List (Reg64 × Sym)) (dirty : List (Nat × Nat × Nat)) (ret : Nat := 0)
    (extra : List (Nat × Nat) := []) (aliases : List (Sym × Nat × Int) := []) (born : List Nat := []) : Cut2 where
  i := i
  ret := ret
  rs := [(17, frameSize + 8), (Reg64.rdi.idx, 296), (Reg64.rdx.idx, 296), (Reg64.rcx.idx, 24), (18, 8)] ++ extra
  regs := (.rsp, .ptr 0 8) :: regs
  words := keepWords ++ gotW ++ execW
  dirty := dirty
  labels := [(gotLabel "free", 4)]
  ro := [4]
  aliases := aliases
  born := born

/-- The frame below the return address: the locals and the pushes. -/
def dFrame : List (Nat × Nat × Nat) := [(0, 0, 2944)]

/-- The frame and the result's tag and `Vec<u32>` (32 bytes). -/
def dRes : List (Nat × Nat × Nat) := [(0, 0, 2944), (1, 0, 32)]

/-- R14 the run, R15 the unconstrained reads' length (ghost 20). -/
def runR : List (Reg64 × Sym) := [(.r14, .ptr 2 0), (.r15, .var 20)]

/-- **`.LBB325_2`** (25): the call of `free` on `keccak_blocks`' buffer, RCX the `Vec`; it returns to 28. -/
def c25 : Cut2 := mk 25 (runR ++ [(.rcx, .ptr 3 0)]) dRes (ret := 28)

/-- **`.LBB325_3`** (28): the pages next; an empty memory goes on to `free` its buffer at 47 (back at 48). -/
def c28 : Cut2 := mk 28 runR dRes (ret := 48)

/-- The loop's registers: RBX the pages' buffer (21), R12 the index (22), R13 `free`'s address, R14 the count
(23), R15 the unconstrained reads' length. -/
def loopR : List (Reg64 × Sym) :=
  [(.rbx, .var 21), (.r12, .var 22), (.r13, .label "free"), (.r14, .var 23), (.r15, .var 20)]

/-- **The pages' loop** (`.LBB325_5`, 36): region 5 the page's word at RBX + 8 R12; `free` returns to 40. -/
def c36 : Cut2 :=
  mk 36 loopR dRes (ret := 40) (extra := [(24, 8)]) (born := [5])
    (aliases := [(.bin .add .W64 (.var 21) (.bin .mul .W64 (.var 22) (.lit 8)), 5, 0)])

/-- **After a page's `free`** (40), R12 the next index; the end goes on to `free` the pages' buffer (back at
48). -/
def c40 : Cut2 := mk 40 loopR dRes (ret := 48)

/-- **`.LBB325_8`** (48): the unconstrained reads' buffer next (back at 56). -/
def c48 : Cut2 := mk 48 runR dRes (ret := 56)

/-- **`.LBB325_11`** (56): `drop_glue::<Trace>` on `exec.trace`; it returns to 60. -/
def c56 : Cut2 := mk 56 [(.r14, .ptr 2 0)] dRes (ret := 60)

/-- **`.LBB325_12`** (60): the epilogue. -/
def c60 : Cut2 := mk 60 [] dRes

/-- **`.LBB325_13`** (69): the `layout_of` fragment's start, RDI the run's `unconstrained_reads` (`exec + 32`), R14
the result, R15 the unconstrained reads' length (ghost 20, `0` here); the arguments the fragment reads as at the
entry: RSI the program, RDX the run, RCX `keccak_blocks`' `Vec`, R8 the public input, R9 the rate. -/
def c69 : Cut2 :=
  mk 69 [(.rdi, .ptr 2 32), (.r14, .ptr 1 0), (.r15, .var 20), (.rsi, .var Reg64.rsi.idx), (.rdx, .ptr 2 0),
    (.rcx, .ptr 3 0), (.r8, .var Reg64.r8.idx), (.r9, .var Reg64.r9.idx)] dFrame

/-- The cuts of G0's walks. -/
def cuts : List Nat := [25, 28, 36, 40, 48, 56, 60, 69]

/-! ## The walks -/

sym_walk wEntry := run code jt cuts entry.i entry.S
sym_walk w25 := run code jt cuts c25.i c25.S
sym_walk w28 := run code jt cuts c28.i c28.S
sym_walk w36 := run code jt cuts c36.i c36.S
sym_walk w40 := run code jt cuts c40.i c40.S
sym_walk w48 := run code jt cuts c48.i c48.S
sym_walk w56 := run code jt cuts c56.i c56.S
sym_walk w60 := run code jt cuts c60.i c60.S

/-! ## The edge checks

Each leaf checked against its target cut by the kernel, in the walks' own module: `edgeOk2` for a leaf at a cut,
`callOk2` for a call (the callee writes none of the regions: `free` and `drop_glue::<Trace>` change only the blocks
they take back, the runtime's memory and the stack), `exitOk` for the return. The ghosts the edges bind: `20` the
unconstrained reads' length (`exec + 48`) at the entry's leaves; at the loop's head `21` the pages' buffer
(`exec + 8`), `22` the index (`0` at the loop's entry, one more after each page), `23` the pages' count
(`exec + 16`), `24` the page's word. -/

/-- The unconstrained reads' length, `exec.unconstrained_reads.len()`. -/
def urLen : Sym := .load 2 48 8

/-- The prologue's and the result's writes. -/
def limE : List (Nat × Nat × Nat) := [(0, 0, 2944), (1, 0, 32)]

/-- **The entry to `.LBB325_13`** (no unconstrained read). -/
theorem wEntry_69 : edgeOk2 [(20, urLen)] entry c69 5 wEntry.S0 [(0, 0, 2944)] = true := by
  decide +kernel

/-- **The entry to `.LBB325_3`** (`keccak_blocks` of capacity `0`). -/
theorem wEntry_28 : edgeOk2 [(20, urLen)] entry c28 5 wEntry.S1 limE = true := by
  decide +kernel

/-- **The entry to `.LBB325_2`**. -/
theorem wEntry_25 : edgeOk2 [(20, urLen)] entry c25 5 wEntry.S1 limE = true := by
  decide +kernel

/-- `free` on `keccak_blocks`' buffer: RDI its word at `8`. -/
theorem w25_rdi : w25.S0.reg .rdi = some (.load 3 8 8) ∧ w25.S0.reg .rsp = some (.ptr 0 0) := by
  decide +kernel

/-- **`free`'s call to `.LBB325_3`**. -/
theorem w25_ok : callOk2 [] [] [] c25 c28 5 w25.S0 [(0, 0, 8)] [] [] = true := by
  decide +kernel

/-- **No page: to `.LBB325_8`**. -/
theorem w28_48 : edgeOk2 [] c28 c48 5 w28.S0 [] = true := by
  decide +kernel

/-- `free` on the pages' buffer, none in it: RDI its word at `8`. -/
theorem w28_rdi : w28.S1.reg .rdi = some (.load 2 8 8) ∧ w28.S1.reg .rsp = some (.ptr 0 0) := by
  decide +kernel

/-- **`free`'s call to `.LBB325_8`**. -/
theorem w28_free : callOk2 [] [] [] c28 c48 5 w28.S1 [(0, 0, 8)] [] [] = true := by
  decide +kernel

/-- The loop's ghosts at its entry: the buffer, index `0`, the count, the first page's word. -/
def loopIn : List (Nat × Sym) := [(21, .load 2 8 8), (22, .lit 0), (23, .load 2 16 8), (24, .load 2 8 8)]

/-- **The loop's entry**. -/
theorem w28_36 : edgeOk2 loopIn c28 c36 5 w28.S2 [] = true := by
  decide +kernel

/-- `free` on a page: RDI the page's word. -/
theorem w36_rdi : w36.S0.reg .rdi = some (.load 5 0 8) ∧ w36.S0.reg .rsp = some (.ptr 0 0) := by
  decide +kernel

/-- **A page's `free`**, the index one more. -/
theorem w36_ok : callOk2 [(22, .bin .add .W64 (.var 22) (.lit 1))] [] [] c36 c40 5 w36.S0 [(0, 0, 8)] [] [] =
    true := by
  decide +kernel

/-- **The next page**: its word at RBX + 8 R12. -/
theorem w40_36 :
    edgeOk2 [(24, .bin .add .W64 (.var 21) (.bin .mul .W64 (.var 22) (.lit 8)))] c40 c36 5 w40.S0 [] = true := by
  decide +kernel

/-- **The last page: to `.LBB325_8`**. -/
theorem w40_48 : edgeOk2 [] c40 c48 5 w40.S1 [] = true := by
  decide +kernel

/-- `free` on the pages' buffer: RDI the buffer. -/
theorem w40_rdi : w40.S2.reg .rdi = some (.var 21) ∧ w40.S2.reg .rsp = some (.ptr 0 0) := by
  decide +kernel

/-- **`free`'s call to `.LBB325_8`**. -/
theorem w40_free : callOk2 [] [] [] c40 c48 5 w40.S2 [(0, 0, 8)] [] [] = true := by
  decide +kernel

/-- **To `.LBB325_11`**, the unconstrained reads moved into the result or their `Vec` of capacity `0`. -/
theorem w48_56 : edgeOk2 [] c48 c56 5 w48.S0 [] = true ∧ edgeOk2 [] c48 c56 5 w48.S1 [] = true := by
  decide +kernel

/-- `free` on the unconstrained reads' buffer: RDI its word at `40` of the run. -/
theorem w48_rdi : w48.S2.reg .rdi = some (.load 2 40 8) ∧ w48.S2.reg .rsp = some (.ptr 0 0) := by
  decide +kernel

/-- **`free`'s call to `.LBB325_11`**. -/
theorem w48_free : callOk2 [] [] [] c48 c56 5 w48.S2 [(0, 0, 8)] [] [] = true := by
  decide +kernel

/-- `drop_glue::<Trace>` on the run's trace, `exec + 56`. -/
theorem w56_rdi : w56.S0.reg .rdi = some (.ptr 2 56) ∧ w56.S0.reg .rsp = some (.ptr 0 0) := by
  decide +kernel

/-- **`drop_glue::<Trace>`'s call to `.LBB325_12`**. -/
theorem w56_ok : callOk2 [] [] [] c56 c60 5 w56.S0 [(0, 0, 8)] [] [] = true := by
  decide +kernel

/-- **The return**. -/
theorem w60_exit : exitOk frameSize c60.toCut w60.S0 (.var 16) [] = true := by
  decide +kernel




/-- The entry's edges' dirty ranges are the next cuts'. -/
theorem entry_cov :
    (entry.dirty ++ limE).all (covered [(20, urLen)] [] entry c25) = true ∧
    (entry.dirty ++ limE).all (covered [(20, urLen)] [] entry c28) = true ∧
    (entry.dirty ++ [(0, 0, 2944)]).all (covered [(20, urLen)] [] entry c69) = true := by
  decide +kernel

/-- **The entry's writes**: with unconstrained reads, the result's tag `UnconstrainedReads` (`2^63 + 2`) and the
reads' `Vec` moved from the run's `32` to the result's `8`; the run and `keccak_blocks`' `Vec` left alone. -/
theorem entry_writes :
    ProverAsm.Bus.X64.LayoutTables.wrote wEntry.S1 1 0 (.lit 9223372036854775810) = true ∧
    ProverAsm.Bus.X64.LayoutTables.copied wEntry.S1 1 8 2 32 3 = true ∧
    ProverAsm.Bus.X64.LayoutTables.untouched wEntry.S1 2 0 296 = true ∧
    ProverAsm.Bus.X64.LayoutTables.untouched wEntry.S1 3 0 24 = true := by
  decide +kernel

/-! ## The tail's writes and what its cuts cover

For the run lemmas (`G0/Run.lean`): each call leaf writes only the callee's return slot, and each leaf's writes and
its cut's dirty ranges are the next cut's; decided here, in the walks' module. -/

/-- The call leaves write only the return slot. -/
theorem calls_wl : writesWithin w25.S0 [(0, 0, 8)] = true ∧ writesWithin w28.S1 [(0, 0, 8)] = true ∧
    writesWithin w36.S0 [(0, 0, 8)] = true ∧ writesWithin w40.S2 [(0, 0, 8)] = true ∧
    writesWithin w48.S2 [(0, 0, 8)] = true ∧ writesWithin w56.S0 [(0, 0, 8)] = true := by
  decide +kernel

/-- The call leaves' dirty ranges are the next cut's. -/
theorem calls_cov :
    (c25.dirty ++ [(0, 0, 8)] ++ []).all (covered [] (exOf [] []) c25 c28) = true ∧
    (c28.dirty ++ [(0, 0, 8)] ++ []).all (covered [] (exOf [] []) c28 c48) = true ∧
    (c36.dirty ++ [(0, 0, 8)] ++ []).all
      (covered [(22, .bin .add .W64 (.var 22) (.lit 1))] (exOf [] []) c36 c40) = true ∧
    (c40.dirty ++ [(0, 0, 8)] ++ []).all (covered [] (exOf [] []) c40 c48) = true ∧
    (c48.dirty ++ [(0, 0, 8)] ++ []).all (covered [] (exOf [] []) c48 c56) = true ∧
    (c56.dirty ++ [(0, 0, 8)] ++ []).all (covered [] (exOf [] []) c56 c60) = true := by
  decide +kernel

/-- The edges' dirty ranges are the next cut's. -/
theorem edges_cov :
    (c28.dirty ++ []).all (covered [] [] c28 c48) = true ∧
    (c28.dirty ++ []).all (covered loopIn [] c28 c36) = true ∧
    (c40.dirty ++ []).all
      (covered [(24, .bin .add .W64 (.var 21) (.bin .mul .W64 (.var 22) (.lit 8)))] [] c40 c36) = true ∧
    (c40.dirty ++ []).all (covered [] [] c40 c48) = true ∧
    (c48.dirty ++ []).all (covered [] [] c48 c56) = true := by
  decide +kernel


end

end ProverX64V3Clmul.Shim.ProveExec.G0
