module

public import Elf.X64.Sym.Cfg.Got
public import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Got
public meta import Elf.X64.Sym.Cfg.Call2
public import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution
public meta import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution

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

namespace ProverAsm.Prove.Exec.G0

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Prove.CpuProveExecution (code)

set_option Elab.async false

@[expose] public section

/-- The frame's size: the callees' return slot, the 2888-byte frame and the six pushes. -/
abbrev frameSize : Nat := 2944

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
    (extra : List (Nat × Nat) := []) (aliases : List (Sym × Nat × Int) := []) : Cut2 where
  i := i
  ret := ret
  rs := [(17, frameSize + 8), (Reg64.rdi.idx, 296), (Reg64.rdx.idx, 296), (Reg64.rcx.idx, 24), (18, 8)] ++ extra
  regs := (.rsp, .ptr 0 8) :: regs
  words := keepWords ++ gotW ++ execW
  dirty := dirty
  labels := [(gotLabel "free", 4)]
  ro := [4]
  aliases := aliases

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
  mk 36 loopR dRes (ret := 40) (extra := [(24, 8)])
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
the result, R15 the unconstrained reads' length (ghost 20, `0` here). -/
def c69 : Cut2 := mk 69 [(.rdi, .ptr 2 32), (.r14, .ptr 1 0), (.r15, .var 20)] dFrame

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

end

end ProverAsm.Prove.Exec.G0
