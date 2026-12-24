module

public import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverX64V3Clmul.Code.Witness.LayoutLayoutOf
public import Bridge.ProverAsm.Statement.Build.X64

/-!
# `cpu::layout::layout_of`'s body: the shared cuts

`layout_of(log_bytecode, log_mem, rows)` of the pinned `x86v3clmul` tier, as the ingested code
`ProverX64V3Clmul.Witness.LayoutLayoutOf.code` (pinned assembly lines 110958 to 113595, 2379 directives). Its proof
is split into segments (L6: A to C, L7: D and E, L8: F and G), each a theorem from one of the cuts below to the
next, so that the segments can be proved apart.

A directive's index counts every instruction and every label of the function but the `.Ltmp` ones, the function's
symbol first (`0`); `cut_labels` checks the four segment cuts against the code.

| cut | directive | label | assembly line | between |
| --- | --- | --- | --- | --- |
| `entry` | 0 | the symbol | 110958 | (A starts) |
| `cB` | 299 | `.LBB327_27` | 111290 | A (heights, framework blocks) and B (flushes) |
| `cD` | 580 | `.LBB327_62` | 111595 | C (table blocks) and D (`column_kappas`) |
| `cF` | 1148 | `.LBB327_143` | 112190 | E (stack) and F (the `BTreeMap` build) |
| `cG` | 1690 | `.LBB327_223` | 112750 | F and G (placements, the result) |

The frame (region 0, ghost 17): six pushes (48 bytes) and `subq $856, %rsp`, and the callees' return slot below,
`48 + 856 + 8 = 912` bytes below the return address (`fsz`); the frame slot `o(%rsp)` of the body is offset
`o + 8` of region 0 (`slot`). The entry's regions: the `Layout`'s 208 bytes (RDI, region 1, ghost 5), the row
counts' 48 (RCX, region 2, ghost 2); then the runtime's GOT slots `gots` (regions 3 to 6, ghosts 18 to 21,
read-only label regions).

The frame slots at the cuts, read off the assembly (the meaning `Body.Inv` gives them):

- always: `8` `log_bytecode` (RSI), `528` `log_mem` (RDX), `760` the `Layout`'s address (RDI), `320` the row
  counts' address (RCX), `576` the heights' buffer (48 bytes, `malloc`), `768` to `816` `taus` (six words);
- `128`, `152`: `push` and `pull`, each a `Vec<Block>` `(cap, ptr, len)`;
- at `cB`: `16` to `56` the `Block` that `pull.push` writes as `pull[2]` (the bytecode's finalize block), R15
  `pull`'s buffer.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Body

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Witness.LayoutLayoutOf

@[expose] public section

/-- The frame below the return address: the six pushes, the body's `856` bytes and the callees' return slot. -/
def fsz : Nat := 48 + 856 + 8

/-- The frame slot `o(%rsp)` of the body: offset `o + 8` of region 0. -/
def slot (o : Nat) : Nat := o + 8

/-- The runtime's functions the body calls through their GOT slots. -/
def gots : List Label := ["malloc", "calloc", "free", "memcpy"]

/-- The entry: the frame, the `Layout` (RDI, 208 bytes), the row counts (RCX, 48 bytes), the GOT slots. -/
def entry : Cut2 := Cut2.entryGot fsz [(5, 208), (2, 48)] gots

/-- The segment cuts' directives. -/
def iB : Nat := 299
def iD : Nat := 580
def iF : Nat := 1148
def iG : Nat := 1690

/-- The segment cuts' directives, for the walks. -/
def cuts : List Nat := [iB, iD, iF, iG]

/-- **The segment cuts are the labels the table names.** -/
theorem cut_labels : code[iB]? = some (.label ".LBB327_27") ∧ code[iD]? = some (.label ".LBB327_62") ∧
    code[iF]? = some (.label ".LBB327_143") ∧ code[iG]? = some (.label ".LBB327_223") := by
  decide +kernel

/-- The pushed callee-saved registers and the return address, in the frame (region 0): RBP, R15, R14, R13, R12,
RBX, below the return address. -/
def pushW : List Write :=
  [⟨0, fsz, 8, .var 16⟩, ⟨0, fsz - 8, 8, .var Reg64.rbp.idx⟩, ⟨0, fsz - 16, 8, .var Reg64.r15.idx⟩,
    ⟨0, fsz - 24, 8, .var Reg64.r14.idx⟩, ⟨0, fsz - 32, 8, .var Reg64.r13.idx⟩,
    ⟨0, fsz - 40, 8, .var Reg64.r12.idx⟩, ⟨0, fsz - 48, 8, .var Reg64.rbx.idx⟩]

/-- The GOT slots' words and label regions, regions 3 to 6. -/
def gotW : List Write := gotWords 2 gots

def gotL : List (Label × Nat) := gots.mapIdx fun j l => (gotLabel l, 3 + j)

/-- The regions every segment cut has: the frame, the `Layout`, the row counts, the GOT slots. -/
def baseRs : List (Nat × Nat) := [(17, fsz + 8), (5, 208), (2, 48), (18, 8), (19, 8), (20, 8), (21, 8)]

/-- The read-only regions: the row counts and the GOT slots. -/
def roRs : List Nat := [2, 3, 4, 5, 6]

/-- A segment cut at `i`: the base regions then `heap` (the heap blocks live there, born: `malloc` hands them
out), RSP the body's (`slot 0` of region 0), the registers `regs`, the words `words` past the pushes' and the GOT
slots'. -/
def mk (i : Nat) (heap : List (Nat × Nat)) (regs : List (Reg64 × Sym)) (words : List Write) : Cut2 where
  i := i
  rs := baseRs ++ heap
  regs := (.rsp, .ptr 0 (slot 0)) :: regs
  words := pushW ++ gotW ++ words
  labels := gotL
  ro := roRs
  born := (List.range heap.length).map (baseRs.length + ·)
  dirty := [(0, 0, fsz), (1, 0, 208)]

end

end ProverAsm.Bus.X64.LayoutOf.Body
