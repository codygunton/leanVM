module

public import Bridge.ProverAsm.Statement.Runtime.Pool
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsRun
public import Elf.X64.Sym.Cfg.Got

/-!
# `segments::run`'s serial part (x86-64): the templates' base

Part (a) of `segments::run` (`Execute.SegmentsRun.code`, directives `1`-`1902`, and the cold blocks
its branches reach) is proved by its own table of symbolic cuts (`Cut2`), whose first is the
loop's head `Head` (`Top.Cuts`, directive `44`). This module fixes what every template of the part
shares.

The frame (region 0, ghost 17): `frameSize = 2448` bytes below the entry's RSP (six pushes, 2392
bytes of locals, the callees' return slot) and the return address. RSP in the body is
`.ptr 0 8`: a body offset `x` (`x(%rsp)`) is frame offset `x + 8`. The pushed registers are at
frame offsets `2400` (RBX) to `2440` (RBP), the return address at `2448`.

The regions every cut has (`baseRs`):

| region | ghost | bytes | what |
|---|---|---|---|
| 0 | 17 | 2456 | the frame |
| 1 | RDI | 104 | the result (`walkResBytes`) |
| 2 | RSI | 48 | the plan's header (read-only) |
| 3 | RDX | 768 | the `Mem` (`memBytes`) |
| 4 | RCX | 288 | the `Run` (`runBytes`) |
| 5 | R8 | 24 | the Keccak steps' `Vec` |
| 6-9 | 18-21 | 8 | the GOT slots of `malloc`, `free`, `calloc`, `bcmp` (read-only) |
| 10, 11 | 22, 23 | 16 | `.LCPI485_0`, `.LCPI485_1` (read-only) |
| 12 | 24 | 20 | `TOPOLOGY` (read-only) |

Ghosts: 0 to 15 the entry's registers, 16 the return address, 17 the frame's base, 18 to 24 the
label regions; 40 to 43 the plan's words `8`, `16`, `40`, `32` (the marks' pointer and length, the
loops' length and pointer), 44 `IN_TASK`'s address; from 45 on, each cut's own.

The frame's words at the loop's head (`headW`): `Top.HeadSlots`' at frame offsets (body offset
plus 8).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The frame's size below the entry's RSP. -/
abbrev frameSize : Nat := 2448

/-- The GOT slots part (a) calls through. -/
def gotSyms : List Label := ["malloc", "free", "calloc", "bcmp"]

/-- `.LCPI485_0`: the reduction table of `GF(2^64)`'s products (`vpshufb`). -/
def lcpi0 : Label := ".LCPI485_0"

/-- `.LCPI485_1`: the `Stop::At` template's first 16 bytes (`vpinsrd`). -/
def lcpi1 : Label := ".LCPI485_1"

/-- The label regions: the GOT slots, the two constants, `TOPOLOGY`. -/
def labs : List (Label × Nat) :=
  gotLabs gotSyms ++ [(lcpi0, 16), (lcpi1, 16), (ProverAsm.Runtime.topologyLabel, 20)]

/-- The label regions' words: the GOT slots'. -/
def labWords : List Write := gotWords 5 gotSyms

/-- The read-only regions every cut has. (`TOPOLOGY`, region 12, among them: its `OnceLock`'s
initialization, called at 1675, is not reached, its `Once` word being `0`, `TopologyAt`, from
`Sofar.pool`.) -/
def baseRo : List Nat := [2, 6, 7, 8, 9, 10, 11, 12]

/-- The regions every cut has. -/
def baseRs : List (Nat × Nat) :=
  [(17, frameSize + 8), (Reg64.rdi.idx, 104), (Reg64.rsi.idx, 48), (Reg64.rdx.idx, 768),
    (Reg64.rcx.idx, 288), (Reg64.r8.idx, 24), (18, 8), (19, 8), (20, 8), (21, 8), (22, 16),
    (23, 16), (24, 20)]

/-- The label regions' places. -/
def baseLabels : List (Label × Nat) :=
  [(gotLabel "malloc", 6), (gotLabel "free", 7), (gotLabel "calloc", 8), (gotLabel "bcmp", 9),
    (lcpi0, 10), (lcpi1, 11), (ProverAsm.Runtime.topologyLabel, 12)]

/-- The pushed registers and the return address. -/
def frameWords : List Write :=
  [⟨0, 2448, 8, .var 16⟩, ⟨0, 2440, 8, .var Reg64.rbp.idx⟩, ⟨0, 2432, 8, .var Reg64.r15.idx⟩,
    ⟨0, 2424, 8, .var Reg64.r14.idx⟩, ⟨0, 2416, 8, .var Reg64.r13.idx⟩,
    ⟨0, 2408, 8, .var Reg64.r12.idx⟩, ⟨0, 2400, 8, .var Reg64.rbx.idx⟩]

/-- `.Lanon.fa7bb112913a791c48da4d7d7df50f96.331`, whose address the head keeps at `432`. -/
def anon331 : Label := ".Lanon.fa7bb112913a791c48da4d7d7df50f96.331"

/-- The frame's words at the loop's head (`Top.HeadSlots`), at frame offsets. -/
def headW : List Write :=
  [⟨0, 16, 8, .ptr 3 0⟩, ⟨0, 128, 8, .ptr 4 0⟩, ⟨0, 280, 8, .ptr 5 0⟩, ⟨0, 328, 8, .ptr 1 0⟩,
    ⟨0, 448, 8, .ptr 2 0⟩, ⟨0, 1024, 8, .var 40⟩, ⟨0, 768, 8, .var 41⟩, ⟨0, 760, 8, .var 42⟩,
    ⟨0, 1016, 8, .var 43⟩, ⟨0, 984, 8, .ptr 3 696⟩, ⟨0, 664, 8, .ptr 3 48⟩,
    ⟨0, 976, 8, .ptr 3 728⟩, ⟨0, 1008, 8, .ptr 4 24⟩, ⟨0, 1000, 8, .ptr 4 48⟩,
    ⟨0, 72, 8, .var 44⟩, ⟨0, 752, 8, .lit 0⟩, ⟨0, 992, 8, .lit 36028797018963966⟩,
    ⟨0, 440, 8, .label anon331⟩]

/-- The words every cut keeps. (The plan's header, region 2, has none: the code reads its words
only at the entry, into the frame, `headW`.) -/
def baseW : List Write := frameWords ++ headW ++ labWords

/-- The frame's 16-byte spills (`vmovdqa`): body offsets `128`, `480`, `896`, `912`, `1744` are
multiples of 16 (the base is `8` modulo `16`); `.LCPI485_0` and `.LCPI485_1` (regions 10, 11) are
16-aligned. -/
def spillAligned : List (Sym × Nat) :=
  [alignFactAt 0 136 16, alignFactAt 0 488 16, alignFactAt 0 904 16, alignFactAt 0 920 16,
    alignFactAt 0 1752 16, alignFact 10 16, alignFact 11 16]

/-- The regions that are born at every cut: all but the five writable ones (the frame, the result,
the objects), whose bytes are the outer memory's complement (`Bridge`). -/
def baseBorn : List Nat := [2, 6, 7, 8, 9, 10, 11, 12]

/-- The writable regions, whole: every cut's dirty ranges. -/
def writable : List (Nat × Nat × Nat) :=
  [(0, 0, frameSize + 8), (1, 0, 104), (3, 0, 768), (4, 0, 288), (5, 0, 24)]

/-- A cut of part (a): directive `i`, RSP in the frame, the registers `regs`, the base's words and
`words`, the base's regions and `rs` (from 13, all born), aliases `al`, read-only regions of its
own; the writable regions dirty; facts `bnds` of its own (a window's alignment), dirty ranges `dty` of its own (a window a callee may
write). -/
def sc (i : Nat) (regs : List (Reg64 × Sym)) (words : List Write := [])
    (rs : List (Nat × Nat) := []) (al : List (Sym × Nat × Int) := []) (ro born : List Nat := [])
    (vregs : List (RegMm × List Sym) := []) (ret : Nat := 0) (labs : List (Label × Nat) := [])
    (bnds : List (Sym × Nat) := []) (dty : List (Nat × Nat × Nat) := []) : Cut2 where
  i := i
  rs := baseRs ++ rs
  regs := (.rsp, .ptr 0 8) :: regs
  vregs := vregs
  words := baseW ++ words
  bounds := spillAligned ++ bnds
  aliases := al
  labels := baseLabels ++ labs
  ro := baseRo ++ ro
  born := baseBorn ++ (List.range rs.length).map (13 + ·) ++ born
  dirty := writable ++ dty
  ret := ret

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial
