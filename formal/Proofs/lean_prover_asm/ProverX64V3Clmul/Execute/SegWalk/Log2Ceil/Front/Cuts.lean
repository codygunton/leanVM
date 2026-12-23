module

public import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import ProverX64V3Clmul.Execute.SegWalk.ObsKit.Cuts

/-!
# `walk::<Segment>`'s `Log2Ceil` handler (x86-64), to the read loop: the cuts

From the handler's entry `.LBB520_180` (directive 1076) to the read loop's head (1253) or, with
`nbits = 0`, the word's end (1106): the bits' base (`heap_base` for a heap destination, returning
at 1090; `OutOfMemory` past `MAX_CELLS`, or `heap_base`'s fault, to `.LBB520_1604` (10096), the
shared `ExecError::new` (back at 10110), the error exit 9580). Directives of
`ProverX64V3Clmul.Execute.SegmentsSegment.code`:

- `1076` (`entry`): RDI the hint, R10 the segment;
- `1090` (`afterHB`): back from `heap_base`, its result at `192(%rsp)`;
- `1097` (`reHB`): the hint read again, the heap's base in RCX;
- `10096` (`errB`), `10110` (`afterErrB`), `9580` (`exitErrB`): the bits' fault;
- `1253` (`head`): the loop's head at `j = 0`, the word `0`; `1106` (`ends`): no bits.

`ObsKit`'s convention: region 0 the frame from `R - 8` (ghost 17), region 1 the segment (20),
region 2 the hint (50); the hint's fields `dst` (`4`, ghost 60), `nbits` (`8`, 61), `floor` (`12`,
62), the bits' tag (`16`, 63) and offset (`20`, 64); `heap_base`'s tag and base (27, 47); RBX
`nbits` after `heap_base` (35); the fault's tag (49), the error's word (40); the bits' base at
the head (49), `nbits` there (35).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Log2Ceil.Front

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The frame (ghost 17) and the segment (ghost 20): `PutKit.rs`. -/
def rs : List (Nat × Nat) := [(17, 2808), (20, 272)]

/-- With the hint's 24 bytes (ghost 50) as region 2. -/
def rsH : List (Nat × Nat) := ObsKit.rsH 24

/-- The loop's locals (`ObsKit.frameWords`). -/
abbrev frameWords : List Write := ObsKit.frameWords

/-- The hint's fields: `dst` (`4`, ghost 60), `nbits` (`8`, 61), `floor` (`12`, 62), the bits'
tag (`16`, 63) and offset (`20`, 64). -/
def hintWords : List Write :=
  ObsKit.hintWords [(4, 4, 0), (8, 4, 0), (12, 4, 0), (16, 4, 0), (20, 4, 0)]

/-- Where the handler writes (`Contract.fwRs`, offsets from `R - 8`); the segment. -/
def dirtyRs : List (Nat × Nat × Nat) :=
  [(0, 0, 8), (0, 32, 40), (0, 56, 64), (0, 152, 160), (0, 168, 176), (0, 512, 520),
    (0, 1092, 1096), (0, 200, 304), (0, 536, 624), (0, 856, 920), (1, 0, 272)]

/-- A cut at `i`. -/
def mkCut (i : Nat) (r : List (Nat × Nat)) (regs : List (Reg64 × Sym)) (ws : List Write)
    (al : List (Sym × Nat × Int) := []) (born ro : List Nat := []) (ret : Nat := 0)
    (dirty : List (Nat × Nat × Nat) := dirtyRs) : Cut2 where
  i := i
  rs := r
  regs := regs ++ [(.r15, .var 15)]
  words := ws
  aliases := al
  bounds := []
  dirty := dirty
  born := born
  ro := ro
  ret := ret

/-- `.LBB520_180`, the handler's entry: RDI the hint, R10 the segment; `heap_base` returns to
1090. -/
def entry : Cut2 :=
  mkCut 1076 rsH [(.rsp, .ptr 0 8), (.rdi, .ptr 2 0), (.r10, .ptr 1 0)]
    (frameWords ++ ObsKit.segWords ++ hintWords) (ro := [2]) (ret := 1090)

/-- `heap_base`'s result at `192(%rsp)`: its tag and base (ghost 27), the base's word (ghost 47);
a call's memory result is a word. -/
def hbWords : List Write := [⟨0, 200, 8, .var 27⟩, ⟨0, 204, 8, .var 47⟩]

/-- Directive 1090, back from `heap_base`: its result; RBX `nbits` (ghost 35). -/
def afterHB : Cut2 :=
  mkCut 1090 rs [(.rsp, .ptr 0 8), (.rbx, .var 35)] (frameWords ++ hbWords)

/-- Directive 1097, the hint (region 2, its address at `32(%rsp)`) read again after `heap_base`:
RCX the heap's base (ghost 49). -/
def reHB : Cut2 :=
  mkCut 1097 rsH [(.rsp, .ptr 0 8), (.rcx, .var 49)] frameWords
    [(.var 50, 2, 0)] (ro := [2])

/-- `.LBB520_1604`, the bits' fault: its tag in EAX (ghost 49); `ExecError::new` returns to
10110. -/
def errB : Cut2 := mkCut 10096 rs [(.rsp, .ptr 0 8), (.rax, .var 49)] frameWords (ret := 10110)

/-- After the shared `ExecError::new`: the error's word (ghost 40). -/
def afterErrB : Cut2 :=
  mkCut 10110 rs [(.rsp, .ptr 0 8)] (frameWords ++ [⟨0, 200, 8, .var 40⟩])

/-- `.LBB520_1586`, the shared error exit. -/
def exitErrB : Cut2 := mkCut 9580 rs [(.rsp, .ptr 0 8)] (frameWords ++ [⟨0, 200, 8, .var 40⟩])

/-- The loop's words: `nbits` at `24(%rsp)` (ghost 35), the bits' base at `48(%rsp)` (ghost
49), from the hint's field or `heap_base`'s base. -/
def loopWords : List Write := [⟨0, 32, 8, .var 35⟩, ⟨0, 56, 8, .var 49⟩]

/-- `.LBB520_203`, the read loop's head at `j = 0`: RBX `j`, R13 and R14 the word's halves. -/
def head : Cut2 :=
  mkCut 1253 rs [(.rsp, .ptr 0 8), (.rbx, .lit 0), (.r13, .lit 0), (.r14, .lit 0)]
    (frameWords ++ loopWords)

/-- `.LBB520_187`, the word's end with no bits: R13 and R14 zero. -/
def ends : Cut2 :=
  mkCut 1106 rs [(.rsp, .ptr 0 8), (.r13, .lit 0), (.r14, .lit 0)] frameWords

/-- The jumps of the paths (`jumpTable code`'s entries). -/
def jt : List (Nat × Nat) :=
  [(1080, 1210), (1083, 9672), (1093, 10090), (1096, 9672), (1102, 1219), (1214, 9672),
    (1218, 1103), (1227, 1253), (9674, 10096), (10110, 9580)]

end

end ProverX64V3Clmul.Execute.SegWalk.Log2Ceil.Front
