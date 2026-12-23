module

public import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import ProverX64V3Clmul.Execute.SegWalk.Log2Ceil.Front.Cuts
public import ProverX64V3Clmul.Field.Inv.Ops

/-!
# `walk::<Segment>`'s `Log2Ceil` handler (x86-64), from the word to the put: the cuts

From the word's end `.LBB520_187` (directive 1106): `μ = max(⌈log2 word⌉, floor)` in EBP, the
destination's cell `fp + dst` in RBX (`OutOfMemory` past `MAX_CELLS` through `ExecError::new`,
back at 1136, to the error exit 9593), then `g^μ` by `F64::pow` inlined (`.LBB520_193`, 1173:
square-and-multiply, low bit first, the exponent in RAX:RCX, the base in RDX, the result in R14)
to `.LBB520_258` (1542), the put's entry. Directives of
`ProverX64V3Clmul.Execute.SegmentsSegment.code`:

- `1106` (`ends`): the word's halves in R13, R14;
- `1136` (`afterErr`), `9593` (`exitErr`): the destination past `MAX_CELLS`;
- `1140` (`mu`): `μ` in EBP, the cell in RBX;
- `1173` (`powH`): the power's loop's head;
- `1542` (`powD`): the power `g^μ` in R14, the cell in RBX.

Region 0 the frame from `R - 8` (ghost 17), region 1 the segment (20), region 2 the hint (50),
region 3 the product's lookup `.LCPI520_0` (69). The hint's fields `dst` (60) and `floor` (62);
`fp` (55), the program (56) and the pc (57); the word's halves (53, 54); at the power's head the
exponent's words (24, 25), the base (26) and the result (28), the cell (74) and `μ` (75); the
error's words (40, 42). The loop's ghosts are below `50`, as `PutKit`'s new ghosts are.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Log2Ceil.Pow

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The frame (ghost 17) and the segment (ghost 20): `PutKit.rs`. -/
def rs : List (Nat × Nat) := [(17, 2808), (20, 272)]

/-- The product's lookup's label. -/
def spillLabel : Label := ".LCPI520_0"

/-- With the hint (ghost 50) and the lookup (ghost 69). -/
def rsL : List (Nat × Nat) := rs ++ [(50, 24), (69, 16)]

/-- Where the handler writes (`Front.dirtyRs`). -/
abbrev dirtyRs : List (Nat × Nat × Nat) := Front.dirtyRs

/-- The loop's locals (`ObsKit.frameWords`), the product's constant `27` at `96(%rsp)`. -/
def frameWords : List Write := ObsKit.frameWords ++ [⟨0, 104, 8, .lit 27⟩, ⟨0, 112, 8, .lit 0⟩]

/-- The hint's `dst` and `floor`; the lookup's lanes. -/
def roWords : List Write :=
  [⟨2, 4, 4, .var 60⟩, ⟨2, 12, 4, .var 62⟩, ⟨3, 0, 8, .lit ProverX64V3Clmul.Field.Inv.spillLo⟩,
    ⟨3, 8, 8, .lit ProverX64V3Clmul.Field.Inv.spillHi⟩]

/-- A cut at `i` over the frame, the segment, the hint and the lookup. -/
def mkCut (i : Nat) (regs : List (Reg64 × Sym)) (ws : List Write) (ret : Nat := 0) : Cut2 where
  i := i
  rs := rsL
  regs := regs ++ [(.r15, .var 15)]
  words := ws
  aliases := [(.var 50, 2, 0)]
  bounds := [alignFact 3 16]
  labels := [(spillLabel, 3)]
  dirty := dirtyRs
  ro := [2, 3]
  ret := ret

/-- A cut at `i` over the frame and the segment. -/
def mkCutF (i : Nat) (regs : List (Reg64 × Sym)) (ws : List Write) : Cut2 where
  i := i
  rs := rs
  regs := regs ++ [(.r15, .var 15)]
  words := ws
  aliases := []
  bounds := []
  dirty := dirtyRs
  ret := 0

/-- `.LBB520_187`, the word's end: its halves in R13, R14; `ExecError::new` returns to 1136. -/
def ends : Cut2 :=
  mkCut 1106 [(.rsp, .ptr 0 8), (.r13, .var 53), (.r14, .var 54)] (frameWords ++ roWords)
    (ret := 1136)

/-- After `ExecError::new` (the destination past `MAX_CELLS`): the error's word (ghost 40) and its
`u32` at `200(%rsp)` (ghost 42). -/
def afterErr : Cut2 :=
  mkCutF 1136 [(.rsp, .ptr 0 8)] (ObsKit.frameWords ++ [⟨0, 200, 8, .var 40⟩, ⟨0, 208, 8, .var 42⟩])

/-- `.LBB520_1550`, the error exit: RAX the error's word, RBX its `u32`. -/
def exitErr : Cut2 :=
  mkCutF 9593 [(.rsp, .ptr 0 8), (.rax, .var 40), (.rbx, .un (.bytes 0 4) .W64 (.var 42))]
    (ObsKit.frameWords ++ [⟨0, 200, 8, .var 40⟩, ⟨0, 208, 8, .var 42⟩])

/-- `.LBB520_190`, `μ` in EBP (ghost 75), the cell in RBX (ghost 74). -/
def mu : Cut2 :=
  mkCut 1140 [(.rsp, .ptr 0 8), (.rbp, .var 75), (.rbx, .var 74)] (frameWords ++ roWords)

/-- `.LBB520_193`, the power's loop's head: RAX, RCX the exponent, RDX the base, R14 the result,
RBX the cell. -/
def powH : Cut2 :=
  mkCut 1173 [(.rsp, .ptr 0 8), (.rax, .var 24), (.rcx, .var 25), (.rdx, .var 26), (.r14, .var 28),
    (.rbx, .var 74)] (frameWords ++ roWords)

/-- `.LBB520_258`, the power done: R14 the power, RBX the cell. -/
def powD : Cut2 :=
  mkCutF 1542 [(.rsp, .ptr 0 8), (.r14, .var 28), (.rbx, .var 74)] ObsKit.frameWords

/-- The jumps of the paths (`jumpTable code`'s entries). -/
def jt : List (Nat × Nat) :=
  [(1128, 1140), (1139, 9593), (1142, 1540), (1147, 1173), (1172, 1542), (1175, 1149),
    (1186, 1149)]

end

end ProverX64V3Clmul.Execute.SegWalk.Log2Ceil.Pow
