module

public import ProverX64V3Clmul.Pool.Basic
public import Elf.X64.Sym.Walk
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsRun

/-!
# `finish`'s head in `segments::run`: the walks' cuts and states (x86-64)

`finish`'s first blocks in `segments::run` (`Execute.SegmentsRun.code`), from the cut at
`.LSegmentsRun_567` (directive `3625`), are run by walks of the symbolic executor from cut to cut:

- `3625` (`L567`): `TOPOLOGY`'s threads, the chunk count `⌈L / 32·T⌉` by a 64- or 32-bit `div`;
- `3674` (`L578`): the chunk width `w = min (max L 1) (max q 64)`, the environment's chain in the
  frame, the task count `⌈L / w⌉` by a second `div`;
- `3713` (`L581`): the chain's last words, `IN_TASK` set;
- `3728` (`L583`): the job's publication.

The walks take the jumps `jt`. Each walk starts from `headS`: region 0 `run`'s frame (2456 bytes from 8 below RSP, so that frame
offset `o` is region offset `o + 8`), region 1 `TOPOLOGY` (read-only), region 2 the thread's
`IN_TASK` byte, whose address is the frame's word at `64`.
-/

namespace ProverX64V3Clmul.Pool.FinishCall

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- `TOPOLOGY`'s label. -/
def topoL : Label := "_RNvNtCsbEINLP2WzYj_8parallel8topology8TOPOLOGY"

/-- The jumps of `finish`'s head and publication, from `jumpTable code` (a hint the walk checks; the
whole function's table is too costly for the kernel to compute). -/
def jt : List (Nat × Nat) :=
  [(3624, 2241), (3628, 4444), (3633, 5179), (3637, 3670), (3641, 3674), (3702, 3708), (3707, 3713),
    (3722, 5184), (3727, 4448), (3730, 3839), (3734, 3839), (3737, 4456), (3745, 4460),
    (3749, 4468), (3754, 5099), (3767, 5111), (3771, 4191), (3782, 3777), (3787, 3793),
    (3792, 3788), (3798, 4477), (3802, 4484), (3807, 5132), (3813, 3818), (3817, 4757),
    (3822, 4512), (3824, 3830), (3829, 4763), (3835, 4522), (3837, 3847), (3838, 5154),
    (3841, 3847), (4195, 4200), (4199, 3772), (4203, 4196), (4206, 4196), (4211, 4196),
    (4219, 4196)]

/-- The blocks that call a stop entry or a `OnceLock`'s setup, which the walks stop at: under the
cut's facts none is reached. -/
def stopBlocks : List Nat := [4444, 4448, 4456, 4460, 4468, 5099, 5111, 5179, 5184]

/-- The head's cuts: `L578`, `L581`, `L583`. -/
def headCuts : List Nat := [3674, 3713, 3728] ++ stopBlocks

/-- The frame (RSP at its offset 8), `TOPOLOGY` and the `IN_TASK` byte. -/
def headS : SState :=
  initRo [1] [2456, 20, 1] [(.rsp, .ptr 0 8)] [(topoL, 1)] [] [(.load 0 72 8, 2, 0)]

/-- After a `div`: RAX and RDX the variables `0` and `1`, the flags unknown. -/
def afterDiv (S : SState) : SState :=
  ((S.setReg .rax (some (.var 0))).setReg .rdx (some (.var 1))).setFlags unknownFlags

/-- `TOPOLOGY` not initialized (its `Once` word not `0`). -/
def cTopo : SBool := (SBool.cmp .eq .W32 (.bin .and .W32 (.load 1 16 4) (.load 1 16 4)) (.lit 0)).not

/-- `32 · num_threads()`, the chunks per thread's count. -/
def tS : Sym := .bin .shl .W64 (.bin .add .W64 (.load 1 8 8) (.load 1 0 8)) (.lit 5)

/-- The divisor is zero. -/
def cT0 : SBool := .cmp .eq .W64 tS (.lit 0)

/-- The outputs' count `L` (the frame's word at `16`). -/
def LS : Sym := .load 0 24 8

/-- `L` and `32 · T` below `2 ^ 32`. -/
def cSmall : SBool := .cmp .eq .W64 (.bin .shr .W64 (.bin .or .W64 LS tS) (.lit 32)) (.lit 0)

/-- The chunks' count `⌈L / 32·T⌉` from the quotient and the remainder (RAX, RDX at `L578`). -/
def qS : Sym :=
  .bin .sub .W64 (.bin .sub .W64 (.reg .rax) (.lit 18446744073709551615))
    (.ite (.cmp .ult .W64 (.reg .rdx) (.lit 1)) (.lit 1) (.lit 0))

/-- At least `64`. -/
def w0S : Sym := .ite (.cmp .ult .W64 qS (.lit 65)) (.lit 64) qS

/-- `max L 1`. -/
def maxS : Sym := .bin .add .W64 LS (.ite (.cmp .ult .W64 LS (.lit 1)) (.lit 1) (.lit 0))

/-- The chunk width `min (max L 1) w0`. -/
def wS : Sym := .ite (.not (.cmp .ult .W64 maxS w0S)) w0S maxS

/-- `L + w - 1`. -/
def mS : Sym := .bin .sub .W64 (.bin .add .W64 LS wS) (.lit 1)

/-- `L + w - 1` and `w` below `2 ^ 32`. -/
def cSmall2 : SBool := .cmp .eq .W64 (.bin .shr .W64 (.bin .or .W64 mS wS) (.lit 32)) (.lit 0)

/-- The environment's chain's first words: at `1024` the view (the outputs' base, `w`, `L`), at
`664` the width, at `448` the closure's two references, at `672` its address. -/
def chainA : List Write :=
  [⟨0, 1048, 8, LS⟩, ⟨0, 1040, 8, wS⟩, ⟨0, 1032, 8, .load 0 32 8⟩, ⟨0, 680, 8, .ptr 0 456⟩,
    ⟨0, 464, 8, .ptr 0 672⟩, ⟨0, 456, 8, .ptr 0 319⟩, ⟨0, 672, 8, wS⟩]

/-- `IN_TASK` set. -/
def cIn : SBool := (SBool.cmp .eq .W8 (.load 2 0 1) (.lit 0)).not

/-- The chain's last words: at `800` the closure's and the view's addresses, at `704` the
environment's word; `IN_TASK` set. -/
def chainB : List Write :=
  [⟨2, 0, 1, .lit 1⟩, ⟨0, 712, 8, .ptr 0 808⟩, ⟨0, 816, 8, .ptr 0 1032⟩, ⟨0, 808, 8, .ptr 0 680⟩]

/-- Whether `S` holds each of `rs` as its atom. -/
def keepsAll (S : SState) (rs : List Reg64) : Bool := rs.all fun r ↦ S.reg r == some (.reg r)

end

end ProverX64V3Clmul.Pool.FinishCall
