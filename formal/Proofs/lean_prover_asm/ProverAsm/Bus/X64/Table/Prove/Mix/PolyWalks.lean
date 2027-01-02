module

public import ProverAsm.Bus.X64.BodyKit.Stage
public import ProverAsm.Bus.X64.Table.Prove.Home
public import Elf.X64.Got
public import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Bus.TableSumcheckProve
public import ProverAsm.Bus.X64.BodyKit.XorEq
public meta import ProverAsm.Bus.X64.BodyKit.XorEq
public meta import ProverAsm.Bus.X64.BodyKit.Stage
public meta import ProverAsm.Bus.X64.Table.Prove.Home
public meta import Elf.X64.Got
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Cut2
public meta import Bridge.ProverX64V3Clmul.Code.Bus.TableSumcheckProve

/-!
# The coefficients of a round's polynomial (2963 to 3365): the walks

Ghost 17 of a template is the frame's start, 18 is RBP. An element has its limbs in three ghosts in a row. The factor of the quadratic part is `e = 1 + zeta[m]`, the running claim with the waiting tables' part `A`,
the messages' sums `p` and `s`.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Mix

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.BodyKit
open ProverX64V3Clmul.Bus.TableSumcheckProve (code jumpTargets)
open ProverX64V3Clmul.Field.Powers (xr tableLanes gSpillLo gSpillHi)

set_option Elab.async false

@[expose] public section

/-- The element in the ghosts from `i` on. -/
def el (i : Nat) : Nat → Sym := fun j ↦ .var (i + j)

/-- **The weights are halved.** Region 1 is the table of the reduction, region 2 is `zeta[m]`. Ghosts: 20 the half, 21 and 22 the last variable and the number of coordinates, 40 the product of the challenges, 43 the sum
of the waiting tables, 46 the low limbs of the claim, 50 `zeta[m]`. -/
def mixT : Cut2 where
  i := 2963
  rs := [(17, 3848), (19, 16), (23, 24)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r15, .var 42), (.r11, .ptr 2 0), (.rax, .var 20)]
  words := [fw 1920 (.var 21), fw 672 (.var 22), fw 1888 (.var 40), fw 1896 (.var 41), fw 1872 (.var 43), fw 1880 (.var 44), fw 1272 (.var 45), fw 192 (.var 46), fw 200 (.var 47), ⟨1, 0, 8, .lit gSpillLo⟩, ⟨1, 8, 8, .lit gSpillHi⟩,
    ⟨2, 0, 8, .var 50⟩, ⟨2, 8, 8, .var 51⟩, ⟨2, 16, 8, .var 52⟩]
  labels := [(".LCPI336_5", 1)]
  bounds := frameBounds [(1888, 16), (1872, 16), (2080, 16), (2048, 16), (192, 16)] ++ [(.bin .and .W64 (.ptr 1 0) (.lit 15), 1)]
  ro := [1, 2]

/-- What is in the frame for the coefficients. Ghosts: 46 the claim, 60 and 64 `p` and `s`, 19 the transcript. -/
abbrev polyW : List Write := [fw 256 (.var 48), fw 192 (.var 46), fw 200 (.var 47), fw 480 (.var 62), fw 488 (.var 66), fw 384 (.var 60), fw 392 (.var 61), fw 1664 (.var 64), fw 1672 (.var 65), fw 440 (.var 19)]

/-- The places of aligned moves. -/
abbrev polyB : List (Nat × Nat) := [(480, 16), (384, 16), (1664, 16), (192, 16), (1984, 16), (1536, 16), (2400, 16), (2336, 16), (1584, 16), (1888, 16)]

/-- **`zeta[m]` is zero.** Ghosts: 50 `e`, whose last limb is zero, 56 the limbs of `A`, the last without the claim's. -/
def zeroT : Cut2 where
  i := 3245
  ret := 3366
  rs := [(17, 3848)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.rdx, .lit 0), (.r14, .var 50), (.r12, .var 51), (.r13, .var 58), (.r15, .var 53)]
  vregs := [(.mm15, [.var 56, .var 57]), (.mm9, [.lit 0, xr (.var 50) (.var 51)]), (.mm10, tableLanes)]
  words := polyW
  bounds := frameBounds polyB

/-- **`zeta[m]` is not zero**: the code inverts it, by its norm. Ghosts: 50 `zeta[m]`, 53 `e`'s first limb, 56 as above. -/
def normT : Cut2 where
  i := 3033
  rs := [(17, 3848)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r15, .var 50), (.r12, .var 51), (.rdx, .var 52), (.r14, .var 53), (.r13, .var 58)]
  vregs := [(.mm15, [.var 56, .var 57]), (.mm9, [.var 52, xr (.var 53) (.var 51)]), (.mm10, tableLanes), (.mm0, [.var 52])]
  words := []
  bounds := frameBounds [(32, 16), (224, 16), (96, 16), (352, 16)]

/-- **The product of the two conjugates**, ghosts 70 to 72. -/
def conjT : Cut2 where
  i := 3093
  ret := 3118
  rs := [(17, 3848)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r15, .var 50), (.r12, .var 51), (.rbx, .var 52), (.r14, .var 53), (.r13, .var 58), (.rsi, .var 72)]
  vregs := [(.mm6, [.var 70, .var 71]), (.mm1, [.var 50]), (.mm2, [.var 50, .var 51]), (.mm0, [.var 52]), (.mm3, [xr (.var 50) (.var 52), xr (.var 51) (.var 52)]), (.mm10, tableLanes)]
  words := []
  bounds := frameBounds [(1120, 16), (160, 16)]

/-- **Back from `F64::inv`**, ghost 73 the inverse of the norm. Region 1 is the table. -/
def backT : Cut2 where
  i := 3118
  rs := [(17, 3848), (20, 16)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r15, .var 50), (.r12, .var 51), (.rbx, .var 52), (.r14, .var 53), (.r13, .var 58), (.rax, .var 73)]
  words := [fw 160 (.var 70), fw 168 (.var 71), fw 1120 (.var 72), fw 1128 (.lit 0), ⟨1, 0, 8, .lit gSpillLo⟩, ⟨1, 8, 8, .lit gSpillHi⟩]
  labels := [(".LCPI336_5", 1)]
  bounds := frameBounds [(1120, 16), (160, 16)] ++ [(.bin .and .W64 (.ptr 1 0) (.lit 15), 1)]
  ro := [1]

/-- **The inverse of `zeta[m]`**, ghosts 74 to 76. -/
def prodT : Cut2 where
  i := 3145
  rs := [(17, 3848)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r15, .var 50), (.r12, .var 51), (.rbx, .var 52), (.r14, .var 53), (.r13, .var 58), (.rsi, .var 76)]
  vregs := [(.mm6, [.var 74, .var 75]), (.mm8, tableLanes)]
  words := [fw 32 (.var 56), fw 40 (.var 57), fw 224 (.var 52), fw 232 (xr (.var 53) (.var 51)), fw 96 (.var 51), fw 104 (.lit 0), fw 352 (.var 52), fw 360 (.var 52), fw 384 (.var 60), fw 392 (.var 61), fw 480 (.var 62), fw 488 (.var 66),
    fw 256 (.var 48)]
  bounds := frameBounds [(96, 16), (384, 16), (480, 16), (224, 16), (32, 16), (352, 16)]

/-- **The linear part before the division**, ghosts 77 to 79. The product `e * p` is in parts: the sums of 80, 82, 84, 86 and of 81, 83, 85, 87, and of 88 to 91. -/
def quotT : Cut2 where
  i := 3194
  ret := 3366
  rs := [(17, 3848), (20, 16)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r15, .var 50), (.r12, .var 51), (.rbx, .var 52), (.r14, .var 53), (.r13, .var 79), (.rsi, .var 76), (.r11, .var 88), (.rax, .var 89), (.rcx, .var 90), (.rdx, .var 91), (.r10, .var 48)]
  vregs := [(.mm7, [.var 77, .var 78]), (.mm6, [.var 74, .var 75]), (.mm2, [.var 80, .var 81]), (.mm3, [.var 82, .var 83]), (.mm4, [.var 84, .var 85]), (.mm5, [.var 86, .var 87]), (.mm15, [.var 60, .var 61]), (.mm14, [.var 62, .var 66]),
    (.mm0, [xr (.var 53) (.var 52), xr (.var 51) (.var 52)]), (.mm1, [.var 52, xr (.var 53) (.var 51)])]
  words := [fw 96 (.var 53), fw 104 (.var 51), ⟨1, 0, 8, .lit gSpillLo⟩, ⟨1, 8, 8, .lit gSpillHi⟩] ++ polyW
  labels := [(".LCPI336_5", 1)]
  bounds := frameBounds ([(96, 16), (32, 16)] ++ polyB) ++ [(.bin .and .W64 (.ptr 1 0) (.lit 15), 1)]
  ro := [1]

sym_walk wMix := run code jumpTargets [3033, 3245, 5800] mixT.i mixT.S
sym_walk wZero := run code jumpTargets [3366] zeroT.i zeroT.S
sym_walk wNorm := run code jumpTargets [3093] normT.i normT.S
sym_walk wConj := run code jumpTargets [3118] conjT.i conjT.S
sym_walk wBack := run code jumpTargets [3145] backT.i backT.S
sym_walk wProd := run code jumpTargets [3194] prodT.i prodT.S
sym_walk wQuot := run code jumpTargets [3366] quotT.i quotT.S

end

end ProverAsm.Bus.X64.Table.Prove.Mix
