module

public import ProverAsm.Bus.X64.BodyKit.Stage
public import ProverAsm.Bus.X64.Table.Prove.Home
public import ProverAsm.Bus.X64.Table.Prove.Msg.Mix
public import ProverAsm.Bus.X64.Table.Prove.Msg.Lanes
public import Elf.X64.Got
public import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Bus.TableSumcheckProve
public meta import ProverAsm.Bus.X64.BodyKit.Stage
public meta import ProverAsm.Bus.X64.Table.Prove.Home
public meta import ProverAsm.Bus.X64.Table.Prove.Msg.Mix
public meta import ProverAsm.Bus.X64.Table.Prove.Msg.Lanes
public meta import Elf.X64.Got
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Cut2
public meta import Bridge.ProverX64V3Clmul.Code.Bus.TableSumcheckProve

/-!
# The end of a table's first active round: the walks of the last free, of the record and of the waiting sum (2017 to 1354)
-/

namespace ProverAsm.Bus.X64.Table.Prove.Msg

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.BodyKit
open ProverX64V3Clmul.Bus.TableSumcheckProve (code jumpTargets)
open ProverAsm.Bus.X64.Table.Prove
open ProverX64V3Clmul.Field.Powers (xr tableLanes gSpillLo gSpillHi)

set_option Elab.async false

@[expose] public section

/-- **The linear part is to be freed** (2017). Region 1 is the GOT slot of `free`. Ghosts: 20 the buffer, 28 and 29 the low limbs of the quadratic coefficient. -/
def linFreeT : Cut2 where
  i := 2017
  ret := 2022
  rs := [(17, 3848), (19, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18)]
  vregs := [(.mm13, eight (.var 28) (.var 29) 49)]
  words := [fw 960 (.var 20), ⟨1, 0, 8, .label "free"⟩]
  labels := [(gotLabel "free", 1)]
  bounds := frameBounds [(96, 16)]
  ro := [1]

/-- **It is freed** (2022). -/
def linFreedT : Cut2 where
  i := 2022
  rs := [(17, 3848)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18)]
  words := [fw 96 (.var 28), fw 104 (.var 29)]
  bounds := frameBounds [(96, 16)]

/-- **The state goes into the table's record** (2024), which has none: region 1 is the `Option` of it, at 152 of the record. Ghosts: 20 the state's capacity, 21 its buffer, 28 and 29 as before. -/
def recordT : Cut2 where
  i := 2024
  ret := 2031
  rs := [(17, 3848), (19, 24)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18)]
  vregs := [(.mm13, eight (.var 28) (.var 29) 49)]
  words := [fw 1256 (.ptr 1 (-152)), ⟨1, 0, 8, .lit 18446744073709551615⟩, fw 432 (.var 20), fw 528 (.var 21)]
  bounds := frameBounds [(96, 16)]

/-- **The table's part of the waiting sum** (2038). Region 1 is the reduction's table. Ghosts: 20 to 22 the coordinate, 23 to 25 the endpoint at zero, 26, 27 and 30 that at one, 31 to 33 the waiting sum, 28 and 29 as before. -/
def mixT : Cut2 where
  i := 2038
  rs := [(17, 3848), (19, 16)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18)]
  vregs := [(.mm13, eight (.var 28) (.var 29) 49)]
  words := [fw 2480 (.var 20), fw 2488 (.var 21), fw 1120 (.var 21), fw 1312 (.var 22), fw 352 (.var 23), fw 360 (.var 24), fw 32 (.var 25), fw 40 (.var 30), fw 320 (.var 26), fw 328 (.var 27), fw 1872 (.var 31), fw 1880 (.var 32),
    fw 1272 (.var 33), ⟨1, 0, 8, .lit gSpillLo⟩, ⟨1, 8, 8, .lit gSpillHi⟩]
  labels := [(".LCPI336_5", 1)]
  bounds := frameBounds [(32, 16), (320, 16), (352, 16), (1872, 16), (2480, 16)] ++ [(.bin .and .W64 (.ptr 1 0) (.lit 15), 1)]
  ro := [1]

sym_walk wLinFree := run code jumpTargets [] linFreeT.i linFreeT.S
sym_walk wLinFreed := run code jumpTargets [2024] linFreedT.i linFreedT.S
sym_walk wRecord := run code jumpTargets [2038] recordT.i recordT.S
sym_walk wMix := run code jumpTargets [1354] mixT.i mixT.S

/-- **The words of the leaf**: the waiting sum with the table's part, and the endpoint that the round sends. -/
theorem mix_sums :
    hasWord mixT wMix.S0 0 1880 (mix0 (.var 20) (.var 21) (.var 22) (.var 23) (.var 24) (.var 25) (.var 26) (.var 27) (.var 30) (.var 31)) = true ∧
    hasWord mixT wMix.S0 0 1888 (mix1 (.var 20) (.var 21) (.var 22) (.var 23) (.var 24) (.var 25) (.var 26) (.var 27) (.var 30) (.var 32)) = true ∧
    hasWord mixT wMix.S0 0 1280 (mix2 (.var 20) (.var 21) (.var 22) (.var 23) (.var 24) (.var 25) (.var 26) (.var 27) (.var 30) (.var 33)) = true ∧
    lanes wMix.S0 .mm0 (pickS (.var 20) (.var 21) (.var 22) (.var 23) (.var 26)) (pickS (.var 20) (.var 21) (.var 22) (.var 24) (.var 27)) = true ∧
    decide (wMix.S0.reg .rax = some (.ite (.not (zeroS (.var 20) (.var 21) (.var 22))) (.var 25) (.var 30))) = true := by
  decide +kernel

end

end ProverAsm.Bus.X64.Table.Prove.Msg
