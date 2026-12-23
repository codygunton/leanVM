module

public import ProverX64V3Clmul.Shim.Start.Exit
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Shim.Start.Cuts

/-!
# `start`'s phase H: the cuts and walks from `tail` to the return

The walks only; the proof of `TailWalk` on them is not written yet.

The failure cuts (`Shim/Start/Cuts.lean`) chain to the return with the status in R15 (ghost `29`):
`errWit` (645) drops the witness and reaches `errMap` (570) through `afterWit` (648); `errMap`
drops the hint map and reaches `errOps` (574); `errOps` frees the instructions' buffer and reaches
`errNames` (193) through `afterOps` (580); `errNames` frees the names' buffer and reaches `ret`
(199, `.LBB19_134`), which writes the status into `res` and returns.
-/

namespace ProverX64V3Clmul.Shim.Start

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Prove.LeanvmProverPinStart (code)

set_option Elab.async false

@[expose] public section


def h557 : Cut2 := mk 557 [(.rbx, .var 33), (.r15, .var 34)] (namesW ++ witW) (ret := 561)
def h561 : Cut2 := mk 561 [] (namesW ++ witW) (ret := 564)
def h564 : Cut2 := mk 564 [] namesW
def copyW : List Write :=
  [slotW 832 (.var 44), slotW 840 (.var 45), slotW 848 (.var 46), slotW 856 (.var 47),
    slotW 864 (.var 48), slotW 872 (.var 49), slotW 400 (.var 52), slotW 408 (.var 53),
    slotW 416 (.var 54), slotW 208 (.var 101), slotW 216 (.var 102), slotW 224 (.var 103),
    slotW 232 (.var 104), slotW 64 (.var 105), slotW 72 (.var 106)]
def alignB : List (Sym × Nat) := [alignFactAt 0 24 16, alignFactAt 0 72 16, alignFactAt 0 408 16]
def h649 : Cut2 :=
  mk 649 [(.rbx, .var 33), (.r15, .var 34), (.r14, .var 100)] (namesW ++ opsW ++ mapW ++ witW)
    (bounds := alignB) (ret := 669)
def h669 : Cut2 :=
  mk 669 [(.rbx, .var 33), (.r15, .var 34), (.r12, .var 35), (.r14, .var 100)]
    (opsW ++ mapW ++ witW ++ copyW) (bounds := alignB) (ret := 694)
def h694 : Cut2 :=
  mk 694 [] [slotW 16 (.var 52), slotW 24 (.var 53), slotW 32 (.var 54), slotW 208 (.var 101),
    slotW 216 (.var 102), slotW 224 (.var 103), slotW 232 (.var 104), slotW 64 (.var 105),
    slotW 72 (.var 106)] (bounds := alignB) (ret := 743)
def h743 : Cut2 := mk 743 [] [⟨1, 0, 8, .lit 18446744073709551615⟩, ⟨1, 8, 4, .lit 2⟩]
def cutsH : List Nat := [193, 543, 557, 561, 564, 645, 649, 669, 694, 743]
sym_walk wTail := run code jt cutsH tail.i tail.S
sym_walk wH557 := run code jt cutsH h557.i h557.S
sym_walk wH561 := run code jt cutsH h561.i h561.S
sym_walk wH564 := run code jt cutsH h564.i h564.S
sym_walk wH649 := run code jt cutsH h649.i h649.S
sym_walk wH669 := run code jt cutsH h669.i h669.S
sym_walk wH694 := run code jt cutsH h694.i h694.S
sym_walk wH743 := run code jt cutsH h743.i h743.S

end

end ProverX64V3Clmul.Shim.Start
