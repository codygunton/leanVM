module

public import ProverAsm.Witness.X64.Lanes.Tpl
public meta import ProverAsm.Witness.X64.Lanes.Tpl
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64), the placed write's frees: the walks

After the put (8125, `.LBB520_1364`) the placed write frees its three temporary blocks, each
through `callq *%r15` (`free`) when its capacity is not zero: `place_value`'s (capacity at `512`,
pointer at `160`), the prior words' (`472`, `144`), the cells' (`112`, `96`); then the row (8143).

`fT`: the frame (region 0, from `R - 8`), RSP `R`, R15 (ghost 15), RBX (ghost 56) and the six
words (ghosts 50 to 55). One walk from each of 8125, 8131 and 8137 to the next, and the checks of
its leaves (`decide +kernel`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Frees

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Execute.SegmentsSegment
open ProverAsm.Witness.X64.Lanes (Tpl)

@[expose] public section

/-- The frees' template: the frame (region 0, `2808` bytes from `R - 8`); the cells' pointer
(`96`, ghost 50) and capacity (`112`, 51), the prior words' pointer (`144`, 52) and capacity
(`472`, 53), `place_value`'s pointer (`160`, 54) and capacity (`512`, 55). -/
def fT : Tpl where
  sizes := [2808]
  regs := [(.rsp, .ptr 0 8), (.r15, .var 15), (.rbx, .var 56)]
  known := [⟨0, 104, 8, .var 50⟩, ⟨0, 120, 8, .var 51⟩, ⟨0, 152, 8, .var 52⟩,
    ⟨0, 480, 8, .var 53⟩, ⟨0, 168, 8, .var 54⟩, ⟨0, 520, 8, .var 55⟩]

/-- The frees' jumps past a call. -/
def jtF : List (Nat × Nat) := [(8127, 8131), (8133, 8137), (8139, 8143)]

/-- **A call leaf of the frees**: RSP `R - 8`, RDI the block's pointer (ghost `p`), R15 and RBX
kept, the return slot its only write. -/
def callLeafOk (S : SState) (p : Nat) : Bool :=
  S.reg .rsp == some (.ptr 0 0) && S.reg .rdi == some (.var p) &&
    S.reg .r15 == some (.var 15) && S.reg .rbx == some (.var 56) && writesWithin S [(0, 0, 8)]

/-- **A leaf past a call**: RSP `R`, R15 and RBX kept, no write. -/
def skipLeafOk (S : SState) : Bool :=
  S.reg .rsp == some (.ptr 0 8) && S.reg .r15 == some (.var 15) &&
    S.reg .rbx == some (.var 56) && writesWithin S []

end

set_option Elab.async false

sym_walk wF0 := run code jtF [8131] 8125 fT.S
sym_walk wF1 := run code jtF [8137] 8131 fT.S
sym_walk wF2 := run code jtF [8143] 8137 fT.S

public section

theorem f0_skip : skipLeafOk wF0.S0 = true := by decide +kernel
theorem f0_call : callLeafOk wF0.S1 54 = true := by decide +kernel
theorem f1_skip : skipLeafOk wF1.S0 = true := by decide +kernel
theorem f1_call : callLeafOk wF1.S1 52 = true := by decide +kernel
theorem f2_skip : skipLeafOk wF2.S0 = true := by decide +kernel
theorem f2_call : callLeafOk wF2.S1 50 = true := by decide +kernel

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Frees
