module

public import ProverAsm.Witness.X64.Lanes.Tpl
public meta import ProverAsm.Witness.X64.Lanes.Tpl
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Bridge.ProverAsm.Statement.Runtime.Basic

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64): the unplaced write's bounds panic

The unplaced write's page lookups (`put`'s, 7397, and `bump`'s, 7477) fail to `.LBB520_1682` (directive 10575), a copy of `.LBB520_898`: it calls
`Option::expect_failed`. The site is dead (decision 14 (c)): the own cells lie in the pages (`Side.ownPaged`), so no walk reaches it.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Unplaced

@[expose] public section

/-- The unplaced write's bounds panic's directive (`.LBB520_1682`). -/
abbrev panicAt1682 : Nat := 10575

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Unplaced
