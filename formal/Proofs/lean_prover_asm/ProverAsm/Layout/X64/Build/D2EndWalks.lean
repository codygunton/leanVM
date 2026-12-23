module

public import ProverAsm.Layout.X64.Build.D2Cuts
public import ProverAsm.Layout.X64.Build.Walks3
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Layout.X64.Build.D2Cuts
public meta import ProverAsm.Layout.X64.Build.Walks3
public meta import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution

/-!
# The pad tail's dispatch (D2): the walk from its inline end to S3's start

D2's inline path (the serial `memset`s, or no tail) ends at `c1552` (`.LBB325_250`, directive 1552) with S2's ghosts
and `IN_TASK` set. The block clears `IN_TASK` and reads the windows' number into R14 and RDX; S3 starts after it, at
`c3` (1560), with its own ghosts: `q`'s buffer is ghost 95 in S2 and 67 in S3, its length 94 and 68,
`taus[KECCAK] & 63` 93 and 62, `2^{taus[KECCAK]}` 96 and 63, the memory's log-size 100 and 69 (`σR`);
`c1552`'s placements' count, the literal `210`, is S3's ghost 41 (`c1552V`).

`wE2` is the walk from `c1552V` to 1560; `wE2_ok` checks its one leaf, the edge to `c3` under `σR`, its writes
`IN_TASK`'s byte.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

/-- S3's ghosts at `c1552`, as S2 names them: `taus[KECCAK] & 63`, `2^{taus[KECCAK]}`, `q`'s buffer and length, the
memory's log-size. -/
def σR : List (Nat × Sym) := [(62, .var 93), (63, .var 96), (67, .var 95), (68, .var 94), (69, .var 100)]

/-- The placements' count's word `576(%rsp)`, the literal `210` at `c1552`, as ghost 41 (S3's). -/
def unsub41 (w : Write) : Write := if w.r == 0 && w.off == 576 then { w with v := .var 41 } else w

/-- `c1552` with the placements' count ghost 41. -/
def c1552V : Cut2 := { c1552 with words := c1552.words.map unsub41 }

/-- The walk's cuts: S3's start and the stops. -/
def cutsE2 : List Nat := [1560] ++ stopSites

/-- `IN_TASK`'s byte, the walk's one write. -/
def limE2 : List (Nat × Nat × Nat) := [(4, 0, 1)]

/-- **The walk's leaf**: at S3's start, the edge to `c3` under `σR`, its writes `IN_TASK`'s byte, `c1552V`'s ranges
covered. -/
def leafE2 (lf : Leaf) : Bool :=
  decide (lf.stop = .at 1560) && edgeOk2 σR c1552V c3 rs3.length lf.S limE2 &&
    c1552V.dirty.all (covered σR [] c1552V c3)

sym_walk_shared wE2 := run code jt cutsE2 c1552V.i c1552V.S

theorem wE2_ok : leavesOk (run code jt cutsE2 c1552V.i c1552V.S) leafE2 = true := by
  rw [wE2]; decide +kernel

/-- `c1552`'s word `576(%rsp)` is the literal `210`. -/
theorem c1552_576 : ∀ w ∈ c1552.words, w.r == 0 && w.off == 576 → w.v = .lit 210 := by
  decide +kernel

end

end ProverAsm.Layout.X64.Build
