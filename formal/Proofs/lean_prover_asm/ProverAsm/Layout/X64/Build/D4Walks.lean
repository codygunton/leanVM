module

public import ProverAsm.Layout.X64.Build.WalkGen
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Layout.X64.Build.WalkGen
public meta import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution

/-!
# The memory image's dispatch (D4): its walks and edge checks

`leafD4Ok` (`leafGen` over D4's cuts) checks every leaf of a walk from D4's start (`c5`) and the small memory's fill
(`cP4`, `cL4`, `cC4`, `cG4`): a stop, or an edge to D4's next cut, to the dispatch's head `cH4` or to S5's start
`c6`. The dispatch from `cH4` is lane B's kit's, with its own walks (`Build.D4Site`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

/-- D4's calls: none (the dispatch's are the kit's walks', `Build.D4Site`). -/
def callD4 (_A : Cut2) (_l : Label) (_r : Nat) (_S : SState) : Bool := false

/-- The memory's length (ghost 24) at least a block of cells (`1024`): the dispatch's side of D4's start. -/
def bigC : SBool × Bool := (smallC, true)

/-- **An edge of the small fill to `B`** (at `j`) takes one of `alt4`'s ways: its conditions hold, its ghosts are the
way's; from D4's start (whose walks may write the `Pool`) it writes only the frame and `IN_TASK`. -/
def wayOk (A B : Cut2) (j : Nat) (lf : Leaf) : Bool :=
  (alt4 A.i j).any (fun p => p.1.all lf.conds.contains && p.2.all fun q => sv (σE A B lf.S) q.1 == q.2) &&
    (A.i != 2158 || writesWithin lf.S lim4)

/-- **A leaf of the small fill** (from one of its cuts, `smallSrc`): a stop, an edge taking one of `alt4`'s ways, or
a leaf of D4's start under `bigC` at the dispatch's head (`cH4`, 2174), its writes in `lim4`. -/
def pathOk (A : Cut2) (lf : Leaf) : Bool :=
  !smallSrc.contains A.i ||
    (A.i == 2158 && lf.conds.contains bigC && decide (lf.stop = .at 2174) && writesWithin lf.S lim4) ||
    match lf.stop with
    | .at j => stopSites.contains j || match cutD4 j with
      | some B => wayOk A B j lf
      | none => false
    | _ => false

/-- The slots the small fill writes from `cG4`: word `i` of column `c` (region `rN + 1 + c`) the cell's words `0`,
`8` and `16` (ghosts 238, 239, 237) and its `g_powers` entry (region `rN`). -/
def slots4 : List (Nat × Sym) :=
  [(rN + 1, .var 238), (rN + 2, .var 239), (rN + 3, .var 237), (rN + 4, .load rN 0 8)]

/-- **A leaf of `cG4` holds the four slots' writes** (`slots4`), each whole. -/
def slotsOk4 (A : Cut2) (lf : Leaf) : Bool :=
  A.i != 2370 || slots4.all fun q => (List.range 8).all fun i => findWrite q.1 i lf.S.mem == some (q.2, i)

/-- **A leaf of a walk of D4 from `A`**, its edge's aliases holding (`alEdge`), a stop only at a panic
(`stopPanic`), the small fill's ways (`pathOk`) and `cG4`'s slots written (`slotsOk4`). -/
def leafD4Ok (A : Cut2) (lf : Leaf) : Bool :=
  leafGen cutD4 callD4 [] A lf && alEdge cutD4 A lf && stopPanic (panicsD4 A) lf && pathOk A lf && slotsOk4 A lf

sym_walk_shared wkD4 := run code jt cutsD4 c5.i c5.S
sym_walk_shared wkPD4 := run code jt cutsD4 cP4.i cP4.S
sym_walk_shared wkLD4 := run code jt cutsD4 cL4.i cL4.S
sym_walk_shared wkCD4 := run code jt cutsD4 cC4.i cC4.S
sym_walk_shared wkGD4 := run code jt cutsD4 cG4.i cG4.S

/-! ## The edge checks, each in the module of its walk -/

theorem wkD4_ok : leavesOk (run code jt cutsD4 c5.i c5.S) (leafD4Ok c5) = true := by
  decide +kernel

theorem wkPD4_ok : leavesOk (run code jt cutsD4 cP4.i cP4.S) (leafD4Ok cP4) = true := by
  decide +kernel

theorem wkLD4_ok : leavesOk (run code jt cutsD4 cL4.i cL4.S) (leafD4Ok cL4) = true := by
  decide +kernel

theorem wkCD4_ok : leavesOk (run code jt cutsD4 cC4.i cC4.S) (leafD4Ok cC4) = true := by
  decide +kernel

theorem wkGD4_ok : leavesOk (run code jt cutsD4 cG4.i cG4.S) (leafD4Ok cG4) = true := by
  decide +kernel

end

end ProverAsm.Layout.X64.Build
