module

public import ProverAsm.Bus.X64.Products.BL.Edge
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Products.BL.Edge
public meta import Bridge.ProverX64V3Clmul.Code.Bus.GkrProveProductsWith

/-!
# `BL`'s walks of tree 2: `next_level`'s dispatch: inline, or on the pool (the wake loop, `drain`, the join)

Per cut `c` of `c704`, `c748`, `c723`, `c1013`, `c1021`, `c1032`, `c782`, `c787`, `c790`, `c853`, the walk `w<c>_2` and the check of its leaves
(`walkB`): every leaf at a cut of `tgts 2` passes `edgeOk2`, every call leaf `callOk2` and
returns to the cut's `ret`, every other leaf is at a refuted stop or a call of a stop entry,
decided on the compiled walk. `ok704`: `c704`'s inline call and its branch to the pool; `ok723`: the inline path's edge to `c853`. The walks' states are shared (`sym_walk_shared`): the tail's
product's values repeat their subterms.
-/

namespace ProverAsm.Bus.X64.Products.BL

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.GkrProveProductsWith (code jumpTargets)

set_option Elab.async false

@[expose] public section

sym_walk_shared w704_2 := run code jumpTargets stops (c704 2).i (c704 2).S
sym_walk_shared w748_2 := run code jumpTargets stops (c748 2).i (c748 2).S
sym_walk_shared w723_2 := run code jumpTargets stops (c723 2).i (c723 2).S
sym_walk_shared w1013_2 := run code jumpTargets stops (c1013 2).i (c1013 2).S
sym_walk_shared w1021_2 := run code jumpTargets stops (c1021 2).i (c1021 2).S
sym_walk_shared w1032_2 := run code jumpTargets stops (c1032 2).i (c1032 2).S
sym_walk_shared w782_2 := run code jumpTargets stops (c782 2).i (c782 2).S
sym_walk_shared w787_2 := run code jumpTargets stops (c787 2).i (c787 2).S
sym_walk_shared w790_2 := run code jumpTargets stops (c790 2).i (c790 2).S
sym_walk_shared w853_2 := run code jumpTargets stops (c853 2).i (c853 2).S

theorem e704_2 : walkB (c704 2) (tgts 2) (run code jumpTargets stops (c704 2).i (c704 2).S) = true := by
  decide +kernel

theorem e748_2 : walkB (c748 2) (tgts 2) (run code jumpTargets stops (c748 2).i (c748 2).S) = true := by
  decide +kernel

theorem e723_2 : walkB (c723 2) (tgts 2) (run code jumpTargets stops (c723 2).i (c723 2).S) = true := by
  decide +kernel

theorem e1013_2 : walkB (c1013 2) (tgts 2) (run code jumpTargets stops (c1013 2).i (c1013 2).S) = true := by
  decide +kernel

theorem e1021_2 : walkB (c1021 2) (tgts 2) (run code jumpTargets stops (c1021 2).i (c1021 2).S) = true := by
  decide +kernel

theorem e1032_2 : walkB (c1032 2) (tgts 2) (run code jumpTargets stops (c1032 2).i (c1032 2).S) = true := by
  decide +kernel

theorem e782_2 : walkB (c782 2) (tgts 2) (run code jumpTargets stops (c782 2).i (c782 2).S) = true := by
  decide +kernel

theorem e787_2 : walkB (c787 2) (tgts 2) (run code jumpTargets stops (c787 2).i (c787 2).S) = true := by
  decide +kernel

theorem e790_2 : walkB (c790 2) (tgts 2) (run code jumpTargets stops (c790 2).i (c790 2).S) = true := by
  decide +kernel

theorem e853_2 : walkB (c853 2) (tgts 2) (run code jumpTargets stops (c853 2).i (c853 2).S) = true := by
  decide +kernel



/-- **`c704`'s leaves**: the inline call of the trampoline (`tramp5`, back at `c723`) passes
`callOk2` with no ghost set, the return slot and `IN_TASK`'s byte its ranges, RSP the return slot,
RDI the job's data, RSI `0`, RDX the chunks' count; such a leaf exists. The branch to `c748`
passes `edgeOk2`, its only ghost the pool (69, `POOL`'s word, region 22), its new region the
pool's (25), its only write `IN_TASK`'s byte, taken with two threads (`thrC`). -/
theorem ok704_2 : ((run code jumpTargets stops (c704 2).i (c704 2).S).getD []).all (fun l =>
    (l.stop != .call tramp5 723 || (callOk2 [] [] [] (c704 2) (c723 2) 25 l.S [(9, 0, 8), (24, 0, 1)] [] [] &&
      l.S.reg .rsp == some (.ptr 8 (-8)) && l.S.reg .rdi == some (.ptr 8 992) &&
      l.S.reg .rsi == some (.lit 0) && l.S.reg .rdx == some tasksS)) &&
    (l.stop != .at 748 || (σOf [] (c704 2) (c748 2) l.S == [(69, .load 22 0 8)] &&
      edgeOk2 [(69, .load 22 0 8)] (c704 2) (c748 2) 25 l.S [(24, 0, 1)] && l.conds.contains (thrC, true)))) &&
    ((run code jumpTargets stops (c704 2).i (c704 2).S).getD []).any (·.stop == .call tramp5 723) = true := by
  decide +kernel

/-- **`c723`'s leaves at `c853`**: `edgeOk2` with no ghost set, no new region, no write. -/
theorem ok723_2 : ((run code jumpTargets stops (c723 2).i (c723 2).S).getD []).all (fun l =>
    l.stop != .at 853 || edgeOk2 [] (c723 2) (c853 2) 25 l.S []) = true := by
  decide +kernel

/-- **`c853`'s leaf at `c992`** (no tail, `rem0`): its only ghost `layers[level + 2]`'s header (79,
`a992`), its only write `IN_TASK`'s byte. -/
theorem ok853_2 : ((run code jumpTargets stops (c853 2).i (c853 2).S).getD []).all (fun l =>
    l.stop != .at 992 || (σOf [] (c853 2) (c992 2) l.S == [(79, a992)] &&
      edgeOk2 [(79, a992)] (c853 2) (c992 2) 25 l.S [(24, 0, 1)] && l.conds == [(rem0, true)])) = true := by
  decide +kernel

/-- **The pool's path's leaves** (`ok748L` to `ok790L`): the publication, the wake loop, `drain`
and the join, each leaf's edge or refuted slow path. -/
theorem okPool_2 :
    ((run code jumpTargets stops (c748 2).i (c748 2).S).getD []).all (ok748L 2) &&
    ((run code jumpTargets stops (c1013 2).i (c1013 2).S).getD []).all (ok1013L 2) &&
    ((run code jumpTargets stops (c1021 2).i (c1021 2).S).getD []).all (ok1021L 2) &&
    ((run code jumpTargets stops (c1032 2).i (c1032 2).S).getD []).all (ok1032L 2) &&
    ((run code jumpTargets stops (c782 2).i (c782 2).S).getD []).all (ok782L 2) &&
    ((run code jumpTargets stops (c787 2).i (c787 2).S).getD []).all (ok787L 2) &&
    ((run code jumpTargets stops (c790 2).i (c790 2).S).getD []).all (ok790L 2) = true := by
  decide +kernel

end

end ProverAsm.Bus.X64.Products.BL
