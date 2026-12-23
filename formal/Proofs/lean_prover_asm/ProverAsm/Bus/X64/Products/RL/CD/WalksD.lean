module

public import ProverAsm.Bus.X64.Products.RL.CD.Step
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public import ProverAsm.Heavy
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Call2
public meta import ProverAsm.Bus.X64.Products.RL.CD.Step
public meta import Bridge.ProverX64V3Clmul.Code.Bus.GkrProveProductsWith

/-!
# `gkr::prove_products_with`: `RL`'s vertical message, part d's walks

The walks from part d's cuts (`CD.Cuts`, `stopsCD`), the chunks' `Vec` and the three `coarsen`s,
up to part e's entry `ve`, each checked by `walkCD` against its cuts `ts<c>` and its calls' cuts
`cs<c>`: `__rust_alloc` and `__rust_realloc` (RAX) and `coarsen` (its result at 1344, the range
`[1344, 1368)`); a leaf at a panic's call has RSP the local area's base; the chunks' failed growth (8898)
is left to the caller (`outs`).
-/

namespace ProverAsm.Bus.X64.Products.RL.CD

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.GkrProveProductsWith

set_option Elab.async false

@[expose] public section

/-- `coarsen`'s results: the `Vec` at 1344 (ghosts from `j`), its range. -/
def coRes (c : Cut2) (j : Nat) : CTgt :=
  { c := c, gs := [], resM := [(8, 1344, j), (8, 1352, j + 1), (8, 1360, j + 2)], clim := [(8, 1344, 1368)] }

/-- `__rust_alloc`'s and `__rust_realloc`'s results: RAX. -/
def alRes (c : Cut2) : CTgt := { c := c, gs := gsAl, res := [(.rax, 1320)] }
def grRes (c : Cut2) : CTgt := { c := c, gs := gsGr, res := [(.rax, 1328)] }

end

@[expose] public section

sym_walk wd0 := run code jumpTargets stopsCD d0.i d0.S

/-- `wd0`'s cuts. -/
def tsd0 : List Tgt := [⟨cc0, gsCc⟩]

/-- `wd0`'s calls' cuts. -/
def csd0 : List CTgt := [alRes (chA 1), alRes (chA 2), alRes (chA 3)]

end

public section

theorem okd0 : walkCD d0 tsd0 csd0 [] (run code jumpTargets stopsCD d0.i d0.S) = true := by
  heavy_decide

end

@[expose] public section

sym_walk wchA1 := run code jumpTargets stopsCD (chA 1).i (chA 1).S

/-- `wchA1`'s cuts. -/
def tschA1 : List Tgt := [⟨(chB 1), []⟩]

/-- `wchA1`'s calls' cuts. -/
def cschA1 : List CTgt := []

end

public section

theorem okchA1 : walkCD (chA 1) tschA1 cschA1 [] (run code jumpTargets stopsCD (chA 1).i (chA 1).S) = true := by
  heavy_decide

end

@[expose] public section

sym_walk wchB1 := run code jumpTargets stopsCD (chB 1).i (chB 1).S

/-- `wchB1`'s cuts. -/
def tschB1 : List Tgt := [⟨(chL 1), gsLp⟩]

/-- `wchB1`'s calls' cuts. -/
def cschB1 : List CTgt := []

end

public section

theorem okchB1 : walkCD (chB 1) tschB1 cschB1 [] (run code jumpTargets stopsCD (chB 1).i (chB 1).S) = true := by
  heavy_decide

end

@[expose] public section

sym_walk wchL1 := run code jumpTargets stopsCD (chL 1).i (chL 1).S

/-- `wchL1`'s cuts. -/
def tschL1 : List Tgt := [⟨cc0, gsCc⟩, ⟨(chL 1), gsLp⟩, ⟨(chL 2), gsLp⟩, ⟨(chL 3), gsLp⟩]

/-- `wchL1`'s calls' cuts. -/
def cschL1 : List CTgt := [grRes (chG 1), grRes (chG 2), grRes (chG 3)]

end

public section

theorem okchL1 : walkCD (chL 1) tschL1 cschL1 [8898] (run code jumpTargets stopsCD (chL 1).i (chL 1).S) = true := by
  heavy_decide

end

@[expose] public section

sym_walk wchG1 := run code jumpTargets stopsCD (chG 1).i (chG 1).S

/-- `wchG1`'s cuts. -/
def tschG1 : List Tgt := [⟨(chN 1), []⟩]

/-- `wchG1`'s calls' cuts. -/
def cschG1 : List CTgt := []

end

public section

theorem okchG1 : walkCD (chG 1) tschG1 cschG1 [] (run code jumpTargets stopsCD (chG 1).i (chG 1).S) = true := by
  heavy_decide

end

@[expose] public section

sym_walk wchN1 := run code jumpTargets stopsCD (chN 1).i (chN 1).S

/-- `wchN1`'s cuts. -/
def tschN1 : List Tgt := [⟨(chL 1), gsLp⟩]

/-- `wchN1`'s calls' cuts. -/
def cschN1 : List CTgt := []

end

public section

theorem okchN1 : walkCD (chN 1) tschN1 cschN1 [] (run code jumpTargets stopsCD (chN 1).i (chN 1).S) = true := by
  heavy_decide

end

@[expose] public section

sym_walk wchA2 := run code jumpTargets stopsCD (chA 2).i (chA 2).S

/-- `wchA2`'s cuts. -/
def tschA2 : List Tgt := [⟨(chB 2), []⟩]

/-- `wchA2`'s calls' cuts. -/
def cschA2 : List CTgt := []

end

public section

theorem okchA2 : walkCD (chA 2) tschA2 cschA2 [] (run code jumpTargets stopsCD (chA 2).i (chA 2).S) = true := by
  heavy_decide

end

@[expose] public section

sym_walk wchB2 := run code jumpTargets stopsCD (chB 2).i (chB 2).S

/-- `wchB2`'s cuts. -/
def tschB2 : List Tgt := [⟨(chL 2), gsLp⟩]

/-- `wchB2`'s calls' cuts. -/
def cschB2 : List CTgt := []

end

public section

theorem okchB2 : walkCD (chB 2) tschB2 cschB2 [] (run code jumpTargets stopsCD (chB 2).i (chB 2).S) = true := by
  heavy_decide

end

@[expose] public section

sym_walk wchL2 := run code jumpTargets stopsCD (chL 2).i (chL 2).S

/-- `wchL2`'s cuts. -/
def tschL2 : List Tgt := [⟨cc0, gsCc⟩, ⟨(chL 2), gsLp⟩, ⟨(chL 3), gsLp⟩]

/-- `wchL2`'s calls' cuts. -/
def cschL2 : List CTgt := [grRes (chG 2), grRes (chG 3)]

end

public section

theorem okchL2 : walkCD (chL 2) tschL2 cschL2 [8898] (run code jumpTargets stopsCD (chL 2).i (chL 2).S) = true := by
  heavy_decide

end

@[expose] public section

sym_walk wchG2 := run code jumpTargets stopsCD (chG 2).i (chG 2).S

/-- `wchG2`'s cuts. -/
def tschG2 : List Tgt := [⟨(chN 2), []⟩]

/-- `wchG2`'s calls' cuts. -/
def cschG2 : List CTgt := []

end

public section

theorem okchG2 : walkCD (chG 2) tschG2 cschG2 [] (run code jumpTargets stopsCD (chG 2).i (chG 2).S) = true := by
  heavy_decide

end

@[expose] public section

sym_walk wchN2 := run code jumpTargets stopsCD (chN 2).i (chN 2).S

/-- `wchN2`'s cuts. -/
def tschN2 : List Tgt := [⟨(chL 2), gsLp⟩]

/-- `wchN2`'s calls' cuts. -/
def cschN2 : List CTgt := []

end

public section

theorem okchN2 : walkCD (chN 2) tschN2 cschN2 [] (run code jumpTargets stopsCD (chN 2).i (chN 2).S) = true := by
  heavy_decide

end

@[expose] public section

sym_walk wchA3 := run code jumpTargets stopsCD (chA 3).i (chA 3).S

/-- `wchA3`'s cuts. -/
def tschA3 : List Tgt := [⟨(chB 3), []⟩]

/-- `wchA3`'s calls' cuts. -/
def cschA3 : List CTgt := []

end

public section

theorem okchA3 : walkCD (chA 3) tschA3 cschA3 [] (run code jumpTargets stopsCD (chA 3).i (chA 3).S) = true := by
  heavy_decide

end

@[expose] public section

sym_walk wchB3 := run code jumpTargets stopsCD (chB 3).i (chB 3).S

/-- `wchB3`'s cuts. -/
def tschB3 : List Tgt := [⟨(chL 3), gsLp⟩]

/-- `wchB3`'s calls' cuts. -/
def cschB3 : List CTgt := []

end

public section

theorem okchB3 : walkCD (chB 3) tschB3 cschB3 [] (run code jumpTargets stopsCD (chB 3).i (chB 3).S) = true := by
  heavy_decide

end

@[expose] public section

sym_walk wchL3 := run code jumpTargets stopsCD (chL 3).i (chL 3).S

/-- `wchL3`'s cuts. -/
def tschL3 : List Tgt := [⟨cc0, gsCc⟩, ⟨(chL 3), gsLp⟩]

/-- `wchL3`'s calls' cuts. -/
def cschL3 : List CTgt := [grRes (chG 3)]

end

public section

theorem okchL3 : walkCD (chL 3) tschL3 cschL3 [8898] (run code jumpTargets stopsCD (chL 3).i (chL 3).S) = true := by
  heavy_decide

end

@[expose] public section

sym_walk wchG3 := run code jumpTargets stopsCD (chG 3).i (chG 3).S

/-- `wchG3`'s cuts. -/
def tschG3 : List Tgt := [⟨(chN 3), []⟩]

/-- `wchG3`'s calls' cuts. -/
def cschG3 : List CTgt := []

end

public section

theorem okchG3 : walkCD (chG 3) tschG3 cschG3 [] (run code jumpTargets stopsCD (chG 3).i (chG 3).S) = true := by
  heavy_decide

end

@[expose] public section

sym_walk wchN3 := run code jumpTargets stopsCD (chN 3).i (chN 3).S

/-- `wchN3`'s cuts. -/
def tschN3 : List Tgt := [⟨(chL 3), gsLp⟩]

/-- `wchN3`'s calls' cuts. -/
def cschN3 : List CTgt := []

end

public section

theorem okchN3 : walkCD (chN 3) tschN3 cschN3 [] (run code jumpTargets stopsCD (chN 3).i (chN 3).S) = true := by
  heavy_decide

end

@[expose] public section

sym_walk wcc0 := run code jumpTargets stopsCD cc0.i cc0.S

/-- `wcc0`'s cuts. -/
def tscc0 : List Tgt := []

/-- `wcc0`'s calls' cuts. -/
def cscc0 : List CTgt := [{ coRes co0 1300 with gs := gsCo }]

end

public section

theorem okcc0 : walkCD cc0 tscc0 cscc0 [] (run code jumpTargets stopsCD cc0.i cc0.S) = true := by
  heavy_decide

end

@[expose] public section

sym_walk wco0 := run code jumpTargets stopsCD co0.i co0.S

/-- `wco0`'s cuts. -/
def tsco0 : List Tgt := []

/-- `wco0`'s calls' cuts. -/
def csco0 : List CTgt := [coRes co1 1303]

end

public section

theorem okco0 : walkCD co0 tsco0 csco0 [] (run code jumpTargets stopsCD co0.i co0.S) = true := by
  heavy_decide

end

@[expose] public section

sym_walk wco1 := run code jumpTargets stopsCD co1.i co1.S

/-- `wco1`'s cuts. -/
def tsco1 : List Tgt := []

/-- `wco1`'s calls' cuts. -/
def csco1 : List CTgt := [coRes co2 1306]

end

public section

theorem okco1 : walkCD co1 tsco1 csco1 [] (run code jumpTargets stopsCD co1.i co1.S) = true := by
  heavy_decide

end

@[expose] public section

sym_walk wco2 := run code jumpTargets stopsCD co2.i co2.S

/-- `wco2`'s cuts. -/
def tsco2 : List Tgt := [⟨ve, []⟩]

/-- `wco2`'s calls' cuts. -/
def csco2 : List CTgt := []

end

public section

theorem okco2 : walkCD co2 tsco2 csco2 [] (run code jumpTargets stopsCD co2.i co2.S) = true := by
  heavy_decide

end

end ProverAsm.Bus.X64.Products.RL.CD
