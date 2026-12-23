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
# `gkr::prove_products_with`: `RL`'s vertical message, part c's walks

The walks from part c's cuts (`CD.Cuts`, `stopsCD`), from the entry `c0` to the groups' blocks of
the three trees, each checked by `walkCD` against its cuts `ts<c>` and its calls' cuts `cs<c>`:
`free` (no results; its own stops `cf0`, `cf1`, `cf2`) and `posix_memalign` (EAX, the block at 672,
its range `[672, 680)`); a leaf at a panic's call has RSP the local area's base.
-/

namespace ProverAsm.Bus.X64.Products.RL.CD

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.GkrProveProductsWith

set_option Elab.async false

@[expose] public section

/-- `posix_memalign`'s results: EAX (1230), the block at 672 (1231), its range. -/
def pmRes : List (Reg64 × Nat) := [(.rax, 1230)]
def pmResM : List (Nat × Nat × Nat) := [(8, 672, 1231)]
def pmClim : List (Nat × Nat × Nat) := [(8, 672, 680)]

end

@[expose] public section

sym_walk wc0 := run code jumpTargets stopsCD c0.i c0.S

/-- `wc0`'s cuts. -/
def tsc0 : List Tgt := [⟨h721, gs721⟩]

/-- `wc0`'s calls' cuts. -/
def csc0 : List CTgt := []

end

public section

theorem okc0 : walkCD c0 tsc0 csc0 [] (run code jumpTargets stopsCD c0.i c0.S) = true := by
  heavy_decide

end

@[expose] public section

sym_walk wh721 := run code jumpTargets stopsCD h721.i h721.S

/-- `wh721`'s cuts. -/
def tsh721 : List Tgt := [⟨cf0, gsCf0⟩, ⟨fr0, gsH⟩, ⟨cf1, gsCf1⟩, ⟨fr1, gsFr1⟩, ⟨cf2, gsCf2⟩, ⟨fr2, gsFr2⟩, ⟨d0, gsD0⟩]

/-- `wh721`'s calls' cuts. -/
def csh721 : List CTgt := []

end

public section

theorem okh721 : walkCD h721 tsh721 csh721 [] (run code jumpTargets stopsCD h721.i h721.S) = true := by
  heavy_decide

end

@[expose] public section

sym_walk wcf0 := run code jumpTargets stopsCD cf0.i cf0.S

/-- `wcf0`'s cuts. -/
def tscf0 : List Tgt := []

/-- `wcf0`'s calls' cuts. -/
def cscf0 : List CTgt := [{ c := fr0, gs := gsH }]

end

public section

theorem okcf0 : walkCD cf0 tscf0 cscf0 [] (run code jumpTargets stopsCD cf0.i cf0.S) = true := by
  heavy_decide

end

@[expose] public section

sym_walk wfr0 := run code jumpTargets stopsCD fr0.i fr0.S

/-- `wfr0`'s cuts. -/
def tsfr0 : List Tgt := [⟨cf1, gsCf1⟩, ⟨fr1, gsFr1⟩, ⟨cf2, gsCf2⟩, ⟨fr2, gsFr2⟩, ⟨d0, gsD0⟩]

/-- `wfr0`'s calls' cuts. -/
def csfr0 : List CTgt := [{ c := pm0, gs := gsPm0, res := pmRes, resM := pmResM, clim := pmClim }]

end

public section

theorem okfr0 : walkCD fr0 tsfr0 csfr0 [] (run code jumpTargets stopsCD fr0.i fr0.S) = true := by
  heavy_decide

end

@[expose] public section

sym_walk wpm0 := run code jumpTargets stopsCD pm0.i pm0.S

/-- `wpm0`'s cuts. -/
def tspm0 : List Tgt := [⟨cf1, gsCf1⟩, ⟨fr1, gsFr1⟩, ⟨cf2, gsCf2⟩, ⟨fr2, gsFr2⟩, ⟨d0, gsD0⟩]

/-- `wpm0`'s calls' cuts. -/
def cspm0 : List CTgt := []

end

public section

theorem okpm0 : walkCD pm0 tspm0 cspm0 [] (run code jumpTargets stopsCD pm0.i pm0.S) = true := by
  heavy_decide

end

@[expose] public section

sym_walk wcf1 := run code jumpTargets stopsCD cf1.i cf1.S

/-- `wcf1`'s cuts. -/
def tscf1 : List Tgt := []

/-- `wcf1`'s calls' cuts. -/
def cscf1 : List CTgt := [{ c := fr1, gs := gsFr1 }]

end

public section

theorem okcf1 : walkCD cf1 tscf1 cscf1 [] (run code jumpTargets stopsCD cf1.i cf1.S) = true := by
  heavy_decide

end

@[expose] public section

sym_walk wfr1 := run code jumpTargets stopsCD fr1.i fr1.S

/-- `wfr1`'s cuts. -/
def tsfr1 : List Tgt := [⟨cf2, gsCf2⟩, ⟨fr2, gsFr2⟩, ⟨d0, gsD0⟩]

/-- `wfr1`'s calls' cuts. -/
def csfr1 : List CTgt := [{ c := pm1, gs := gsPm1, res := pmRes, resM := pmResM, clim := pmClim }]

end

public section

theorem okfr1 : walkCD fr1 tsfr1 csfr1 [] (run code jumpTargets stopsCD fr1.i fr1.S) = true := by
  heavy_decide

end

@[expose] public section

sym_walk wpm1 := run code jumpTargets stopsCD pm1.i pm1.S

/-- `wpm1`'s cuts. -/
def tspm1 : List Tgt := [⟨cf2, gsCf2⟩, ⟨fr2, gsFr2⟩, ⟨d0, gsD0⟩]

/-- `wpm1`'s calls' cuts. -/
def cspm1 : List CTgt := []

end

public section

theorem okpm1 : walkCD pm1 tspm1 cspm1 [] (run code jumpTargets stopsCD pm1.i pm1.S) = true := by
  heavy_decide

end

@[expose] public section

sym_walk wcf2 := run code jumpTargets stopsCD cf2.i cf2.S

/-- `wcf2`'s cuts. -/
def tscf2 : List Tgt := []

/-- `wcf2`'s calls' cuts. -/
def cscf2 : List CTgt := [{ c := fr2, gs := gsFr2 }]

end

public section

theorem okcf2 : walkCD cf2 tscf2 cscf2 [] (run code jumpTargets stopsCD cf2.i cf2.S) = true := by
  heavy_decide

end

@[expose] public section

sym_walk wfr2 := run code jumpTargets stopsCD fr2.i fr2.S

/-- `wfr2`'s cuts. -/
def tsfr2 : List Tgt := [⟨d0, gsD0⟩]

/-- `wfr2`'s calls' cuts. -/
def csfr2 : List CTgt := [{ c := pm2, gs := gsPm2, res := pmRes, resM := pmResM, clim := pmClim }]

end

public section

theorem okfr2 : walkCD fr2 tsfr2 csfr2 [] (run code jumpTargets stopsCD fr2.i fr2.S) = true := by
  heavy_decide

end

@[expose] public section

sym_walk wpm2 := run code jumpTargets stopsCD pm2.i pm2.S

/-- `wpm2`'s cuts. -/
def tspm2 : List Tgt := [⟨d0, gsD0⟩]

/-- `wpm2`'s calls' cuts. -/
def cspm2 : List CTgt := []

end

public section

theorem okpm2 : walkCD pm2 tspm2 cspm2 [] (run code jumpTargets stopsCD pm2.i pm2.S) = true := by
  heavy_decide

end

end ProverAsm.Bus.X64.Products.RL.CD
