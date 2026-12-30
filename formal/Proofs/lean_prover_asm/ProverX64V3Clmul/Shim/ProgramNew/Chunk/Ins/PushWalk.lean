module

public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Cuts
public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Walk
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Isa.ProgramNew

/-!
# The push's walks

From `PG` (the entry): to `PA` when the `Vec` has room, else `grow_one`, which returns to `PA`;
`PA` is `PB` with the slot (no step); from `PB` to `H`. The edges' checks, decided here (rule 14).
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Isa.ProgramNew

set_option Elab.async false

@[expose] public section

sym_walk wPG := run code jt cuts PG.i PG.S

sym_walk wPB := run code jt cuts PB.i PB.S

/-- `PG → PA`: the length. -/
def σGA : List (Nat × Sym) := [(86, .load 11 16 8)]

/-- `PA → PB`: the slot. -/
def σAB : List (Nat × Sym) := [(87, slotS)]

/-- The push's writes: the length, the slot. -/
def limB : List (Nat × Nat × Nat) := [(11, 16, 24), (12, 0, 2)]

/-- `grow_one`'s range: the `RawVecInner`. -/
def climG : List (Nat × Nat × Nat) := [(11, 0, 16)]

theorem ok_GA : edgeOk2 σGA PG PA 12 wPG.S0 [] = true := by decide +kernel
theorem ok_GgA : callOk2 σGA [] [] PG PA 12 wPG.S1 [(0, 0, fsz)] climG [] = true := by decide +kernel
theorem ok_AB : edgeOk2 σAB PA PB 12 PA.S [] = true := by decide +kernel
theorem ok_BH : edgeOk2 [] PB H 11 wPB.S0 limB = true := by decide +kernel

theorem ww_G0 : writesWithin wPG.S0 [] = true := by decide +kernel
theorem ww_G1 : writesWithin wPG.S1 [(0, 0, fsz)] = true := by decide +kernel
theorem ww_B : writesWithin wPB.S0 limB = true := by decide +kernel

/-- The push writes the length plus one at `16` of the `Vec`. -/
theorem wB_len : ∀ t < 8, findWrite 11 (16 + t) wPB.S0.mem =
    some (.bin .add .W64 (.var 86) (.lit 1), t) := by decide +kernel

/-- `grow_one` takes the entry's `Vec` (region `11`'s base) in RDI, RSP the frame's base. -/
theorem rdiG : wPG.S1.reg .rdi = some (.bin .add .W64 (.lit 96) entS) := by decide +kernel
theorem rspG : wPG.S1.reg .rsp = some (.ptr 0 0) := by decide +kernel

/-- `PG`'s frame is `PA`'s. -/
theorem cov_GA : PG.dirty.all (covered σGA [] PG PA) = true := by decide +kernel

/-- `PG`'s frame and the call's return address are `PA`'s. -/
theorem cov_GgA : (PG.dirty ++ [(0, 0, fsz)]).all (covered σGA [] PG PA) = true := by
  decide +kernel

/-- `PA`'s frame is `PB`'s. -/
theorem cov_AB : PA.dirty.all (covered σAB [] PA PB) = true := by decide +kernel

/-- `PB`'s frame is `H`'s. -/
theorem cov_BH : PB.dirty.all (covered [] [] PB H) = true := by decide +kernel

end

end ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins
