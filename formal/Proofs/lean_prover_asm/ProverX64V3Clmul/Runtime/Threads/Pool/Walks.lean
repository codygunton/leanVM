module

public import ProverAsm.Heavy
public import Elf.X64.Sym
public meta import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Pool.Closure0Closure1Closure12
public meta import Bridge.ProverX64V3Clmul.Code.Pool.Closure0Closure1Closure12

/-!
# The walks of a worker's loop between the pool's words (threads, step 2)

The worker's loop (`Closure0Closure1Closure12.code`) spins on the generation (directives 55-68), joins a dispatch
(189-202), calls `drain` (203, 204), leaves it (205) and reads the generation again (206-210). Its accesses of the
pool's words are each stepped alone from any memory (`Pool/Loads.lean`: the loads at 63, 191, 195 and 207;
`Pool/Join.lean`: the join at 201; `Pool/Exit.lean`: the exit at 205). The walks here run the code between them,
with the worker's own frame as the only region: the 72 bytes of its locals at RSP and the 8 bytes below RSP, where
the call of `drain` pushes its return address. So no step between the pool's words reads or writes any byte of
memory but the worker's frame.

The cuts are the six accesses, the spin's head (55) and the place where the spin gives up and goes to park (69).
The leaves:
- `spin55`: from the spin's head, which stores the remembered generation (R13) at `64(%rsp)` and zeroes the spin
  count, to the generation's load (63);
- `spin64`: after that load, to the entry word's load (195: the generation moved), back to the load (63), or to the
  parking (69, after 4096 rounds);
- `spin66`: from the spin's count check (66), where the parking path comes back, to the load (63) or the parking;
- `seen192`: after the load at 191, to the spin's head (the generation as remembered) or to the entry word's load;
- `try196`: after the entry word's load, to the join (201), or, the entry word closed, to the load at 191;
- `after202`: after the join, on a failure back to the join or to 191, on a success to `drain`'s entry, its return
  address the exit (205);
- `back206`: after the exit, to the load at 207; `seen208`: after it, to the spin's head or the entry word's load.
-/

namespace ProverAsm.Threads.Pool

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool

@[expose] public section

/-- The worker's frame: region 0 the 8 bytes below RSP and the 72 bytes of its locals. -/
def tW : SState := init [80] [(.rsp, .ptr 0 8)]

/-- The cuts: the spin's head, the pool's words' accesses, the parking. -/
def wCuts : List Nat := [55, 63, 69, 191, 195, 201, 205, 207]

end

set_option Elab.async false

sym_walk spin55 := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets wCuts 55 tW
sym_walk spin64 := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets wCuts 64 tW
sym_walk spin66 := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets wCuts 66 tW
sym_walk seen192 := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets wCuts 192 tW
sym_walk try196 := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets wCuts 196 tW
sym_walk after202 := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets wCuts 202 tW
sym_walk back206 := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets wCuts 206 tW
sym_walk seen208 := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets wCuts 208 tW

end ProverAsm.Threads.Pool
