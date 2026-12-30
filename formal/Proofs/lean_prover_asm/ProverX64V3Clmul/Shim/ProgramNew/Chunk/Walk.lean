module

public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Cuts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Isa.ProgramNew

/-!
# The blocks loop's walks between the words

From `chunk` to `H`; from `H` to `W` or `coll`; from `W` to the next `W`, `coll` (a zero word)
or `K` (a key). The edges' substitutions and their checks, decided here, in the walks' module
(rule 14).
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Chunk

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Isa.ProgramNew

set_option Elab.async false

@[expose] public section

sym_walk wChunk := run code jt cuts chunk.i chunk.S

sym_walk wH := run code jt cuts H.i H.S

sym_walk wW := run code jt cuts W.i W.S

/-- The block's words: `min (g 67) 2^14`. -/
def takeS : Sym := .ite (.cmp .ult .W64 (.var 67) (.lit 16384)) (.var 67) (.lit 16384)

/-- The block's end: `g 68 + 8 · takeS`. -/
def endS : Sym := .bin .add .W64 (.var 68) (.bin .mul .W64 (.un .trunc .W32 takeS) (.lit 8))

/-- `chunk → H`: the empty map, the block's end, the words left after it, the first word. -/
def σC : List (Nat × Sym) :=
  [(67, .bin .sub .W64 (.var 67) takeS), (69, .lit 0), (71, .lit 0), (72, endS), (73, .lit 0),
    (74, .var 68), (75, .lit 0)]

/-- `H → W`: the counter in RCX. -/
def σHW : List (Nat × Sym) := [(76, .un (.bytes 0 4) .W64 (.var 75))]

/-- `W → W`, a zero word: the counter, the next word. -/
def σWW : List (Nat × Sym) :=
  [(74, .ptr 11 8), (76, .bin .add .W32 (.var 76) (.lit 1))]

/-- `W → K`, a key: the counter after and before, the word, the next word. -/
def σWK : List (Nat × Sym) :=
  [(74, .ptr 11 8), (76, .bin .add .W32 (.var 76) (.lit 1)), (77, .var 76), (78, .load 11 0 8)]

theorem ok_chunk : edgeOk2 σC chunk H 11 wChunk.S0 [(0, 0, fsz)] = true := by decide +kernel
theorem ok_HW : edgeOk2 σHW H W 11 wH.S0 [] = true := by decide +kernel
theorem ok_Hcoll : edgeOk2 [] H coll 11 wH.S0 [] = true := by decide +kernel
theorem ok_WW : edgeOk2 σWW W W 11 wW.S0 [] = true := by decide +kernel
theorem ok_Wcoll : edgeOk2 [] W coll 11 wW.S0 [] = true := by decide +kernel
theorem ok_WK : edgeOk2 σWK W K 11 wW.S1 [] = true := by decide +kernel

theorem ww_chunk : writesWithin wChunk.S0 [(0, 0, fsz)] = true := by decide +kernel
theorem ww_H : writesWithin wH.S0 [] = true := by decide +kernel
theorem ww_W0 : writesWithin wW.S0 [] = true := by decide +kernel
theorem ww_W1 : writesWithin wW.S1 [] = true := by decide +kernel

end

end ProverX64V3Clmul.Shim.ProgramNew.Chunk
