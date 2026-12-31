module

public import ProverAsm.Keccak.X64.HashMany.PartWordDefs
public meta import ProverAsm.Keccak.X64.HashMany.PartWordDefs
public meta import ProverAsm.Keccak.X64.HashMany.TailLoop

/-!
# The tail's partial word: its walks and closed checks

From the partial word's head (`.LBB203_49`, `pcW w` with `w` the tail's whole words, R13 the literal
`32 w` that the first load indexes by) the code loads lane `w` of the four states (`p1C`), then
copies the tail's last `part = len % 136 % 8` bytes of each of the four inputs into the frame's word
at `1280` by `memcpy` (four calls through the GOT; `mcC j` after the `j`th, the word copied a memory
result, ghost `79 + j`), gathers them in YMM0 and XORs them into the lanes, then reaches the
padding's head (`padC`, `.LBB203_65`). With `part = 0` it goes there at once.

The cuts after the head have the frame's regions and the slot of a call's return address just below
the frame (region 10, born: it is in the outer memory).

- `pc_ok`: the head's load, each word;
- `p1_ok`, `mc1_ok` to `mc4_ok`: the walks from `p1C` and after each call, their panics refuted,
  their calls' and the padding's edges, the gathered lanes.

Part 1 of 3 of `ProverAsm.Keccak.X64.HashMany.PartWord`, split so that the parts build side by side; `ProverAsm.Keccak.X64.HashMany.PartWord` imports them.
-/
namespace ProverAsm.Keccak.X64.HashMany

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Statement ProverAsm.Statement.Keccak
open ProverX64V3Clmul.Keccak.LanesHashManyFromStateUninit
open ProverAsm.Model.Keccak.Sponge

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false


set_option maxHeartbeats 0 in
sym_walk wPc0 := run code (jumpTable code) [287] 285 (pcW 0).S

public theorem pc_ok0 : ∃ l, pcWalk 0 = some l ∧ pcOk 0 l = true := ⟨_, wPc0, by decide +kernel⟩

set_option maxHeartbeats 0 in
sym_walk wPc1 := run code (jumpTable code) [287] 285 (pcW 1).S

public theorem pc_ok1 : ∃ l, pcWalk 1 = some l ∧ pcOk 1 l = true := ⟨_, wPc1, by decide +kernel⟩

set_option maxHeartbeats 0 in
sym_walk wPc2 := run code (jumpTable code) [287] 285 (pcW 2).S

public theorem pc_ok2 : ∃ l, pcWalk 2 = some l ∧ pcOk 2 l = true := ⟨_, wPc2, by decide +kernel⟩

set_option maxHeartbeats 0 in
sym_walk wPc3 := run code (jumpTable code) [287] 285 (pcW 3).S

public theorem pc_ok3 : ∃ l, pcWalk 3 = some l ∧ pcOk 3 l = true := ⟨_, wPc3, by decide +kernel⟩

set_option maxHeartbeats 0 in
sym_walk wPc4 := run code (jumpTable code) [287] 285 (pcW 4).S

public theorem pc_ok4 : ∃ l, pcWalk 4 = some l ∧ pcOk 4 l = true := ⟨_, wPc4, by decide +kernel⟩

set_option maxHeartbeats 0 in
sym_walk wPc5 := run code (jumpTable code) [287] 285 (pcW 5).S

public theorem pc_ok5 : ∃ l, pcWalk 5 = some l ∧ pcOk 5 l = true := ⟨_, wPc5, by decide +kernel⟩

set_option maxHeartbeats 0 in
sym_walk wPc6 := run code (jumpTable code) [287] 285 (pcW 6).S

public theorem pc_ok6 : ∃ l, pcWalk 6 = some l ∧ pcOk 6 l = true := ⟨_, wPc6, by decide +kernel⟩

set_option maxHeartbeats 0 in
sym_walk wPc7 := run code (jumpTable code) [287] 285 (pcW 7).S

public theorem pc_ok7 : ∃ l, pcWalk 7 = some l ∧ pcOk 7 l = true := ⟨_, wPc7, by decide +kernel⟩

set_option maxHeartbeats 0 in
sym_walk wPc8 := run code (jumpTable code) [287] 285 (pcW 8).S

public theorem pc_ok8 : ∃ l, pcWalk 8 = some l ∧ pcOk 8 l = true := ⟨_, wPc8, by decide +kernel⟩

end ProverAsm.Keccak.X64.HashMany
