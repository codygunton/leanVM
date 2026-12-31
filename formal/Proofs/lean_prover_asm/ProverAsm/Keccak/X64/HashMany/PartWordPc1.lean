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

Part 2 of 3 of `ProverAsm.Keccak.X64.HashMany.PartWord`, split so that the parts build side by side; `ProverAsm.Keccak.X64.HashMany.PartWord` imports them.
-/
namespace ProverAsm.Keccak.X64.HashMany

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Statement ProverAsm.Statement.Keccak
open ProverX64V3Clmul.Keccak.LanesHashManyFromStateUninit
open ProverAsm.Model.Keccak.Sponge

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false


set_option maxHeartbeats 0 in
sym_walk wPc9 := run code (jumpTable code) [287] 285 (pcW 9).S

public theorem pc_ok9 : ∃ l, pcWalk 9 = some l ∧ pcOk 9 l = true := ⟨_, wPc9, by decide +kernel⟩

set_option maxHeartbeats 0 in
sym_walk wPc10 := run code (jumpTable code) [287] 285 (pcW 10).S

public theorem pc_ok10 : ∃ l, pcWalk 10 = some l ∧ pcOk 10 l = true := ⟨_, wPc10, by decide +kernel⟩

set_option maxHeartbeats 0 in
sym_walk wPc11 := run code (jumpTable code) [287] 285 (pcW 11).S

public theorem pc_ok11 : ∃ l, pcWalk 11 = some l ∧ pcOk 11 l = true := ⟨_, wPc11, by decide +kernel⟩

set_option maxHeartbeats 0 in
sym_walk wPc12 := run code (jumpTable code) [287] 285 (pcW 12).S

public theorem pc_ok12 : ∃ l, pcWalk 12 = some l ∧ pcOk 12 l = true := ⟨_, wPc12, by decide +kernel⟩

set_option maxHeartbeats 0 in
sym_walk wPc13 := run code (jumpTable code) [287] 285 (pcW 13).S

public theorem pc_ok13 : ∃ l, pcWalk 13 = some l ∧ pcOk 13 l = true := ⟨_, wPc13, by decide +kernel⟩

set_option maxHeartbeats 0 in
sym_walk wPc14 := run code (jumpTable code) [287] 285 (pcW 14).S

public theorem pc_ok14 : ∃ l, pcWalk 14 = some l ∧ pcOk 14 l = true := ⟨_, wPc14, by decide +kernel⟩

set_option maxHeartbeats 0 in
sym_walk wPc15 := run code (jumpTable code) [287] 285 (pcW 15).S

public theorem pc_ok15 : ∃ l, pcWalk 15 = some l ∧ pcOk 15 l = true := ⟨_, wPc15, by decide +kernel⟩

set_option maxHeartbeats 0 in
sym_walk wPc16 := run code (jumpTable code) [287] 285 (pcW 16).S

public theorem pc_ok16 : ∃ l, pcWalk 16 = some l ∧ pcOk 16 l = true := ⟨_, wPc16, by decide +kernel⟩

end ProverAsm.Keccak.X64.HashMany
