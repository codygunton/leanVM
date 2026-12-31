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

Part 3 of 3 of `ProverAsm.Keccak.X64.HashMany.PartWord`, split so that the parts build side by side; `ProverAsm.Keccak.X64.HashMany.PartWord` imports them.
-/
namespace ProverAsm.Keccak.X64.HashMany

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Statement ProverAsm.Statement.Keccak
open ProverX64V3Clmul.Keccak.LanesHashManyFromStateUninit
open ProverAsm.Model.Keccak.Sponge

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false


set_option maxHeartbeats 0 in
sym_walk wP1 := pwWalk p1C

public theorem p1_ok : ∃ l, pwWalk p1C = some l ∧ pwOk0 l = true := ⟨_, wP1, by decide +kernel⟩

set_option maxHeartbeats 0 in
sym_walk wMc1 := pwWalk (mcC 1)

public theorem mc1_ok : ∃ l, pwWalk (mcC 1) = some l ∧ pwOkC 1 321 [] l = true :=
  ⟨_, wMc1, by decide +kernel⟩

set_option maxHeartbeats 0 in
sym_walk wMc2 := pwWalk (mcC 2)

public theorem mc2_ok : ∃ l, pwWalk (mcC 2) = some l ∧ pwOkC 2 335 [] l = true :=
  ⟨_, wMc2, by decide +kernel⟩

set_option maxHeartbeats 0 in
sym_walk wMc3 := pwWalk (mcC 3)

public theorem mc3_ok : ∃ l, pwWalk (mcC 3) = some l ∧
    pwOkC 3 352 (σ4 (leafSt l (.call "memcpy" 352))) l = true ∧ pwOk3 l = true :=
  ⟨_, wMc3, by decide +kernel, by decide +kernel⟩

set_option maxHeartbeats 0 in
sym_walk wMc4 := pwWalk (mcC 4)

public theorem mc4_ok : ∃ l, pwWalk (mcC 4) = some l ∧ pwOk4 l = true := ⟨_, wMc4, by decide +kernel⟩

end ProverAsm.Keccak.X64.HashMany
