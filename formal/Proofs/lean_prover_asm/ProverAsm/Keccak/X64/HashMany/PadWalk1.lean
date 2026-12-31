module

public import ProverAsm.Keccak.X64.HashMany.PadWalkDefs
public meta import ProverAsm.Keccak.X64.HashMany.PadWalkDefs
public meta import ProverAsm.Keccak.X64.HashMany.PartWordDefs

/-!
# The padding: its walks and closed checks

From the padding's head (`padW w`, `.LBB203_65`, R13 the literal `32 w`) the code XORs the padding
lane into lane `w` (YMM0) and stores it, XORs the end bit into lane 16, loads the lanes into the
loop's places (`inLoc`) and their column parities into `parReg`, sets up the next group's
registers and reaches the last block's loop (`tlC`, `.LBB203_66`). The cut there has the group's
128 bytes of `out` as a new region 11 (ghost 33), which the frame's word at `424` points to: the
loop's output (`startA`'s region 6).

- `pad_ok`: each word's one-leaf walk, its edge, its lanes (`expT`) and parities.

Part 2 of 2 of `ProverAsm.Keccak.X64.HashMany.PadWalk`, split so that the parts build side by side; `ProverAsm.Keccak.X64.HashMany.PadWalk` imports them.
-/
namespace ProverAsm.Keccak.X64.HashMany

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Statement ProverAsm.Statement.Keccak
open ProverX64V3Clmul.Keccak.LanesHashManyFromStateUninit

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false


set_option maxHeartbeats 0 in
sym_walk wPad9 := run code (jumpTable code) [1072] 994 (padW 9).S

public theorem pad_ok9 : ∃ l, padWalk 9 = some l ∧ padOk 9 l = true := ⟨_, wPad9, by decide +kernel⟩

set_option maxHeartbeats 0 in
sym_walk wPad10 := run code (jumpTable code) [1072] 994 (padW 10).S

public theorem pad_ok10 : ∃ l, padWalk 10 = some l ∧ padOk 10 l = true := ⟨_, wPad10, by decide +kernel⟩

set_option maxHeartbeats 0 in
sym_walk wPad11 := run code (jumpTable code) [1072] 994 (padW 11).S

public theorem pad_ok11 : ∃ l, padWalk 11 = some l ∧ padOk 11 l = true := ⟨_, wPad11, by decide +kernel⟩

set_option maxHeartbeats 0 in
sym_walk wPad12 := run code (jumpTable code) [1072] 994 (padW 12).S

public theorem pad_ok12 : ∃ l, padWalk 12 = some l ∧ padOk 12 l = true := ⟨_, wPad12, by decide +kernel⟩

set_option maxHeartbeats 0 in
sym_walk wPad13 := run code (jumpTable code) [1072] 994 (padW 13).S

public theorem pad_ok13 : ∃ l, padWalk 13 = some l ∧ padOk 13 l = true := ⟨_, wPad13, by decide +kernel⟩

set_option maxHeartbeats 0 in
sym_walk wPad14 := run code (jumpTable code) [1072] 994 (padW 14).S

public theorem pad_ok14 : ∃ l, padWalk 14 = some l ∧ padOk 14 l = true := ⟨_, wPad14, by decide +kernel⟩

set_option maxHeartbeats 0 in
sym_walk wPad15 := run code (jumpTable code) [1072] 994 (padW 15).S

public theorem pad_ok15 : ∃ l, padWalk 15 = some l ∧ padOk 15 l = true := ⟨_, wPad15, by decide +kernel⟩

set_option maxHeartbeats 0 in
sym_walk wPad16 := run code (jumpTable code) [1072] 994 (padW 16).S

public theorem pad_ok16 : ∃ l, padWalk 16 = some l ∧ padOk 16 l = true := ⟨_, wPad16, by decide +kernel⟩

end ProverAsm.Keccak.X64.HashMany
