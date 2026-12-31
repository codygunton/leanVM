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

Part 1 of 2 of `ProverAsm.Keccak.X64.HashMany.PadWalk`, split so that the parts build side by side; `ProverAsm.Keccak.X64.HashMany.PadWalk` imports them.
-/
namespace ProverAsm.Keccak.X64.HashMany

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Statement ProverAsm.Statement.Keccak
open ProverX64V3Clmul.Keccak.LanesHashManyFromStateUninit

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false


set_option maxHeartbeats 0 in
sym_walk wPad0 := run code (jumpTable code) [1072] 994 (padW 0).S

public theorem pad_ok0 : ∃ l, padWalk 0 = some l ∧ padOk 0 l = true := ⟨_, wPad0, by decide +kernel⟩

set_option maxHeartbeats 0 in
sym_walk wPad1 := run code (jumpTable code) [1072] 994 (padW 1).S

public theorem pad_ok1 : ∃ l, padWalk 1 = some l ∧ padOk 1 l = true := ⟨_, wPad1, by decide +kernel⟩

set_option maxHeartbeats 0 in
sym_walk wPad2 := run code (jumpTable code) [1072] 994 (padW 2).S

public theorem pad_ok2 : ∃ l, padWalk 2 = some l ∧ padOk 2 l = true := ⟨_, wPad2, by decide +kernel⟩

set_option maxHeartbeats 0 in
sym_walk wPad3 := run code (jumpTable code) [1072] 994 (padW 3).S

public theorem pad_ok3 : ∃ l, padWalk 3 = some l ∧ padOk 3 l = true := ⟨_, wPad3, by decide +kernel⟩

set_option maxHeartbeats 0 in
sym_walk wPad4 := run code (jumpTable code) [1072] 994 (padW 4).S

public theorem pad_ok4 : ∃ l, padWalk 4 = some l ∧ padOk 4 l = true := ⟨_, wPad4, by decide +kernel⟩

set_option maxHeartbeats 0 in
sym_walk wPad5 := run code (jumpTable code) [1072] 994 (padW 5).S

public theorem pad_ok5 : ∃ l, padWalk 5 = some l ∧ padOk 5 l = true := ⟨_, wPad5, by decide +kernel⟩

set_option maxHeartbeats 0 in
sym_walk wPad6 := run code (jumpTable code) [1072] 994 (padW 6).S

public theorem pad_ok6 : ∃ l, padWalk 6 = some l ∧ padOk 6 l = true := ⟨_, wPad6, by decide +kernel⟩

set_option maxHeartbeats 0 in
sym_walk wPad7 := run code (jumpTable code) [1072] 994 (padW 7).S

public theorem pad_ok7 : ∃ l, padWalk 7 = some l ∧ padOk 7 l = true := ⟨_, wPad7, by decide +kernel⟩

set_option maxHeartbeats 0 in
sym_walk wPad8 := run code (jumpTable code) [1072] 994 (padW 8).S

public theorem pad_ok8 : ∃ l, padWalk 8 = some l ∧ padOk 8 l = true := ⟨_, wPad8, by decide +kernel⟩

end ProverAsm.Keccak.X64.HashMany
