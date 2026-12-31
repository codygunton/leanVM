module

public import ProverAsm.Keccak.X64.HashMany.PadWalkDefs
public import ProverAsm.Keccak.X64.HashMany.PadWalk0
public import ProverAsm.Keccak.X64.HashMany.PadWalk1

/-!
# The padding: its walks and closed checks

From the padding's head (`padW w`, `.LBB203_65`, R13 the literal `32 w`) the code XORs the padding
lane into lane `w` (YMM0) and stores it, XORs the end bit into lane 16, loads the lanes into the
loop's places (`inLoc`) and their column parities into `parReg`, sets up the next group's
registers and reaches the last block's loop (`tlC`, `.LBB203_66`). The cut there has the group's
128 bytes of `out` as a new region 11 (ghost 33), which the frame's word at `424` points to: the
loop's output (`startA`'s region 6).

- `pad_ok`: each word's one-leaf walk, its edge, its lanes (`expT`) and parities.
-/

namespace ProverAsm.Keccak.X64.HashMany

/-- **The padding's checks**, each word. -/
public theorem pad_ok : ∀ w < 17, ∃ l, padWalk w = some l ∧ padOk w l = true
  | 0, _ => pad_ok0
  | 1, _ => pad_ok1
  | 2, _ => pad_ok2
  | 3, _ => pad_ok3
  | 4, _ => pad_ok4
  | 5, _ => pad_ok5
  | 6, _ => pad_ok6
  | 7, _ => pad_ok7
  | 8, _ => pad_ok8
  | 9, _ => pad_ok9
  | 10, _ => pad_ok10
  | 11, _ => pad_ok11
  | 12, _ => pad_ok12
  | 13, _ => pad_ok13
  | 14, _ => pad_ok14
  | 15, _ => pad_ok15
  | 16, _ => pad_ok16
  | w + 17, h => absurd h (by omega)

end ProverAsm.Keccak.X64.HashMany
