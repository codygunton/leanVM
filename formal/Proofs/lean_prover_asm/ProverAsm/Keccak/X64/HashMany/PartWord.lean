module

public import ProverAsm.Keccak.X64.HashMany.PartWordDefs
public import ProverAsm.Keccak.X64.HashMany.PartWordPc0
public import ProverAsm.Keccak.X64.HashMany.PartWordPc1
public import ProverAsm.Keccak.X64.HashMany.PartWordMc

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
-/

namespace ProverAsm.Keccak.X64.HashMany

/-- **The heads' checks**, each word. -/
public theorem pc_ok : ∀ w < 17, ∃ l, pcWalk w = some l ∧ pcOk w l = true
  | 0, _ => pc_ok0
  | 1, _ => pc_ok1
  | 2, _ => pc_ok2
  | 3, _ => pc_ok3
  | 4, _ => pc_ok4
  | 5, _ => pc_ok5
  | 6, _ => pc_ok6
  | 7, _ => pc_ok7
  | 8, _ => pc_ok8
  | 9, _ => pc_ok9
  | 10, _ => pc_ok10
  | 11, _ => pc_ok11
  | 12, _ => pc_ok12
  | 13, _ => pc_ok13
  | 14, _ => pc_ok14
  | 15, _ => pc_ok15
  | 16, _ => pc_ok16
  | w + 17, h => absurd h (by omega)

end ProverAsm.Keccak.X64.HashMany
