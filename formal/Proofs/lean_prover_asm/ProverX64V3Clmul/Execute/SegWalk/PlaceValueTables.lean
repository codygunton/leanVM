module

public import Bridge.ProverAsm.Statement.Keccak.Contracts

/-!
# `place_value`'s constant pools (x86-64)

`placeValueTables`: the read-only data that `isa::keccak::place_value` loads at its entry whatever the cell.
-/

namespace ProverX64V3Clmul.Execute.SegWalk

@[expose] public section

/-- `place_value`'s constant pools (`.LCPI195_0` to `.LCPI195_5`), the lane indices and the
shifts and masks of its fills' byte masks, which its entry loads whatever the cell. -/
def placeValueTables : List (Label × List UInt8) :=
  [(".LCPI195_0", ProverAsm.Statement.Keccak.wordsBytes [0, 1, 2, 3]),
    (".LCPI195_1", ProverAsm.Statement.Keccak.wordsBytes [56]),
    (".LCPI195_2", ProverAsm.Statement.Keccak.wordsBytes [32]),
    (".LCPI195_3", ProverAsm.Statement.Keccak.wordsBytes [255]),
    (".LCPI195_4", ProverAsm.Statement.Keccak.wordsBytes [16]),
    (".LCPI195_5", ProverAsm.Statement.Keccak.wordsBytes [4])]

end

end ProverX64V3Clmul.Execute.SegWalk
