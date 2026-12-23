module

/-!
# The read-only constants the proofs state

Written by `Bridge/rustc_prover/ingest/constants-lean.py` from the `constants` of
`rodata-contracts.json`, whose bytes are the pinned assembly's (`placement.py --state`). Do not
edit.
-/

namespace ProverAsm.Witness.X64.Consts

@[expose] public section

/-- The bytes of `.LCPI206_1`. -/
abbrev lcpi206_1 : List UInt8 :=
  [15, 15, 15, 15, 15, 15, 15, 15]

/-- The bytes of `.LCPI206_2`. -/
abbrev lcpi206_2 : List UInt8 :=
  [51, 51, 51, 51, 51, 51, 51, 51]

/-- The bytes of `.LCPI206_3`. -/
abbrev lcpi206_3 : List UInt8 :=
  [85, 85, 85, 85, 85, 85, 85, 85]

/-- The bytes of `.LCPI206_4`. -/
abbrev lcpi206_4 : List UInt8 :=
  [0, 1, 8, 9, 0, 1, 8, 9, 2, 3, 10, 11, 2, 3, 10, 11, 20, 21, 28, 29, 20, 21, 28, 29, 22, 23,
    30, 31, 22, 23, 30, 31]

/-- The bytes of `.LCPI206_5`. -/
abbrev lcpi206_5 : List UInt8 :=
  [255, 0]

/-- The bytes of `.LCPI211_1`. -/
abbrev lcpi211_1 : List UInt8 :=
  [15, 15, 15, 15, 15, 15, 15, 15]

/-- The bytes of `.LCPI211_2`. -/
abbrev lcpi211_2 : List UInt8 :=
  [51, 51, 51, 51, 51, 51, 51, 51]

/-- The bytes of `.LCPI211_3`. -/
abbrev lcpi211_3 : List UInt8 :=
  [85, 85, 85, 85, 85, 85, 85, 85]

/-- The bytes of `.LCPI211_4`. -/
abbrev lcpi211_4 : List UInt8 :=
  [255, 0]

end

end ProverAsm.Witness.X64.Consts
