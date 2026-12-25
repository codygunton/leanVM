module

public import ProverAsm.Witness.X64.Lanes.Stage

/-!
# The transpose's templates and source functions

The definitions `ProverAsm.Witness.X64.Lanes.Walks` runs its walks from and reads its leaves with,
apart from the walks: the gather's template `gS`, and the sources of a leaf's frame words
(`gatherSrc`, `srcW`) with their tests (`gOk`, `GSrcAll`). `cli/GenerateSrcTables.lean` imports
this module, not the walks', so that it runs when the committed source tables are stale.
-/

namespace ProverAsm.Witness.X64.Lanes

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- The rows' size: 64 rows of a word, `64` bytes apart. -/
def rowsSize : Nat := 4040

/-- The rows' region: after the frame and the constants. -/
def rowsRegion : Nat := 6

/-- **The gather's template**: the stage template's frame and constants (`lanesT`), RAX and R14 the
ghosts 18 and 19, the frame word at `64` the ghost 27, YMM9 the mask, and region 6 the 64 rows,
read only, at the address the code forms (an alias over the three ghosts). -/
def gS : SState :=
  (lanesT.tpl [(.rax, .var 18), (.r14, .var 19)] stageVregs [rowsSize] [(rowsAddr, rowsRegion, 0)]
    [⟨0, 64, 8, .var 27⟩]).S

/-- `GSrcAll`'s test of bit `c` of frame word `z` from `704`: its source a bit of a row. -/
def gOk (S : SState) (z c : Nat) : Bool :=
  match srcOf S (704 + 8 * z) c with
  | some (r, o', c') => r == rowsRegion && o' % 64 == 0 && decide (o' < 4096) && decide (c' < 64)
  | none => false

/-- Every bit of the 64 frame words from `704` in the gather's leaf `S` has a source, a row. -/
def GSrcAll (S : SState) : Bool :=
  (List.range 64).all fun z ↦ (List.range 64).all fun c ↦
    match srcOf S (704 + 8 * z) c with
    | some (r, o', c') => r == rowsRegion && o' % 64 == 0 && decide (o' < 4096) && decide (c' < 64)
    | none => false

/-- The gather's source of bit `c` of frame word `z` from `704`: a row and a bit. -/
def gatherSrc (S : SState) (z c : Nat) : Nat × Nat :=
  match srcOf S (704 + 8 * z) c with
  | some (_, o', c') => (o' / 64, c')
  | none => (0, 0)

/-- A stage's source, as a word index from `704` and a bit. -/
def srcW (S : SState) (base z c : Nat) : Nat × Nat := Transpose.srcW S base 704 z c

end

end ProverAsm.Witness.X64.Lanes
