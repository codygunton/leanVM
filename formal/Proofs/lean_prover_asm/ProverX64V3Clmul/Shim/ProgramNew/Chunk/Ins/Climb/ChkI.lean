module

public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb.StepChk
public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb.InsNodes
public meta import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb.StepChk
public meta import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb.InsNodes

/-!
# A level of the climb: the inserts' byte maps

The map of the node taking the middle entry, at the insert's last cut (`KL`, `XL`), as its walks'
stores and `memmove`s compose it from the identity: `fNF pi n` for a non-full parent `P` (at `pi` of
its `n`), `fF pi` for the half of a full one. `okI_all`, `okIF_all`: each is an insert's
(`insOk`), its last walk's writes dropped.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb

set_option Elab.async false

@[expose] public section

/-- The ranges of `X` the insert's last walk writes: the key, the edge, the length. -/
def insRs (i : Nat) : List (Nat × Nat) := [(8 + 8 * i, 16 + 8 * i), (376 + 8 * i, 384 + 8 * i), (362, 364)]

/-- The map after an insert's `memmove`s and stores into a node of `L` entries at `i`. -/
def insF (i L : Nat) : Nat → Option Src :=
  if i < L then
    let f1 := cpF (stF idF []) (stF idF []) (8 + 8 * (i + 1)) (8 + 8 * i) (8 * (L - i))
    let f2 := cpF (stF f1 []) (stF f1 []) (96 + 24 * (i + 1)) (96 + 24 * i) (24 * (L - i))
    let ws := entWs (96 + 24 * i)
    stF (cpF (stF f2 ws) (stF f2 ws) (368 + 8 * (i + 2)) (368 + 8 * (i + 1)) (8 * (L - i))) []
  else stF idF (entWs (96 + 24 * i))

/-- **The insert's map is an insert's**, for `i` and `L`. -/
def okI (i L : Nat) : Bool := insOk (dropF (insF i L) (insRs i)) i L

/-- **Every insert's map**: a non-full parent's (`L < 11`), a full one's half (`L ≤ 6`). -/
theorem okI_all : ∀ L < 11, ∀ i < L + 1, okI i L = true := by decide +kernel

end

end ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb
