module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Unplaced.Step
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Writes
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Ends
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Row.Keep

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64), the unplaced write: `OfFrame`

`MidL` across the handler's own frame writes, from the placed write's state (`Placed.PAt`):
`PAt.ofMidL`, `PAt.of_writes`, `PAt.toMidL`; the segment's word at `0` is off `fw`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Unplaced

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open LeanVM LeanVM.Parameters LeanVM.Semantics
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints

public section

variable [Host] {c : OpCtx} {la : BitVec 64} {hk : VecHdr} {ks : Array KeccakState}

/-- **`OfFrame` holds** under the handler's precondition. -/
theorem ofFrame_of {mo : Vector Nat 4} {tail b8 cap out : Nat} {x : Vector Nat 2}
    {flags : KeccakFlags} (P : Pre c mo tail b8 cap out x flags la hk ks) :
    OfFrame c la hk ks := by
  intro lanes s m m' M hkd hso hrsp hdf hr15
  obtain ⟨σ1, h1, tb1, hk', A⟩ := Placed.PAt.ofMidL P M
  have hsegW : WordAt m'.dmem c.R 8 c.sa.toNat := M.segW.of_agree fun i hi ↦ by
    refine hso _ fun h ↦ ?_
    have h8 : ∀ q ∈ fwOffs, 8 ≤ q.1 := by decide
    exact Row.not_fw P.toOpPre (j := i) (by omega) (fun q hq ↦ .inl (by have := h8 q hq; omega))
      h.2.1
  exact (A.of_writes hkd hso (fun p hp ↦ .inl hp) hrsp hdf hr15 hsegW).toMidL

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Unplaced
