module

public import ProverX64V3Clmul.Runtime.RealRun.Kinds
public import Bridge.ProverAsm.Statement.TranscriptTier.Layout

/-!
# Checks of the transcript's data layouts at a stop

- `fsAtB` (`fsAt_of`): `FsAt d a (fsOf s a)`. The sponge is read off the 240 bytes at `a` as `StateBytes` lays it out
  (`fsOf`): the tag and the ground challenge, the 25 lanes as its state, the `n_pending` scalars from the rate's
  lanes; the check then compares the bytes with the ones `StateBytes` gives that sponge, so a misread sponge fails.
-/

namespace ProverX64V3Clmul.Runtime.RealRun

open NativeRustcX64 ProverAsm.Runtime LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile (Sponge duplexInput rateScalars)
open ProverAsm.Statement.Transcript (StateBytes groundBytes lanesBytes scalarSize)
open ProverAsm.Statement.TranscriptTier (FsAt)

@[expose] public section

/-- Word `i` of the memory at `a`: the 8 bytes from `a + 8 i`. -/
def wordOf (s : Stop) (a : BitVec 64) (i : Nat) : UInt64 := UInt64.ofNat (wordVal s (a + BitVec.ofNat 64 (8 * i)) 8)

/-- **The sponge the 240 bytes at `a` hold**: words `0..4` the ground challenge (word `0` its tag), words `4..29` the
lanes, word `29` the number of waiting scalars, each scalar the rate's lanes `4i..4i+4` (three limbs, its tag). -/
def fsOf (s : Stop) (a : BitVec 64) : Sponge :=
  let w := wordOf s a
  let lane (j : Nat) : UInt64 := w (4 + j)
  { state := Vector.ofFn fun j : Fin 25 ↦ lane j
    pending := (List.range (min (w 29).toNat rateScalars)).map fun i ↦
      (E.ofLimbs (K.ofLane (lane (4 * i))) (K.ofLane (lane (4 * i + 1))) (K.ofLane (lane (4 * i + 2))),
        (lane (4 * i + 3)).toNat)
    ground := if w 0 = 1 then some (E.ofLimbs (K.ofLane (w 1)) (K.ofLane (w 2)) (K.ofLane (w 3))) else none }

/-- The bytes `8..32` at `a`: the ground challenge's, or spare when none waits. -/
def spareOf (s : Stop) (a : BitVec 64) : List UInt8 :=
  (List.range 24).map fun i ↦ UInt8.ofNat (wordVal s (a + BitVec.ofNat 64 (8 + i)) 1)

/-- The 240 bytes of the sponge `sp`, `StateBytes`'s, with `spare` in the ground's place. -/
def fsBytes (sp : Sponge) (spare : List UInt8) : List UInt8 :=
  groundBytes sp.ground spare ++ lanesBytes (duplexInput sp) ++ wordBytes sp.pending.length.toUInt64

/-- **`FsAt d a (fsOf s a)`** at the stop. -/
def fsAtB (s : Stop) (a : BitVec 64) : Bool :=
  let sp := fsOf s a
  decide (sp.pending.length ≤ rateScalars) && bytesB s a (fsBytes sp (spareOf s a))

end

public section

theorem fsAt_of {s : Stop} {a : BitVec 64} (h : fsAtB s a = true) : FsAt s.data.dmem a (fsOf s a) := by
  simp only [fsAtB, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨_, ⟨h.1, spareOf s a, by simp [spareOf, scalarSize], rfl⟩, bytes_of h.2⟩

end

end ProverX64V3Clmul.Runtime.RealRun
