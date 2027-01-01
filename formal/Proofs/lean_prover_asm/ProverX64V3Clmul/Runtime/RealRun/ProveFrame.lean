module

public import ProverX64V3Clmul.Runtime.RealRun.Rt
public import ProverX64V3Clmul.Runtime.RealRun.Regions
public import ProverAsm.Contract.Prove.TranscriptAnnounce

/-!
# `ProveFrame` at a stop

`proveFrameB` (`proveFrame_of`): every conjunct of `ProveFrame rt S σ m` (`TranscriptAnnounce.lean`) but the runtime's invariant, for the ghost state `Stop.σ`:
RSP modulo 16, `RtPre`, the frame's 2888 bytes mapped, not wrapping, not the runtime's and apart from the GOT slots, the round constants in place, not wrapping,
not the runtime's and apart from the stack and the frame.
-/

namespace ProverX64V3Clmul.Runtime.RealRun

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Contract.Transcript (ProveFrame)

@[expose] public section

def proveFrameB [Kraken.Labels] (R : Rec) (s : Stop) (S : Nat) : Bool :=
  decide ((s.reg .rsp).toNat % 16 = 0) && rtPreB R s S && noWrapB (s.reg .rsp) 2888 &&
    mappedAtB s (s.reg .rsp) 2888 && notOwnedB R s (s.reg .rsp) 2888 && gotApartB (s.reg .rsp) 2888 && rcAtB s &&
    noWrapB ProverAsm.Statement.TranscriptTier.rcAddr ProverAsm.Statement.TranscriptTier.rcSize &&
    notOwnedB R s ProverAsm.Statement.TranscriptTier.rcAddr ProverAsm.Statement.TranscriptTier.rcSize &&
    apartB ProverAsm.Statement.TranscriptTier.rcAddr ProverAsm.Statement.TranscriptTier.rcSize
      (s.reg .rsp - BitVec.ofNat 64 S) (S + 2888)

/-- **`proveFrameB` gives `ProveFrame`**, given the runtime's invariant of the chosen state. -/
theorem proveFrame_of [Kraken.Labels] {R : Rec} {s : Stop} {S : Nat} {rt : Runtime} (h : proveFrameB R s S = true)
    (hinv : rt.Inv (s.σ R) s.data.dmem) : ProveFrame rt S (s.σ R) s.data := by
  simp only [proveFrameB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hal, hrt⟩, hnw⟩, hmap⟩, hown⟩, hgot⟩, hrc⟩, hrnw⟩, hrown⟩, hrap⟩ := h
  refine ⟨by rw [Stop.rsp_data]; exact hal, rtPre_of hrt hinv, by rw [Stop.rsp_data]; exact noWrap_of hnw,
    by rw [Stop.rsp_data]; exact mappedAt_of hmap, ?_, by rw [Stop.rsp_data]; exact gotApart_of hgot,
    rcAt_of hrc, noWrap_of hrnw, notOwned_of hrown, by rw [Stop.rsp_data]; exact apart_of hrap⟩
  intro i hi
  have := notOwned_of hown i hi
  simpa [ProverAsm.Statement.Commit.X64.frameAt, Stop.rsp_data] using this

end

end ProverX64V3Clmul.Runtime.RealRun
