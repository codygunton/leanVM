module

public import ProverX64V3Clmul.Hints.Insert.Facts

/-!
# `Index::insert`'s probe (x86-64)

From `115` (`tC`, `TF`): the tag bit set, the home slot `h` read; if empty, the key stored there
and the return; else the loop (`140`, `pC`, `PF`) reads the next slot until an empty one, stores the
key there and returns. `place_spec`: the run reaches a stop or the return with the key placed
(`DoneI`).
-/

namespace ProverX64V3Clmul.Hints.Insert

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Model.Hints
open ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.KeccakGkr LeanVM.Parameters
open ProverX64V3Clmul.Execute.IndexInsert

public section

variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {m0 : MachineData}
  {old : List Region} {Q : RtState → Prop} {hc : IndexHdr} {tc : Index}

/-- **The probe's start**: a stop, the return with the key in its home slot, or the loop. -/
theorem stepT (hp : Placed code k) (hpre : RtPre rt (S + insertFrame) σ m0)
    (hgot : GotApart (aOf m0) indexBytes) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 80 (OutI S σ m0 old) (HI S σ m0 old) tC (TF rt S σ m0 old Q hc tc) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ DoneI rt S σ m0 old Q hc tc st' ∨
      ∃ g' j D, At2 k m0 80 (OutI S σ m0 old) (HI S σ m0 old) pC
        (PF rt S σ m0 old Q hc tc j D) g' st') st := by
  refine At2.walk hp hA wT ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc', hpc⟩ ↦ ?_, fun st' ⟨hm, hc', hpc⟩ ↦ ?_, fun st' ⟨hm, hc', hpc⟩ ↦ ?_,
      fun st' ⟨hm, hc', hpc⟩ ↦ ?_, trivial⟩
  · sorry
  · sorry
  · sorry
  · sorry

end

end ProverX64V3Clmul.Hints.Insert
