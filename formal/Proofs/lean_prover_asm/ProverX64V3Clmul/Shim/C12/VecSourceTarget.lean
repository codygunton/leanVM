import ProverAsm.Runtime.X64.FinishGrow
import ProverAsm.Heavy

/-!
# C12.18: why the growth of a vector failed

`rawVecNullFailureSource` is the corrected text, from `finish_grow`'s contract (`fg_specAl_relabel`). It has the text of `StopCut.FgFailureSource`, whose clause on the runtime's state is empty (it asks for some state with the same blocks); here that state is the
one after the call.
-/

namespace Deployment.C12.Target

section

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.X64.FinishGrow ProverAsm.Statement.TranscriptTier

/-- **C12.18: where `finish_grow` reports a failure, the allocator gave no block.** For each copy of `finish_grow` in the pinned program (`ρ` renames its labels): it returns, and if its result is the error, then the runtime's live blocks are as before the call and
nothing was given away; and if the asked layout has a valid size, the error's first word, the alignment, is not `0`. `raw_vec::handle_error` takes that word in RDI and reports a failed allocation for it, and a capacity overflow only for `0`.

A corrected text. Approved on 31 December 2026 by the project's coordinator, on delegation from Cody Gunton.

**Reason.** The first text takes a trace of steps that has a call of the allocator with its return. The allocator is outside the program, so no trace has it (`not_observedGotReturn`), and the text holds only because its premises can not be met
(`rawVecNullFailureSource_of_external`).

**Weaker**: the contracts of `malloc` and `realloc` are premises. It speaks of the return of `finish_grow`, not of the state at `handle_error`: not that RSI holds the size there, nor of the call that reached it. The null result is the failure case of the allocator's contract; the call
itself is not named. `calloc` is not covered.

**Stronger**: it can be used: its premises are the entry of a growth. It covers the capacity overflow too. -/
def rawVecNullFailureSource : Prop :=
  ∀ [Host] (ρ : Label → Label) {k : Nat} {rt : Runtime} {S Sr size : Nat},
    NativeRustcX64.Placed (ProverX64V3Clmul.Runtime.FinishGrowCore.code.map (relabel ρ)) k → MallocSpec rt Sr → ReallocSpec rt Sr → Sr + 80 ≤ S →
    ∀ σ, Spec (Kraken.label! (ρ fgSym)) (FgPreAl rt S size σ) fun m m' ↦
      word m'.dmem (reg m .rdi) = 1#64 →
        (∃ σ', RtPostRel rt S σ σ' (fun a ↦ InRange (reg m .rdi) 24 a ∨ InRegions (old size m) a) (InRegions (old size m)) m m' ∧ σ'.live = σ.live ∧ HoleKept m m') ∧
        (nbOf size m + (reg m .r8).toNat ≤ 2 ^ 63 → word m'.dmem (reg m .rdi + 8#64) ≠ 0#64)

theorem rawVecNullFailureSource_holds : Deployment.C12.Target.rawVecNullFailureSource := fun {_} ρ {_ _ _ _ _} hp hmal hre hS σ m hm ↦
  (fg_specAl_relabel ρ hp hmal hre hS σ m hm).mono fun _ ⟨a, b, _, σ', hr, _, hc⟩ ↦ ⟨a, b, fun h1 ↦ by
    rcases hc with ⟨_, hl, hq, hh⟩ | ⟨h0, _⟩
    · exact ⟨⟨σ', hr, hl, hh⟩, hq⟩
    · rw [h0] at h1
      exact absurd h1 (by decide)⟩

end

#guard_axioms rawVecNullFailureSource_holds

end Deployment.C12.Target
