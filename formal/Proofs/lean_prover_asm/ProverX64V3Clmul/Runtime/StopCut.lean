module

public import ProverAsm.Runtime.X64.FinishGrow
public import ProverAsm.Runtime.X64.AllocStop
public import ProverAsm.Heavy

/-!
# The failure source of `finish_grow`, in the contracts' form (C12.18)

`rawVecNullFailureSource` (`StopSource.lean`) speaks of a trace through an external allocator's call and
return, which a checked trace cannot hold (`not_observedGotReturn`). The contracts of the prover cut such a
call at its contract: `MallocSpec` and `ReallocSpec` return null with the live blocks unchanged, or a block.
So the statement here is on a function's contract:

- `FgFailureSource`: when `finish_grow` returns the error `1`, the runtime allocated nothing (`σ'.live = σ.live`,
  the allocator's failure arm), and the layout's alignment (the error's first word, which `handle_error` takes in RDI)
  is not `0` unless `n + align > 2 ^ 63`: an allocation failure, or a size overflow. `AllocStopIf c`
  (`AllocStop.lean`) says the same of a stop that a contract reaches, `c` the size bound.

`fgFailureSource_of_fgSpecAl` proves it for every copy of `finish_grow` from `FgSpecAl`, which
`fg_specAl_relabel` proves from the allocator's contracts.
-/

namespace ProverX64V3Clmul.Runtime.StopCut

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.X64.FinishGrow

@[expose] public section

/-- **`finish_grow` fails only by a failed allocation or an overflow**: at its return, if the result is the error
`1`, the runtime's live blocks are unchanged, and the layout's alignment is not `0` (so `handle_error` takes an
allocation failure, not a capacity overflow) where the layout `n + align` is valid. -/
def FgFailureSource [Host] (sym : Label) (rt : Runtime) (S size : Nat) : Prop :=
  ∀ σ, Spec (Kraken.label! sym) (FgPreAl rt S size σ) fun m m' ↦
    word m'.dmem (reg m .rdi) = 1#64 →
      (∃ σ' : RtState, σ'.live = σ.live) ∧
      (nbOf size m + (reg m .r8).toNat ≤ 2 ^ 63 → word m'.dmem (reg m .rdi + 8#64) ≠ 0#64)

end

public section

/-- **`FgFailureSource` from `FgSpecAl`**: the error arm of the contract is the allocator's failure arm. -/
theorem fgFailureSource_of_fgSpecAl [Host] {sym : Label} {rt : Runtime} {S size : Nat}
    (h : FgSpecAl sym rt S size) : FgFailureSource sym rt S size := by
  intro σ m hpre
  refine (h σ m hpre).mono fun st ⟨a, b, c⟩ ↦ ⟨a, b, fun h1 ↦ ?_⟩
  obtain ⟨-, σ', -, -, hcase⟩ := c
  rcases hcase with ⟨-, hl, hq, -⟩ | ⟨h0, -⟩
  · exact ⟨⟨σ', hl⟩, fun h ↦ (hq h).1⟩
  · rw [h0] at h1
    exact absurd h1 (by decide)

end

#guard_axioms fgFailureSource_of_fgSpecAl

end ProverX64V3Clmul.Runtime.StopCut
