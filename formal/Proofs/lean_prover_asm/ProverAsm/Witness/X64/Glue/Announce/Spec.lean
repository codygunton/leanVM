module

public import ProverAsm.Witness.X64.Glue.Announce.PreRun
public import ProverAsm.Witness.X64.Glue.Announce.End
public import ProverAsm.Heavy

/-!
# The announce fragment's contract

`announce_spec`: `AnnounceSpec` at `proveAnnounceLoc`, from the fragment's start (directive 2658, `s0`) to its stop
(directive 3267, `cE`): the prefix sums `committed_size` (`prefix_run`), the chain announces the scalars (`chain`),
and at the stop's cut `AnnouncePost` holds (`end_post`). The callees' contracts are hypotheses: `duplex` (both
entries) and `do_reserve_and_handle` with `Sr` bytes of stack, each callee's stack within the fragment's `S`.
-/

namespace ProverAsm.Witness.X64.Glue.Announce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Glue ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Prove.CpuProveExecution

@[expose] public section

/-- **The transcript prologue's contract**, from directive 2658 to directive 3267 of `cpu::prove_execution`. -/
theorem announce_spec [Host] {k : Nat} (hp : Placed code k) {rt : Runtime} {S Sr : Nat} {cell : BitVec 64}
    (hSr : Sr + 8 ≤ S) (hsd : duplexStack + 8 ≤ S) (hdup : DuplexSpec) (hraw : DuplexRawSpec)
    (hres : ReserveSpec rt Sr) :
    AnnounceSpec rt S cell (Host.addrOf (k + s0.i)) (Host.addrOf (k + cE.i)) proveAnnounceLoc := by
  intro σ T pool wp sc iv publicInput pl m hpre
  let x : Ctx := ⟨rt, S, Sr, σ, T, pool, wp, cell, sc, iv, publicInput, pl, m⟩
  have hx : Ok x := ⟨hpre, hSr, hsd⟩
  have hc : Callees x := ⟨hdup, hraw, hres⟩
  exact (prefix_run hp hx).bind fun _ ⟨_, h⟩ ↦ (chain hp hx hc h).mono fun _ hf ↦
    hf.elim (fun ⟨_, hA⟩ ↦ .inl ⟨hA.pc, end_post hx hA⟩) .inr

end

#guard_axioms announce_spec

end ProverAsm.Witness.X64.Glue.Announce
