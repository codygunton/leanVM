module

public import ProverAsm.Runtime.X64.ReserveFs
public import ProverAsm.Runtime.X64.CommitStage
import ProverAsm.Contract.Commit.RoomNamed
import ProverAsm.Heavy

/-!
# The transcript's growth, each stop with the allocation that failed

`reserve_named`: `do_reserve_and_handle` of `fiat_shamir_prover` on a full `Vec<u8>` returns grown, or the run is at `raw_vec::handle_error` after `malloc` or `realloc`, called
by `finish_grow`, answered null (`growStage`).
-/

namespace ProverAsm.Runtime.X64.ReserveFs

open NativeRustcX64
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverAsm.Contract.Commit.Room (Weaker mallocVia_from reallocVia_from)
open ProverX64V3Clmul.Runtime.ReserveFiatShamir

public section

/-- The two allocations in the code of `finish_grow` at the placement `kf`: a new block and a larger one. -/
@[expose] def growCalls : List (Label × Nat) := [("malloc", 27), ("realloc", 17)]

/-- **The stage of the transcript's growth**: the two allocations of `finish_grow` at `kf`, each before a `raw_vec::handle_error`. -/
@[expose] def growStage [Host] (kf : Nat) : Stage := allocStage kf growCalls

/-- **A full `Vec<u8>` grows, or one of the two allocations of `finish_grow` answered null** in the run from the call, and the run is at
`raw_vec::handle_error` (`growStage`). The new length is below `2^62`, so the capacity does not overflow. -/
theorem reserve_named [Host] {k kf : Nat} (hp : NativeRustcX64.Placed code k)
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FinishGrowFiatShamir.code kf) {rt : Runtime} {S Sr : Nat} (hmal : MallocSpec rt Sr)
    (hre : ReallocSpec rt Sr) (hS : Sr + 80 ≤ S) {σ : RtState} {h : VecHdr} (m : MachineData) (hpre : ReservePreFor 1 1 false rt S σ h m)
    (hcap : h.cap.toNat < (reg m .rsi).toNat + (reg m .rdx).toNat) (hlen : (reg m .rsi).toNat + (reg m .rdx).toNat < 2 ^ 62) :
    Eventually (step1 Host.exe) (fun st => (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ ReservePostFor 1 1 rt S σ h m st.data) ∨
      StageStop (growStage kf) ⟨m, Kraken.label! reserveSym⟩ st) ⟨m, Kraken.label! reserveSym⟩ := by
  let s0 : MachineState := ⟨m, Kraken.label! reserveSym⟩
  let F : MachineState → Prop := fun st => ∃ c ∈ growCalls, ∃ r, r.pc = Host.addrOf (kf + (c.2 + 1)) ∧ NullFrom s0 c.1 r ∧ Reaches r st
  have hw : Weaker rt rt := .rfl
  have hfg : FinishGrowFs.FgSpecVia rt rt F (fun s => ¬ Reaches s0 s) (Sr + 32) 1 (1 * Reserve.newCap (reg m .rsi).toNat (reg m .rdx).toNat h.cap.toNat 1) :=
    FinishGrowFs.fg_specVia hpf hw (fun _ _ ⟨c, hc, r, h1, h2, h3⟩ hr => ⟨c, hc, r, h1, h2, h3.trans hr⟩)
      (fun r hpc hr => ⟨("malloc", 27), by simp [growCalls], r, hpc, hr, .refl r⟩)
      (fun r hpc hr => ⟨("realloc", 17), by simp [growCalls], r, hpc, hr, .refl r⟩)
      (fun _ h0 _ => mallocVia_from s0 hmal h0) (fun _ h0 _ => reallocVia_from s0 hre h0) (Nat.le_refl _)
  refine (eventually_reaches ((reserve_inVia hp hw (fun _ _ ⟨c, hc, r, h1, h2, h3⟩ hr => ⟨c, hc, r, h1, h2, h3.trans hr⟩) hfg (by omega)).run m hpre rfl rfl)).mono
    fun s ⟨hs, hr⟩ => hs.imp_right fun hs => ?_
  rcases hs with ⟨-, ⟨⟨c, hc, r, h1, h2, h3⟩, hf⟩ | h63⟩ | hs
  · refine h2.stop ?_ h3 hf
    rw [h1]
    exact List.mem_map_of_mem (f := fun c : Label × Nat => LibSite.c c.1 (Host.addrOf (kf + (c.2 + 1))) VecExit) hc
  · unfold Reserve.newCap at h63
    split at h63 <;> omega
  · exact absurd hr hs

end

#guard_axioms reserve_named

end ProverAsm.Runtime.X64.ReserveFs
