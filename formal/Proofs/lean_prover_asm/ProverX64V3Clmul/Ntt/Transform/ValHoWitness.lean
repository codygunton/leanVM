module

public import ProverX64V3Clmul.Ntt.Transform.ValHoRF
public import ProverAsm.Witness.Commit

/-!
# The hand-over's race-free facts for the witness writing sink (`Call.HoRFOk`, `Call.HoGuardRF`)

The witness writing sink (`ProverAsm.Witness.Commit.sinkJob`: each call writes `1` at `0x61000`, its heap the live
block there, `jobHeap`) is admissible only on `SinkAdmissible`'s race-free branch (its `TransformPre` is at the empty
program). For a call whose sink is that job:

- `Call.witness_hoRFOk`: the race-free branch at the explicit witnesses of `sinkAdmissible_w` (`B`, `P`, `R` empty,
  `W` the byte `0x61000`, `A` the word there), rev 6's `hP` vacuous (`P` empty).
- `Call.witness_hoGuardRF`: the guard, the heap off the regions kept by any change (the heap is one constant block).

They feed `Call.seg_hoRF`, which stays CONDITIONAL on the OPEN premise `RaceFreeLive01` (held drafts 01 and 02).
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 hiding rcAddr
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.TransformJobs ProverX64V3Clmul.DispKit

@[expose] public section

/-- The witness sink's race-free witnesses: no block, no renamed word, no read, the footprint the byte `0x61000`,
the atomic words the word there. -/
def witnessRFW : HoRFW :=
  ⟨fun _ _ ↦ False, fun _ ↦ False, fun _ p ↦ p = 0x61000, fun _ _ ↦ False, fun p ↦ InRange 0x61000 8 p⟩

section
variable {c : Call}

/-- **`HoRFOk` for the witness writing sink**: the call's sink the witness's job (`hj`), its bytes holding
`0x61000` (`hJ`), the worker's cell off it (`hcell`): `sinkAdmissible_w` at the call's invariant and readiness,
both kept by a change that keeps mapped memory mapped. -/
theorem Call.witness_hoRFOk (hj : c.j = ProverAsm.Witness.Commit.sinkJob) (hJ : c.J 0x61000)
    (hcell : ∀ i < 8, c.cell + BitVec.ofNat 64 i ≠ 0x61000) : c.HoRFOk witnessRFW := by
  have hR : ∀ cl d d', c.a.claimReady ProverAsm.Witness.Commit.sinkJob c.kL cl d → Kept d d' →
      c.a.claimReady ProverAsm.Witness.Commit.sinkJob c.kL cl d' :=
    fun _ _ _ h hk i h1 h2 ↦ ⟨(h i h1 h2).1, (h i h1 h2).2.1, (h i h1 h2).2.2.1, hk _ (h i h1 h2).2.2.2⟩
  obtain ⟨hu, hcf, hif, his, hrs, hff, hrace, hat, hcom, hrf⟩ :=
    ProverAsm.Witness.Commit.sinkAdmissible_w c.cell ProverAsm.Witness.Commit.sinkJob.Inv
      (c.a.claimReady ProverAsm.Witness.Commit.sinkJob c.kL) hR
      (fun _ _ h hk ↦ ProverAsm.Witness.Commit.sinkJob_inv_kept h hk) c.cellsF hcell
  have hE : c.hoEff = claimEff (fun _ ↦ ProverAsm.Witness.Commit.wr) := by
    unfold Call.hoEff
    rw [hj]
    rfl
  refine ⟨?_, ?_, fun _ _ h ↦ h, ?_, ?_, ?_, ?_, fun _ p hp ↦ by subst hp; exact hJ, hrace, hat, ?_, ?_,
    fun _ h ↦ h.elim⟩
  · rw [hE, hj]; exact hu
  · rw [hE]; exact hcf
  · rw [hj]; exact hif
  · rw [hj]; exact his
  · rw [hj]; exact hrs
  · rw [hE, hj]; exact hff
  · rw [hE, hj]; exact hcom
  · rw [hj]; exact hrf

/-- **The guard on the race-free route for the witness writing sink** (`Call.hoGuardRF_of`): its heap is the one
constant block (`jobHeap`), so the heap off the regions holds of every memory once it holds of one. Named: the
job's regions off `J` (`hJrs`: `Call.ho_rsJ` from the sink's call slot off `J`, rev 3's (4)), `Fresh` and the cells
off the regions (`hFrs`, `hCrs`). -/
theorem Call.witness_hoGuardRF (hj : c.j = ProverAsm.Witness.Commit.sinkJob)
    (hH : c.H = ProverAsm.Witness.Commit.jobHeap) (hJ : c.J 0x61000)
    (hcell : ∀ i < 8, c.cell + BitVec.ofNat 64 i ≠ 0x61000)
    (hJrs : ∀ p, InRegions c.hoArgs.rs p → ¬ c.J p) (hFrs : ∀ p, InRegions c.hoArgs.rs p → ¬ c.j.Fresh p)
    (hCrs : ∀ p, InRegions c.hoArgs.rs p → ¬ c.cellsF p) : c.HoGuardRF witnessRFW := by
  have hc : ∀ d d', c.hoArgs.HeapOff d → c.hoArgs.HeapOff d' := fun d d' ho p ⟨b, hb, hin⟩ ↦ by
    change b ∈ c.H d' at hb
    rw [hH] at hb
    exact ho p ⟨b, by change b ∈ c.H d; rw [hH]; exact hb, hin⟩
  exact Call.hoGuardRF_of (c.witness_hoRFOk hj hJ hcell) hJrs hFrs hCrs
    (fun d d' _ ho ↦ hc d d' ho) (fun d d' ho _ _ ↦ hc d d' ho) fun d d' ho _ _ ↦ hc d d' ho

end

end

end ProverX64V3Clmul.Ntt.Transform
