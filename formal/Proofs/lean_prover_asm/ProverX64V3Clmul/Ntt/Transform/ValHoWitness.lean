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
- `Call.witness_route`: both, from `transform`'s precondition and the held separations of `Call.seg_hoRF`.

They feed `Call.seg_hoRF`.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 hiding rcAddr
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.TransformJobs ProverX64V3Clmul.DispKit

@[expose] public section

-- The contracts' labels are the host's, not the witness's.
attribute [-instance] ProverAsm.Witness.Commit.labels ProverAsm.Witness.TranscriptTier.labels
  ProverAsm.Runtime.Witness.labels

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
theorem Call.witness_hoGuardRF [Kraken.Labels] (hj : c.j = ProverAsm.Witness.Commit.sinkJob)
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

section
variable [Host] {c : Call}

/-- **The job's regions hold no byte of the workers' `SCRATCH` cells**: the frame's by the stack's place, the sink's
`call` slot by rev 4's facts (`hs4`), the window's words by `TransformPre`. -/
theorem Call.ho_rsCells (h : Pre c) (hs4 : c.SlotR4) {p : BitVec 64} (hp : InRegions c.hoArgs.rs p) :
    ¬ c.cellsF p := by
  rintro ⟨i, hi, hc⟩
  have hin : InRegions (c.sc.regions c.T) p :=
    ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, hc⟩
  have frm : ∀ {o n : Nat}, o + n ≤ 624 → ¬ InRange (c.tpB + BitVec.ofNat 64 o) n p := fun hon hq ↦
    (h.safe_stack (h.frame_sr (by omega) hq)).scr hin
  obtain ⟨r, hr, hrp⟩ := hp
  simp only [HandOver.HoArgs.rs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact frm (o := 176) (n := 8) (by decide) hrp
  · exact frm (o := 88) (n := 16) (by decide) hrp
  · exact frm (o := 296) (n := 8) (by decide) hrp
  · exact frm (o := 216) (n := 24) (by decide) hrp
  · exact frm (o := 328) (n := 32) (by decide) hrp
  · exact frm (o := 128) (n := 8) (by decide) hrp
  · exact frm (o := 152) (n := 1) (by decide) hrp
  · exact (hs4.argSafe h hrp).scr hin
  · exact (h.argSafe (.inl hrp)).scr hin

/-- **The race-free route's facts for the witness writing sink** (`Call.HoRFRoute` but for `drain`'s contract), from
`transform`'s precondition: the worker's cell is a byte a dispatch reads, so off the sink's bytes, and the job's
regions are off the sink's bytes and the cells. Named: the held `hslot`, `hs4`, `hFrs`, as `Call.seg_hoRF`'s. -/
theorem Call.witness_route (h : Pre c) (hj : c.j = ProverAsm.Witness.Commit.sinkJob)
    (hH : c.H = ProverAsm.Witness.Commit.jobHeap) (hJ : c.J 0x61000)
    (hslot : ∀ p, InRange c.slotA 8 p → ¬ c.J p) (hs4 : c.SlotR4)
    (hFrs : ∀ p, InRegions c.hoArgs.rs p → ¬ c.j.Fresh p) : ∃ x : HoRFW, c.HoRFOk x ∧ c.HoGuardRF x := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ev, tb, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, hDRJ, -⟩ := h.pre
  have hcell : ∀ i < 8, c.cell + BitVec.ofNat 64 i ≠ 0x61000 := fun i hi he ↦
    hDRJ _ (.inr (.inr (.inr (.inl (ProverAsm.Commit.X64.inRange_add _ hi))))) (he.symm ▸ hJ)
  exact ⟨witnessRFW, c.witness_hoRFOk hj hJ hcell,
    c.witness_hoGuardRF hj hH hJ hcell (c.ho_rsJ h hslot) hFrs fun _ hp ↦ c.ho_rsCells h hs4 hp⟩

end

end

end ProverX64V3Clmul.Ntt.Transform
