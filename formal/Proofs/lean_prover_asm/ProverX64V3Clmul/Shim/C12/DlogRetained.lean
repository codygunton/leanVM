module

public import ProverX64V3Clmul.Shim.C12.DlogRetainedStatement
public import ProverX64V3Clmul.Hints.Words

/-!
# C12.06: `TABLE` across the late activity of the pool

The late activity writes only `LateFree`, the runtime's memory and unmapped bytes (`Late.same`). A byte of `TABLE` or of
its blocks is mapped, not the runtime's and not `LateFree` (the target's hypothesis), so it is unchanged: `DlogTableAt.of_agree`.
The runtime's later state keeps the live blocks (`Late.live`) and owns no mapped byte it did not own (`Late.own`), which is
all the table asks of the runtime.
-/

namespace Deployment.C12

open ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.Hints ProverX64V3Clmul.Runtime

public section

theorem retainedDlogTableAcrossLate_holds [Host] (rt : Runtime) (T : Nat) (wp : BitVec 64)
    (σ σ' : RtState) (m m' : MachineData) (h : Option GPowHdr) :
    retainedDlogTableAcrossLate rt T wp σ σ' m m' h := by
  intro hD hq hL
  have hmap : ∀ p, TableMem h p → (m.dmem.get? p).isSome := by
    intro p hp
    obtain ⟨hmapT, -, -, -, hw⟩ := hD
    rcases hp with hp | ⟨g, hg, b, hb, hpb⟩
    · exact Mapped.get_of_inRange hmapT hp
    · subst hg
      obtain ⟨-, -, -, hbl, -⟩ := hw
      exact Mapped.get_of_inRange (hbl b hb).2.1 hpb
  have hag : ∀ p, TableMem h p → m'.dmem.get? p = m.dmem.get? p := fun p hp ↦
    hL.same p fun hc ↦ by
      rcases hc with hc | hc | hc
      · exact (hq p hp).1 hc
      · exact (hq p hp).2 hc
      · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hmap p hp)
        rw [hv] at hc
        exact absurd hc (by simp)
  have h1 := DlogTableAt.of_agree hD hag
  have hD0 := hD
  obtain ⟨hmapT, hnw, hown, hgot, hw⟩ := h1
  obtain ⟨-, -, hown0, -, -⟩ := hD0
  refine ⟨hmapT, hnw, ?_, hgot, ?_⟩
  · rintro p ⟨r, hr, hp⟩ ho
    rw [List.mem_singleton] at hr
    subst hr
    rcases hL.own p ho with ho | hn
    · exact hown0 p ⟨_, List.mem_singleton_self _, hp⟩ ho
    · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hmap p (.inl hp))
      rw [hv] at hn
      exact absurd hn (by simp)
  · cases h with
    | none => exact hw
    | some g =>
      obtain ⟨hw0, hg, hgi, hbl, hdj⟩ := hw
      exact ⟨hw0, hg, hgi, fun b hb ↦ ⟨by rw [hL.live]; exact (hbl b hb).1, (hbl b hb).2⟩, hdj⟩

end

end Deployment.C12
