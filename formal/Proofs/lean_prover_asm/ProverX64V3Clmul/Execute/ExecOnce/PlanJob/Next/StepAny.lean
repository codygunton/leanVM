module

public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next.CallStep

/-!
# `next` (x86-64): a step from each cut

- `step_any`: from each cut but the two before a call.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (RHint)
open ProverAsm.Model.End (StrRefAt ReadsIn)
open ProverAsm.Runtime.HashTable (RawTable)
open ProverX64V3Clmul.Execute.ExecutePlanNext (code)

public section

section
variable [Host] {c : NC} {K : Nat} {rt : Runtime} {tb : BitVec 64} {stop : MachineState → Prop} {cur : List Region}
  {g : Nat → BitVec 64} {st : MachineState}

/-- The entry's step, from its cut. -/
theorem s_entry' (he : c.Entry) (hp : Placed code K) (hA : c.x.At K cur (node 0) (fact c cur 0) g st) : Goal rt K c cur 0 g st := by
  obtain ⟨d, pc⟩ := st
  obtain ⟨hd, hc⟩ := hA.at2.p
  have hpc : pc = Host.addrOf K := hA.at2.pc
  subst hc
  obtain rfl : d = c.m0 := hd
  subst hpc
  have hμ : ∀ g g' (d : MachineData), μ 0 g d = μ 0 g' d := fun g g' d ↦ by unfold μ; simp only [W]
  exact (s_entry he hp).monoR fun st' h ↦ h.imp_right fun ⟨j', g', h1, h2⟩ ↦ ⟨j', g', h1, by rw [hμ g (gE c)]; exact h2⟩

/-- **A step from a cut** that is not before a call. -/
theorem step_any (he : c.Entry) (hbud : rt.budget ≤ c.S) (hp : Placed code K) {j : Nat} (hj : j < 24) (h13 : j ≠ 13)
    (hA : c.x.At K cur (node j) (fact c cur j) g st) : Goal rt K c cur j g st := by
  have hc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨
      j = 12 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 ∨ j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 22 ∨ j = 23 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s_entry' he hp hA
  · exact s_front he hp hA
  · exact s_outer he hp hA
  · exact s_list he hp hA
  · exact s_hint he hp hA
  · exact s_hashLoop he hp hA
  · exact s_hashOdd he hp hA
  · exact s_hashed he hp hA
  · exact s_group he hp hA
  · exact s_group0 he hp hA
  · exact s_hits he hbud hp hA
  · exact s_compared he hp hA
  · exact s_found he hp hA
  · exact s_rehashed he hp hA
  · exact s_grown he hp hA
  · exact s_push he hp hA
  · exact s_slot0 he hp hA
  · exact s_slotNext he hp hA
  · exact s_slotHit he hp hA
  · exact s_fixup he hp hA
  · exact s_fixByte he hp hA
  · exact s_store he hp hA
  · exact s_mirror he hp hA

end

end

end ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next
