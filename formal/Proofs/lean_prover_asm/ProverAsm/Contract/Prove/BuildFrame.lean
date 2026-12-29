module

public import ProverAsm.Contract.Prove.Assembly
import ProverAsm.Heavy

/-!
# The enclosing frame across `layout::build`

`frame_with`: the caller's frame at the end of a stage that dispatches and frees blocks, with regions of its own, from
what each of their bytes is off.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

@[expose] public section

section
variable [Kraken.Labels] {rt rt₀ : Runtime} {S T : Nat} {σ σ' : RtState} {pool wp cell : BitVec 64} {sc : Scratches}
  {freed rs ro : List (BitVec 64 × Nat)} {lines' : Nat → BitVec 64 × Nat} {m m' : MachineData} {q : BitVec 64}

/-- **The frame with the regions `rs`**, none of whose bytes a dispatch or the pool's threads use. What the threads
only read may be in a region of `ro`. -/
theorem frame_with (hF : FragmentFrame σ pool wp cell T sc S 2888 [] m)
    (h1 : ∀ q, DispatchReads pool wp T cell m.dmem q ∨ WorkerMem σ wp T sc.tbs m.dmem q → ¬ InRegions rs q)
    (h2 : 2 ≤ T → ∀ q, ThreadRo q → ∀ r ∈ rs, InRange r.1 r.2 q → r ∈ ro) :
    FragmentFrame σ pool wp cell T sc S 2888 rs m ro := by
  obtain ⟨a1, a2, a3, a4, ⟨b1, b2, b3, b4, b5, b6⟩, a6, a7, a8⟩ := hF
  refine ⟨a1, a2, a3, a4, ⟨b1, b2, b3, fun q hq ↦ ?_, fun hT q hq ↦ ?_, b6⟩, a6, a7, a8⟩
  · obtain ⟨c1, c2, c3, c4⟩ := b4 q hq
    refine ⟨c1, c2, c3, fun ⟨r, hr, hx⟩ ↦ ?_⟩
    rcases List.mem_append.mp hr with hr | hr
    · exact c4 ⟨r, List.mem_append_left _ hr, hx⟩
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact c4 ⟨_, List.mem_append_right _ List.mem_cons_self, hx⟩
      · exact h1 q hq ⟨r, hr, hx⟩
  · obtain ⟨c1, c2, c3, c4, c5⟩ := b5 hT q hq
    refine ⟨c1, c2, c3, c4, fun r hr hx ↦ ?_⟩
    rcases List.mem_cons.mp hr with rfl | hr
    · exact absurd (c5 _ List.mem_cons_self hx) List.not_mem_nil
    · exact h2 hT q hq r hr hx

end

end

#guard_axioms frame_with

end ProverAsm.Contract.Prove.EntryImage
