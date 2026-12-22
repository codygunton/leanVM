module

public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail.NewChunkCall
import ProverAsm.Heavy

/-!
# `walk::<Mem>`'s `Deref` handler (x86-64): `TailOk`

The tail from the bumps (`5262`) to the back edge (`5720`): `tail_bumps`, then the push of the
`Drow`, into the last chunk (`push_inChunk`, from `5330`) or into a new one (`newChunkOk`, from
`5309`, given `malloc`'s and `RawVec<Vec<Drow>>::grow_one`'s contracts).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverAsm.Statement.RawVec (GrowOneSpecFor)
open ProverAsm.Runtime.X64.GrowOneDrowVec (drowVecGrowOneSym)

@[expose] public section

variable [Host]

/-- **The tail**: the bumps, then the push into the last chunk or a new one. -/
theorem tailOk {K : MemWalkKit} {rt : Runtime} {S : Nat} (hg : MemGrowSpec rt S)
    (hmal : MallocSpec rt S) (hgo : GrowOneSpecFor drowVecGrowOneSym 24 8 rt S) :
    TailOk K rt S := by
  intro k hpl c s0 L o1 o2 o3 mode m0 a2 a3 s m hK hrt hS h0 h _ _ hins hcnt
  subst hrt hS
  refine tail_bumps hpl hg h0 h ⟨hcnt.1, counts_room hcnt.2.1 hcnt.2.2⟩
    (fun st h ↦ .done _ (.inr h)) fun st n hrows hpc s' hb ↦ ?_
  rcases hpc with ⟨hpc, hz⟩ | ⟨hpc, hz, h13, hbx⟩
  · rw [state_eta hpc]
    exact newChunkOk hmal hgo k hpl c s0 L m0 s s' a2 a3 st.data n o1 o2 o3 mode hK rfl rfl h0 hb
      hrows hz hins
  · rw [state_eta hpc]
    exact push_inChunk hpl h0 hb hrows hz h13 hbx hins

end

#guard_axioms tailOk

end ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail
