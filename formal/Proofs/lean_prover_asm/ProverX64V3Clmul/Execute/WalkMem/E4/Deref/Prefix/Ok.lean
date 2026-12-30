module

public import ProverX64V3Clmul.Execute.WalkMem.Fails
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Prefix.Log
public import ProverX64V3Clmul.Execute.WalkMem.BabyBlocks
import ProverAsm.Heavy

/-!
# `walk::<Mem>`'s `Deref` handler (x86-64): `PrefixOk`

`prefixOk`: from the op's entry (3387) the machine reaches the mode's dispatch (4854) in `AtMode`,
the error exit or a stop, given the contracts of the callees the prefix calls: `ExecError::new`,
`Mem::grow`, `RawVec<u32>::grow_one` and `GPow::log_miss`. It chains `prefix_entry` (`a1`, its
`Mem::grow`), `prefix_read` (`read(a1)`, the unwritten read pushed) and `prefix_log` (`a2`, `a3`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E4.Deref

open ProverX64V3Clmul.Runtime (FailStop)
open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegWalk (ExecErrorNewAllocSpec)

public section

variable [Host]

/-- **`Deref`'s prefix meets `PrefixOk`**, from its callees' contracts. -/
theorem prefixOk {K : MemWalkKit} {rt : Runtime} {S : Nat} (hS : ExecErrorNewAllocSpec rt S)
    (hg : MemGrowSpec rt S) (hgo : ReadsGrowOneSpec rt S) (hlm : MemLogMissSpec rt S) :
    PrefixOk K rt S := by
  intro k hpl c s0 L o1 o2 o3 mode m0 _ hrt hSc h
  subst hrt hSc
  have hbaby := babyBlocksPos
  have hstop : ∀ st, FailStop (OpFails c s0 (.deref o1 o2 o3 mode) ∧ c.Wide) st → Eventually (step1 Host.exe) (fun st ↦
      (st.pc = Host.addrOf (k + 4854) ∧ ∃ s a2, AtMode c s0 L m0 o1 o2 o3 mode a2 s st.data) ∨
      E3.OpErr c k s0 L (.deref o1 o2 o3 mode) m0 st ∨ FailStop (OpFails c s0 (.deref o1 o2 o3 mode) ∧ c.Wide) st) st :=
    fun st h ↦ .done _ (.inr (.inr h))
  refine prefix_entry hpl hS hg hbaby h hstop (fun st h ↦ .done _ (.inr (.inl h)))
    fun st hpc s hR ↦ ?_
  have hcnt : (s.mem.cells (a1Of s0 o1)).count + 1 < 2 ^ 32 := by
    rw [hR.mem, ensure_cells]
    exact count_lt h.cnt.1 h.cnt.2.1 h.cnt.2.2.2 _
  have hsz : s.mem.unwrittenReads.size < 2 ^ 59 := by
    rw [hR.mem, ProverAsm.Model.Execute.Mem.reads_ensure]
    exact h.readsFit.lt (by decide)
  exact prefix_read hpl hgo hbaby hR hpc hcnt hsz hstop fun st hpc s A ↦
    prefix_log hpl hS hlm hbaby h A hpc hstop (fun st h ↦ .done _ (.inr (.inl h)))
      fun st hpc s a2 hM ↦ .done _ (.inl ⟨hpc, s, a2, hM⟩)

end

#guard_axioms prefixOk

end ProverX64V3Clmul.Execute.WalkMem.E4.Deref
