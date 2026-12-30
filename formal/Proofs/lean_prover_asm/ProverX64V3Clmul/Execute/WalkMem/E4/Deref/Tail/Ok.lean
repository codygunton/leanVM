module

public import ProverX64V3Clmul.Runtime.GrowOneAbort
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail.NewChunkCall
import ProverAsm.Heavy

/-!
# `walk::<Mem>`'s `Deref` handler (x86-64): `TailOk`

The tail from the bumps (`5262`) to the back edge (`5720`): `tail_bumps`, then the push of the
`Drow`, into the last chunk (`push_inChunk`, from `5330`) or into a new one (`newChunkOk`, from
`5309`, given `malloc`'s and `RawVec<Vec<Drow>>::grow_one`'s contracts).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail

open ProverX64V3Clmul.Runtime (GrowOneAbortFor)
open ProverAsm.Model.Trace (esCnt esBc cntBump readCountsN rowCounts countsOf rowCounts_one
  rowCounts_three esCnt_append esBc_append)

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverAsm.Runtime.X64.GrowOneCopies (drowVecGrowOneSym)
open ProverAsm.Model.Execute (emitOf derefTarget)
open LeanVM.Semantics (DerefMode)

@[expose] public section

variable [Host]

/-- **`Deref`'s row's counts**: `a1`'s read's count, `a2`'s and `a3`'s before their bumps, from
the counts at the bumps (`a1`'s read's), are the step's reads' over the steps' counts. -/
theorem tail_rows {c : Ctx} {s0 s : LS} {L : Nat} {m0 : MachineData} {o1 o2 o3 : Nat}
    {mode : DerefMode} {a2 a3 : Nat} (hpre : OpPre c s0 L (.deref o1 o2 o3 mode) m0)
    (htg : derefTarget s0.mem (a1Of s0 o1) o2 = a2) (ha3 : a3 = s0.r.fp + o3)
    (hmc : s.mem.cnt = cntBump s0.mem.cnt (a1Of s0 o1)) :
    [(s0.mem.read (a1Of s0 o1)).2.1, (s.mem.cells a2).count, ((s.mem.bump a2).2.cells a3).count] =
      rowCounts (emitOf c.prog s0.mem s0.r (.deref o1 o2 o3 mode)) (esCnt s0.es) := by
  subst htg ha3
  obtain ⟨-, he3⟩ := emit_deref3 (c := c) (s0 := s0) hpre.ins
  rw [← hpre.rows.1, rowCounts_three he3.1 rfl, read_count_cnt, ← hmc, ← bump_cnt]
  rfl

/-- **The tail**: the bumps, then the push into the last chunk or a new one. -/
theorem tailOk {K : MemWalkKit} {rt : Runtime} {S : Nat} (hg : MemGrowSpec rt S)
    (hmal : MallocSpec rt S) (hgo : GrowOneAbortFor drowVecGrowOneSym 24 8 rt S) :
    TailOk K rt S := by
  intro k hpl c s0 L o1 o2 o3 mode m0 a2 a3 s m hK hrt hS h0 h htg ha3 hins hcnt hpre hmc
  subst hrt hS
  have hroom := counts_room hcnt.2.1 hcnt.2.2
  refine tail_bumps hpl hg h0 h ⟨hcnt.1, hroom⟩
    (F := False) (fun st h ↦ .done _ (.inr (h.abort id))) fun st n hrows hpc s' hb hw h14 h12 ↦ ?_
  -- The row's counts in place: their sources (`CountsAt`), the steps' (`tail_rows`, `bc_prev`).
  have hu0 : (s0.mem.read (a1Of s0 o1)).2.1 < 2 ^ 32 := by
    rw [read_count_cnt]
    have h1 := hpre.cnt.1 (a1Of s0 o1)
    have h2 := hpre.cnt.2.1
    have h3 := hpre.cnt.2.2.2
    have hm : ProverAsm.Model.Execute.maxSteps = 134217728 := by decide
    rw [hm] at h3
    show (s0.mem.cells _).count < _
    omega
  have hu1 : (s.mem.cells a2).count < 2 ^ 32 := by have := hcnt.1 a2; omega
  have hu2 : ((s.mem.bump a2).2.cells a3).count < 2 ^ 32 := by
    have e : ((s.mem.bump a2).2.cells a3).count = cntBump s.mem.cnt a2 a3 :=
      congrFun (bump_cnt s.mem a2) a3
    rw [e]
    unfold cntBump
    have h2 := hcnt.1 a2
    have h3 := hcnt.1 a3
    split
    · show (s.mem.cells a2).count + 1 < _
      omega
    · show (s.mem.cells a3).count < _
      omega
  have hC : derefPush.CountsAt c st.data (s0.mem.read (a1Of s0 o1)).2.1 (s.mem.cells a2).count
      ((s.mem.bump a2).2.cells a3).count (s0.r.bytecodeCount s0.r.pc - 1) :=
    ⟨hw, fun _ ↦ h14, fun o h ↦ by simp [derefPush] at h, h12, hb.run.count, hu0, hu1, hu2,
      hpre.bc_prev.2⟩
  have hcsE := tail_rows (c := c) hpre htg ha3 hmc
  rcases hpc with ⟨hpc, hz⟩ | ⟨hpc, hz, h13, hbx⟩
  · rw [state_eta hpc]
    exact newChunkOk hmal hgo k hpl c s0 L m0 s s' a2 a3 st.data n o1 o2 o3 mode hK rfl rfl h0 hb
      hrows hz hins _ _ _ _ hC hcsE hpre.bc_prev.1
  · rw [state_eta hpc]
    exact push_inChunk hpl h0 hb hrows hz h13 hbx hins hC hcsE hpre.bc_prev.1

end

#guard_axioms tailOk

end ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail
