module

public import ProverX64V3Clmul.Execute.SegWalk.Jump.Lift

/-!
# `walk::<Segment>`'s `Jump` handler (x86-64): the row before the target

**`jump_row`**: from the handler's entry (4782), the three cells in range, every run comes to the branch (5153) with the row pushed (`Tail`), or to the block of the first read whose word is not in `K` (`AtFault`), or to
a stop. Nothing of the target is looked up before 5153 (`TailSpec`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Jump

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.Loop
open ProverAsm.Model.Execute (maxCells)

public section

variable [Host] {E : RunCfg} {k : Nat} {c : Ctx} {s : LS} {m : MachineData}

/-- **The row comes before the target.** -/
theorem jump_row (hR : E.Ok) (hF : E.Full) (hpl : Placed code k) {oc od of : Nat} (hC : Callees E c.rt c.hS) (hI : LoopIn E c s m) (hroom : Room E s.mem 6 64)
    (P : Loop.OpPre c s (.jump oc od of) m) (M : OpModel s) (hlt : s.r.fp + oc < maxCells ∧ s.r.fp + od < maxCells ∧ s.r.fp + of < maxCells) :
    Eventually E.tr (fun st ↦ E.Stp st ∨
      (st.pc = Host.addrOf (k + 5153) ∧ ∃ cv d f s3, readsE s.mem (s.r.fp + oc) (s.r.fp + od) (s.r.fp + of) = .ok ((cv, d, f), s3) ∧ Tail (c.opc s m) cv d f (s3.row 4) st.data) ∨
      AtFault E k (c.opc s m) (s.r.fp + oc) (s.r.fp + od) (s.r.fp + of) st) ⟨m, Host.addrOf (k + 4782)⟩ := by
  obtain ⟨hJ, hfr, hrows, hRo⟩ := op_facts P M
  have H := P.toOp M
  have hIn := hI.octx hroom (opAddr c s.r.pc) 0
  have hroom4 : Room E s.mem 1 4 := hroom.mono (by decide) (by decide)
  have hcl : [s.r.fp + oc, s.r.fp + od, s.r.fp + of] = cellsOf (c.opc s m) := by
    unfold cellsOf; rw [hJ.1, hJ.2.1, hJ.2.2]; rfl
  refine Eventually.bindR (Cells.cells_spec hpl hR hF (hI.octx hroom _ _) hC.errNew H hJ) fun st h ↦ ?_
  rcases h with ⟨hpc1, -, hD⟩ | ⟨_, -, -, hno, -⟩ | hs
  · obtain ⟨d1, pc1⟩ := st
    obtain rfl : pc1 = Host.addrOf (k + 4830) := hpc1
    refine (reads_cut hpl hR hF (hI.octx hroom _ _) hC.readK H hfr hlt.1 hlt.2.1 hlt.2.2 hroom4 M.fit hcl hD).bindR fun st h ↦ ?_
    rcases h with ⟨hpc2, cv, d, f, s3, hrd, hRP⟩ | h | hs
    · obtain ⟨d2, pc2⟩ := st
      obtain rfl : pc2 = Host.addrOf (k + 4868) := hpc2
      refine (Row.row_spec hpl hR hF (hI.octx hroom _ _) hC.row H (readsE_core hrd).1 (hroom4.uses (k := 0) (j := 3) (readsE_uses hlt.1 hlt.2.1 hlt.2.2 hrd)) hRo
        (by rw [readsE_rows hrd]; exact hrows) M.cnt_lt hRP).monoR fun st h ↦ ?_
      rcases h with ⟨hpc3, hT⟩ | hs
      · exact .inr (.inl ⟨hpc3, cv, d, f, s3, hrd, hT⟩)
      · exact .inl hs
    · exact .done _ (.inr (.inr h))
    · exact .done _ (.inl hs)
  · exact absurd hlt hno
  · exact .done _ (.inl hs)

end

#guard_axioms jump_row

end ProverX64V3Clmul.Execute.SegWalk.Jump
