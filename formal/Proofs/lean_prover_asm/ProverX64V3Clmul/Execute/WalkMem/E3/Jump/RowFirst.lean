module

public import ProverX64V3Clmul.Execute.WalkMem.E3.Jump.Assemble

/-!
# `walk::<Mem>`'s `Jump` handler (x86-64): the row before the target

**`jump_row`**: from the handler's entry (3590), the three cells in range, every run comes to the branch (4051) with the row pushed (`AtPushed`), or to the block of the first read whose word is not in `K`
(`AtNotInK`), or to a stop. Nothing of the target is looked up before 4051 (`branch`, `Taken.log_d`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E3.Jump

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Runtime (GrowOneAbortFor AllocAbort FailStop)
open ProverAsm.Runtime.X64.GrowOneCopies (drowVecGrowOneSym)
open ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail (PushOut)
open ProverAsm.Model.Execute (maxCells emitOf)

@[expose] public section

variable [Host] {k : Nat} {c : Ctx} {s0 : LS} {L : Nat} {m0 : MachineData}

/-- **At the branch** (4051): the three words in `K` and read (`AtRow` at the push's start), the row pushed (`PushOut`). -/
def AtPushed (c : Ctx) (k : Nat) (s0 : LS) (L : Nat) (m0 : MachineData) (oc od of : Nat) (st : MachineState) : Prop :=
  ∃ (s : LS) (m : MachineData), AtRow c s0 L m0 oc od of s m ∧ PushOut c k jumpPush s0 L m0 m (emitOf c.prog s0.mem s0.r (.jump oc od of)) s.mem st

/-- **At a read's fault**, its block: the first read whose word is not in `K`; the loop there, the table's row count the entry's. -/
def AtNotInK (c : Ctx) (k : Nat) (s0 : LS) (L : Nat) (m0 : MachineData) (oc od of : Nat) (st : MachineState) : Prop :=
  ∃ (i : Nat) (s : LS), st.pc = Host.addrOf (k + i) ∧ On c s L st.data ∧ (∀ n, WordAt m0.dmem (c.slot 1640) 8 n → WordAt st.data.dmem (c.slot 1640) 8 n) ∧
    ((i = 7359 ∧ ¬ InK (s0.mem.read (s0.r.fp + oc)).1) ∨
      (i = 7375 ∧ InK (s0.mem.read (s0.r.fp + oc)).1 ∧ ¬ InK (readD s0.mem (s0.r.fp + oc) (s0.r.fp + od)).1) ∨
      (i = 7470 ∧ InK (s0.mem.read (s0.r.fp + oc)).1 ∧ InK (readD s0.mem (s0.r.fp + oc) (s0.r.fp + od)).1 ∧
        ¬ InK (readF s0.mem (s0.r.fp + oc) (s0.r.fp + od) (s0.r.fp + of)).1))

/-- **The row comes before the target.** -/
theorem jump_row (hpl : Placed ExecuteMem.code k) (hg : MemGrowSpec c.rt c.S) (hgo : ReadsGrowOneSpec c.rt c.S) (hbaby : BabyBlocksPos)
    (hmal : MallocSpec c.rt c.S) (hdg : GrowOneAbortFor drowVecGrowOneSym 24 8 c.rt c.S) {oc od of : Nat} (hpre : OpPre c s0 L (.jump oc od of) m0)
    (hlt : s0.r.fp + oc < maxCells ∧ s0.r.fp + od < maxCells ∧ s0.r.fp + of < maxCells) :
    Eventually (step1 Host.exe) (fun st ↦ FailStop ((∃ f, ProverAsm.Model.Execute.runOp c.plan s0.ks s0.mem s0.r (.jump oc od of) = .error f) ∧ c.Wide) st ∨
      AtPushed c k s0 L m0 oc od of st ∨ AtNotInK c k s0 L m0 oc od of st) ⟨m0, Host.addrOf (k + 3590)⟩ := by
  have h0 := hpre.on
  refine jump_entry hpl hpre (fun _ _ _ h ↦ absurd hlt.1 (Nat.not_lt.2 h)) (fun _ _ _ _ h ↦ absurd hlt.2.1 (Nat.not_lt.2 h))
    (fun _ _ _ _ _ h ↦ absurd hlt.2.2 (Nat.not_lt.2 h)) fun st hpc hR ↦ ?_
  rw [state_eta hpc]
  refine read_c_to hpl hg hgo hbaby hpre hR (fun _ ↦ .inl) (fun st s hpc hon _ _ hrh hn ↦ .done _ (.inr (.inr ⟨_, s, hpc, hon, hrh, .inl ⟨rfl, hn⟩⟩))) fun st1 s1 hpc1 hD ↦ ?_
  rw [state_eta hpc1]
  refine read_d_to hpl hg hgo hbaby h0 hD (fun _ ↦ .inl) (fun st s hpc hon _ _ hrh hn ↦ .done _ (.inr (.inr ⟨_, s, hpc, hon, hrh, .inr (.inl ⟨rfl, hD.kc, hn⟩)⟩))) fun st2 s2 hpc2 hF ↦ ?_
  rw [state_eta hpc2]
  refine read_f_to hpl hg hgo hbaby h0 hF (fun _ ↦ .inl) (fun st s hpc hon _ _ hrh hn ↦ .done _ (.inr (.inr ⟨_, s, hpc, hon, hrh, .inr (.inr ⟨rfl, hF.kc, hF.kd, hn⟩)⟩))) fun st3 s3 hpc3 hA ↦ ?_
  rw [state_eta hpc3]
  exact (row_push hpl hmal hdg hpre hA).mono fun st4 h4 ↦ h4.elim (fun h ↦ .inr (.inl ⟨s3, st3.data, hA, h⟩)) fun h ↦ .inl (.inl h)

end

#guard_axioms jump_row

end ProverX64V3Clmul.Execute.WalkMem.E3.Jump
