module

public import ProverAsm.Runtime.X64.LoneAlloc

/-!
# Claims that write their worker's slot, on the caller's thread

`ClaimRunSlots.lone`: the walk that `ClaimRunSlots.dispatch` gives to the pool also makes one run of the program when a function calls the job's trampoline itself, with all
tasks as one claim. The claim may read its thread's number, which is `0` at `cell`: `loneNum` is the dispatch of one worker that says so.
-/

namespace ProverAsm.Runtime

open NativeRustcX64 NativeRustcX64.Sym

set_option Elab.async false

/-- **The dispatch of one worker**, whose claim may read its number. -/
@[expose] public def loneNum [Kraken.Labels] (rt : Runtime) (S : Nat) (tbs : Nat → BitVec 64) (off : Nat) (job : Job) (cell : BitVec 64) (σ : RtState)
    (lines : Nat → BitVec 64 × Nat) (e : MachineData) (stop : MachineState → Prop) : Disp :=
  { loneDisp rt S tbs off job cell σ lines e stop with idsOk := True }

public section

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {tbs : Nat → BitVec 64} {off : Nat} {job : Job} {cell : BitVec 64} {σ : RtState} {lines : Nat → BitVec 64 × Nat} {e : MachineData}
  {stop : MachineState → Prop}

/-- The number adds no byte to the dispatch's own. -/
theorem loneNum_id {q : BitVec 64} : (loneNum rt S tbs off job cell σ lines e stop).Id q ↔ (loneDisp rt S tbs off job cell σ lines e stop).Id q :=
  ⟨fun h ↦ h.elim .inl fun ⟨_, _, _, h⟩ ↦ .inl h, fun h ↦ h.elim .inl fun h ↦ h.1.elim⟩

theorem loneNum_local {q : BitVec 64} : (loneNum rt S tbs off job cell σ lines e stop).Local q ↔ (loneDisp rt S tbs off job cell σ lines e stop).Local q :=
  or_congr_right (or_congr_left loneNum_id)

theorem LoneRoom.numOk (h : LoneRoom rt S tbs off cell σ lines e) : LocalJob.EntryOk (loneNum rt S tbs off job cell σ lines e stop) := by
  have E := h.entryOk (job := job) (stop := stop)
  exact ⟨E.rt, E.tls, fun q hq ↦ E.loc q (loneNum_local.1 hq), fun q hq ↦ E.cell q (loneNum_id.1 hq), fun q hq ↦ ⟨(E.bar q hq).1, fun hx ↦ (E.bar q hq).2.1 (loneNum_id.1 hx), (E.bar q hq).2.2⟩, E.fix⟩

/-- The job's bytes, as for `loneDisp`. -/
theorem LoneRoom.numBytes {J : BitVec 64 → Prop} {R W : Claim → BitVec 64 → Prop} (hB : ClaimBytes (loneDisp rt S tbs off job cell σ lines e stop) J R W) :
    ClaimBytes (loneNum rt S tbs off job cell σ lines e stop) J R W :=
  ⟨fun c q hc hq ↦ ⟨(hB.use c q hc hq).1, fun hx ↦ (hB.use c q hc hq).2.1 (loneNum_local.1 hx), (hB.use c q hc hq).2.2⟩, hB.fixed,
    fun q hq ↦ ⟨(hB.job q hq).1, fun hx ↦ (hB.job q hq).2.1 (loneNum_local.1 hx), (hB.job q hq).2.2⟩, fun q hq ↦ ⟨fun hx ↦ (hB.got q hq).1 (loneNum_local.1 hx), (hB.got q hq).2⟩⟩

end

/-- **The claim of all tasks on the caller's thread**, from the trampoline's entry at `e` to its return or a stop, for the caller's `T` workers. -/
theorem ClaimRunSlots.lone [Host] {rt : Runtime} {S : Nat} {tbs : Nat → BitVec 64} {off : Nat} {job : Job} {cell : BitVec 64} {σ : RtState} {lines : Nat → BitVec 64 × Nat}
    {e : MachineData} {J : BitVec 64 → Prop} {K : Slots} {R W : Claim → BitVec 64 → Prop} {Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop} {N : Claim → Nat}
    {stop : MachineState → Prop} (hrun : ClaimRunSlots rt S 1 tbs True job cell J K R W Q N stop e.dmem) (hK : SlotUse 1 job.tasks J K R W Q e.dmem) (L : LoneLib rt (tbs 0))
    (h : LoneRoom rt S tbs off cell σ lines e) (hB : ClaimBytes (loneDisp rt S tbs off job cell σ lines e stop) J R W) (hhu : HoleUnmapped e.dmem)
    (hcell : cell = tbs 0 + addrOf workerIdDtpoffLabel) (hnw : NoWrap cell 8) (hpos : 0 < job.tasks)
    (hpre : ClaimPre S job cell (fun _ ↦ True) (fun _ ↦ False) (fun _ _ ↦ True) ⟨0, job.tasks, 0⟩ e) (h0 : WordAt e.dmem cell 8 0) {T : Nat} (hT : 0 < T)
    (ht : TlsScratch σ T tbs off lines e.dmem)
    (hoff : ∀ w < T, w ≠ 0 → ∀ q, InRange (scratchCell (tbs w) off) scratchCellBytes q → ¬ W ⟨0, job.tasks, 0⟩ q ∧ ¬ scratchRet e S q) :
    Eventually (step1 Host.exe) (fun st ↦ stop st ∨ LoneEnd (loneDisp rt S tbs off job cell σ lines e stop) T W
      (fun c bs M ↦ Q c bs M ∧ K.I 0 [c] M) ⟨0, job.tasks, 0⟩ e st) ⟨e, job.entry⟩ := by
  have hH : K.H 0 e.dmem = [] := (hK.init 0 (by decide)).1
  have hW : ∀ {q}, ((K.placed (loneNum rt S tbs off job cell σ lines e stop)).Wr W e) ⟨0, job.tasks, 0⟩ q → W ⟨0, job.tasks, 0⟩ q := fun {q} hq ↦ hq.resolve_right fun ⟨b, hb, _⟩ ↦ by
    have hb : b ∈ K.H 0 e.dmem := hb
    rw [hH] at hb
    cases hb
  refine (SlotJob.lone (c := ⟨0, job.tasks, 0⟩) (m0 := e) (Stp := stop) (ClaimRunSlots.slotJob (D := loneNum rt S tbs off job cell σ lines e stop) (U := True) (ids := True) h.numOk
    (LoneRoom.numBytes hB) hrun hK hhu fun _ ↦ ⟨trivial, fun w hw ↦ ?_⟩) rfl L h.numOk (fun _ hs ↦ hs) ⟨hpos, Nat.le_refl _, Nat.zero_lt_one⟩ hpre rfl (fun _ ↦ h0) rfl hT ht hoff).mono
    fun st hx ↦ hx.imp_right fun E ↦ ?_
  · obtain rfl : w = 0 := by have hw : w < 1 := hw; omega
    exact ⟨hcell, hnw⟩
  · obtain ⟨bs, σ', l', hQ, h1⟩ := E.run
    have hs : ∀ q, LoneW (loneNum rt S tbs off job cell σ lines e stop) ((K.placed (loneNum rt S tbs off job cell σ lines e stop)).Wr W e) ⟨0, job.tasks, 0⟩ e q →
        LoneW (loneDisp rt S tbs off job cell σ lines e stop) W ⟨0, job.tasks, 0⟩ e q := fun q hq ↦ hq.imp_left hW
    refine ⟨E.pc, E.rsp, E.regs, E.df, E.same.mono hs, bs, σ', l', ⟨hQ.1, (hQ.2.2 [] ⟨(hK.init 0 (by decide)).2, fun b hb ↦ ?_⟩).1⟩, h1⟩
    have hb : b ∈ K.H 0 e.dmem := hb
    rw [hH] at hb
    cases hb

#guard_axioms ClaimRunSlots.lone

end

end ProverAsm.Runtime
