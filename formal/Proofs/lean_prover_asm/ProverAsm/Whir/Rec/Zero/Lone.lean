module

public import ProverAsm.Whir.Open.Calls.DispChunks
public import ProverAsm.Whir.Rec.Commit.SumBase
public import ProverAsm.Runtime.SegQuiet
import ProverAsm.Layout.TableFill.Run
import ProverAsm.Runtime.RunData
import ProverAsm.Whir.Open.Free
import ProverAsm.Heavy

/-!
# A job's trampoline that the body calls itself, from the job's contract on the pool (x86-64)

`aloneAt_of_run`: one claim of all tasks is a claim of the pool's contract (`ChunkJob.ChunksRun`), so that contract gives the call by the body, also where the job calls the C library's memory functions.
`lone_data`: what that needs of the state at the call.
-/

namespace ProverAsm.Whir.Rec.Zero

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Commit
open ProverAsm.Whir.Open (FrLow itAt Lead AloneAt ChunkBody GotRun callGot_sym one_eq)
open ProverX64V3Clmul.Whir.Chunks (ChunkJob)
open ProverX64V3Clmul.Whir.FnDisp (tasks tasks_pos)

set_option linter.unusedSectionVars false

public section

section
variable [Host] {rt : Runtime} {S1 : Nat} {J : ChunkJob} {vt : BitVec 64} {entry : Int64} {m : MachineData}

/-- **The call by the body, from the pool's contract.** The worker's number of the claim is a word of the job's data: the contract holds for each. -/
theorem aloneAt_of_run (h : ∀ T cell, GotRun J rt S1 T vt cell entry fun _ ↦ False) (hM : MemSpecs rt rt.budget) (hw : 0 < J.w) (hn : 0 < J.n) (hd : rt.DataOk (fun q ↦ J.Bytes q ∨ scratchRet m S1 q ∨ CallGot q) m.dmem)
    (hg : GotSeen m S1) : AloneAt J S1 entry m := by
  intro h1 h2 h3 hst hru hoff hi
  have ht := tasks_pos (J := J) hw hn
  have hx := h (J.e.toNat + 1) J.data ⟨0, tasks J, J.e.toNat⟩ ⟨ht, Nat.le_refl _, Nat.lt_succ_self _⟩ m ⟨h1, h2, h3, hst, hru.1, hoff, hi.data, hi, trivial, hru.2⟩ hg
  refine (ProverAsm.Layout.TableFill.quiet_run hM hx fun p b hp ↦ ⟨(hd p b hp).1, fun hq ↦ (hd p b hp).2 ?_⟩).mono fun st hs ↦ ?_
  · rcases hq with ((hq | hq) | hq | hq) | hq | hq
    · exact .inl (.inl hq)
    · exact .inr (.inr hq)
    · exact .inl (.inr hq.out)
    · exact .inr (.inl hq)
    · exact .inl (.inr hq.out)
    · exact .inr (.inl hq)
  · exact hs.resolve_right id
end

section
variable [Host] {rt : Runtime} {S Sd : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 m1 c : MachineData} {lines' : Nat → BitVec 64 × Nat} {own ts : List (BitVec 64 × Nat)} {F : Nat} {C : ProverAsm.Runtime.X64.DispSite.SiteC} {J : ChunkJob}

/-- **The state at the call**: the C library's fixed bytes are in place and off the job's bytes, and the GOT slots hold their functions. -/
theorem lone_data (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (h : CallKept rt S σ T pool wp tb cell sc F blocks ps m0 σ' lines' own m1) (hro : RoAt S σ T pool wp tb cell sc blocks ps m0 ts)
    (htk : GotApart (itAt tb) 1) (L : Lead m0 (F + 8) tb m1 { c with regs := m1.regs }) (hS48 : 48 ≤ F) (hS : Sd + 8 + F ≤ S) (B : ChunkBody C m0 F own ts J c) (hsp : rspOf c = rspOf m0 - BitVec.ofNat 64 (F + 8)) :
    rt.DataOk (fun q ↦ J.Bytes q ∨ scratchRet c Sd q ∨ CallGot q) c.dmem ∧ GotSeen c Sd := by
  have h1 := H.rsp
  have h3 := H.sub (n := F + 8) (by omega)
  have hS' : 48 ≤ S := by omega
  obtain ⟨freed, hfr, hD, hK⟩ := h.run
  have hinv : rt.Inv σ' m1.dmem := hD.1.1
  have hsub : (rspOf c - BitVec.ofNat 64 Sd).toNat = (rspOf m0).toNat - (F + 8) - Sd := by
    rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hsp, h3]; omega), hsp, h3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hst0 : ∀ q, scratchRet c Sd q → scratchRet m0 S q := fun q hq ↦ H.stkR.mpr (by
    unfold scratchRet at hq
    rw [inRange_iff (by rw [hsub]; omega), hsub] at hq
    omega)
  have stk : ∀ q, FrLow m0 (F + 8) q → scratchRet m0 S q := fun q hq ↦ H.stkR.mpr (by unfold FrLow at hq; omega)
  have rto : ∀ q, σ'.own q → ¬ scratchRet m0 S q ∧ q ≠ itAt tb := fun q hq ↦ by
    refine ⟨fun hx ↦ h.still_rt (H.still hx) (.inl hq), fun hx ↦ ?_⟩
    subst hx
    exact (h.back (.inl hq)).elim H.task_rt fun ⟨b, hb, hq⟩ ↦ H.task_blocks ⟨b, List.mem_cons_of_mem _ hb, hq⟩
  have same : ∀ q, ¬ FrLow m0 (F + 8) q → q ≠ itAt tb → c.dmem.get? q = m1.dmem.get? q := fun q h1 h2 ↦ L.same q fun hx ↦ hx.elim h1 h2
  have hinv' : rt.Inv σ' c.dmem := rt.inv_frame σ' _ _ hinv fun p hp ↦ same p (fun hx ↦ (rto p hp).1 (stk p hx)) (rto p hp).2
  have hG : GotSlots σ' m1.dmem := hD.1.2.2
  have gs : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ scratchRet m0 S (gotAddr l + BitVec.ofNat 64 i) ∧ gotAddr l + BitVec.ofNat 64 i ≠ itAt tb := fun l hl i hi ↦
    ⟨H.rt.2.2.2.2.2 l hl i hi, fun he ↦ htk l hl i hi (he ▸ inRange_self (by decide))⟩
  refine ⟨fun p b hp ↦ ⟨(hp σ' c.dmem hinv').2, fun hw ↦ ?_⟩, fun l hl ↦ ⟨(hG.1 l hl).1.of_agree fun i hi ↦ same _ (fun hx ↦ (gs l hl i hi).1 (stk _ hx)) (gs l hl i hi).2, (hG.1 l hl).2.1⟩,
    fun q hq l hl i hi hx ↦ (gs l hl i hi).1 (one_eq hx ▸ hst0 q hq)⟩
  have ho := (hp σ' c.dmem hinv').1
  rcases hw with hw | hw | ⟨l, hl, hx⟩
  · rcases B.bytes p hw with ⟨hx, -⟩ | ⟨b, hb, hx⟩ | hx
    · exact (rto p ho).1 (H.stkR.mpr (by unfold FrLow at hx; omega))
    · exact h.own_rt hb hx (.inl ho)
    · exact (hro.now H h hx).2.2.1 ho
  · exact (rto p ho).1 (hst0 p hw)
  · obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hx
    exact (hG.1 l (callGot_sym hl)).2.2 i hi ho

end

#guard_axioms aloneAt_of_run
#guard_axioms lone_data

end

end ProverAsm.Whir.Rec.Zero
