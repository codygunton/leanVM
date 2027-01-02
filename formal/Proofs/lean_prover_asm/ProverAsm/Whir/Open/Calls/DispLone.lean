module

public import ProverAsm.Whir.Open.Calls.Disp
public import ProverAsm.Runtime.X64.JobSpecTo
import ProverAsm.Runtime.PoolCarry
import ProverAsm.Runtime.Fragment
import ProverAsm.Heavy

/-!
# A job that the body runs itself (x86-64)

Where the pool has one thread, or the job one task, the compiler's code calls the job's trampoline on all tasks, with `IN_TASK` at `1` as in a dispatch.

- `lone_to`: **the call**, from the trampoline's contract for one thread (`JobSpecTo`), with the same facts at its end as `disp_to`.
-/

namespace ProverAsm.Whir.Open

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir (proverStateBytes)
open ProverAsm.Whir.Rec.Kit
open ProverAsm.Runtime.X64.DispSite

set_option linter.unusedSectionVars false

public section

variable [Host] {rt : Runtime} {S Sd : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 m1 : MachineData} {lines' : Nat → BitVec 64 × Nat} {own ts : List (BitVec 64 × Nat)} {F n : Nat} {C : SiteC} {c : MachineState} {job : Job} {J Wr : BitVec 64 → Prop}
  {eff : Claim → DataMem → DataMem} {Inv : DataMem → Prop}

/-- **The job's trampoline called by the body**, from the state `c` at its entry, whose return address is pushed below the frame: all tasks as one claim of worker `0`. The job's bytes may
have the number of the worker, at `cell`. -/
theorem lone_to (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (h : CallKept rt S σ T pool wp tb cell sc F blocks ps m0 σ' lines' own m1) (hAr : Args σ T pool wp tb cell sc blocks ps m0 n)
    (Ro : SiteRo S σ T pool wp tb cell sc blocks ps m0 C.vt job.entry) (hro : RoAt S σ T pool wp tb cell sc blocks ps m0 ts) (L : Lead m0 (F + 8) tb m1 { c.data with regs := m1.regs })
    (hF48 : 48 ≤ F) (h16 : F % 16 = 8) (hS : Sd + drainFrame + 8 + F ≤ S) (hfw : ∀ x ∈ C.frW, x.1 + x.2 + 48 ≤ F)
    (hspec : JobSpecTo (fun _ ↦ False) rt Sd T sc.tbs sc.off job cell Inv J (fun _ _ ↦ True) eff Eq fun _ ↦ []) (hT : 0 < T) (h0 : 0 < job.tasks)
    (bytes : ∀ q, J q → (FrLow m0 F q ∧ ¬ FrW C (rspOf m0 - BitVec.ofNat 64 F) q) ∨ InRegions own q ∨ InRegions ts q ∨ InRange cell 8 q) (wr : ∀ q, Wr q → InRegions own q)
    (heff : ∀ d q, ¬ Wr q → (eff ⟨0, job.tasks, 0⟩ d).get? q = d.get? q) (hinv : Inv c.data.dmem) (hsp : rspOf c.data = rspOf m0 - BitVec.ofNat 64 (F + 8)) (hdf : c.data.df = false)
    (rdi : reg c.data .rdi = job.data) (rsi : (reg c.data .rsi).toNat = 0) (rdx : (reg c.data .rdx).toNat = job.tasks) (hpc : c.pc = job.entry) :
    Eventually (step1 Host.exe) (fun e ↦ e.pc = retOf c.data ∧ (∀ r, calleeSaved r = true → reg e.data r = reg c.data r) ∧
      DispatchedTo rt S σ T pool wp tb cell sc blocks ps m0 own F n C J (fun m d _ _ ↦ ∀ q, J q → d.get? q = (eff ⟨0, job.tasks, 0⟩ m.dmem).get? q) (fun _ _ ↦ False) Wr { c.data with regs := m1.regs } e.data) c := by
  have h1 := H.rsp
  have h2 := H.sub (n := F) (by omega)
  have h3 := H.sub (n := F + 8) (by omega)
  have hal := H.align
  have hS48 : 48 ≤ S := by omega
  have hdr : drainFrame = 128 := rfl
  obtain ⟨mE, -, hE⟩ := shifted H h hS48
  have D1 := lead_rt H h Ro L (by omega) hS48
  have hready : PoolReady σ' T pool wp cell { sc with lines := lines' } c.data.dmem := D1.2.2.1
  obtain ⟨-, rtL, src⟩ := lead_src H h L
  have hcell : ∀ q, InRange cell 8 q → PoolByte σ T pool wp cell sc m0 q := fun q hq ↦ .inl (.inr (.inr (.inr (.inl hq))))
  have hsub : (rspOf c.data - BitVec.ofNat 64 Sd).toNat = (rspOf m0).toNat - (F + 8) - Sd := by
    rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hsp, h3]; omega), hsp, h3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  -- The callee's stack.
  have hst : ∀ q, scratchRet c.data Sd q → (rspOf m0).toNat - (F + 8) - Sd ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat - F := fun q hq ↦ by
    unfold scratchRet at hq
    rw [inRange_iff (by rw [hsub]; omega), hsub] at hq
    omega
  have hmine : ∀ q, scratchRet c.data Sd q → FrLow m0 (F + 8 + Sd) q ∨ q = itAt tb := fun q hq ↦ by
    have := hst q hq
    unfold FrLow
    exact .inl (by omega)
  have hm : ∀ q, scratchRet c.data Sd q → (c.data.dmem.get? q).isSome := fun q hq ↦ L.kept q (h.stk_map H (H.stkR.mpr (by have := hst q hq; omega)))
  have hstk : StackOk c.data Sd := by
    refine ⟨by rw [hsp, h3]; omega, by rw [hsp, h3]; omega, fun i hi ↦ hm _ (inRange_lt' hi)⟩
  -- A byte of the job.
  have hb : ∀ q, J q → ¬ scratchRet c.data Sd q ∧ OffRt σ' T sc.tbs sc.off lines' q ∧ ¬ RtMem σ' T lines' c.data.dmem q := fun q hq ↦ by
    by_cases hc : InRange cell 8 q
    · have tw : ThreadWord sc.tbs 0 q := .inl (by rw [← hready.1.2.2.2.2.1]; exact hc)
      have r : ¬ RtMem σ' T lines' c.data.dmem q := fun hx ↦ src hx (hcell q hc)
      obtain ⟨-, -, -, -, -, k, -⟩ := hready.1.2.2.2.1 0 hT
      exact ⟨fun hx ↦ (lead_off H h Ro (by omega) hS48 (hmine q hx)).1 (hcell q hc), ⟨(k q tw).2.1, (hready.2.1 0 hT).2 q tw, fun i hi hx ↦ hx.elim ((k q tw).2.2 i hi) fun hx ↦ r (.inr (.inr ⟨i, hi, hx⟩))⟩, r⟩
    · have b := lead_byte (J := fun q ↦ J q ∧ ¬ InRange cell 8 q) H h L hF48 hS hfw hro (fun q hq ↦ (bytes q hq.1).imp_right (Or.imp_right fun h ↦ h.resolve_right hq.2)) hE q ⟨hq, hc⟩
      refine ⟨fun hx ↦ b.stack (by rw [h2]; have := hst q hx; omega), b.off, fun hx ↦ ?_⟩
      rcases hx with hx | hx | ⟨i, hi, hx⟩
      · exact b.off.1 hx
      · exact not_none_of_some b.mapped hx
      · exact b.off.2.2 i hi (.inr hx)
  have hpre : JobPre rt Sd T sc.tbs sc.off job cell Inv J (fun _ _ ↦ True) (fun _ ↦ []) ⟨0, job.tasks, 0⟩ σ' lines' c.data := by
    refine ⟨⟨rdi, rsi, rdx, hstk, by rw [hsp, h3]; omega, fun q hq hj ↦ (hb q hj).1 hq, hready.1.2.2.1, hinv, trivial, hdf⟩, ⟨fun _ hb ↦ (nomatch hb), fun _ hb ↦ (nomatch hb)⟩, D1.1,
      hready.1.2.2.2.1, fun q hq ↦ hq.elim (fun hq ↦ (hb q hq).2.1) fun hq ↦ ?_⟩
    have t := lead_off H h Ro (by omega) hS48 (hmine q hq)
    exact ⟨fun hx ↦ t.2.1 (.inl hx), t.2.2, fun i hi hx ↦ hx.elim (fun hx ↦ t.1 (.inr (.inr ⟨i, hi, hx⟩))) fun hx ↦ t.2.1 (.inr (.inr ⟨i, hi, hx⟩))⟩
  have hrun := hspec hready.2.1 ⟨0, job.tasks, 0⟩ ⟨h0, Nat.le_refl _, hT⟩ σ' lines' c.data hpre
  rw [← hpc] at hrun
  refine hrun.mono fun e hx ↦ ?_
  obtain ⟨e1, e2, σ2, l2, ⟨⟨d, rfl, hsame⟩, hsv, edf, -⟩, hstep, -⟩ := hx.resolve_right id
  -- A byte that neither the runtime nor the claim writes.
  have off : ∀ q, ¬ scratch c.data Sd q → ¬ RtMem σ' T lines' c.data.dmem q → ¬ Wr q → e.data.dmem.get? q = c.data.dmem.get? q := fun q a1 a2 a3 ↦
    (hsame q fun hx ↦ hx.elim a1 fun hx ↦ a2 hx.1).trans (heff _ q a3)
  have hsc : ∀ q, scratch c.data Sd q → scratchRet c.data Sd q := fun q hq ↦ by unfold scratch scratchRet InRange at *; omega
  have same : ∀ q, PoolByte σ T pool wp cell sc m0 q → e.data.dmem.get? q = c.data.dmem.get? q := fun q hq ↦
    off q (fun hx ↦ (lead_off H h Ro (by omega) hS48 (hmine q (hsc q hx))).1 hq) (fun hx ↦ src hx hq) fun hx ↦ by
      obtain ⟨b, hb, hy⟩ := wr q hx
      exact h.own_pool H hb hy hq
  have pr : ∀ q, DispatchReads pool wp T cell m1.dmem q ∨ WorkerMem σ' wp T sc.tbs m1.dmem q → PoolByte σ T pool wp cell sc m0 q := fun q hq ↦ (h.shared_back hq).imp_right .inl
  have arr : 2 ≤ T → ∀ q, InRange wp (workerBytes * T) q → e.data.dmem.get? q = c.data.dmem.get? q := fun hT q hq ↦ same q (pr q (.inl (.inl ⟨hT, .inr (.inl hq)⟩)))
  have hrsp : rspOf e.data = rspOf m0 - BitVec.ofNat 64 F := by
    rw [e2, hsp, BitVec.ofNat_add, ← BitVec.sub_sub]
    exact BitVec.sub_add_cancel _ _
  have D2 : DispatchRt rt σ' σ2 pool wp cell T { sc with lines := lines' } [] l2 { c.data with regs := m1.regs } e.data := by
    refine site_rt H h Ro L (by omega) hS48 hstep (fun hT ↦ ?_)
      (fun q hq ↦ same q (pr q (.inl (.inr (hq.elim (fun hq ↦ hq.imp_right (Or.imp_right .inl)) fun hq ↦ .inr (.inr (.inr hq)))))))
      (fun hT ↦ Woken.of_kept (arr hT)) (fun hi i h0 hi' ho ↦ ?_) fun hT q hq ↦ arr hT q (Nat.lt_of_lt_of_le hq (Nat.le_mul_of_pos_right _ (by omega)))
    · have W := (hready.1.2.1 hT).words.keep fun q hq ↦ same q (pr q (.inl (.inl ⟨hT, .inl hq⟩)))
      exact ⟨W.1, W.2.1, W.2.2.1, W.2.2.2.2.2, W.2.2.2.1, W.2.2.2.2.1⟩
    · refine (hi i h0 hi' (ho.of_agree fun j hj ↦ (arr (by omega) _ (entry_inRange hi' (by unfold workerOnce workerBytes; omega))).symm)).of_agree fun j hj ↦ same _ (pr _ (.inr (.inl ⟨i, hi', .inr (inRange_lt' hj)⟩)))
  refine ⟨e1, hsv.1, left_of (n := n) (Sd := Sd) H h hAr Ro L (by omega) (by omega) hF48 hS hfw wr D2 hrsp edf hsv.2 (fun q a1 a2 _ ↦ off q (fun hx ↦ a1 (.inl ?_)) (fun hx ↦ ?_) a2)
    ⟨c.data, e.data.dmem, σ2, l2, fun q hq ↦ hsame q fun hx ↦ ?_, fun _ _ ↦ rfl, fun _ _ h ↦ h, fun _ _ ↦ rfl⟩⟩
  · have e : (rspOf m1 - BitVec.ofNat 64 (Sd + drainFrame + 8)).toNat = (rspOf m0).toNat - F - (Sd + drainFrame + 8) := by
      rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), h.rsp, h2]; omega), h.rsp, h2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have := hst q (hsc q hx)
    unfold scratch
    rw [inRange_iff (by rw [e]; omega), e]
    omega
  · rcases rtL hx with hx | hx | ⟨i, hi, hx⟩
    · exact a1 (.inr (.inl hx))
    · exact a1 (.inr (.inr (.inl hx)))
    · exact a1 (.inr (.inr (.inr (.inr (.inl ⟨i, hi, .inr hx⟩)))))
  · exact hx.elim (fun hx ↦ (hb q hq).1 (hsc q hx)) fun hx ↦ (hb q hq).2.2 hx.1

#guard_axioms lone_to

end

end ProverAsm.Whir.Open
