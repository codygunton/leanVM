module

import ProverX64V3Clmul.Runtime.DfRun
import ProverX64V3Clmul.Runtime.BodyStep
public import ProverX64V3Clmul.Shim.ProveExec.Ret

/-!
# The second error exit of `cpu::prove_execution`, after the layout's drop (`113` to the return)

A layout too large for the field returns `Err(WitnessOutOfRange)`: the code writes the error, drops the `Layout`
(`112`), and at `113` goes to the frees that `Err(UnconstrainedReads)` also takes. `range_ret` is the run from `113`:
the lanes' buffer, the memory's pages, their `Vec`, the unconstrained reads' `Vec` and the trace are freed, and the
result is as at `113`.

**Open.** The step before, `drop_glue::<Layout>` at `112`: no contract of it is here. It must leave `AtRange`, and a
runtime with no block that the entry did not have: the drop frees every block of the layout.
-/

namespace ProverX64V3Clmul.Shim.ProveExec

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Calib
open ProverX64V3Clmul.KeccakGkr ProverAsm.Statement.Commit
open ProverX64V3Clmul.Shim.Drop
open ProverX64V3Clmul.Shim.Drop.Trace (sl sl_in sl_len Runs Same cz cz_eval RowsOk code1)

@[expose] public section

/-- **After the layout's drop** (`113`), reached from the entry `m`: RSP the frame's, the pushed registers and the two
words in the frame, the lanes' `Vec` in RBX, the number of unconstrained reads in R15. -/
structure AtRange [Host] (k : Nat) (a : RunMem) (m : MachineData) (st : MachineState) : Prop where
  rsp : rspOf st.data = rspOf m - BitVec.ofNat 64 hF.P
  df : st.data.df = false
  words : ∀ x ∈ hF.saved,
    KeccakF.WordAt st.data.dmem (stackBelow m (hF.P + 8) + BitVec.ofNat 64 x.2) (m.regs.get64 x.1)
  slotE : ∀ j < 8, st.data.dmem.get? (stackBelow m (hF.P + 8) + BitVec.ofNat 64 (200 + j)) =
    some (Sym.byteOf (reg m .rdx) j)
  slotU : ∀ j < 8, st.data.dmem.get? (stackBelow m (hF.P + 8) + BitVec.ofNat 64 (152 + j)) =
    some (Sym.byteOf (off (reg m .rdx) 32) j)
  rbx : st.data.regs.get64 .rbx = reg m .rcx
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 a.urLen
  pc : st.pc = Host.addrOf (k + 113)

end

public section
variable [Host] {rt : Runtime} {S : Nat} {σ σ1 : RtState} {a : RunMem} {B : BitVec 64 → Nat} {m : MachineData}

/-- **From `113` to the return**, if the run from the entry wrote only the call's stack and the result's first 32 bytes
(`hf`, `hW`) and the live blocks are the entry's: what every error exit leaves (`ErrPost`), the result's 32 bytes as at
`113`. -/
theorem range_ret {k k2 Sf : Nat} (hp : Placed (pe.take 118) k) (hp2 : Placed code1.code k2) (hS : Sf + 48 ≤ S)
    (hfree : FreeSpec rt Sf) (h : HeadPre rt S σ a B m) {st : MachineState} (hA : AtRange k a m st)
    {W : BitVec 64 → Prop} (hf : Frame rt σ σ1 W (fun _ ↦ False) m st.data)
    (hW : ∀ p, W p → scratch m (S + hF.P + 8) p ∨ InRange (reg m .rdi) 32 p) (hl : KeepsLive σ σ1)
    (ho : ∀ b ∈ σ1.live, b ∈ σ.live) (hh : HoleKept m st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧
      ∃ σ', ErrPost rt (S + hF.P + 8) σ σ' (a.all B m.dmem (reg m .rdx)) m st'.data ∧
        ∀ q, InRange (reg m .rdi) 32 q → st'.data.dmem.get? q = st.data.dmem.get? q) st := by
  have hlen := pe_len
  have hk : Left σ (a.given B m.dmem (reg m .rdx)) [] m st.data.dmem :=
    ⟨List.nil_prefix, fun q hq hs ↦ hf.1 q (fun hx ↦ hq (hx.imp_right False.elim)) hs⟩
  have hwf : (FE hF m st.data [(reg m .rcx, 24)] 0).WF :=
    wf1 ⟨h.run.frm_mapped (st := st) hk, h.run.frm_noWrap⟩
      (h.run.area_obj (st := st) hk (o := (reg m .rcx, 24)) (by simp) within_self (Nat.succ_pos _))
  have hm0 : Match (FE hF m st.data [(reg m .rcx, 24)] 0) mS st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hA.rsp.trans frm8.symm, hA.rbx.trans (BitVec.add_zero _).symm, trivial⟩
      trivial trivial trivial
  have hcl : a.lanesCap < 2 ^ 64 := by rw [← h.at_.lanesCap]; exact LibcWitness.wordOf_lt _ _
  have hl0 : (FE hF m st.data [(reg m .rcx, 24)] 0).load 1 0 8 = BitVec.ofNat 64 a.lanesCap := by
    rw [load_rest (r := 0) rfl, ← h.at_.lanesCap, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact congrArg _ (wordOf_eq_of fun i hi ↦ h.same hf hW (.inr (.inl (inRange_lt (by omega)))))
  have hlE : (FE hF m st.data [(reg m .rcx, 24)] 0).load 0 200 8 = reg m .rdx :=
    load_frame (LibcWitness.wordAt_of_byteOf fun j hj ↦ by rw [add_add_ofNat]; exact (hA.slotE j hj).trans (by simp)).2
  obtain ⟨S1, x1, hx1, rfl, hmem1, hs1, hc1, h141⟩ := xAfter
  refine hm0.df_then (exec_at (R := fun st1 ↦ Match (FE hF m st.data [(reg m .rcx, 24)] 0) S1 st1.data ∧
      PcOk (FE hF m st.data [(reg m .rcx, 24)] 0) (.cond (.not (cz 0)) ".LCpuProveExecution_2")
        (Host.addrOf (k + 113 + (sl pe 113 4).length)) st1)
    (head_in hp (by omega) (by decide)) hx1 hwf (fun _ h ↦ by cases h) hA.pc hm0 fun st h1 h2 ↦ .done _ ⟨h1, h2⟩)
    fun st1 ⟨hm1, hpc1⟩ hdf1 ↦ ?_
  have hd1 : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf hmem1
  have hsp1 : rspOf st1.data = rspOf m - BitVec.ofNat 64 hF.P :=
    (reg_kept hm0 hm1 (hs1 .rsp (by simp)).1 (hs1 .rsp (by simp)).2).trans hA.rsp
  have h151 : st1.data.regs.get64 .r15 = BitVec.ofNat 64 a.urLen :=
    (reg_kept hm0 hm1 (hs1 .r15 (by simp)).1 (hs1 .r15 (by simp)).2).trans hA.r15
  have h14 : st1.data.regs.get64 .r14 = reg m .rdx := (hm1.regs _ _ h141).trans hlE
  have hcx : st1.data.regs.get64 .rcx = reg m .rcx := (hm1.regs _ _ hc1).trans (BitVec.add_zero _)
  simp only [PcOk] at hpc1
  rw [show (SBool.not (cz 0)).eval (FE hF m st.data [(reg m .rcx, 24)] 0) = !(cz 0).eval _ from rfl,
    cz_eval hl0 hcl, sl_len (by omega), Nat.add_assoc] at hpc1
  -- from a state with `st`'s memory at the frees
  have go : ∀ st2 : MachineState, st2.data.dmem = st.data.dmem → rspOf st2.data = rspOf m - BitVec.ofNat 64 hF.P →
      st2.data.df = false → st2.data.regs.get64 .r14 = reg m .rdx →
      st2.data.regs.get64 .r15 = BitVec.ofNat 64 a.urLen →
      ((a.lanesCap ≠ 0 ∧ st2.data.regs.get64 .rcx = reg m .rcx ∧ st2.pc = Host.addrOf (k + 25)) ∨
        (a.lanesCap = 0 ∧ st2.pc = Host.addrOf (k + 28))) →
      Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧
        ∃ σ', ErrPost rt (S + hF.P + 8) σ σ' (a.all B m.dmem (reg m .rdx)) m st'.data ∧
          ∀ q, InRange (reg m .rdi) 32 q → st'.data.dmem.get? q = st.data.dmem.get? q) st2 := by
    intro st2 hd hsp hdf h14 h15 hpc
    rw [← hd]
    exact tail_ret (by have h := hp.take 69; rwa [List.take_take, show min 69 118 = 69 from rfl] at h) hp2 hS hfree h
      { rsp := hsp, df := hdf, words := by rw [hd]; exact hA.words, slotE := by rw [hd]; exact hA.slotE
        slotU := by rw [hd]; exact hA.slotU, r14 := h14, r15 := h15, pc := hpc }
      (hf.congr hd) hW hl ho fun q hq hn ↦ by rw [hd]; exact hh q hq hn
  by_cases h0 : a.lanesCap = 0
  swap
  · simp only [h0, decide_false, Bool.not_false, ↓reduceIte] at hpc1
    exact go st1 hd1 hsp1 (hdf1.trans hA.df) h14 h151 (.inl ⟨h0, hcx, hpc1.trans (head_label hp (by decide) pe_labels.2.1)⟩)
  simp only [h0, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc1
  -- no lanes' buffer: the jump past its `free`
  have hk1 : Left σ (a.given B m.dmem (reg m .rdx)) [] m st1.data.dmem := by rw [hd1]; exact hk
  have hwf1 : (FE hF m st1.data [] 0).WF := wf0 ⟨h.run.frm_mapped (st := st1) hk1, h.run.frm_noWrap⟩
  have hm1' : Match (FE hF m st1.data [] 0) nS st1.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hsp1.trans frm8.symm, trivial⟩ trivial trivial trivial
  obtain ⟨S2, x2, hx2, rfl, hmem2, hs2⟩ := xSkip
  refine hm1'.df_then (exec_at (R := fun st2 ↦ Match (FE hF m st1.data [] 0) S2 st2.data ∧
      PcOk (FE hF m st1.data [] 0) (.jump ".LCpuProveExecution_3") (Host.addrOf (k + 117 + (sl pe 117 1).length)) st2)
    (head_in hp (by omega) (by decide)) hx2 hwf1 (fun _ h ↦ by cases h) hpc1 hm1' fun st h1 h2 ↦ .done _ ⟨h1, h2⟩)
    fun st2 ⟨hm2, hpc2⟩ hdf2 ↦ ?_
  have kp : ∀ r ∈ [Reg64.rsp, .r15, .rcx, .r14], st2.data.regs.get64 r = st1.data.regs.get64 r := fun r hr ↦
    reg_kept hm1' hm2 (hs2 r hr).1 (hs2 r hr).2
  exact go st2 ((hm2.dmem_eq hwf1 hmem2).trans hd1) ((kp .rsp (by simp)).trans hsp1)
    ((hdf2.trans hdf1).trans hA.df) ((kp .r14 (by simp)).trans h14) ((kp .r15 (by simp)).trans h151)
    (.inr ⟨h0, hpc2.trans (head_label hp (by decide) pe_labels.2.2.1)⟩)

end

#guard_axioms range_ret

end ProverX64V3Clmul.Shim.ProveExec
