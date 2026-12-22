module

public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail.Bumps
public import ProverX64V3Clmul.Execute.WalkMem.E2.PutStates

/-!
# `walk::<Mem>`'s inlined `Machine::read` (x86-64): the `ensure`

A handler's read first covers its cell (`Machine::ensure`): `used ≤ a` calls `Mem::grow(ma, a)`.

- `On.ensure_step`: from the loop at `s`, the cell `a` in a register `r`, a walk testing `used ≤ a`,
  `Mem::grow`'s call and its return walk: at the read the loop at `s` with the `Mem`
  `s.mem.ensure a` (the runtime and the `Mem`'s headers perhaps changed), `a` below its `used`, a
  step, the callee-saved registers `rs` and the frame above `R` kept.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem
open ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail (usedLe usedLe_eval rsp_call rsp_R reg_ma reg_kept
  atR atR_rsp grow_used)
open ProverX64V3Clmul.Execute.WalkMem.E2 (putS0)
open ProverX64V3Clmul.Execute.WalkMem.E3 (mem_load)
open ProverAsm.Model.Execute (Mem)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- `ensure` of a covered cell keeps the `Mem`. -/
theorem ensure_of_lt' {x : Mem GPow} {a : Nat} (h : a < x.used) : x.ensure a = x := by
  unfold Mem.ensure; exact ite_eq_right_of_eq_false _ _ (by simp; omega)

/-- `ensure` of a cell past `used` grows the `Mem`. -/
theorem ensure_of_ge {x : Mem GPow} {a : Nat} (h : x.used ≤ a) : x.ensure a = x.grow a := by
  unfold Mem.ensure; exact ite_eq_left_of_eq_true _ _ (by simp [h])

variable [Host] {k : Nat} {c : Ctx} {s : LS} {L : Nat} {m : MachineData}

/-- **The ensure**, the cell `a` in register `r`: the walk `w0` from `i0` tests `used ≤ a`
(`usedLe r`) and goes to `Mem::grow`'s block `iG` or the read `i1`; `wG` calls `Mem::grow(ma, r)`,
`wR` returns to `i1`. Each keeps the callee-saved registers `rs` (`r` among them). -/
theorem On.ensure_step (hpl : Placed ExecuteMem.code k) (hg : MemGrowSpec c.rt c.S)
    (hbaby : BabyBlocksPos) (h : On c s L m) {r : Reg64} {a : Nat} (ha : a < 2 ^ 32)
    (hr : reg m r = BitVec.ofNat 64 a) {rs : List Reg64} (hrs : r ∈ rs)
    (hcs : ∀ x ∈ rs, calleeSaved x = true)
    {i0 iG jG i1 : Nat} {S0 Sl SG SR : SState}
    (w0 : run code jt [i1, iG] i0 S0 =
      some [⟨[(usedLe r, true)], Sl, .at iG⟩, ⟨[(usedLe r, false)], Sl, .at i1⟩])
    (hm0 : Match (c.env m [] [] 0) S0 m)
    (wG : run code jt [] iG putS0 = some [⟨[], SG, .call memGrowLabel jG⟩])
    (wR : run code jt [i1] jG putS0 = some [⟨[], SR, .at i1⟩])
    (hq0 : Sl.mem = [] ∧ Sl.reg .rsp = some (.ptr 0 8) ∧ ∀ x ∈ rs, Sl.reg x = some (.reg x))
    (hqG : writesWithin SG [(0, 0, 8)] = true ∧ frameFree false [] [(0, 0, 8)] = true ∧
      SG.reg .rsp = some (.ptr 0 0) ∧ SG.reg .rdi = some (.ptr 2 0) ∧ SG.reg .rsi = some (.reg r) ∧
      ∀ x ∈ rs, SG.reg x = some (.reg x))
    (hqR : SR.mem = [] ∧ SR.reg .rsp = some (.ptr 0 8) ∧ ∀ x ∈ rs, SR.reg x = some (.reg x))
    {R : MachineState → Prop} (hstop : ∀ st, AtStop st → Eventually (step1 Host.exe) R st)
    (cont : ∀ st : MachineState, st.pc = Host.addrOf (k + i1) →
      ∀ (σ' : RtState) (hm' : MemHdrs) (tb' : Option Hints.GPowHdr),
      On c { s with σ := σ', mem := s.mem.ensure a, hm := hm', tb := tb' } L st.data →
      Step c s { s with σ := σ', mem := s.mem.ensure a, hm := hm', tb := tb' } [] m st.data →
      a < (s.mem.ensure a).used → (∀ x ∈ rs, reg st.data x = reg m x) →
      (∀ p, InRange c.R walkFrame p → st.data.dmem.get? p = m.dmem.get? p) →
      Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + i0)⟩ := by
  have H := h.held
  have hwf : (c.env m [] [] 0).WFRo := h.env_wf (by simp) (by simp) (by simp)
  have hused : (c.env m [] [] 0).load 2 736 8 = BitVec.ofNat 64 s.mem.used :=
    mem_load (o := 736) H.mem.mem.used
  have hu64 : s.mem.used < 2 ^ 64 := by have := E1.wordAt_lt H.mem.mem.used; simpa using this
  have hle := usedLe_eval (r := r) hused hr hu64 (by omega)
  obtain ⟨hmem0, hrsp0, hk0⟩ := hq0
  refine walk_then hpl w0 hwf ⟨trivial, trivial, trivial⟩ rfl hm0
    ⟨fun st1 ⟨hm1, hc, hpc1⟩ ↦ ?_, fun st1 ⟨hm1, hc, hpc1⟩ ↦ ?_, trivial⟩
  · -- `used ≤ a`: `Mem::grow(a)`, then on to the read.
    have hge : s.mem.used ≤ a := by
      have := hle.symm.trans hc.1; simpa using this
    have hd1 : st1.data.dmem = m.dmem := hm1.dmem_eq_ro hwf hmem0
    have hon1 : On c s L st1.data := h.congr hd1 ((rsp_R hm1 hrsp0).trans h.rsp.symm) hm1.df
    have hk1 : ∀ x ∈ rs, reg st1.data x = reg m x := fun x hx ↦ reg_kept hm1 (hk0 x hx)
    have hwfG : (c.env st1.data [] [] (Host.addrOf (k + jG)).toBitVec).WFRo :=
      hon1.env_wf (by simp) (by simp) (by simp)
    have hmG : Match (c.env st1.data [] [] (Host.addrOf (k + jG)).toBitVec) putS0 st1.data :=
      hon1.handler_match (by simp) (by simp) (by simp) (by simp) (by simp)
    obtain ⟨hwG, hfG, hrspG, hrdiG, hrsiG, hkG⟩ := hqG
    refine walk_then hpl wG hwfG ⟨rfl, trivial⟩ hpc1 hmG ⟨fun st2 ⟨hm2, _, hpc2⟩ ↦ ?_, trivial⟩
    obtain ⟨honv, hstv, hfrv⟩ := hon1.retLeaf hwfG hm2 hwG hfG (m' := atR c st2.data) rfl rfl
      (atR_rsp _)
    have hk2 : ∀ x ∈ rs, reg st2.data x = reg m x := fun x hx ↦
      (reg_kept hm2 (hkG x hx)).trans (hk1 x hx)
    have hrsi : reg st2.data .rsi = BitVec.ofNat 64 a := by
      show st2.data.regs.get64 .rsi = _
      rw [hm2.regs .rsi _ hrsiG]
      exact (hk1 r hrs).trans hr
    refine honv.growCall hg hbaby hpc2 rfl (hm2.df.trans hon1.df) (rsp_call hm2 hrspG)
      (reg_ma hm2 hrdiG) hrsi ha hge hstop
      fun st3 hpc3 σ' hm' tb' hon3 hst3 hcs3 hfr3 ↦ ?_
    have hwf3 : (c.env st3.data [] [] 0).WFRo := hon3.env_wf (by simp) (by simp) (by simp)
    have hm3 : Match (c.env st3.data [] [] 0) putS0 st3.data :=
      hon3.handler_match (by simp) (by simp) (by simp) (by simp) (by simp)
    obtain ⟨hmemR, hrspR, hkR⟩ := hqR
    refine walk_then hpl wR hwf3 ⟨trivial, trivial⟩ hpc3 hm3 ⟨fun st4 ⟨hm4, _, hpc4⟩ ↦ ?_, trivial⟩
    have hd4 : st4.data.dmem = st3.data.dmem := hm4.dmem_eq_ro hwf3 hmemR
    have hon4 := hon3.congr hd4 ((rsp_R hm4 hrspR).trans hon3.rsp.symm) hm4.df
    have hst4 : Step c s { s with σ := σ', mem := s.mem.grow a, hm := hm', tb := tb' } [] m st4.data :=
      Step.trans h hon1 (Step.of_fixed h (fun p hp ↦ by rw [hd1]; exact hp) (W := fun _ ↦ False)
        (fun p _ ↦ by rw [hd1]) (fun _ hp ↦ hp.elim))
        (Step.trans hon1 honv hstv (Step.trans honv hon3 hst3 (Step.of_fixed hon3
          (fun p hp ↦ by rw [hd4]; exact hp) (W := fun _ ↦ False) (fun p _ ↦ by rw [hd4])
          (fun _ hp ↦ hp.elim))))
    rw [← ensure_of_ge hge] at hon4 hst4
    refine cont st4 hpc4 σ' hm' tb' hon4 hst4 (by rw [ensure_of_ge hge, grow_used]; omega)
      (fun x hx ↦ (reg_kept hm4 (hkR x hx)).trans ((hcs3 x (hcs x hx)).trans (hk2 x hx)))
      fun p hp ↦ ?_
    rw [hd4, hfr3 p hp]
    exact (hfrv p hp).trans (by rw [hd1])
  · -- `a < used`: on to the read.
    have hlt : a < s.mem.used := by
      have := hle.symm.trans hc.1; simpa using this
    have hd1 : st1.data.dmem = m.dmem := hm1.dmem_eq_ro hwf hmem0
    have hon1 : On c s L st1.data := h.congr hd1 ((rsp_R hm1 hrsp0).trans h.rsp.symm) hm1.df
    have hx : { s with σ := s.σ, mem := s.mem.ensure a, hm := s.hm, tb := s.tb } = s := by
      rw [ensure_of_lt' hlt]
    refine cont st1 hpc1 s.σ s.hm s.tb (by rw [hx]; exact hon1) (by
      rw [hx]
      exact Step.of_fixed h (fun p hp ↦ by rw [hd1]; exact hp) (W := fun _ ↦ False)
        (fun p _ ↦ by rw [hd1]) (fun _ hp ↦ hp.elim)) (by rw [ensure_of_lt' hlt]; exact hlt)
      (fun x hx ↦ reg_kept hm1 (hk0 x hx)) fun p _ ↦ by rw [hd1]

end

end ProverX64V3Clmul.Execute.WalkMem
