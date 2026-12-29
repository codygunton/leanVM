module

public import ProverX64V3Clmul.Runtime.FailStop
public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail.Bumps
public import ProverX64V3Clmul.Execute.WalkMem.E2.PutStates

/-!
# `walk::<Mem>`'s inlined `Machine::read` (x86-64): the `ensure`

A handler's read first covers its cell (`Machine::ensure`): `used ≤ a` calls `Mem::grow(ma, a)`.

- `usedLeS aS`: the test `used ≤ a`, `a` the value `aS`.
- `On.ensure_step`: from the loop at `s`, a walk testing `used ≤ a` (`a` the value `aS`, which the
  walk's leaf copies to the register `r`), `Mem::grow`'s call and its return walk: at the read the
  loop at `s` with the `Mem` `s.mem.ensure a` (the runtime and the `Mem`'s headers perhaps changed),
  `a` below its `used` and in `r`, a step, the callee-saved registers `rs` and the frame above `R`
  kept. `On.ensure_stepG`: `Mem::grow`'s call walk may take the `Mem` from registers `rpm` (of
  `rs`) that hold it.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open ProverX64V3Clmul.Runtime (FailStop)
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem
open ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail (rsp_call rsp_R reg_ma reg_kept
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

/-- The test `used ≤ a` (the `Mem`'s `736`), `a` the value `aS`; `usedLe r` is `usedLeS (.reg r)`. -/
def usedLeS (aS : Sym) : SBool :=
  .or (.cmp .ult .W64 (.load 2 736 8) aS) (.cmp .eq .W64 (.load 2 736 8) aS)

variable [Host] {k : Nat} {c : Ctx} {s : LS} {L : Nat} {m : MachineData}

/-- **The ensure**, the cell `a` the value `aS`: the walk `w0` from `i0` tests `used ≤ a`
(`usedLeS aS`), leaves `a` in the callee-saved register `r` and goes to `Mem::grow`'s block `iG` or
the read `i1`; `wG` (from the registers `rpm` of `rs` the `Mem`'s pointer) calls
`Mem::grow(ma, r)`, `wR` returns to `i1`. Each keeps `r` (after `w0`) and the callee-saved
registers `rs`. -/
theorem On.ensure_stepG (hpl : Placed ExecuteMem.code k) (hg : MemGrowSpec c.rt c.S)
    (h : On c s L m) {aS : Sym} {a : Nat} (ha : a < 2 ^ 32)
    (haS : aS.eval (c.env m [] [] 0) = BitVec.ofNat 64 a) {r : Reg64} (hcr : calleeSaved r = true)
    {rs : List Reg64} (hcs : ∀ x ∈ rs, calleeSaved x = true)
    {rpm : List Reg64} (hrpm : ∀ x ∈ rpm, reg m x = c.ma) (hrpms : ∀ x ∈ rpm, x ∈ rs)
    {i0 iG jG i1 : Nat} {S0 Sl SG SR : SState}
    (w0 : run code jt [i1, iG] i0 S0 =
      some [⟨[(usedLeS aS, true)], Sl, .at iG⟩, ⟨[(usedLeS aS, false)], Sl, .at i1⟩])
    (hm0 : Match (c.env m [] [] 0) S0 m)
    (wG : run code jt [] iG (handlerS [] [] (rpm.map fun x ↦ (x, .ptr 2 0)) []) =
      some [⟨[], SG, .call memGrowLabel jG⟩])
    (wR : run code jt [i1] jG putS0 = some [⟨[], SR, .at i1⟩])
    (hq0 : Sl.mem = [] ∧ Sl.reg .rsp = some (.ptr 0 8) ∧ Sl.reg r = some aS ∧
      ∀ x ∈ rs, Sl.reg x = some (.reg x) ∨ ∃ v, Sl.reg x = some v ∧ S0.reg x = some v)
    (hqG : writesWithin SG [(0, 0, 8)] = true ∧ frameFree false [] [(0, 0, 8)] = true ∧
      SG.reg .rsp = some (.ptr 0 0) ∧ SG.reg .rdi = some (.ptr 2 0) ∧ SG.reg .rsi = some (.reg r) ∧
      ∀ x ∈ r :: rs, SG.reg x = some (.reg x) ∨ (x ∈ rpm ∧ SG.reg x = some (.ptr 2 0)))
    (hqR : SR.mem = [] ∧ SR.reg .rsp = some (.ptr 0 8) ∧ ∀ x ∈ r :: rs, SR.reg x = some (.reg x))
    {R : MachineState → Prop} {F : Prop} (hstop : ∀ st, FailStop F st → Eventually (step1 Host.exe) R st)
    (cont : ∀ st : MachineState, st.pc = Host.addrOf (k + i1) →
      ∀ (σ' : RtState) (hm' : MemHdrs) (tb' : Option Hints.GPowHdr),
      On c { s with σ := σ', mem := s.mem.ensure a, hm := hm', tb := tb' } L st.data →
      Step c s { s with σ := σ', mem := s.mem.ensure a, hm := hm', tb := tb' } [] m st.data →
      a < (s.mem.ensure a).used → reg st.data r = BitVec.ofNat 64 a →
      (∀ x ∈ rs, reg st.data x = reg m x) →
      (∀ p, InRange c.R walkFrame p → st.data.dmem.get? p = m.dmem.get? p) →
      Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + i0)⟩ := by
  have H := h.held
  have hwf : (c.env m [] [] 0).WFRo := h.env_wf (by simp) (by simp) (by simp)
  have hused : (c.env m [] [] 0).load 2 736 8 = BitVec.ofNat 64 s.mem.used :=
    mem_load (o := 736) H.mem.mem.used
  have hu64 : s.mem.used < 2 ^ 64 := by have := E1.wordAt_lt H.mem.mem.used; simpa using this
  have hle := E3.Set.grow_eval (t := aS) hused haS hu64 (by omega)
  obtain ⟨hmem0, hrsp0, hr0, hk0'⟩ := hq0
  -- The registers `rs` at the test's leaf: kept, or the value they had.
  have hk0 : ∀ {st1 : MachineState}, Match (c.env m [] [] 0) Sl st1.data →
      ∀ x ∈ rs, reg st1.data x = reg m x := fun hm1 x hx ↦ by
    rcases hk0' x hx with h | ⟨v, h, h0⟩
    · exact reg_kept hm1 h
    · exact (hm1.regs x _ h).trans (hm0.regs x _ h0).symm
  have hra : ∀ {st1 : MachineState}, Match (c.env m [] [] 0) Sl st1.data →
      reg st1.data r = BitVec.ofNat 64 a := fun hm1 ↦ (hm1.regs r _ hr0).trans haS
  refine walk_then hpl w0 hwf ⟨trivial, trivial, trivial⟩ rfl hm0
    ⟨fun st1 ⟨hm1, hc, hpc1⟩ ↦ ?_, fun st1 ⟨hm1, hc, hpc1⟩ ↦ ?_, trivial⟩
  · -- `used ≤ a`: `Mem::grow(a)`, then on to the read.
    have hge : s.mem.used ≤ a := by
      have := hle.symm.trans hc.1; simpa using this
    have hd1 : st1.data.dmem = m.dmem := hm1.dmem_eq_ro hwf hmem0
    have hon1 : On c s L st1.data := h.congr hd1 ((rsp_R hm1 hrsp0).trans h.rsp.symm) hm1.df
    have hk1 : ∀ x ∈ rs, reg st1.data x = reg m x := hk0 hm1
    have hr1 := hra hm1
    have hwfG : (c.env st1.data [] [] (Host.addrOf (k + jG)).toBitVec).WFRo :=
      hon1.env_wf (by simp) (by simp) (by simp)
    have hb2 : (c.env st1.data [] [] (Host.addrOf (k + jG)).toBitVec).regions[2]? =
        some (c.ma, memBytes) := rfl
    have hmG : Match (c.env st1.data [] [] (Host.addrOf (k + jG)).toBitVec)
        (handlerS [] [] (rpm.map fun x ↦ (x, .ptr 2 0)) []) st1.data :=
      hon1.handler_match (by simp) (by simp) (fun q hq ↦ by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
        show reg st1.data x = _
        rw [hk1 x (hrpms x hx), hrpm x hx]
        have := eval_ptr hb2 0
        simpa using this.symm) (by simp) (by simp)
    obtain ⟨hwG, hfG, hrspG, hrdiG, hrsiG, hkG⟩ := hqG
    refine walk_then hpl wG hwfG ⟨rfl, trivial⟩ hpc1 hmG ⟨fun st2 ⟨hm2, _, hpc2⟩ ↦ ?_, trivial⟩
    obtain ⟨honv, hstv, hfrv⟩ := hon1.retLeaf hwfG hm2 hwG hfG (m' := atR c st2.data) rfl rfl
      (atR_rsp _)
    have hkG' : ∀ x ∈ r :: rs, reg st2.data x = reg st1.data x := fun x hx ↦ by
      rcases hkG x hx with h | ⟨hx', h⟩
      · exact reg_kept hm2 h
      · exact (reg_ma hm2 h).trans ((hrpm x hx').symm.trans (hk1 x (hrpms x hx')).symm)
    have hk2 : ∀ x ∈ rs, reg st2.data x = reg m x := fun x hx ↦
      (hkG' x (List.mem_cons_of_mem _ hx)).trans (hk1 x hx)
    have hr2 : reg st2.data r = BitVec.ofNat 64 a := (hkG' r List.mem_cons_self).trans hr1
    have hrsi : reg st2.data .rsi = BitVec.ofNat 64 a := by
      show st2.data.regs.get64 .rsi = _
      rw [hm2.regs .rsi _ hrsiG]
      exact hr1
    refine honv.growCall hg hpc2 rfl (hm2.df.trans hon1.df) (rsp_call hm2 hrspG)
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
      ((reg_kept hm4 (hkR r List.mem_cons_self)).trans ((hcs3 r hcr).trans hr2))
      (fun x hx ↦ (reg_kept hm4 (hkR x (List.mem_cons_of_mem _ hx))).trans
        ((hcs3 x (hcs x hx)).trans (hk2 x hx)))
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
      (hra hm1) (hk0 hm1) fun p _ ↦ by rw [hd1]

/-- **The ensure** (`On.ensure_stepG`), `Mem::grow`'s call walk from `putS0`. -/
theorem On.ensure_step (hpl : Placed ExecuteMem.code k) (hg : MemGrowSpec c.rt c.S)
    (h : On c s L m) {aS : Sym} {a : Nat} (ha : a < 2 ^ 32)
    (haS : aS.eval (c.env m [] [] 0) = BitVec.ofNat 64 a) {r : Reg64} (hcr : calleeSaved r = true)
    {rs : List Reg64} (hcs : ∀ x ∈ rs, calleeSaved x = true)
    {i0 iG jG i1 : Nat} {S0 Sl SG SR : SState}
    (w0 : run code jt [i1, iG] i0 S0 =
      some [⟨[(usedLeS aS, true)], Sl, .at iG⟩, ⟨[(usedLeS aS, false)], Sl, .at i1⟩])
    (hm0 : Match (c.env m [] [] 0) S0 m)
    (wG : run code jt [] iG putS0 = some [⟨[], SG, .call memGrowLabel jG⟩])
    (wR : run code jt [i1] jG putS0 = some [⟨[], SR, .at i1⟩])
    (hq0 : Sl.mem = [] ∧ Sl.reg .rsp = some (.ptr 0 8) ∧ Sl.reg r = some aS ∧
      ∀ x ∈ rs, Sl.reg x = some (.reg x))
    (hqG : writesWithin SG [(0, 0, 8)] = true ∧ frameFree false [] [(0, 0, 8)] = true ∧
      SG.reg .rsp = some (.ptr 0 0) ∧ SG.reg .rdi = some (.ptr 2 0) ∧ SG.reg .rsi = some (.reg r) ∧
      ∀ x ∈ r :: rs, SG.reg x = some (.reg x))
    (hqR : SR.mem = [] ∧ SR.reg .rsp = some (.ptr 0 8) ∧ ∀ x ∈ r :: rs, SR.reg x = some (.reg x))
    {R : MachineState → Prop} {F : Prop} (hstop : ∀ st, FailStop F st → Eventually (step1 Host.exe) R st)
    (cont : ∀ st : MachineState, st.pc = Host.addrOf (k + i1) →
      ∀ (σ' : RtState) (hm' : MemHdrs) (tb' : Option Hints.GPowHdr),
      On c { s with σ := σ', mem := s.mem.ensure a, hm := hm', tb := tb' } L st.data →
      Step c s { s with σ := σ', mem := s.mem.ensure a, hm := hm', tb := tb' } [] m st.data →
      a < (s.mem.ensure a).used → reg st.data r = BitVec.ofNat 64 a →
      (∀ x ∈ rs, reg st.data x = reg m x) →
      (∀ p, InRange c.R walkFrame p → st.data.dmem.get? p = m.dmem.get? p) →
      Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + i0)⟩ :=
  h.ensure_stepG hpl hg ha haS hcr hcs (rpm := []) (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) w0 hm0 wG wR
    ⟨hq0.1, hq0.2.1, hq0.2.2.1, fun x hx ↦ .inl (hq0.2.2.2 x hx)⟩
    ⟨hqG.1, hqG.2.1, hqG.2.2.1, hqG.2.2.2.1, hqG.2.2.2.2.1, fun x hx ↦ .inl (hqG.2.2.2.2.2 x hx)⟩
    hqR hstop cont

end

end ProverX64V3Clmul.Execute.WalkMem
