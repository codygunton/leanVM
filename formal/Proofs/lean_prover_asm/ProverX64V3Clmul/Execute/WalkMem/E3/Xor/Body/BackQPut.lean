module

public import ProverX64V3Clmul.Execute.WalkMem.Fails
public import ProverX64V3Clmul.Execute.WalkMem.E3.Xor.Body.BackQPutWalks
public import ProverX64V3Clmul.Execute.WalkMem.E3.Xor.Body.BackTests
public import ProverX64V3Clmul.Execute.WalkMem.E3.Xor.Body.Put
public import ProverX64V3Clmul.Execute.WalkMem.E2.PutProof
import ProverAsm.Heavy

/-!
# `walk::<Mem>`'s `Xor`/`Mul` handler (x86-64): the quotient's put

`qPutOk`: from `AtQPut` (6292), R12 spilled (`qSp`), the handler's copy of the put (`qPut`,
`E2.put_cell`) of the quotient at the unknown operand `t`; its error is the op's (`runArith_mul_solve`
with the put failing); from its continuations (6331, or 6901 and R12's reload) `aa`'s cover test
and `Mem::grow` (`On.ensure_step`) to the first read past its test (5403), the `Mem` `put` gives,
`aa` covered (`solved_qput`: `finish` from it is `runArith`'s).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E3.Xor

open ProverX64V3Clmul.Runtime (AllocAbort FailStop)
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail (rsp_R reg_ma reg_kept)
open ProverAsm.Model.Execute (Op maxCells Mem)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-! ## The model -/

/-- `finish` reads `aa` first: covering `aa` before changes nothing. -/
theorem finish_ensure (isXor : Bool) (x : Mem GPow) (r : ProverAsm.Model.Execute.Run)
    (aa ab ac : Nat) : finish isXor (x.ensure aa) r aa ab ac = finish isXor x r aa ab ac := by
  unfold finish
  rw [read_ensure]

/-- **The model past the quotient's put**: `runArith` is `finish` from the `Mem` the put gives,
`aa` covered. -/
theorem solved_qput {s0 : LS} {a b cc : Nat} (ha : s0.r.fp + a < maxCells)
    (hb : s0.r.fp + b < maxCells) (hc : s0.r.fp + cc < maxCells)
    (hcnt : s0.mem.CountsLe) (hrf : ReadsFit s0.mem s0.r.steps 0) (hwc : s0.mem.isWritten (s0.r.fp + cc) = true)
    (hne : s0.mem.isWritten (s0.r.fp + a) ≠ s0.mem.isWritten (s0.r.fp + b))
    (hnz : s0.mem.word (knownOf s0.mem (s0.r.fp + a) (s0.r.fp + b)) ≠ 0) {x' : Mem GPow}
    (hput : s0.mem.put (unknownOf s0.mem (s0.r.fp + a) (s0.r.fp + b))
      (quotOf s0.mem (s0.r.fp + a) (s0.r.fp + b) (s0.r.fp + cc)) = .ok x') :
    Solved s0 false a b cc (x'.ensure (s0.r.fp + a)) := by
  have hsc := (ProverAsm.Model.Execute.Mem.sameCounts_put hput).trans
    (ProverAsm.Model.Execute.Mem.sameCounts_ensure x' (s0.r.fp + a))
  refine ⟨?_, hsc.countsLe hcnt, hsc.2, hrf.of_eq ((ProverAsm.Model.Execute.Mem.reads_ensure _).trans (ProverAsm.Model.Execute.Mem.reads_put hput))⟩
  rw [runArith_mul_solve _ _ _ _ _ ha hb hc hwc hne hnz, finish_ensure]
  unfold unknownOf quotOf knownOf at hput
  simp only [bind, Except.bind, hput]

/-- **The quotient's put failing**: `runArith` fails with it. -/
theorem runArith_qput_err {s0 : LS} {a b cc : Nat} (ha : s0.r.fp + a < maxCells)
    (hb : s0.r.fp + b < maxCells) (hc : s0.r.fp + cc < maxCells)
    (hwc : s0.mem.isWritten (s0.r.fp + cc) = true)
    (hne : s0.mem.isWritten (s0.r.fp + a) ≠ s0.mem.isWritten (s0.r.fp + b))
    (hnz : s0.mem.word (knownOf s0.mem (s0.r.fp + a) (s0.r.fp + b)) ≠ 0)
    {f : ProverAsm.Model.Execute.Fault}
    (hput : s0.mem.put (unknownOf s0.mem (s0.r.fp + a) (s0.r.fp + b))
      (quotOf s0.mem (s0.r.fp + a) (s0.r.fp + b) (s0.r.fp + cc)) = .error f) :
    ProverAsm.Model.Execute.runArith false s0.mem s0.r a b cc = .error f := by
  rw [runArith_mul_solve _ _ _ _ _ ha hb hc hwc hne hnz]
  unfold unknownOf quotOf knownOf at hput
  simp only [bind, Except.bind, hput]

variable [Host] {k : Nat} {c : Ctx} {s0 : LS} {L : Nat} {m0 : MachineData} {a b cc : Nat}

/-! ## Past the put -/

/-- **`Mem::grow(ma, a)`** from its block `iG` (`wG`, its return `wR` to `i1`), `used ≤ a`, `a` in
`r`: at `i1` the loop with the `Mem` covering `a`, a step, `a` in `r`, the registers `rs` and the
frame above `R` kept. (`On.ensure_step`'s grow, its test the other way round: `ja`.) -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.On.grow_step (hpl : Placed ExecuteMem.code k)
    (hg : MemGrowSpec c.rt c.S) {s : LS} {m : MachineData}
    (h : On c s L m) {a : Nat} (ha : a < 2 ^ 32) (hge : s.mem.used ≤ a) {r : Reg64}
    (hr : reg m r = BitVec.ofNat 64 a) (hcr : calleeSaved r = true) {rs : List Reg64} (hcs : ∀ x ∈ rs, calleeSaved x = true)
    {iG jG i1 : Nat} {SG SR : SState}
    (wG : run code jt [] iG E2.putS0 = some [⟨[], SG, .call memGrowLabel jG⟩])
    (wR : run code jt [i1] jG E2.putS0 = some [⟨[], SR, .at i1⟩])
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
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + iG)⟩ := by
  have hwfG : (c.env m [] [] (Host.addrOf (k + jG)).toBitVec).WFRo :=
    h.env_wf (by simp) (by simp) (by simp)
  have hmG : Match (c.env m [] [] (Host.addrOf (k + jG)).toBitVec) E2.putS0 m :=
    h.handler_match (by simp) (by simp) (by simp) (by simp) (by simp)
  obtain ⟨hwG, hfG, hrspG, hrdiG, hrsiG, hkG⟩ := hqG
  refine walk_then hpl wG hwfG ⟨rfl, trivial⟩ rfl hmG ⟨fun st2 ⟨hm2, _, hpc2⟩ ↦ ?_, trivial⟩
  obtain ⟨honv, hstv, hfrv⟩ := h.retLeaf hwfG hm2 hwG hfG (m' := E4.Deref.Tail.atR c st2.data) rfl
    rfl (E4.Deref.Tail.atR_rsp _)
  have hk2 : ∀ x ∈ rs, reg st2.data x = reg m x := fun x hx ↦
    reg_kept hm2 (hkG x (List.mem_cons_of_mem _ hx))
  have hr2 : reg st2.data r = BitVec.ofNat 64 a := (reg_kept hm2 (hkG r List.mem_cons_self)).trans hr
  have hrsi : reg st2.data .rsi = BitVec.ofNat 64 a := by
    show st2.data.regs.get64 .rsi = _
    rw [hm2.regs .rsi _ hrsiG]
    exact hr
  refine honv.growCall hg hpc2 rfl (hm2.df.trans h.df) (E4.Deref.Tail.rsp_call hm2 hrspG)
    (reg_ma hm2 hrdiG) hrsi ha hge hstop
    fun st3 hpc3 σ' hm' tb' hon3 hst3 hcs3 hfr3 ↦ ?_
  have hwf3 : (c.env st3.data [] [] 0).WFRo := hon3.env_wf (by simp) (by simp) (by simp)
  have hm3 : Match (c.env st3.data [] [] 0) E2.putS0 st3.data :=
    hon3.handler_match (by simp) (by simp) (by simp) (by simp) (by simp)
  obtain ⟨hmemR, hrspR, hkR⟩ := hqR
  refine walk_then hpl wR hwf3 ⟨trivial, trivial⟩ hpc3 hm3 ⟨fun st4 ⟨hm4, _, hpc4⟩ ↦ ?_, trivial⟩
  have hd4 : st4.data.dmem = st3.data.dmem := hm4.dmem_eq_ro hwf3 hmemR
  have hon4 := hon3.congr hd4 ((rsp_R hm4 hrspR).trans hon3.rsp.symm) hm4.df
  have hst4 : Step c s { s with σ := σ', mem := s.mem.grow a, hm := hm', tb := tb' } [] m st4.data :=
    Step.trans h honv hstv (Step.trans honv hon3 hst3 (Step.of_fixed hon3
      (fun p hp ↦ by rw [hd4]; exact hp) (W := fun _ ↦ False) (fun p _ ↦ by rw [hd4])
      (fun _ hp ↦ hp.elim)))
  rw [← ensure_of_ge hge] at hon4 hst4
  refine cont st4 hpc4 σ' hm' tb' hon4 hst4
    (by rw [ensure_of_ge hge, E4.Deref.Tail.grow_used]; omega)
    ((reg_kept hm4 (hkR r List.mem_cons_self)).trans ((hcs3 r hcr).trans hr2))
    (fun x hx ↦ (reg_kept hm4 (hkR x (List.mem_cons_of_mem _ hx))).trans
      ((hcs3 x (hcs x hx)).trans (hk2 x hx)))
    fun p hp ↦ ?_
  rw [hd4, hfr3 p hp]
  exact hfrv p hp

/-- `aa`'s cover test the other way round (`ja`): `used > a`. -/
def usedGtS (aS : Sym) : SBool :=
  .and (.not (.cmp .ult .W64 (.load 2 736 8) aS)) (.not (.cmp .eq .W64 (.load 2 736 8) aS))

/-- **From a continuation of the put**, its `Mem` past `s`: `aa`'s cover test (`w0`, from `i0`)
and `Mem::grow`, then the first read past its test (5403). -/
theorem qput_after (hpl : Placed ExecuteMem.code k) (hg : MemGrowSpec c.rt c.S)
    (h0 : On c s0 L m0) {s : LS} {m : MachineData}
    (hx : XRun c s0 L m0 s m) (hop : XOp c s0 false a b cc) (hsame : SameRun s0 s)
    (hsol : Solved s0 false a b cc (s.mem.ensure (s0.r.fp + a)))
    (hbp : reg m .rbp = BitVec.ofNat 64 (s0.r.fp + a))
    (h14 : reg m .r14 = BitVec.ofNat 64 (s0.r.fp + a))
    (h12 : reg m .r12 = BitVec.ofNat 64 (s0.r.fp + b))
    (h13 : reg m .r13 = BitVec.ofNat 64 (s0.r.fp + b)) (htag : TagR15 false m)
    (h128 : WordAt m.dmem (c.slot 128) 8 (s0.r.fp + cc))
    (h112 : WordAt m.dmem (c.slot 112) 8 (s0.r.fp + cc)) {i0 : Nat} {Sl : SState}
    (w0 : run code jt [5403, 6335] i0 sNone =
      some [⟨[(usedGtS (.reg .rbp), true)], Sl, .at 5403⟩,
        ⟨[(usedGtS (.reg .rbp), false)], Sl, .at 6335⟩])
    (hq0 : Sl.mem = [] ∧ Sl.reg .rsp = some (.ptr 0 8) ∧ Sl.reg .rbp = some (.reg .rbp) ∧
      ∀ x ∈ [Reg64.r12, .r13, .r14, .r15], Sl.reg x = some (.reg x)) :
    Eventually (step1 Host.exe) (BackPost c k s0 L m0 false a b cc) ⟨m, Host.addrOf (k + i0)⟩ := by
  have hon := hx.on
  have H := hon.held
  have hnwF := hon.frame_noWrap
  have ha32 : s0.r.fp + a < 2 ^ 32 := by have := hop.ltA; have : maxCells = 2 ^ 28 := rfl; omega
  have hu64 : s.mem.used < 2 ^ 64 := by have := E1.wordAt_lt H.mem.mem.used; simpa using this
  set env := c.env m [] [] 0 with henv
  have hwf : env.WFRo := hon.env_wf (by simp) (by simp) (by simp)
  have hm0 : Match env sNone m :=
    hon.handler_match (by simp) (by simp) (by simp) (by simp) (by simp)
  have hgt := gtC_eval (env := env) (x := .load 2 736 8) (y := .reg .rbp)
    (mem_load (o := 736) H.mem.mem.used) hbp hu64 (by omega)
  obtain ⟨hmem0, hrsp0, hbp0, hk0⟩ := hq0
  -- The first read past its test, from a machine `st` with the loop at `s'`.
  have toReads : ∀ (st : MachineState) (s' : LS), st.pc = Host.addrOf (k + 5403) →
      XRun c s0 L m0 s' st.data → s'.r = s.r ∧ s'.ks = s.ks ∧ s'.es = s.es ∧ s'.rh = s.rh ∧
        s'.hk = s.hk → s'.mem = s.mem.ensure (s0.r.fp + a) → s0.r.fp + a < s'.mem.used →
      (∀ x ∈ [Reg64.rbp, .r12, .r13, .r14, .r15], reg st.data x = reg m x) →
      (∀ p, InRange c.R walkFrame p → st.data.dmem.get? p = m.dmem.get? p) →
      Eventually (step1 Host.exe) (BackPost c k s0 L m0 false a b cc) st := by
    intro st s' hpc hx' hs hmem hlt hrs hfr
    have keep : ∀ {o : Nat} {v : Nat}, o + 8 + 8 ≤ frameBytes → WordAt m.dmem (c.slot o) 8 v →
        WordAt st.data.dmem (c.slot o) 8 v := fun hle hw ↦
      wordAt_keep hw fun p hp ↦ hfr p (slot_above hnwF hle (by decide) hp)
    refine .done _ (.inl ⟨s', .inr ⟨hpc, hlt⟩, hx', hop,
      ⟨hs.1.trans hsame.1, hs.2.1.trans hsame.2.1, hs.2.2.1.trans hsame.2.2.1,
        hs.2.2.2.1.trans hsame.2.2.2.1, hs.2.2.2.2.trans hsame.2.2.2.2⟩, by rw [hmem]; exact hsol,
      (hrs .rbp (by simp)).trans hbp, (hrs .r14 (by simp)).trans h14,
      (hrs .r12 (by simp)).trans h12, (hrs .r13 (by simp)).trans h13,
      by unfold TagR15; rw [hrs .r15 (by simp)]; exact htag, keep (by decide) h128,
      keep (by decide) h112⟩)
  refine walk_then hpl w0 hwf ⟨trivial, trivial, trivial⟩ rfl hm0
    ⟨fun st1 ⟨hm1, hc, hpc1⟩ ↦ ?_, fun st1 ⟨hm1, hc, hpc1⟩ ↦ ?_, trivial⟩
  all_goals
    have hd1 : st1.data.dmem = m.dmem := hm1.dmem_eq_ro hwf hmem0
    have hx1 := hx.same h0 hd1 (rsp_R hm1 hrsp0) hm1.df
    have hk1 : ∀ x ∈ [Reg64.rbp, .r12, .r13, .r14, .r15], reg st1.data x = reg m x := by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | hx
      · exact reg_kept hm1 hbp0
      · exact reg_kept hm1 (hk0 _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto))
  · -- `used > aa`: the first read.
    have hlt : s0.r.fp + a < s.mem.used := by
      have := hgt.symm.trans hc.1; simpa using this
    exact toReads st1 s hpc1 hx1 ⟨rfl, rfl, rfl, rfl, rfl⟩ (ensure_of_lt' hlt).symm hlt hk1
      fun p _ ↦ by rw [hd1]
  · -- `used ≤ aa`: `Mem::grow`, then the first read.
    have hge : s.mem.used ≤ s0.r.fp + a := by
      have := hgt.symm.trans hc.1; simp at this; omega
    obtain ⟨-, hqG, hqR⟩ := ensA_leaves
    obtain ⟨d1, pc1⟩ := st1
    change pc1 = _ at hpc1
    subst hpc1
    refine hx1.on.grow_step hpl hg ha32 hge ((hk1 .rbp (by simp)).trans hbp) (r := .rbp) (by decide)
      (rs := [.r12, .r13, .r14, .r15]) (by decide) rGA rGARet hqG hqR
      (fun st h ↦ .done _ (.inr (.inr h))) ?_
    intro st hpc σ' hm' tb' hon2 hstep2 hlt hbp2 hrs hfr2
    refine toReads st _ hpc (hx1.next h0 hon2 hstep2 hfr2) ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl hlt
      (fun x hx ↦ ?_) fun p hp ↦ (hfr2 p hp).trans (by rw [show d1.dmem = m.dmem from hd1])
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | hx
    · exact hbp2.trans hbp.symm
    · exact (hrs _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto)).trans
        (hk1 _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto))

/-! ## The put -/

/-- **The quotient's put**: `QPutOk`. -/
theorem qPutOk {K : MemWalkKit} {rt : Runtime} {S : Nat} (hg : MemGrowSpec rt S)
    (hC : MemConflictSpec rt S) (hSp : MemSpreadSpec rt S) :
    QPutOk K rt S := by
  intro k hpl c s0 L a b cc m0 s m _ hrt hS hpre h
  subst hrt hS
  have h0 := hpre.on
  have hon := h.run.on
  have hnwF := hon.frame_noWrap
  have hmc : maxCells = 2 ^ 28 := rfl
  set t := unknownOf s0.mem (s0.r.fp + a) (s0.r.fp + b) with ht
  set q := quotOf s0.mem (s0.r.fp + a) (s0.r.fp + b) (s0.r.fp + cc) with hq
  have htlt : t < maxCells := by
    have := h.op.ltA; have := h.op.ltB
    rw [ht]; unfold unknownOf; split <;> omega
  have hcnt : s0.mem.CountsLe := h.op.cnt.1
  -- R12's spill (6292 → 6294).
  set env := c.env m [] [] 0 with henv
  have hwf : env.WFRo := hon.env_wf (by simp) (by simp) (by simp)
  have hm : Match env sNone m := hon.handler_match (by simp) (by simp) (by simp) (by simp) (by simp)
  obtain ⟨hw1, h456, hrsp1, hk1⟩ := qSp_leaf
  refine walk_then (st := ⟨m, _⟩) hpl qSp hwf ⟨trivial, trivial⟩ rfl hm
    ⟨fun st1 ⟨hm1, _, hpc1⟩ ↦ ?_, trivial⟩
  obtain ⟨hx1, keep⟩ := h.run.slotLeaf h0 hwf hm1 hrsp1 hw1 (by decide) (by decide) (by decide)
  have hr1 : ∀ x ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], reg st1.data x = reg m x :=
    fun x hx ↦ reg_kept hm1 (hk1 x hx)
  have h448 : WordAt st1.data.dmem (c.slot 448) 8 (s0.r.fp + b) := by
    have := E3.Set.spill_word hm1 (o := 448) (by decide) h456
    rwa [show (Sym.reg .r12).eval env = _ from h.r12,
      E1.toNat_ofNat_lt (by have := h.op.ltB; omega)] at this
  -- The put's start: `PutSt` at the machine itself.
  have hPS : E2.PutSt c false s L st1.data qPut.rs st1.data s st1.data :=
    ⟨hx1.on, hx1.on, Step.of_fixed hx1.on (fun _ hp ↦ hp) (W := fun _ ↦ False) (fun _ _ ↦ rfl)
      (fun _ hp ↦ hp.elim), fun _ _ ↦ rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ ↦ rfl,
      fun _ _ _ ↦ rfl⟩
  have hr : qPut.r.eval (c.env st1.data [] [] 0) = BitVec.ofNat 64 t :=
    slot_load (o := 48) (keep (by decide) (by decide) (by decide) h.t48)
  have hrr : qPut.rr.eval (c.env st1.data [] [] 0) = BitVec.ofNat 64 t :=
    slot_load (o := 96) (keep (by decide) (by decide) (by decide) h.t96)
  have hv : SegWalk.WordE st1.data.dmem (c.slot qPut.q) q := by
    obtain ⟨v0, v8, v16⟩ := h.q
    refine ⟨keep (by decide) (by decide) (by decide) v0, ?_, ?_⟩
    · have := keep (o := 1024 + 8) (n := 8) (by decide) (by decide) (by decide)
        (by rw [c.slot_shift]; exact v8)
      rwa [c.slot_shift] at this
    · have := keep (o := 1024 + 16) (n := 8) (by decide) (by decide) (by decide)
        (by rw [c.slot_shift]; exact v16)
      rwa [c.slot_shift] at this
  have he0 : qPut.e0.eval (c.env st1.data [] [] 0) = BitVec.ofNat 64 q.c0.lane.toNat :=
    slot_load (o := 720) (keep (by decide) (by decide) (by decide) h.q0)
  have he8 : qPut.e8.eval (c.env st1.data [] [] 0) = BitVec.ofNat 64 q.c1.lane.toNat :=
    slot_load (o := 728) (keep (by decide) (by decide) (by decide) h.q1)
  have he16 : qPut.e16.eval (c.env st1.data [] [] 0) = BitVec.ofNat 64 q.c2.lane.toNat :=
    (hr1 .rbx (by simp)).trans h.q2
  have hlt : t < s.mem.used := by
    rw [h.mem, ProverAsm.Model.Execute.Mem.used_ensure]; omega
  refine ev_at hpc1 <| (E2.put_cell k hpl c hg hC hSp qPut false qPut_walks s s L st1.data
    st1.data hPS t q htlt hr hrr (fun hp ↦ absurd hp (by decide)) hv hv he0 he8 he16 6294
    (.inl ⟨rfl, hlt⟩)).bind ?_
  have hput_eq : ∀ {r : Except ProverAsm.Model.Execute.Fault (Mem GPow)}, s.mem.put t q = r →
      s0.mem.put t q = r := fun hr ↦ by rw [h.mem, put_ensure] at hr; exact hr
  have hrunE : ∀ {f}, s0.mem.put t q = .error f → ProverAsm.Model.Execute.runOp c.plan s0.ks s0.mem s0.r (arithOp false a b cc) = .error f := fun hf ↦ by
    rw [runOp_arith, runArith_qput_err h.op.ltA h.op.ltB h.op.ltC h.wc h.wne h.nz hf]
    rfl
  rintro st (hstop | ⟨hpc, hkl, s', eb, f, hon', hst, herr, hfresh, hput, -, -⟩ |
    ⟨hpc, s', hPS', hput, -, -, hld⟩)
  · exact .done _ (.inr (.inr (hstop.imp (And.imp_left fun ⟨f, hf⟩ ↦ ⟨f, hrunE (hput_eq hf)⟩))))
  · -- The put failing: the op's error exit.
    refine .done _ (.inr (.inl ⟨fun p hp ↦ (hkl p (.inl hp)).trans (hx1.keeps p hp), hpc, s', eb,
      f, hon', Step.trans h0 hx1.on hx1.step hst, herr, hfresh, hrunE (hput_eq hput)⟩))
  -- A continuation: the cut carried, then `aa`'s cover test.
  have hput' := hput_eq hput
  have hx2 : XRun c s0 L m0 s' st.data := hx1.next' h0 hPS'.on hPS'.step hPS'.keeps
    (hPS'.frame.wordAt hnwF (o := 1264) (n := 8) (by decide) (by decide) hx1.count)
  have hk2 : ∀ x ∈ qPut.rs, reg st.data x = reg m x := fun x hx ↦
    (hPS'.regs x hx).trans (hr1 x (by simp [qPut] at hx ⊢; tauto))
  have hsame : SameRun s0 s' := ⟨hPS'.same.1.trans h.same.1, hPS'.same.2.1.trans h.same.2.1,
    hPS'.same.2.2.1.trans h.same.2.2.1, hPS'.same.2.2.2.1.trans h.same.2.2.2.1,
    hPS'.same.2.2.2.2.trans h.same.2.2.2.2⟩
  have hsol := solved_qput h.op.ltA h.op.ltB h.op.ltC hcnt h.op.reads h.wc h.wne h.nz hput'
  have k128 := hPS'.frame.wordAt hnwF (o := 128) (n := 8) (by decide) (by decide)
    (keep (by decide) (by decide) (by decide) h.c128)
  have k112 := hPS'.frame.wordAt hnwF (o := 112) (n := 8) (by decide) (by decide)
    (keep (by decide) (by decide) (by decide) h.c112)
  have k448 := hPS'.frame.wordAt hnwF (o := 448) (n := 8) (by decide) (by decide) h448
  have hbp := (hk2 .rbp (by simp [qPut])).trans h.rbp
  have h14 := (hk2 .r14 (by simp [qPut])).trans h.r14
  have h13 := (hk2 .r13 (by simp [qPut])).trans h.r13
  have htag : TagR15 false st.data := by
    unfold TagR15; rw [hk2 .r15 (by simp [qPut])]; exact h.tag
  rcases hld with ⟨hpcN, hldN⟩ | hpcN2
  · -- 6331: R12 reloaded by the put's walk.
    have h12 : reg st.data .r12 = BitVec.ofNat 64 (s0.r.fp + b) :=
      hldN (.r12, 448) (by simp [qPut]) _ k448
    obtain ⟨d, pc⟩ := st
    change pc = _ at hpcN
    subst hpcN
    exact qput_after hpl hg h0 hx2 h.op hsame hsol hbp h14 h12 h13 htag k128 k112 qE
      (qE_leaves _ (by simp))
  · -- 6901: R12's reload (to 6902), then the cover test.
    have hon2 := hx2.on
    set env2 := c.env st.data [] [] 0 with henv2
    have hwf2 : env2.WFRo := hon2.env_wf (by simp) (by simp) (by simp)
    have hm2 : Match env2 sNone st.data :=
      hon2.handler_match (by simp) (by simp) (by simp) (by simp) (by simp)
    obtain ⟨hmem3, hrsp3, h12S, hk3⟩ := qR12_leaf
    refine walk_then hpl qR12 hwf2 ⟨trivial, trivial⟩ hpcN2 hm2
      ⟨fun st3 ⟨hm3, _, hpc3⟩ ↦ ?_, trivial⟩
    have hd3 : st3.data.dmem = st.data.dmem := hm3.dmem_eq_ro hwf2 hmem3
    have hk3' : ∀ x ∈ [Reg64.rbp, .r13, .r14, .r15], reg st3.data x = reg st.data x :=
      fun x hx ↦ reg_kept hm3 (hk3 x hx)
    have h12 : reg st3.data .r12 = BitVec.ofNat 64 (s0.r.fp + b) :=
      (hm3.regs .r12 _ h12S).trans (slot_load (o := 448) k448)
    obtain ⟨d, pc⟩ := st3
    change pc = _ at hpc3
    subst hpc3
    exact qput_after hpl hg h0 (hx2.same h0 hd3 (rsp_R hm3 hrsp3) hm3.df) h.op hsame hsol
      ((hk3' .rbp (by simp)).trans hbp) ((hk3' .r14 (by simp)).trans h14) h12
      ((hk3' .r13 (by simp)).trans h13)
      (by unfold TagR15; rw [hk3' .r15 (by simp)]; exact htag)
      (by rw [hd3]; exact k128) (by rw [hd3]; exact k112) qE2 (qE_leaves _ (by simp))

end

#guard_axioms qPutOk

end ProverX64V3Clmul.Execute.WalkMem.E3.Xor
