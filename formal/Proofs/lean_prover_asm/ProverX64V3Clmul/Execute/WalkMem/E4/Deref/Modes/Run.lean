module

public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes.Kit
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Common
public import ProverX64V3Clmul.Execute.WalkMem.Jt
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes.States

/-!
# `walk::<Mem>`'s `Deref` handler (x86-64): the modes' cuts

`ModeRun`: at a cut of the modes, the loop in `s` (`E3.OpRun` from the op's entry), `a2`, `a3` in
range, the run and the rows as at the entry, the read's count at `720(%rsp)`: `AtTail` but the
registers. `AtMode.toRun` enters it; `ModeRun.leaf` and `ModeRun.memCall` carry it across a leaf
and a call on the `Mem` (`OpRun.leaf`, `OpRun.memCall`); `ModeRun.tail` leaves it at the bumps.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Hints (GPowHdr inRange_off0)
open ProverAsm.Model.Execute (maxCells)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

variable [Host] {c : Ctx} {s0 s : LS} {L : Nat} {m0 m m' : MachineData} {o1 a2 a3 : Nat}

/-- **At a cut of the modes**: `AtTail` but the registers. -/
structure ModeRun (c : Ctx) (s0 : LS) (L : Nat) (m0 : MachineData) (o1 a2 a3 : Nat) (s : LS)
    (m : MachineData) : Prop where
  run : E3.OpRun c s0 L m0 s m
  lt2 : a2 < maxCells
  lt3 : a3 < maxCells
  same : s.r = s0.r ∧ s.ks = s0.ks ∧ s.es = s0.es ∧ s.rh = s0.rh ∧ s.hk = s0.hk
  r1 : WordAt m.dmem (c.slot 720) 8 (s0.mem.read (a1Of s0 o1)).2.1

/-- The dispatch is a cut of the modes. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.E4.Deref.AtMode.toRun {o2 o3 : Nat} {mode : LeanVM.Semantics.DerefMode}
    (h : AtMode c s0 L m0 o1 o2 o3 mode a2 s m) : ModeRun c s0 L m0 o1 a2 (s0.r.fp + o3) s m :=
  ⟨h.run, h.lt2, h.lt3, h.same, h.r1⟩

/-- **At the bumps**, the registers given. -/
theorem ModeRun.tail (h : ModeRun c s0 L m0 o1 a2 a3 s m) (hrsi : reg m .rsi = c.ma)
    (h13 : reg m .r13 = BitVec.ofNat 64 a2) (h15 : reg m .r15 = BitVec.ofNat 64 a3) :
    AtTail c s0 L m0 o1 a2 a3 s m :=
  ⟨h.run, h.lt2, h.lt3, h.same, ⟨hrsi, h13, h15⟩, h.r1⟩

/-- **A leaf keeps the cut**: `OpRun.leaf`, the read's count at `720(%rsp)` off the writes. -/
theorem ModeRun.leaf (h : ModeRun c s0 L m0 o1 a2 a3 s m) {ex : List Region} {ro : List Nat}
    {ret : BitVec 64} (hwf : (c.env m ex ro ret).WFRo) {S : SState}
    (hm : Match (c.env m ex ro ret) S m') (hrsp : S.reg .rsp = some (.ptr 0 8))
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true)
    (hok : frameFree false ro lim = true) (hro : 0 ∉ ro)
    (hcnt : countFree lim (ex.map (·.2)) = true) (h720 : slotOff 720 8 lim (ex.map (·.2)) = true) :
    ModeRun c s0 L m0 o1 a2 a3 s m' :=
  ⟨h.run.leaf hwf hm hrsp hw hok hro hcnt, h.lt2, h.lt3, h.same,
    h.run.on.slot_kept hwf hm hw hro (o := 720) (n := 8) (by decide) (by decide) h720 h.r1⟩

/-- **A call on the `Mem` from a cut of the modes** (`OpRun.memCall`): at the return, the cut with
the callee's runtime, `Mem`, headers and `TABLE`, the `Step` from the entry handing out `eb`. -/
theorem ModeRun.memCall (h0 : On c s0 L m0) (h : ModeRun c s0 L m0 o1 a2 a3 s m) {k : Nat}
    {ex : List Region} {ro : List Nat} {ret : BitVec 64} (hwf : (c.env m ex ro ret).WFRo)
    {S : SState} {st1 : MachineState} (hm1 : Match (c.env m ex ro ret) S st1.data)
    (hrsp1 : S.reg .rsp = some (.ptr 0 0)) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin S lim = true) (hok : frameFree false ro lim = true) (hro : 0 ∉ ro)
    (hcnt : countFree lim (ex.map (·.2)) = true) (h720 : slotOff 720 8 lim (ex.map (·.2)) = true)
    {l : Label} {i : Nat} (hpc : Stop.Ok (c.env m ex ro ret) k st1 (.call l i))
    {P : MachineData → Prop} {Q : MachineData → MachineData → Prop}
    (hspec : SpecOrStop (Kraken.label! l) P Q)
    (hP : MemCallPre c.rt c.S s.σ c.ma s.hm s.mem s.tb st1.data → P st1.data)
    {x' : ProverAsm.Model.Execute.Mem GPow} {Wc : BitVec 64 → Prop} {eb : List Region}
    {rt : MemHdrs → MachineData → Prop}
    (hQ : ∀ m', Q st1.data m' →
      MemCallPost c.rt c.S s.σ c.ma s.hm s.mem s.tb x' Wc eb rt st1.data m')
    (hWc : ∀ p, Wc p → InRange (c.R - 8#64) frameBytes p ∧ ¬ HeldReads c s p ∧ ¬ slotBytes c p ∧
      ¬ iterBytes c p ∧ ¬ InRange (c.slot 1264) 8 p ∧ ¬ InRange (c.slot 720) 8 p)
    (hbaby : BabyBlocksPos) {R : MachineState → Prop}
    (hstop : ∀ st, AtStop st → Eventually (step1 Host.exe) R st)
    (cont : ∀ st2 : MachineState, st2.pc = Host.addrOf (k + i) →
      ∀ (σ' : RtState) (hm' : MemHdrs) (tb' : Option GPowHdr),
      (eb = [] → ModeRun c s0 L m0 o1 a2 a3 { s with σ := σ', mem := x', hm := hm', tb := tb' }
        st2.data) →
      On c { s with σ := σ', mem := x', hm := hm', tb := tb' } L st2.data →
      Step c s0 { s with σ := σ', mem := x', hm := hm', tb := tb' } eb m0 st2.data →
      KeepsSlots c m0 st2.data → rt hm' st2.data →
      (∀ p, InRange c.R walkFrame p → ¬ Wc p → st2.data.dmem.get? p = st1.data.dmem.get? p) →
      (∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r) →
      Eventually (step1 Host.exe) R st2) :
    Eventually (step1 Host.exe) R st1 := by
  have hnw := h.run.on.frame_noWrap
  have hr1 : WordAt st1.data.dmem (c.slot 720) 8 (s0.mem.read (a1Of s0 o1)).2.1 :=
    h.run.on.slot_kept hwf hm1 hw hro (o := 720) (n := 8) (by decide) (by decide) h720 h.r1
  refine h.run.memCall h0 hwf hm1 hrsp1 hw hok hro hcnt hpc hspec hP hQ
    (fun p hp ↦ ⟨(hWc p hp).1, (hWc p hp).2.1, (hWc p hp).2.2.1, (hWc p hp).2.2.2.1,
      (hWc p hp).2.2.2.2.1⟩) hbaby hstop
    fun st2 hpc2 σ' hm' tb' hon hstep hkeeps hiter hcount hret hkeep hsaved ↦ ?_
  refine cont st2 hpc2 σ' hm' tb' (fun heb ↦ ⟨⟨hon, heb ▸ hstep, hkeeps, hiter, hcount⟩, h.lt2, h.lt3,
    h.same, hr1.of_agree fun j hj ↦ hkeep _ (slot_walkFrame hnw (by decide) (by decide) (inRange_off0 hj))
      fun hc ↦ (hWc _ hc).2.2.2.2.2 (inRange_off0 hj)⟩) hon hstep hkeeps hret hkeep hsaved

omit [Host] in
/-- The `Mem`'s pointer, region `2`'s base. -/
theorem ptr2_eval [Kraken.Labels] (m : MachineData) (ex : List Region) (ro : List Nat) (ret : BitVec 64) :
    (Sym.ptr 2 0).eval (c.env m ex ro ret) = c.ma := by
  have := eval_ptr (c.env_base_fixed m ex ro ret (j := 2) (r := (c.ma, memBytes)) rfl) 0
  simpa using this

/-- **A cut's machine matches `sNone`** in the environment with no extra region. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.On.none_match {s : LS} {m : MachineData}
    (h : On c s L m) (ret : BitVec 64) :
    (c.env m [] [] ret).WFRo ∧ Match (c.env m [] [] ret) sNone m :=
  ⟨h.env_wf (by simp) (by simp) (by simp),
    h.handler_match (by simp) (by simp) (by simp) (by simp) (by simp)⟩

omit [Host] in
/-- `panic_bounds_check` is a stop entry. -/
theorem boundsCheck_stop :
    ("_RNvNtCskADBYZwJmSU_4core9panicking18panic_bounds_check" : Label) ∈ stopEntries := by
  simp [stopEntries]

/-- **A panic's join** (`8085`, `8376`): its walk calls a stop entry. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.On.panic {k : Nat} (hpl : Placed ExecuteMem.code k)
    {s : LS} {st : MachineState} (h : On c s L st.data) {j i : Nat} {l : Label}
    {cs : List (SBool × Bool)} {S : SState}
    (hw : NativeRustcX64.Sym.run ExecuteMem.code jt [] j sNone = some [⟨cs, S, .call l i⟩]) (hl : l ∈ stopEntries)
    (hpc : st.pc = Host.addrOf (k + j)) {R : MachineState → Prop}
    (hstop : ∀ st, AtStop st → Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨hwf, hm⟩ := h.none_match (Host.addrOf (k + i)).toBitVec
  exact walk_then hpl hw hwf ⟨rfl, trivial⟩ hpc hm
    ⟨fun st1 ⟨_, _, hpc1⟩ ↦ hstop st1 (stop_call hpc1 hl), trivial⟩

/-- **A call on the `Mem` at a cut of the modes**: the cut at the `call` (`j`), its walk only the
call (the registers but RSP as at the cut, RSP `R - 8`, the objects held); `ModeRun.memCall`. -/
theorem ModeRun.call {k : Nat} (hpl : Placed ExecuteMem.code k) (h0 : On c s0 L m0)
    {st : MachineState} (h : ModeRun c s0 L m0 o1 a2 a3 s st.data) {j i : Nat} {l : Label}
    {S : SState} (hw : NativeRustcX64.Sym.run ExecuteMem.code jt [] j sNone = some [⟨[], S, .call l i⟩])
    (hS : callLeaf S = true)
    (hpc : st.pc = Host.addrOf (k + j))
    {P : MachineData → Prop} {Q : MachineData → MachineData → Prop}
    (hspec : SpecOrStop (Kraken.label! l) P Q)
    (hP : ∀ m1, (∀ r, r ≠ .rsp → reg m1 r = reg st.data r) → rspOf m1 = c.R - 8#64 →
      Held c s m1.dmem → MemCallPre c.rt c.S s.σ c.ma s.hm s.mem s.tb m1 → P m1)
    {x' : ProverAsm.Model.Execute.Mem GPow} {Wc : BitVec 64 → Prop} {eb : List Region}
    {rt : MemHdrs → MachineData → Prop}
    (hQ : ∀ m1 m', (∀ r, r ≠ .rsp → reg m1 r = reg st.data r) → Q m1 m' →
      MemCallPost c.rt c.S s.σ c.ma s.hm s.mem s.tb x' Wc eb rt m1 m')
    (hWc : ∀ p, Wc p → InRange (c.R - 8#64) frameBytes p ∧ ¬ HeldReads c s p ∧ ¬ slotBytes c p ∧
      ¬ iterBytes c p ∧ ¬ InRange (c.slot 1264) 8 p ∧ ¬ InRange (c.slot 720) 8 p)
    (hbaby : BabyBlocksPos) {R : MachineState → Prop}
    (hstop : ∀ st, AtStop st → Eventually (step1 Host.exe) R st)
    (cont : ∀ st2 : MachineState, st2.pc = Host.addrOf (k + i) →
      ∀ (σ' : RtState) (hm' : MemHdrs) (tb' : Option GPowHdr),
      (eb = [] → ModeRun c s0 L m0 o1 a2 a3 { s with σ := σ', mem := x', hm := hm', tb := tb' }
        st2.data) →
      On c { s with σ := σ', mem := x', hm := hm', tb := tb' } L st2.data →
      Step c s0 { s with σ := σ', mem := x', hm := hm', tb := tb' } eb m0 st2.data →
      KeepsSlots c m0 st2.data → rt hm' st2.data →
      (∀ p, InRange c.R walkFrame p → ¬ Wc p → st2.data.dmem.get? p = st.data.dmem.get? p) →
      (∀ r, calleeSaved r = true → reg st2.data r = reg st.data r) →
      Eventually (step1 Host.exe) R st2) :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨hwf, hm⟩ := h.run.on.none_match (Host.addrOf (k + i)).toBitVec
  refine walk_then hpl hw hwf ⟨rfl, trivial⟩ hpc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ ↦ ?_, trivial⟩
  simp only [callLeaf, Bool.and_eq_true, beq_iff_eq] at hS
  obtain ⟨⟨hrsp, hwr⟩, hregs⟩ := hS
  have hr1 : ∀ r, r ≠ .rsp → reg st1.data r = reg st.data r := fun r hr ↦ by
    have hmem : r ∈ allRegs := by cases r <;> simp [allRegs]
    have := List.all_eq_true.mp hregs r hmem
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, hr, false_or] at this
    exact hm1.regs r _ this
  have hs1 := hm1.sameOutside_within hwf hwr
  have hrspV : rspOf st1.data = c.R - 8#64 := by
    show st1.data.regs.get64 .rsp = _
    rw [hm1.regs .rsp _ hrsp]
    have := eval_ptr (env := c.env st.data [] [] (Host.addrOf (k + i)).toBitVec) (r := 0)
      (b := c.R - 8#64) (sz := frameBytes) rfl 0
    simpa using this
  have hok0 : frameFree false [] [(0, 0, 8)] = true := by decide
  obtain ⟨hkL, hsL, hWL, -⟩ := h.run.on.leafW hwf hm1 hwr hok0
  have H1 : Held c s st1.data.dmem :=
    h.run.on.held.of_agree hkL fun p hp ↦ hsL p fun hw' ↦ (hWL p hw').2.1 hp
  refine h.memCall h0 hwf hm1 hrsp hwr (by decide) (by simp) (by decide) (by decide) hpc1 hspec
    (hP _ hr1 hrspV H1) (fun m' hq ↦ hQ _ _ hr1 hq) hWc hbaby hstop
    fun st2 hpc2 σ' hm' tb' hrun hon hstep hkeeps hret hkeep hsaved ↦
      cont st2 hpc2 σ' hm' tb' hrun hon hstep hkeeps hret (fun p hp hc ↦ ?_)
        fun r hr ↦ (hsaved r hr).trans (hr1 r (by rintro rfl; cases hr))
  rw [hkeep p hp hc]
  refine hs1 p ?_
  rintro ⟨q, hq, b, sz, hb, h1, h2⟩
  simp only [List.mem_singleton] at hq
  subst hq
  have hb0 : (c.env st.data [] [] (Host.addrOf (k + i)).toBitVec).regions[0]? =
      some (c.R - 8#64, frameBytes) := rfl
  rw [hb0, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  have hnw := h.run.on.frame_noWrap
  have hF : frameBytes = 2696 := rfl
  have hW : walkFrame = 2688 := rfl
  unfold NoWrap at hnw
  have hR8 : (c.R - 8#64).toNat + 8 = c.R.toNat := by
    have : c.R = c.R - 8#64 + 8#64 := (BitVec.sub_add_cancel _ _).symm
    rw [this, BitVec.toNat_add]
    simp only [BitVec.sub_add_cancel]
    have h8' : (8#64).toNat = 8 := rfl
    rw [h8']
    omega
  rw [Runtime.inRange_iff (by omega)] at hp
  simp only at h1 h2
  omega

end

end ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes
