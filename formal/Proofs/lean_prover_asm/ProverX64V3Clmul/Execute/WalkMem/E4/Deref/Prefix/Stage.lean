module

public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Common
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Prefix.Err
public import ProverX64V3Clmul.Execute.WalkMem.Run
public import ProverX64V3Clmul.Execute.WalkMem.Kit

/-!
# `walk::<Mem>`'s `Deref` handler (x86-64): the prefix's state between cuts

`PSt`: from the op's entry `m0` in `s0`, at `m` the loop in `s` (`On`), a `Step` from `m0` handing
nothing, the locals and the bytecode count's slot kept; the run and the rows as at the entry; `o3`
at `112(%rsp)` and the mode's byte at `448(%rsp)`, the entry's spills.

- `PSt.leaf`: a walk's leaf that only spills, off those two slots, keeps `PSt`.
- `PSt.memCall`: a call on the `Mem` from a leaf that writes only the return address: `PSt` at the
  callee's state.
- `PSt.opRun`: `PSt` gives `E3.OpRun`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E4.Deref

open ProverX64V3Clmul.Runtime (AllocAbort FailStop)
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open LeanVM.Semantics (DerefMode)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

variable [Host] {k : Nat} {c : Ctx} {s0 : LS} {L : Nat} {m0 : MachineData} {o3 : Nat}
  {mode : DerefMode}

/-- **The prefix between cuts**: see the module doc. -/
structure PSt (c : Ctx) (s0 : LS) (L : Nat) (m0 : MachineData) (o3 : Nat) (mode : DerefMode)
    (s : LS) (m : MachineData) : Prop where
  on0 : On c s0 L m0
  iter0 : IterLocals c s0.r.pc s0.r.steps s0.r.fp m0.dmem
  on : On c s L m
  step : Step c s0 s [] m0 m
  keeps : KeepsLocals c false m0 m
  count : WordAt m.dmem (c.slot 1264) 8 (s0.r.bytecodeCount s0.r.pc - 1)
  same : s.r = s0.r ∧ s.ks = s0.ks ∧ s.es = s0.es ∧ s.rh = s0.rh ∧ s.hk = s0.hk
  o3 : WordAt m.dmem (c.slot 112) 8 o3
  modeByte : WordAt m.dmem (c.slot 448) 1 (derefModeByte mode)

/-- The ranges of region `0` a leaf of the prefix must miss: the bytecode count (`1264`), `o3`
(`112`) and the mode's byte (`448`); `sz` the sizes of the walk's extra regions. -/
def missAt (lim : List (Nat × Nat × Nat)) (o n : Nat) (sz : List Nat := []) : Bool :=
  lim.all fun q ↦ if q.1 = 0 then decide (q.2.2 ≤ o + 8) || decide (o + 8 + n ≤ q.2.1)
    else decide (q.2.2 ≤ ((fixedSizes ++ sz)[q.1]?).getD 0)

/-- `missAt` for the prefix's three slots. -/
def pstMiss (lim : List (Nat × Nat × Nat)) (sz : List Nat := []) : Bool :=
  missAt lim 1264 8 sz && missAt lim 112 8 sz && missAt lim 448 1 sz

/-- `PSt` gives `E3.OpRun`. -/
theorem PSt.opRun {s : LS} {m : MachineData} (h : PSt c s0 L m0 o3 mode s m) :
    E3.OpRun c s0 L m0 s m :=
  ⟨h.on, h.step, fun p hp ↦ h.keeps p (.inl hp), h.iter0.keep h.keeps, h.count⟩

/-- **A leaf that only spills** (RSP back at `R`, its writes `lim` spills off the locals and the
prefix's slots, `pstMiss`) keeps `PSt`, the loop at the same state. -/
theorem PSt.leaf {s : LS} {m m' : MachineData} (h : PSt c s0 L m0 o3 mode s m)
    {ret : BitVec 64} (hwf : (c.env m [] [] ret).WFRo) {S : SState}
    (hm : Match (c.env m [] [] ret) S m') (hrsp : S.reg .rsp = some (.ptr 0 8))
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true)
    (hok : frameFree false [] lim = true) (hmiss : pstMiss lim = true) :
    PSt c s0 L m0 o3 mode s m' := by
  obtain ⟨hon', hkeep, hstep⟩ := h.on.leaf hwf hm hrsp hw hok
  simp only [pstMiss, Bool.and_eq_true] at hmiss
  obtain ⟨⟨h1, h2⟩, h3⟩ := hmiss
  exact ⟨h.on0, h.iter0, hon', Step.trans h.on0 h.on h.step hstep, KeepsLocals.trans h.keeps hkeep,
    h.on.slot_kept hwf hm hw (by simp) (by decide) (by decide) h1 h.count, h.same,
    h.on.slot_kept hwf hm hw (by simp) (by decide) (by decide) h2 h.o3,
    h.on.slot_kept hwf hm hw (by simp) (by decide) (by decide) h3 h.modeByte⟩

/-- **A leaf that writes nothing**, in any well-formed environment (read-only extra regions), keeps
`PSt`; memory as before. -/
theorem PSt.quiet {s : LS} {m m' : MachineData} (h : PSt c s0 L m0 o3 mode s m)
    {ex : List Region} {ro : List Nat} {ret : BitVec 64} (hwf : (c.env m ex ro ret).WFRo)
    {S : SState} (hm : Match (c.env m ex ro ret) S m') (hmem : S.mem = [])
    (hrsp : S.reg .rsp = some (.ptr 0 8)) : PSt c s0 L m0 o3 mode s m' ∧ m'.dmem = m.dmem := by
  have hd : m'.dmem = m.dmem := hm.dmem_eq_ro hwf hmem
  have hb0 : (c.env m ex ro ret).regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have hr : rspOf m' = rspOf m := by
    show m'.regs.get64 .rsp = _
    rw [hm.regs .rsp _ hrsp, h.on.rsp]
    exact (eval_ptr hb0 8).trans (BitVec.sub_add_cancel _ _)
  have hstep : Step c s s [] m m' :=
    Step.of_fixed h.on (fun p hp ↦ by rw [hd]; exact hp) (W := fun _ ↦ False)
      (fun p _ ↦ by rw [hd]) (fun _ hp ↦ hp.elim)
  exact ⟨⟨h.on0, h.iter0, h.on.congr hd hr hm.df, Step.trans h.on0 h.on h.step hstep,
    fun p hp ↦ by rw [hd]; exact h.keeps p hp, hd ▸ h.count, h.same, hd ▸ h.o3,
    hd ▸ h.modeByte⟩, hd⟩

/-- **A leaf that writes nothing** keeps `PSt`. -/
theorem PSt.noWrite {s : LS} {m m' : MachineData} (h : PSt c s0 L m0 o3 mode s m)
    {ret : BitVec 64} (hwf : (c.env m [] [] ret).WFRo) {S : SState}
    (hm : Match (c.env m [] [] ret) S m') (hrsp : S.reg .rsp = some (.ptr 0 8))
    (hmem : S.mem = []) : PSt c s0 L m0 o3 mode s m' :=
  h.leaf hwf hm hrsp (lim := []) (by simp [writesWithin, hmem]) (by decide) (by decide)

/-- **A call on the `Mem`** from a leaf that writes only the return address (`R - 8`): at the
return, `PSt` with the callee's `Mem` `x'`, runtime and `TABLE`; the call's result; the callee-saved
registers; the frame above `R` as at the call. -/
theorem PSt.memCall {s : LS} {m : MachineData}
    (h : PSt c s0 L m0 o3 mode s m) {ret : BitVec 64} (hwf : (c.env m [] [] ret).WFRo)
    {S : SState} {st1 : MachineState} (hm1 : Match (c.env m [] [] ret) S st1.data)
    (hrsp1 : S.reg .rsp = some (.ptr 0 0)) (hw : writesWithin S [(0, 0, 8)] = true) {l : Label}
    {i : Nat} (hpc : Stop.Ok (c.env m [] [] ret) k st1 (.call l i)) {P : Prop}
    {Stp : MachineState → Prop} {Q : MachineData → Prop} (hspec : ProverX64V3Clmul.Runtime.SpecAt (Kraken.label! l) st1.data P Stp Q)
    (hP : MemCallPre c.rt c.S s.σ c.ma s.hm s.mem s.tb st1.data → P)
    {x' : ProverAsm.Model.Execute.Mem GPow} {ret' : MemHdrs → MachineData → Prop}
    (hQ : ∀ m', Q m' →
      MemCallPost c.rt c.S s.σ c.ma s.hm s.mem s.tb x' (fun _ ↦ False) [] ret' st1.data m')
    (hbaby : BabyBlocksPos) {R : MachineState → Prop}
    (hstop : ∀ st, Stp st → Eventually (step1 Host.exe) R st)
    (cont : ∀ st2 : MachineState, st2.pc = Host.addrOf (k + i) →
      ∀ (σ' : RtState) (hm' : MemHdrs) (tb' : Option Hints.GPowHdr),
      PSt c s0 L m0 o3 mode { s with σ := σ', mem := x', hm := hm', tb := tb' } st2.data →
      ret' hm' st2.data → SavedRegs st1.data st2.data →
      (∀ p, InRange c.R walkFrame p → st2.data.dmem.get? p = m.dmem.get? p) →
      Eventually (step1 Host.exe) R st2) :
    Eventually (step1 Host.exe) R st1 := by
  have hnw := h.on.frame_noWrap
  refine h.on.memCall_leaf (k := k) hwf hm1 hrsp1 hw (hl := false) (by decide) hpc hspec hP
    (ret' := fun x'' eb hm' m' ↦ x'' = x' ∧ eb = [] ∧ ret' hm' m')
    (fun m' hq ↦ ⟨x', [], (hQ m' hq).ret_mono fun _ _ hr ↦ ⟨rfl, rfl, hr⟩⟩) (Wc := fun _ ↦ False)
    (fun _ hp ↦ hp.elim) hbaby hstop
    fun st2 hpc2 x'' eb σ' hm' tb' hon hstep hret hkeep hsv hfr hs ↦ ?_
  obtain ⟨rfl, rfl, hret⟩ := hret
  have hkeepF : ∀ p, InRange c.R walkFrame p → st2.data.dmem.get? p = m.dmem.get? p := fun p hp ↦
    (hfr p hp id).trans (hs p (E3.not_leafW_ret hnw hp))
  have wk : ∀ {o n v : Nat}, o + 8 + n ≤ frameBytes → 0 < n → WordAt m.dmem (c.slot o) n v →
      WordAt st2.data.dmem (c.slot o) n v := fun hle' hn hw' ↦
    wordAt_keep hw' fun p hp ↦ hkeepF p (E3.slot_above hnw hle' hn hp)
  exact cont st2 hpc2 σ' hm' tb' ⟨h.on0, h.iter0, hon, Step.trans h.on0 h.on h.step hstep,
    fun p hp ↦ (hkeepF p (E3.local_above hnw hp)).trans (h.keeps p hp),
    wk (by decide) (by decide) h.count, h.same, wk (by decide) (by decide) h.o3,
    wk (by decide) (by decide) h.modeByte⟩ hret hsv hkeepF

end

end ProverX64V3Clmul.Execute.WalkMem.E4.Deref
