module

public import ProverX64V3Clmul.Execute.WalkMem.E3.Common
public import ProverX64V3Clmul.Execute.WalkMem.MemCall

/-!
# An op handler's cuts: leaves and calls on the `Mem` (x86-64)

`E3.OpRun` (an op handler's cut, entered at `m0` in `s0`) carried across a walk:

- `IterLocals.of_keep`: the iteration's locals stay where their bytes do.
- `OpRun.leaf`: a leaf that wrote only frame bytes off the locals (`frameFree`) and off the
  bytecode count's slot, RSP back at `R`.
- `OpRun.memCall`: a leaf at a call on the `Mem` (`MemCallPre`, `MemCallPost`), the call, and its
  return: the loop with the callee's `Mem`, a `Step` from `m0` handing out the call's blocks.
- `stop_call`: a leaf at a call of a stop entry (`panic_bounds_check`) is `AtStop`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Hints (GPowHdr inRange_off0)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

variable [Host] {c : Ctx} {s s0 : LS} {L : Nat} {m m0 m' : MachineData}

omit [Host] in
/-- **The iteration's locals stay** where their bytes do. -/
theorem IterLocals.of_keep {pc steps fp : Nat} {d d' : DataMem} (h : IterLocals c pc steps fp d)
    (hk : ∀ p, iterBytes c p → d'.get? p = d.get? p) : IterLocals c pc steps fp d' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨h1.of_agree fun i hi ↦ hk _ ?_, h2.of_agree fun i hi ↦ hk _ ?_,
    h3.of_agree fun i hi ↦ hk _ ?_, h4.of_agree fun i hi ↦ hk _ ?_, h5.of_agree fun i hi ↦ hk _ ?_,
    h6.of_agree fun i hi ↦ hk _ ?_, h7.of_agree fun i hi ↦ hk _ ?_, h8.of_agree fun i hi ↦ hk _ ?_⟩
  · exact .inl (inRange_off0 hi)
  · exact .inr (.inl (inRange_off0 hi))
  · exact .inr (.inr (.inl (inRange_off0 hi)))
  · exact .inr (.inr (.inr (.inl (inRange_off0 hi))))
  · exact .inr (.inr (.inr (.inr (.inl (inRange_off0 hi)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl (inRange_off0 hi))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl (inRange_off0 hi)))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (inRange_off0 hi)))))))

/-- The frame slot `o`'s `n` bytes (region `0`'s `[o + 8, o + 8 + n)`) off a leaf's writes `lim`,
the other ranges in their regions: `On.slot_kept`'s check. -/
def slotFree (o n : Nat) (lim : List (Nat × Nat × Nat)) (exs : List Nat) : Bool :=
  lim.all fun q ↦ if q.1 = 0 then decide (q.2.2 ≤ o + 8) || decide (o + 8 + n ≤ q.2.1)
    else decide (q.2.2 ≤ ((fixedSizes ++ exs)[q.1]?).getD 0)

/-- The bytecode count's slot (`1264`) off a leaf's writes. -/
abbrev countFree (lim : List (Nat × Nat × Nat)) (exs : List Nat) : Bool := slotFree 1264 8 lim exs

/-- **A leaf keeps the cut**: from `OpRun` at `m`, a leaf of a walk in `c.env m ex ro ret` whose
writes `lim` are frame bytes off the locals (`frameFree`) and off the bytecode count's slot
(`countFree`), RSP back at `R`, is at the cut again, the loop in the same state. -/
theorem E3.OpRun.leaf (h : E3.OpRun c s0 L m0 s m) {ex : List Region} {ro : List Nat}
    {ret : BitVec 64} (hwf : (c.env m ex ro ret).WFRo) {S : SState}
    (hm : Match (c.env m ex ro ret) S m') (hrsp : S.reg .rsp = some (.ptr 0 8))
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true)
    (hok : frameFree false ro lim = true) (hro : 0 ∉ ro)
    (hcnt : countFree lim (ex.map (·.2)) = true) : E3.OpRun c s0 L m0 s m' := by
  obtain ⟨hon, hkl, -⟩ := h.on.leaf hwf hm hrsp hw hok
  have hk : Kept m.dmem m'.dmem := hm.kept_ro hwf
  have hs := hm.sameOutside_within hwf hw
  have hok' := h.on.spills_ok (ex := ex) (ret := ret) hok
  refine ⟨hon, h.step.then_fixed h.on hk hs fun p hp ↦ c.frame_or_name (hok' p hp).1.1,
    fun p hp ↦ (hkl p (.inl hp)).trans (h.keeps p hp),
    h.iter.of_keep fun p hp ↦ hkl p (.inr (.inl hp)), ?_⟩
  exact h.on.slot_kept hwf hm hw hro (o := 1264) (n := 8) (by decide) (by decide) hcnt h.count

omit [Host] in
/-- **A local's byte is above `R`**, in the frame the loop's callees keep. -/
theorem locals_walkFrame (hnw : NoWrap (c.R - 8#64) frameBytes) {p : BitVec 64}
    (hp : slotBytes c p ∨ iterBytes c p ∨ (false ∧ hintLoopBytes c p)) :
    InRange c.R walkFrame p := by
  obtain ⟨r, hr, h1, h2⟩ := local_range (hl := false) hnw hp
  have hle := localRanges_le false r hr
  have h8 : ∀ r ∈ localRanges false, 8 ≤ r.1 := by decide
  have h8r := h8 r hr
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
  rw [Runtime.inRange_iff (by omega)]; omega

omit [Host] in
/-- **A frame slot is above `R`**, in the frame the loop's callees keep. -/
theorem slot_walkFrame (hnw : NoWrap (c.R - 8#64) frameBytes) {o n : Nat} (hle : o + n ≤ walkFrame)
    (hn : 0 < n) {p : BitVec 64} (hp : InRange (c.slot o) n p) : InRange c.R walkFrame p := by
  have hF : frameBytes = 2696 := rfl
  have hW : walkFrame = 2688 := rfl
  have ha : c.slot o = c.R - 8#64 + BitVec.ofNat 64 (o + 8) := by simpa using c.slot_add o 0
  unfold NoWrap at hnw
  have hta : (c.slot o).toNat = (c.R - 8#64).toNat + (o + 8) := by
    rw [ha, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := o + 8) (by omega),
      Nat.mod_eq_of_lt (by omega)]
  have hR8 : (c.R - 8#64).toNat + 8 = c.R.toNat := by
    have : c.R = c.R - 8#64 + 8#64 := (BitVec.sub_add_cancel _ _).symm
    rw [this, BitVec.toNat_add]
    simp only [BitVec.sub_add_cancel]
    have h8' : (8#64).toNat = 8 := rfl
    rw [h8']
    omega
  rw [Runtime.inRange_iff (by rw [hta]; omega), hta] at hp
  rw [Runtime.inRange_iff (by omega)]; omega

/-- **A call on the `Mem` from a cut**: from `OpRun` at `m` (the loop at `s`, entered at `m0` in
`s0`), a leaf of a walk in `c.env m ex ro ret` at a call of `l` (RSP `R - 8`), whose writes `lim`
are the return address and frame bytes off the locals (`frameFree`) and the bytecode count's slot
(`countFree`); `l`'s contract, whose precondition `MemCallPre` gives and whose postcondition is a
`MemCallPost` to `x'` writing `Wc` (frame bytes off what `Held` reads and the locals) and handing out
`eb`. Then the machine reaches a stop, or the call's return with the loop at `s` but the
callee's runtime, `Mem`, headers and `TABLE`: `On`, a `Step` from `m0` handing out `eb`, the fixed
locals, the iteration's and the bytecode count's slot kept, the call's result, the frame above
`R` as the leaf left it but for `Wc`, the callee-saved registers. -/
theorem E3.OpRun.memCall (h0 : On c s0 L m0) (h : E3.OpRun c s0 L m0 s m) {k : Nat}
    {ex : List Region} {ro : List Nat} {ret : BitVec 64} (hwf : (c.env m ex ro ret).WFRo)
    {S : SState} {st1 : MachineState} (hm1 : Match (c.env m ex ro ret) S st1.data)
    (hrsp1 : S.reg .rsp = some (.ptr 0 0)) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin S lim = true) (hok : frameFree false ro lim = true) (hro : 0 ∉ ro)
    (hcnt : countFree lim (ex.map (·.2)) = true) {l : Label} {i : Nat}
    (hpc : Stop.Ok (c.env m ex ro ret) k st1 (.call l i))
    {P : MachineData → Prop} {Q : MachineData → MachineData → Prop}
    (hspec : SpecOrStop (Kraken.label! l) P Q)
    (hP : MemCallPre c.rt c.S s.σ c.ma s.hm s.mem s.tb st1.data → P st1.data)
    {x' : ProverAsm.Model.Execute.Mem GPow} {Wc : BitVec 64 → Prop} {eb : List Region}
    {rt : MemHdrs → MachineData → Prop}
    (hQ : ∀ m', Q st1.data m' →
      MemCallPost c.rt c.S s.σ c.ma s.hm s.mem s.tb x' Wc eb rt st1.data m')
    (hWc : ∀ p, Wc p → InRange (c.R - 8#64) frameBytes p ∧ ¬ HeldReads c s p ∧ ¬ slotBytes c p ∧
      ¬ iterBytes c p ∧ ¬ InRange (c.slot 1264) 8 p)
    (hbaby : BabyBlocksPos) {R : MachineState → Prop}
    (hstop : ∀ st, AtStop st → Eventually (step1 Host.exe) R st)
    (cont : ∀ st2 : MachineState, st2.pc = Host.addrOf (k + i) →
      ∀ (σ' : RtState) (hm' : MemHdrs) (tb' : Option GPowHdr),
      On c { s with σ := σ', mem := x', hm := hm', tb := tb' } L st2.data →
      Step c s0 { s with σ := σ', mem := x', hm := hm', tb := tb' } eb m0 st2.data →
      KeepsSlots c m0 st2.data → IterLocals c s0.r.pc s0.r.steps s0.r.fp st2.data.dmem →
      WordAt st2.data.dmem (c.slot 1264) 8 (s0.r.bytecodeCount s0.r.pc - 1) → rt hm' st2.data →
      (∀ p, InRange c.R walkFrame p → ¬ Wc p → st2.data.dmem.get? p = st1.data.dmem.get? p) →
      (∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r) →
      Eventually (step1 Host.exe) R st2) :
    Eventually (step1 Host.exe) R st1 := by
  obtain ⟨hk, hs, hW, hkl⟩ := h.on.leafW hwf hm1 hw hok
  have hnw := h.on.frame_noWrap
  have hb0 : (c.env m ex ro ret).regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have hrsp : rspOf st1.data = c.R - 8#64 := by
    show st1.data.regs.get64 .rsp = _
    rw [hm1.regs .rsp _ hrsp1]
    exact (eval_ptr hb0 0).trans (by simp)
  have hdf : st1.data.df = false := hm1.df.trans h.on.df
  have hpre := h.on.memCallPre hrsp hdf hk hs fun p hp ↦ ⟨(hW p hp).1, (hW p hp).2.1⟩
  have hcount1 : WordAt st1.data.dmem (c.slot 1264) 8 (s0.r.bytecodeCount s0.r.pc - 1) :=
    h.on.slot_kept hwf hm1 hw hro (o := 1264) (n := 8) (by decide) (by decide) hcnt h.count
  refine call_leafS hpc hspec (hP hpre) (fun st2 hpc2 hrsp2 hQ2 ↦ ?_) hstop
  have hrsp2' : rspOf st2.data = c.R := by rw [hrsp2, hrsp]; exact BitVec.sub_add_cancel _ _
  have hsaved : ∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r := by
    obtain ⟨-, _, _, _, hrp, -⟩ := hQ _ hQ2
    exact fun r hr ↦ hrp.1.1 r hr
  obtain ⟨σ', hm', tb', hon2, hstep2, hret, hkeep⟩ := h.on.of_memCall hrsp hk hs hW (hQ _ hQ2)
    (fun p hp ↦ ⟨(hWc p hp).1, (hWc p hp).2.1, (hWc p hp).2.2.1⟩) hrsp2' hbaby
  have hloc : ∀ p, slotBytes c p ∨ iterBytes c p ∨ (false ∧ hintLoopBytes c p) → ¬ Wc p →
      st2.data.dmem.get? p = m.dmem.get? p := fun p hp hc ↦
    (hkeep p (locals_walkFrame hnw hp) hc).trans (hkl p hp)
  refine cont st2 hpc2 σ' hm' tb' hon2 (Step.trans h0 h.on h.step hstep2)
    (fun p hp ↦ (hloc p (.inl hp) fun hc ↦ (hWc p hc).2.2.1 hp).trans (h.keeps p hp))
    (h.iter.of_keep fun p hp ↦ hloc p (.inr (.inl hp)) fun hc ↦ (hWc p hc).2.2.2.1 hp)
    (hcount1.of_agree fun j hj ↦ hkeep _ (slot_walkFrame hnw (by decide) (by decide) (inRange_off0 hj))
      fun hc ↦ (hWc _ hc).2.2.2.2 (inRange_off0 hj)) hret hkeep hsaved

/-- **A call of a stop entry** (`panic_bounds_check`) is at a stop. -/
theorem stop_call {env : Env} {k : Nat} {st : MachineState} {l : Label} {i : Nat}
    (hpc : Stop.Ok env k st (.call l i)) (hl : l ∈ stopEntries) : AtStop st :=
  ⟨l, hl, hpc.1⟩

end

end ProverX64V3Clmul.Execute.WalkMem
