module

public import ProverX64V3Clmul.Execute.WalkMem.E5.Place.Run
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Heavy
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `walk::<Mem>`'s `KECCAK` handler (x86-64): freeing a held block

The placed write frees the blocks it holds (the cells' `Vec<u32>`, the prior words, `place_value`'s
result) on each of its ways out: after the put loop (6538), after a failed put (8219), after a cell
past `MAX_CELLS` (6085). `PRun.free_leaf`: from the run holding `eb`, a walk's leaf that spills and
calls `free` of one of them, `b`; at the return the run holds the others.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E5.Place

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.WalkMem.E3.Xor (slot_notLim)
open ProverX64V3Clmul.Execute.SegRun (walkResBytes)
open ProverX64V3Clmul.KeccakGkr (Frame not_isNone_of_isSome)

@[expose] public section

variable [Host] {k : Nat} {c : Ctx} {L : Nat} {s0 s : LS} {m0 m : MachineData} {eb : List Region}

/-- A held block is held once: the blocks are apart, none empty. -/
theorem PRun.nodup (h : PRun c s0 L m0 eb s m) : eb.Nodup :=
  h.apart.imp_of_mem fun {a b} ha _ hab he ↦ by
    subst he
    have := (h.temp a ha).1
    unfold Apart at hab
    omega

/-- A temporary block is none of the bytes of the `TABLE` built after the entry. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.TempSafe.not_tableNew {s0 s : LS}
    {m : MachineData} {b : Region} (h : TempSafe c s m b) : b ∉ Hints.tableNew s0.tb s.tb := by
  intro hb
  have h0 : InRange b.1 b.2 b.1 := by simpa using Hints.inRange_off0 (b := b.1) (i := 0) h.1
  cases hs0 : s0.tb with
  | some y => simp [Hints.tableNew, hs0] at hb
  | none =>
    cases hs : s.tb with
    | none => simp [Hints.tableNew, hs0, hs] at hb
    | some x =>
      simp only [Hints.tableNew, hs0, hs] at hb
      exact (h.2 b.1 h0).2.2.1 (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
        (.inr ⟨x, hs, b, hb, h0⟩))))))))))))

/-- **A temporary block after a call that took back another one**: memory mapped as before, the
runtime's new state owning none of its bytes. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.TempSafe.of_frame {s : LS} {m m' : MachineData}
    {b : Region} (h : TempSafe c s m b) {σ' : RtState} {W G : BitVec 64 → Prop}
    (hF : Frame c.rt s.σ σ' W G m m') (hG : ∀ p, InRange b.1 b.2 p → ¬ G p) :
    TempSafe c { s with σ := σ' } m' b := by
  refine ⟨h.1, fun p hp ↦ ?_⟩
  obtain ⟨hm, ho, hR, hreg, hc, hst⟩ := h.2 p hp
  refine ⟨hF.kept_at hm ho (hG p hp), fun h1 ↦ ?_, hR, hreg, hc, hst⟩
  rcases hF.2.2.2.2.1 p h1 with h2 | h2 | h2
  · exact ho h2
  · exact not_isNone_of_isSome hm h2
  · exact hG p hp h2

/-- **`free` of a temporary block from a walk's leaf**: from the loop at `s` at `m`, a step from
the entry handing out `eb`, a leaf that spilled frame bytes `lim` (off the locals) and calls `free`
with RDI a temporary block `b` of `eb` (held once): at `free`'s return (`i`), the loop at `s` with
the runtime's new state, the step handing out `eb.erase b`; the locals kept, the callee-saved
registers as at the call, the frame above `R` as at the call and, off `lim`, as at `m`, the bytes of
the other temporary blocks apart from `b` as at `m`, and the result's as at the call. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.On.free_leaf (hfree : FreeSpec c.rt c.S) (h0 : On c s0 L m0) (hon : On c s L m)
    (hst : Step c s0 s eb m0 m) {ex : List Region} {ro : List Nat} {ret : BitVec 64}
    (hwf : (c.env m ex ro ret).WFRo) {S : SState} {st1 : MachineState}
    (hm : Match (c.env m ex ro ret) S st1.data) (hrsp : S.reg .rsp = some (.ptr 0 0))
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true)
    (hok : frameFree false ro lim = true) (hl0 : ∀ q ∈ lim, q.1 = 0 ∧ q.2.2 ≤ frameBytes)
    {i : Nat} (hpc : Stop.Ok (c.env m ex ro ret) k st1 (.call "free" i)) {b : Region}
    (hb : b ∈ eb) (hT : TempSafe c s m b) (hbnw : NoWrap b.1 b.2) (hbe : b ∉ eb.erase b)
    (hrdi : reg st1.data .rdi = b.1) {R : MachineState → Prop}
    (cont : ∀ (st2 : MachineState) (σ' : RtState), st2.pc = Host.addrOf (k + i) →
      On c { s with σ := σ' } L st2.data → Step c s0 { s with σ := σ' } (eb.erase b) m0 st2.data →
      KeepsLocals c false m st2.data →
      (∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r) →
      (∀ p, InRange c.R walkFrame p → st2.data.dmem.get? p = st1.data.dmem.get? p) →
      (∀ p, InRange c.R walkFrame p → ¬ limW (c.env m ex ro ret) lim p →
        st2.data.dmem.get? p = m.dmem.get? p) →
      (∀ b' : Region, TempSafe c s m b' → NoWrap b'.1 b'.2 → Apart b'.1 b'.2 b.1 b.2 →
        TempSafe c { s with σ := σ' } st2.data b' ∧
          ∀ p, InRange b'.1 b'.2 p → st2.data.dmem.get? p = m.dmem.get? p) →
      (∀ p, InRange c.res walkResBytes p → st2.data.dmem.get? p = st1.data.dmem.get? p) →
      Eventually (step1 Host.exe) R st2) :
    Eventually (step1 Host.exe) R st1 := by
  have H := hon.held
  have hdf1 : st1.data.df = false := hm.df.trans hon.df
  obtain ⟨hsl, hce⟩ := hon.spillLeaf_of_match hwf hm hrsp hw hok hl0 hdf1
  have hsl' := hsl
  obtain ⟨hk1, W1, hs1, hW1⟩ := hsl'
  have P1 := hon.memCallPre hce.1 hce.2 hk1 hs1 fun p hp ↦ ⟨.inl (hW1 p hp).1, (hW1 p hp).2.1⟩
  have hlive : (reg st1.data .rdi, b.2) ∈ s.σ.live := by rw [hrdi]; exact hst.eb_live hb
  obtain ⟨-, -, hb0⟩ := P1.rt.2.2.1.2.2 _ hlive
  have hmap : Mapped st1.data.dmem (reg st1.data .rdi) b.2 := fun j hj ↦ by
    rw [hrdi]; exact hk1 _ (hT.2 _ (Hints.inRange_off0 hj)).1
  have hnw1 : NoWrap (reg st1.data .rdi) b.2 := by rw [hrdi]; exact hbnw
  have hoff : ∀ i < b.2, ¬ scratchRet st1.data c.S (reg st1.data .rdi + BitVec.ofNat 64 i) := fun i hi hs ↦ by
    rw [hrdi] at hs
    refine (hT.2 _ (Hints.inRange_off0 hi)).2.2.2.2.2 ?_
    unfold scratchRet at hs
    rwa [hce.1, show c.R - 8#64 - BitVec.ofNat 64 c.S = c.R - BitVec.ofNat 64 (c.S + 8) from by
      rw [Nat.add_comm, BitVec.ofNat_add]; exact BitVec.sub_sub _ _ _] at hs
  refine call_leaf hpc (hfree s.σ b.2) ⟨⟨P1.rt, .inr ⟨hlive, hmap, hnw1, hoff⟩⟩, (by call_rule hce.2)⟩
    fun st2 hpc2 hrsp2 ⟨⟨σ', hpost⟩, hdf2⟩ ↦ ?_
  rcases hpost with ⟨h0', -⟩ | ⟨-, hpost, hl⟩
  · exact absurd h0' hb0.1
  rw [hrdi] at hpost hl
  have hrsp2' : rspOf st2.data = c.R := by rw [hrsp2, hce.1]; exact BitVec.sub_add_cancel _ _
  have F2 : Frame c.rt s.σ σ' (scratch st1.data c.S) (InRange b.1 b.2) st1.data st2.data :=
    Frame.of_postRel hpost fun _ h ↦ h
  obtain ⟨hon2, kl2⟩ := hon.of_free hsl hce.1 hT.tempOff hT.1 F2 hl hrsp2' hdf2
  have hst1 : Step c s0 s eb m0 st1.data := Step.of_spill hst hon hsl
  have hst2 : Step c s0 { s with σ := σ' } (eb.erase b) m0 st2.data := by
    refine Step.free h0 hst1 hb hT.1 ?_ hce.1 F2 hl
    simp only [List.mem_append, not_or]
    exact ⟨⟨TempSafe.not_block hT, TempSafe.not_tableNew hT⟩, hbe⟩
  -- The frame above `R`: neither the callee's stack nor the block.
  have hfr : ∀ p, InRange c.R walkFrame p → st2.data.dmem.get? p = st1.data.dmem.get? p := by
    intro p hp
    obtain ⟨hf, hnS⟩ := hon.above_R hp
    obtain ⟨hmp, hop⟩ := H.frame_mapped hf
    exact F2.get_eq hop (fun hw' ↦ hnS (scratch_callee' hce.1 hw'))
      (fun hb' ↦ (hT.2 p hb').2.2.2.1 ⟨c.frameReg, List.mem_append_left _ List.mem_cons_self, hf⟩)
      (hk1 p hmp)
  have hsL : SameOutside m.dmem st1.data.dmem (limW (c.env m ex ro ret) lim) :=
    hm.sameOutside_within hwf hw
  have hfr' : ∀ p, InRange c.R walkFrame p → ¬ limW (c.env m ex ro ret) lim p →
      st2.data.dmem.get? p = m.dmem.get? p := fun p hp hnl ↦ (hfr p hp).trans (hsL p hnl)
  obtain ⟨W', F1, -⟩ := hon.spill_frame (Frame.refl (W := fun _ ↦ False) (G := fun _ ↦ False)
    hon.rt) (fun _ h ↦ h.elim) hsl
  -- The result: data memory none of the runtime's, off the callee's stack and the block.
  have hres : ∀ p, InRange c.res walkResBytes p → st2.data.dmem.get? p = st1.data.dmem.get? p := by
    intro p hp
    have hr : (c.res, walkResBytes) ∈ c.fixedRegs := by simp [Ctx.fixedRegs]
    have hrt : (c.res, walkResBytes) ∈ c.fixedRegs.tail := by simp [Ctx.fixedRegs]
    have hop : ¬ s.σ.own p := H.notOwned p ⟨_, List.mem_append_left _ hr, hp⟩
    have hmp : (m.dmem.get? p).isSome := by
      have := H.mapped _ hr _ hp
      rwa [ProverX64V3Clmul.Execute.SegWalk.base_off] at this
    refine F2.get_eq hop (fun hsc ↦ not_inRange_of_apart (H.stack.1 _ (List.mem_append_right _ hrt))
      (hon.fixed_noWrap hr) hon.stack_noWrap.1 hp (scratch_callee' hce.1 hsc))
      (fun hb' ↦ (hT.2 p hb').2.2.2.1 ⟨_, List.mem_append_left _ hr, hp⟩) (hk1 p hmp)
  refine cont st2 σ' hpc2 hon2 hst2 kl2 (fun r hr ↦ hpost.1.1 r hr) hfr hfr' (fun b' hT' hnw' hap ↦ ?_) hres
  have h1 : TempSafe c { s with σ := s.σ } st1.data b' := TempSafe.of_frame hT' F1 fun _ _ h ↦ h
  refine ⟨TempSafe.of_frame h1 F2 fun p hp hpb ↦ not_inRange_of_apart hap hnw' hbnw hp hpb,
    fun p hp ↦ ?_⟩
  obtain ⟨hmp, hop, -, hreg, -, hstk⟩ := hT'.2 p hp
  refine (F2.get_eq hop (fun hsc ↦ hstk ?_)
    (not_inRange_of_apart hap hnw' hbnw hp) (hk1 p hmp)).trans (hsL p fun hl ↦ hreg ?_)
  · exact scratch_callee' hce.1 hsc
  · exact ⟨c.frameReg, List.mem_append_left _ List.mem_cons_self,
      (hon.opScratch_of_free hok (List.all_eq_true.2 fun q hq ↦ by simp [(hl0 q hq).1]) hl).1⟩

/-- **`free` of a held block from a walk's leaf**: `On.free_leaf` for the run holding `eb`, the leaf
missing the fixed slots; the run holds `eb.erase b`. -/
theorem PRun.free_leaf (hfree : FreeSpec c.rt c.S) (h0 : On c s0 L m0)
    (h : PRun c s0 L m0 eb s m) {ex : List Region} {ro : List Nat} {ret : BitVec 64}
    (hwf : (c.env m ex ro ret).WFRo) {S : SState} {st1 : MachineState}
    (hm : Match (c.env m ex ro ret) S st1.data) (hrsp : S.reg .rsp = some (.ptr 0 0))
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true)
    (hok : frameFree false ro lim = true) (hl0 : ∀ q ∈ lim, q.1 = 0 ∧ q.2.2 ≤ frameBytes)
    (hmiss : [(20, 4), (72, 8), (1232, 8), (1264, 8)].all (fun on ↦ lim.all fun q ↦
      decide (q.2.2 ≤ on.1 + 8) || decide (on.1 + 8 + on.2 ≤ q.2.1)) = true)
    {i : Nat} (hpc : Stop.Ok (c.env m ex ro ret) k st1 (.call "free" i)) {b : Region}
    (hb : b ∈ eb) (hrdi : reg st1.data .rdi = b.1) {R : MachineState → Prop}
    (cont : ∀ (st2 : MachineState) (σ' : RtState), st2.pc = Host.addrOf (k + i) →
      PRun c s0 L m0 (eb.erase b) { s with σ := σ' } st2.data →
      (∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r) →
      (∀ p, InRange c.R walkFrame p → st2.data.dmem.get? p = st1.data.dmem.get? p) →
      (∀ {o n v : Nat}, o + 8 + n ≤ frameBytes → 0 < n →
        lim.all (fun q ↦ decide (q.2.2 ≤ o + 8) || decide (o + 8 + n ≤ q.2.1)) = true →
        WordAt m.dmem (c.slot o) n v → WordAt st2.data.dmem (c.slot o) n v) →
      (∀ b' ∈ eb.erase b, ∀ p, InRange b'.1 b'.2 p → st2.data.dmem.get? p = m.dmem.get? p) →
      (∀ p, InRange c.res walkResBytes p → st2.data.dmem.get? p = st1.data.dmem.get? p) →
      Eventually (step1 Host.exe) R st2) :
    Eventually (step1 Host.exe) R st1 := by
  have hnw := h.on.frame_noWrap
  have hb0' : (c.env m ex ro ret).regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have hl0' : lim.all (fun q ↦ q.1 == 0) = true :=
    List.all_eq_true.2 fun q hq ↦ by simp [(hl0 q hq).1]
  refine On.free_leaf hfree h0 h.on h.step hwf hm hrsp hw hok hl0 hpc hb (h.temp b hb) (h.nowrap b hb)
    h.nodup.not_mem_erase hrdi fun st2 σ' hpc2 hon2 hst2 kl2 hsv hfr hfr' htmp hres ↦ ?_
  have keep : ∀ {o n v : Nat}, o + 8 + n ≤ frameBytes → 0 < n →
      lim.all (fun q ↦ decide (q.2.2 ≤ o + 8) || decide (o + 8 + n ≤ q.2.1)) = true →
      WordAt m.dmem (c.slot o) n v → WordAt st2.data.dmem (c.slot o) n v := fun hle hn hmi hwd ↦
    wordAt_keep hwd fun p hp ↦ hfr' p (E3.slot_above hnw hle hn hp)
      (slot_notLim hb0' hnw hl0' hle hn hmi hp)
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hmiss
  obtain ⟨m20, m72, m1232, m1264⟩ := hmiss
  have hoth : ∀ b' ∈ eb.erase b, TempSafe c { s with σ := σ' } st2.data b' ∧
      ∀ p, InRange b'.1 b'.2 p → st2.data.dmem.get? p = m.dmem.get? p := fun b' hb' ↦ by
    have hb'e := List.mem_of_mem_erase hb'
    have hne : b' ≠ b := fun he ↦ h.nodup.not_mem_erase (he ▸ hb')
    exact htmp b' (h.temp b' hb'e) (h.nowrap b' hb'e) (pairwise_apart h.apart hb'e hb hne)
  exact cont st2 σ' hpc2 ⟨hon2, hst2, fun p hp ↦ (kl2 p (.inl hp)).trans (h.keeps p hp),
    keep (by decide) (by decide) m20 h.pc, keep (by decide) (by decide) m72 h.program,
    keep (by decide) (by decide) m1232 h.steps, keep (by decide) (by decide) m1264 h.count,
    fun b' hb' ↦ (hoth b' hb').1, fun b' hb' ↦ h.nowrap b' (List.mem_of_mem_erase hb'),
    h.apart.sublist List.erase_sublist⟩ hsv hfr keep (fun b' hb' ↦ (hoth b' hb').2) hres

end

#guard_axioms ProverX64V3Clmul.Execute.WalkMem.On.free_leaf
#guard_axioms PRun.free_leaf

end ProverX64V3Clmul.Execute.WalkMem.E5.Place
