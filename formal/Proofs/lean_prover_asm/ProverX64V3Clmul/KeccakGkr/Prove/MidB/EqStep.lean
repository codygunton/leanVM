module

public import ProverX64V3Clmul.KeccakGkr.Prove.MidState
public import ProverX64V3Clmul.KeccakGkr.Prove.EqCall
public import ProverX64V3Clmul.KeccakGkr.Prove.TailLayer
public import ProverAsm.Heavy

/-!
# `Witness::prove`'s `eq_table(&segment)` (x86-64)

From `c1658` (`P1666`) to `eq_table`'s return (`c1664`, `P1664`): `eq_table(&mut eq, segment,
seg_log)` through the dispatch (`EqTab.EqTableSpec`), the run once the transcript's proof grew
(`RunT`) across it with `eq`'s buffer a new block holding `eqSegM`.

- `RunT.dispatch`: the run across a dispatch from the frame that hands out one new block;
- `RunT.rdArea`, `RunT.frameArea`, `RunT.blockArea`, `area_zero`: the `FillTab.Area`s at a call
  from the frame: read bytes, frame bytes, bytes of a block of the run, no bytes;
- `eq_step`: `EqStepStmt`.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier LeanVM.Protocol.Compile
open ProverAsm.Statement (SliceAt F192At)
open ProverX64V3Clmul.Mle.FillTab (Disp DispAt)
open ProverX64V3Clmul.KeccakGkr.SlotWeights (Frame.drop_born Frame.drop_gift)

/-! ## The run across a dispatch that hands out a block -/

public section

variable [Kraken.Labels] {c : Call} {lines : Nat → BitVec 64 × Nat} {bl : List Region}
  {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σc : RtState} {d : MachineData}

omit [Kraken.Labels] in
/-- A byte the run may hand out was the runtime's, unmapped, an old line's or the proof's old
block's at the entry. -/
theorem prov_cases {p : BitVec 64} (hp : Prov c p) :
    c.σ.own p ∨ (c.m0.dmem.get? p).isNone ∨ (oldLine c p ∨ ProofB c p) := by
  rcases hp with h' | h' | h' | h'
  · exact .inl h'
  · exact .inr (.inl h')
  · exact .inr (.inr (.inl h'))
  · exact .inr (.inr (.inr h'))

/-- **The run across a dispatch** (`eq_table`) called from `d` (RSP `2000` below the entry's): its
effect a `Frame` that writes the callee's stack, `W` (on the call's stack) and the bytes the
dispatch may write, and gives back the current scratch lines; the live blocks of positive size kept
but those lines; the dispatch's shared memory again with the lines `lines'`; the workers' array
unchanged. The run's blocks, of positive size, stay; the new block `nb`, live, its bytes the
runtime's or unmapped at the call and none of the new lines', joins them. -/
theorem RunT.dispatch (he : Entry c) (h : RunT c lines bl sp pf pv σc d)
    (hr : rspOf d = rspOf c.m0 - BitVec.ofNat 64 2000) {σ2 : RtState} {d' : MachineData}
    {W : BitVec 64 → Prop}
    (hf : Frame c.rt σc σ2 (fun p ↦ scratch d c.S p ∨ W p ∨ c.X.W lines d.dmem p)
      (fun p ↦ ∃ i < c.X.T, InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 p) d d')
    (hW : ∀ p, W p → scratchRet c.m0 c.n p)
    (hkeep : ∀ b ∈ σc.live, 0 < b.2 → (∀ i < c.X.T, b ≠ lineBlock (lines i)) → b ∈ σ2.live)
    {lines' : Nat → BitVec 64 × Nat} (hdisp : DispAt c.X σ2 lines' d'.dmem)
    (hnew : ∀ i < c.X.T, ∀ p, InRange (lineBlock (lines' i)).1 (lineBlock (lines' i)).2 p →
      σc.own p ∨ (d.dmem.get? p).isNone ∨ c.X.W lines d.dmem p)
    (hsi : 2 ≤ c.X.T → CallSince c.X.T c.X.p c.X.wp [] σc lines d.dmem σ2 lines' d'.dmem)
    (hnl : ∀ b ∈ σ2.live, b ∉ σc.live → ∀ p, InRange b.1 b.2 p → RtMem σc c.X.T lines d.dmem p)
    (hpos : ∀ b ∈ bl, 0 < b.2) {nb : Region} (hnbl : nb ∈ σ2.live)
    (hnbB : ∀ p, InRange nb.1 nb.2 p → σc.own p ∨ (d.dmem.get? p).isNone)
    (hnbL : ∀ i < c.X.T, ∀ p, InRange (lineBlock (lines' i)).1 (lineBlock (lines' i)).2 p →
      ¬InRange nb.1 nb.2 p) :
    RunT c lines' (nb :: bl) sp pf pv σ2 d' := by
  have hla := h.frame.2.2.1
  have hfc : ∀ q, c.X.Fixed d'.dmem q → c.X.Fixed d.dmem q := fun _ ↦
    Disp.fixed_since fun hT ↦ .of_since (hsi hT) h.disp.thr
  have hcurS : ∀ p, (∃ i < c.X.T, InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 p) →
      c.X.Shared lines d.dmem p := fun p hp ↦ .inl (.inr (.inr hp))
  have hcur : ∀ p, (∃ i < c.X.T, InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 p) →
      Prov c p := fun p ⟨i, hi, hin⟩ ↦ h.linesFrom i hi p hin
  -- A new line's byte: the runtime's or unmapped at the call, or a current line's.
  have hnew' : ∀ i < c.X.T, ∀ p, InRange (lineBlock (lines' i)).1 (lineBlock (lines' i)).2 p →
      (σc.own p ∨ (d.dmem.get? p).isNone) ∨
        ∃ j < c.X.T, InRange (lineBlock (lines j)).1 (lineBlock (lines j)).2 p :=
    fun i hi p hp ↦ by
    by_cases hT : 2 ≤ c.X.T
    · rcases ((hsi hT).lines i hi p hp).elim id fun ⟨_, hb, _⟩ ↦ absurd hb List.not_mem_nil with h' | h' | h'
      · exact .inl (.inl h')
      · exact .inl (.inr h')
      · exact .inr h'
    rcases hnew i hi p hp with h' | h' | h'
    · exact .inl (.inl h')
    · exact .inl (.inr h')
    · rcases Disp.shared_iff.mp (show c.X.Shared lines d.dmem p from .inl h') with hfx | hl
      · exact absurd ((Disp.fixed_congr (fun h ↦ absurd h hT) p).mpr hfx) (hdisp.linesApart i hi p hp)
      · exact .inr hl
  -- A shared byte now is a shared one at the call, or a new line's.
  have hsh' : ∀ q, c.X.Shared lines' d'.dmem q → c.X.Shared lines d.dmem q ∨
      ∃ i < c.X.T, InRange (lineBlock (lines' i)).1 (lineBlock (lines' i)).2 q := fun q hq ↦ by
    rcases Disp.shared_iff.mp hq with hq | hq
    · exact .inl (Disp.shared_iff.mpr (.inl (hfc q hq)))
    · exact .inr hq
  -- A byte the runtime owns or that is unmapped at the call is none of the transcript's.
  have hpsOff : ∀ p, (σc.own p ∨ (d.dmem.get? p).isNone) →
      ¬InRange (reg c.m0 .rdx) psSize p ∧ ¬InRegions (hT c pv).blocks p := fun p hp ↦
    ⟨fun hin ↦ he.ps_not_prov hin (h.born hp), fun ⟨q, hq, hin⟩ ↦ by
      have hql := psAt_live h.ps q hq
      rcases hp with hp | hp
      · exact live_not_own hla hql hin hp
      · exact not_isNone_of_isSome (live_mapped hla hql hin) hp⟩
  have hstk : ∀ p, scratchRet c.m0 c.n p →
      ¬InRange (reg c.m0 .rdx) psSize p ∧ ¬InRegions (hT c pv).blocks p := fun p hs ↦
    ⟨fun hin ↦ (he.psBytes_off (.inl hin)).1 hs, fun hin ↦ (hT_blocks hin).elim
      (fun h' ↦ he.prov_off (h.pvFrom p h') hs) fun h' ↦ (he.psBytes_off (.inr h')).1 hs⟩
  refine ⟨Frame.drop_gift (Frame.drop_born ((h.frame.trans hf).mono
      (W' := fun p ↦ (Wr c p ∨ ProofB c p ∨ InRange (reg c.m0 .rdi) 48 p) ∨
        ∃ i < c.X.T, InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 p)
      (fun p hp ↦ ?_) fun _ h ↦ h) fun p hp ↦ .inr
        ((prov_cases (hcur p hp)).imp_right (Or.imp_right .inl)))
      (fun p hp ↦ prov_cases (hcur p hp)),
    fun b hb hp hpf hnl ↦ hkeep b (h.keep b hb hp hpf hnl) hp fun i hi he' ↦
      he.live_not_prov hb hp hpf hnl (h.linesFrom i hi _ (by rw [← he']; exact inRange_first hp)),
    fun b hb hnb p hp ↦ by
      by_cases hc : b ∈ σc.live
      · exact h.newLive b hc hnb p hp
      · rcases hnl b hb hc p hp with h' | h' | h'
        · exact h.born (.inl h')
        · exact h.born (.inr h')
        · exact hcur p h',
    fun b hb ↦ ?_, fun b hb p hp ↦ ?_, hdisp, fun i hi p hp ↦ ?_, fun q hq hs ↦ ?_, ?_, h.pvFrom,
    fun hT ↦ since_trans_give (h.since hT) (hsi hT) fun _ ⟨_, hb, _⟩ ↦ absurd hb List.not_mem_nil⟩
  · -- the writes: the run's, the stack's, the dispatch's
    rcases hp with hp | hp | hp | hp
    · exact .inl hp
    · exact .inl (.inl (.inl (he.scratch_call hr hp)))
    · exact .inl (.inl (.inl (hW p hp)))
    · rcases Disp.W_since h.started hp with hp | hp | hp
      · exact .inl (.inl (.inr (.inr (.inl hp))))
      · exact .inl (.inl (.inr (.inr (.inr (.inl hp)))))
      · exact .inr hp
  · -- the blocks
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨hnbl, fun p hp ↦ h.born (hnbB p hp)⟩
    · exact ⟨hkeep b (h.blocks b hb).1 (hpos b hb)
        (ne_line (hpos b hb) (h.blOff b hb b.1 (inRange_first (hpos b hb))).1), (h.blocks b hb).2⟩
  · -- the blocks are off the shared bytes and the transcript
    rcases List.mem_cons.mp hb with rfl | hb
    · have hbp := hnbB p hp
      refine ⟨fun hs ↦ ?_, (hpsOff p hbp).1, (hpsOff p hbp).2⟩
      rcases hsh' p hs with hs | ⟨i, hi, hin⟩
      · rcases hbp with hbp | hbp
        · exact (h.disp.own p hs).1 hbp
        · exact not_isNone_of_isSome (h.disp.mapped p hs) hbp
      · exact hnbL i hi p hin hp
    · obtain ⟨hsh, hps1, hps2⟩ := h.blOff b hb p hp
      refine ⟨fun hs ↦ ?_, hps1, hps2⟩
      have hl := (h.blocks b hb).1
      rcases hsh' p hs with hs | ⟨i, hi, hin⟩
      · exact hsh hs
      · rcases hnew' i hi p hin with (h' | h') | h'
        · exact live_not_own hla hl hp h'
        · exact not_isNone_of_isSome (live_mapped hla hl hp) h'
        · exact hsh (hcurS p h')
  · -- the new lines' bytes
    rcases hnew' i hi p hp with h' | h'
    · exact h.born h'
    · exact hcur p h'
  · -- the stack and the transcript are off the new shared bytes
    rcases hsh' q hs with hs | ⟨i, hi, hin⟩
    · exact h.stackX q hq hs
    · rcases hnew' i hi q hin with h' | h'
      · rcases hq with hq | hq | hq
        · exact he.prov_off (h.born h') hq
        · exact (hpsOff q h').1 hq
        · exact (hpsOff q h').2 hq
      · exact h.stackX q hq (hcurS q h')
  · -- the transcript
    refine psAt_keep h.ps hf.2.2.2.1 (fun p hp ↦ ?_) fun b hb ↦
      hkeep b (psAt_live h.ps b hb) (psBlocks_pos hb) (ne_line (psBlocks_pos hb)
        (h.stackX b.1 (.inr (.inr ⟨b, hb, inRange_first (psBlocks_pos hb)⟩))))
    have hnS : ∀ p, (InRange (reg c.m0 .rdx) psSize p ∨ InRegions (hT c pv).blocks p) →
        ¬c.X.Shared lines d.dmem p := fun p hp ↦ h.stackX p (.inr hp)
    rcases hp with hp | (hp | hp | hp) | hp | hp
    · exact hpsOff p (.inl hp)
    · exact hstk p (he.scratch_call hr hp)
    · exact hstk p (hW p hp)
    · exact ⟨fun hin ↦ hnS p (.inl hin) (.inl hp), fun hin ↦ hnS p (.inr hin) (.inl hp)⟩
    · exact ⟨fun hin ↦ hnS p (.inl hin) (hcurS p hp), fun hin ↦ hnS p (.inr hin) (hcurS p hp)⟩
    · exact hpsOff p (.inr hp)

end

/-! ## Areas at a call from the frame -/

public section

variable [Kraken.Labels] {c : Call} {lines : Nat → BitVec 64 × Nat} {bl : List Region}
  {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σc : RtState} {d : MachineData}

/-- A read byte, data memory at the entry, is none the run may hand out. -/
theorem rd_not_prov (he : Entry c) {p : BitVec 64} (hp : c.Rd p) (hm : (c.m0.dmem.get? p).isSome) :
    ¬Prov c p := by
  obtain ⟨ho, -, -, -, hbl⟩ := he.rd p hp
  rintro (h' | h' | h' | ⟨b, hb, hin⟩)
  · exact ho h'
  · exact not_unm_of_isSome hm h'
  · exact (he.rdX p hp).1 (.inl (.inr (.inr h')))
  · exact hbl ⟨b, by simp only [PsHeap.blocks, List.mem_append]; exact .inl (.inl hb), hin⟩

/-- **The read bytes keep their values** along the run. -/
theorem RunT.rd_get (he : Entry c) (h : RunT c lines bl sp pf pv σc d) {p : BitVec 64}
    (hp : c.Rd p) (hm : (c.m0.dmem.get? p).isSome) : d.dmem.get? p = c.m0.dmem.get? p := by
  obtain ⟨-, hs0, hop, hps, -⟩ := he.rd p hp
  refine h.get_eq (rd_not_prov he hp hm) (fun hw ↦ ?_) hop hm
  rcases hw with hw | hw | hw
  · exact hs0 hw
  · exact hps hw
  · exact (he.rdX p hp).1 (.inl hw)

/-- A constant along the run. -/
theorem RunT.constAt (he : Entry c) (h : RunT c lines bl sp pf pv σc d) {l : Label} {n v : Nat}
    (hc : ConstAt c.Rd c.m0.dmem l n v) : WordAt d.dmem (addrOf l) n v :=
  hc.1.of_agree fun i hi ↦ h.rd_get he (hc.2.2 i hi) (hc.1.1 i hi)

/-- **Read bytes as a `FillTab.Area`** at a call from the frame. -/
theorem RunT.rdArea (he : Entry c) (h : RunT c lines bl sp pf pv σc d)
    (hr1 : rspOf d = rspOf c.m0 - BitVec.ofNat 64 2000) {a : BitVec 64} {n : Nat}
    (hnw : NoWrap a n)
    (hrd : ∀ i < n, c.Rd (a + BitVec.ofNat 64 i) ∧ (c.m0.dmem.get? (a + BitVec.ofNat 64 i)).isSome) :
    Mle.FillTab.Area c.S σc c.X lines d a n := by
  have hnp : ∀ i < n, ¬Prov c (a + BitVec.ofNat 64 i) := fun i hi ↦
    rd_not_prov he (hrd i hi).1 (hrd i hi).2
  refine ⟨fun i hi ↦ h.mapped (hnp i hi) (hrd i hi).2, hnw,
    fun i hi hs ↦ (he.rd _ (hrd i hi).1).2.1 (scratchRet_call he hr1 hs),
    fun l hl i hi hin ↦ ?_, fun i hi ↦ ⟨fun ho ↦ hnp i hi (h.born (.inl ho)),
      fun hs ↦ (h.shared hs).elim (he.rdX _ (hrd i hi).1).1 (hnp i hi)⟩⟩
  obtain ⟨j, hj, he'⟩ := eq_add_of_inRange hin
  have := (he.rdX _ (hrd j hj).1).2 l hl i hi
  rw [← he'] at this
  exact this (Mle.FillTab.inRange_self _)

/-- A byte that no code writes, data memory at the entry, is none the run may hand out. -/
theorem ro_not_prov {p : BitVec 64} (hp : Ro c p) (hm : (c.m0.dmem.get? p).isSome) : ¬Prov c p := by
  rintro (h' | h' | h' | ⟨b, hb, hin⟩)
  · exact hp.1 h'
  · exact not_unm_of_isSome hm h'
  · exact hp.2.2.2.2.2.1 (.inr (.inr h'))
  · exact hp.2.2.2.2.1 ⟨b, by simp only [PsHeap.blocks, List.mem_append]; exact .inl (.inl hb), hin⟩

/-- **The bytes that no code writes keep their values** along the run. -/
theorem RunT.ro_get (h : RunT c lines bl sp pf pv σc d) {p : BitVec 64} (hp : Ro c p)
    (hm : (c.m0.dmem.get? p).isSome) : d.dmem.get? p = c.m0.dmem.get? p :=
  h.get_eq (ro_not_prov hp hm) (fun hw ↦ hw.elim hp.2.1 fun hw ↦ hw.elim hp.2.2.2.1 hp.2.2.2.2.2.1) hp.2.2.1 hm

/-- **Bytes that no code writes as a `FillTab.AreaRo`** at a call from the frame. -/
theorem RunT.roArea (he : Entry c) (h : RunT c lines bl sp pf pv σc d)
    (hr1 : rspOf d = rspOf c.m0 - BitVec.ofNat 64 2000) {a : BitVec 64} {n : Nat} (hnw : NoWrap a n)
    (hrd : ∀ i < n, Ro c (a + BitVec.ofNat 64 i) ∧ (c.m0.dmem.get? (a + BitVec.ofNat 64 i)).isSome) :
    Mle.FillTab.AreaRo c.S σc c.X lines d a n := by
  have hnp : ∀ i < n, ¬Prov c (a + BitVec.ofNat 64 i) := fun i hi ↦ ro_not_prov (hrd i hi).1 (hrd i hi).2
  refine ⟨fun i hi ↦ h.mapped (hnp i hi) (hrd i hi).2, hnw,
    fun i hi hs ↦ (hrd i hi).1.2.1 (scratchRet_call he hr1 hs), fun l hl i hi hin ↦ ?_,
    fun i hi ↦ ⟨fun ho ↦ hnp i hi (h.born (.inl ho)), fun hw ↦ ?_⟩⟩
  · obtain ⟨j, hj, he'⟩ := eq_add_of_inRange hin
    have := (hrd j hj).1.2.2.2.2.2.2 l hl i hi
    rw [← he'] at this
    exact this (Mle.FillTab.inRange_self _)
  · rcases Disp.W_since h.started hw with hw | hw | ⟨j, hj, hin⟩
    · exact (hrd i hi).1.2.2.2.2.2.1 (.inl hw)
    · exact (hrd i hi).1.2.2.2.2.2.1 (.inr (.inl hw))
    · exact hnp i hi (h.linesFrom j hj _ hin)

/-- **Frame bytes as a `FillTab.Area`** at a call from the frame: region `0`'s bytes from `o`. -/
theorem RunT.frameArea (he : Entry c) (h : RunT c lines bl sp pf pv σc d)
    (hr1 : rspOf d = rspOf c.m0 - BitVec.ofNat 64 2000) {o n : Nat} (ho : 16 ≤ o)
    (hon : o + n ≤ 2008) : Mle.FillTab.Area c.S σc c.X lines d (c.base + BitVec.ofNat 64 o) n := by
  obtain ⟨h1, h2, h3, h4, hn', hS⟩ := he.rsp_toNat
  have hd : (rspOf d).toNat = (rspOf c.m0).toNat - 2000 := by
    rw [hr1, NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat]; omega),
      BitVec.toNat_ofNat]
  have hst : ∀ i < n, scratchRet c.m0 c.n (c.base + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
    fun i hi ↦ by rw [add_add_ofNat]; exact he.frame_stack (by omega)
  have hG : ∀ p, oldLine c p ∨ ProofB c p → ¬scratchRet c.m0 c.n p := fun _ hp ↦
    hp.elim (fun h' ↦ (he.oldLine_off h').1) fun h' ↦ (he.psBytes_off (proofB_ps h')).1
  refine ⟨fun i hi ↦ h.stackMapped he (hst i hi),
    by unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega, fun i hi hs ↦ ?_,
    fun l hl i hi hin ↦ ?_, fun i hi ↦ ⟨Frame.not_own he.rt h.frame hG (hst i hi),
      h.stackX _ (.inl (hst i hi))⟩⟩
  · rw [ProverX64V3Clmul.KeccakGkr.scratchRet_iff (by omega) (by omega), add_add_ofNat,
      toNat_add_ofNat _ _ (by omega)] at hs
    omega
  · obtain ⟨j, hj, he'⟩ := eq_add_of_inRange hin
    rw [add_add_ofNat] at he'
    exact he.rt.2.2.2.2.2 l hl i hi (by rw [he']; exact he.frame_stack (by omega))

/-- **The first `n` bytes of a block of the run as a `FillTab.Area`** at a call from the frame. -/
theorem RunT.blockArea (he : Entry c) (h : RunT c lines bl sp pf pv σc d)
    (hr1 : rspOf d = rspOf c.m0 - BitVec.ofNat 64 2000) {b : Region} (hb : b ∈ bl) {n : Nat}
    (hn : n ≤ b.2) : Mle.FillTab.Area c.S σc c.X lines d b.1 n := by
  have hla := h.frame.2.2.1
  have hl := (h.blocks b hb).1
  have hin : ∀ i < n, InRange b.1 b.2 (b.1 + BitVec.ofNat 64 i) := fun i hi ↦
    inRange_of_lt _ (by omega)
  have hnw := (hla.2.2 b hl).2.1
  refine ⟨fun i hi ↦ live_mapped hla hl (hin i hi), by unfold NoWrap at hnw ⊢; omega,
    fun i hi hs ↦ he.prov_off ((h.blocks b hb).2 _ (hin i hi)) (scratchRet_call he hr1 hs),
    fun l hl' i hi hq ↦ h.frame.2.2.2.2.2.1.2.1 b hl l hl' i hi (by unfold InRange at hq ⊢; omega),
    fun i hi ↦ ⟨live_not_own hla hl (hin i hi), (h.blOff b hb _ (hin i hi)).1⟩⟩

omit [Kraken.Labels] in
/-- **No bytes** are a `FillTab.Area`, at any address. -/
theorem area_zero [Kraken.Labels] {S : Nat} {σ : RtState} {X : Mle.FillTab.Disp} {m : MachineData}
    (a : BitVec 64) : Mle.FillTab.Area S σ X lines m a 0 :=
  ⟨fun _ hi ↦ absurd hi (Nat.not_lt_zero _), by unfold NoWrap; have := a.isLt; omega,
    fun _ hi ↦ absurd hi (Nat.not_lt_zero _), fun _ _ _ _ hq ↦ by unfold InRange at hq; omega,
    fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩

end

/-! ## `eq_table(&segment)`'s call -/

public section

variable [Host]

omit [Host] in
theorem dropCut_1658 : DropCut c1658 := ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩

omit [Host] in
theorem dropCut_1664 : DropCut c1664 := ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩

/-- **`EqStepStmt`**: from `c1658`, `eq_table` on the segment, its buffer a new block of the run
holding `eqSegM`, at `c1664`, or a stop. -/
theorem eq_step : EqStepStmt := by
  intro k c pl g st hp he heq hA
  obtain ⟨hdf, h30, h31, h67, hcv, ⟨a, lines, pv, σc, sp, pf, haeq, haai, hrun, hpos, hdisj, hmv,
    hwh⟩, hseg, hsegLen, hsegCap, -, hpt, hptLen, hcl, hwL, hmu, -, hval⟩ := hA.p
  obtain ⟨h1, h2, h3, h4, hn, hS⟩ := he.rsp_toNat
  have hbase : c.base.toNat + 2016 ≤ 2 ^ 64 := by omega
  refine walkReach hp hA w1658 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ hrs ↦ ?_, trivial⟩
  obtain ⟨r0, rdi, rsi, rdx, cW⟩ := w1658_ok
  let env := c1658.envAt k g st.data
  have hAc := dropCut_1658
  have hBc := dropCut_1664
  have hb0 := drop_region0 (k := k) hAc hA.fixed.base_eq st.data
  have hk1 := hm.kept_ro hA.wf
  have hr1 := drop_rsp hAc hA hm r0
  have hdf1 : st1.data.df = false := hm.df.trans hdf
  have hrun1 := hrun.stackWrite he hk1 (hm.sameOutside_within hA.wf cW) fun p hp ↦
    lim0_stack he hb0 hp
  have hla1 := hrun1.frame.2.2.1
  -- The walk writes the segment's pointer (region offset `16`) only.
  have hlimW : ∀ q ∈ ([(0, 8, 24)] : List (Nat × Nat × Nat)), q.1 = 0 ∧ q.2.2 ≤ 2016 := by decide
  have hs1 := hm.sameOutside_within hA.wf w1658_ww
  set bl := a.taken ++ bl2058 g with hbl
  -- The arguments.
  have hrdi : reg st1.data .rdi = c.base + BitVec.ofNat 64 592 := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ rdi]
    show env.base 0 + BitVec.ofInt 64 592 = _
    rw [Env.base_eq hb0]; rfl
  have hrsi : reg st1.data .rsi = g 36 := hm.regs .rsi _ rsi
  have hrdx : reg st1.data .rdx = BitVec.ofNat 64 (segment c).length :=
    (show reg st1.data .rdx = _ from hm.regs .rdx _ rdx).trans hsegLen
  have hlen5 : (segment c).length ≤ 5 := by rw [length_sampledN]; exact segN_le5 he
  -- The segment: none, or the first `24 · L` bytes of its block, a block of the run.
  have hsegB : 0 < (segment c).length → (g 36, 24 * (g 35).toNat) ∈ bl := fun hl ↦ by
    have h35 : g 35 ≠ 0 := fun h0 ↦ by
      have h := hsegCap.1
      rw [h0] at h
      change (segment c).length ≤ 0 at h
      omega
    refine List.mem_append_right _ ?_
    rw [bl2058, bl2063, bl2066, vecBl_ne h35]
    simp
  have hsegIn : ∀ i < 24 * (segment c).length,
      InRange (g 36) (24 * (g 35).toNat) (BitVec.ofNat 64 (g 36).toNat + BitVec.ofNat 64 i) :=
    fun i hi ↦ by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
      exact inRange_of_lt _ (by have := Nat.mul_le_mul_left 24 hsegCap.1; omega)
  -- Bytes of the run's blocks: kept by the walk.
  have hkB1 : ∀ p, InRegions bl p → st1.data.dmem.get? p = st.data.dmem.get? p :=
    fun p ⟨b, hb, hin⟩ ↦ hs1 p fun hl ↦ he.prov_off ((hrun.blocks b hb).2 p hin)
      (inLim_stack he hb0 hlimW hl)
  have hseg1 : SliceAt 24 8 (F192At (fun _ ↦ True)) st1.data.dmem (g 36).toNat (segment c) :=
    sliceE_agree hseg fun i hi ↦ hkB1 _ ⟨_, hsegB (by omega), hsegIn i hi⟩
  set D := c.X.W lines st1.data.dmem with hD
  have hpre : Mle.EqTab.EqTabPre c.rt c.S c.Sc σc c.X lines D (segment c) st1.data := {
    rt := hrun1.rtPre he hr1
    df := hdf1
    rsp16 := by
      have := he.rsp16
      rw [hr1, NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat]; omega),
        BitVec.toNat_ofNat]
      omega
    hS := by
      have hst := he.eqStack
      have h9 := he.shape.nLog_ge
      unfold Mle.FillTab.stackFor at hst ⊢
      have : Mle.FillTab.levelBytes * ((segment c).length / 10 + 1) ≤
          Mle.FillTab.levelBytes * (c.w.shape.nLog / 10 + 1) :=
        Nat.mul_le_mul_left _ (by have := Nat.div_le_div_right (c := 10) (show
          (segment c).length ≤ c.w.shape.nLog by omega); omega)
      omega
    hSc := he.hSc
    len := by omega
    rdx := hrdx
    rAt := fun i hi ↦ by
      rw [hrsi]
      have := eAt_of_f192At (hseg1.2.2.2 i hi)
      rwa [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
    rA := by
      rw [hrsi]
      rcases Nat.eq_zero_or_pos (segment c).length with hl | hl
      · rw [hl]; exact area_zero _
      · exact hrun1.blockArea he hr1 (hsegB hl) (by have := Nat.mul_le_mul_left 24 hsegCap.1; omega)
    out := by rw [hrdi]; exact hrun1.frameArea he hr1 (by decide) (by decide)
    apOut := by
      rw [hrdi, hrsi]
      rcases Nat.eq_zero_or_pos (segment c).length with hl | hl
      · exact .inr hl
      · -- a frame byte is on the stack, a block's byte is not
        refine .inl (apart_of_bytes (by decide) (by omega) fun i hi hin ↦ ?_)
        obtain ⟨t, ht1, ht2, he'⟩ := frame_of_inRange hin
        have hq := (hrun1.blocks _ (hsegB hl)).2 _ (inRange_of_lt (g 36) (j := i)
          (n := 24 * (g 35).toNat)
          (by have := Nat.mul_le_mul_left 24 hsegCap.1; omega))
        rw [he'] at hq
        exact he.prov_off hq (he.frame_stack (by omega))
    one := hrun1.constAt he he.one
    oneA := (hrun1.rdArea he hr1 he.one.2.1 (constAt_rd he.one)).ro
    s32 := he.s32.1.1.of_agree fun i hi ↦ hrun1.ro_get (he.s32.1.2.2 i hi) (he.s32.1.1.1 i hi)
    s32Al := he.s32.2
    s32A := hrun1.roArea he hr1 he.s32.1.2.1 (constAt_rd he.s32.1)
    s16 := hrun1.constAt he he.s16.1
    s16Al := he.s16.2
    s16A := (hrun1.rdArea he hr1 he.s16.1.2.1 (constAt_rd he.s16.1)).ro
    disp := hrun1.disp
    stack := fun q hq ↦ hrun1.stackX q (.inl (scratchRet_call he hr1 hq))
    there := fun hT ↦ hrun1.there he hT
    dW := fun q hq ↦ hq }
  refine sub_back (.tail _ (.tail _ (.tail _ (.head _)))) hrs hpc ((At2.callS (Stp := ProverX64V3Clmul.Runtime.AllocAbort) hA hm hpc (heq c.S σc lines D (segment c)) hpre rfl
    (σ := []) (res := []) (resM := eqSegRes) (p := 8) (lim := lim0)
    (clim := [cstk, (0, 592, 616)]) (cp := []) (Rc := RcOfT c env) e1664 fun st2 hq ↦ ?_).mono
    fun _ h ↦ h.imp_left fun h ↦ ⟨_, h⟩)
  obtain ⟨hsv, hdf2, -, σ2, buf, hf2, hw0, hw8, hw16, hvals, hbne, hbal, hlive, hown, hkeep, l',
    hdisp, hnew, hnb, hsi, hnl⟩ := hq
  rw [hrdi] at hw0 hw8 hw16 hf2
  set N := 2 ^ (segment c).length with hN
  have hN64 : N < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  -- The ghosts after the call: `eq_table(&segment)`'s `Vec`.
  have hk : ∀ j, j ≠ 90 → j ≠ 91 → j ≠ 92 → gC [] [] eqSegRes env st2.data j = g j :=
    fun j a b c' ↦ gC_keep (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) fun q hq ↦ by
      simp only [eqSegRes, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> intro h <;> simp at h <;> omega
  have hgw : ∀ (j o : Nat), (0, o, j) ∈ eqSegRes →
      gC [] [] eqSegRes env st2.data j = word st2.data.dmem (c.base + BitVec.ofNat 64 o) := by
    intro j o hj
    simp only [eqSegRes, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hj
    have hb0' : env.base 0 = c.base := Env.base_eq hb0
    rcases hj with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
    · show word st2.data.dmem (env.base 0 + BitVec.ofNat 64 592) = _; rw [hb0']
    · show word st2.data.dmem (env.base 0 + BitVec.ofNat 64 600) = _; rw [hb0']
    · show word st2.data.dmem (env.base 0 + BitVec.ofNat 64 608) = _; rw [hb0']
  rw [show c.base + BitVec.ofNat 64 592 + 8#64 = c.base + BitVec.ofNat 64 600 from
    add_add_ofNat _ _ _] at hw8
  rw [show c.base + BitVec.ofNat 64 592 + 16#64 = c.base + BitVec.ofNat 64 608 from
    add_add_ofNat _ _ _] at hw16
  have g90 := (hgw 90 592 (by simp [eqSegRes])).trans (word_of_wordAt hw0)
  have g91 : gC [] [] eqSegRes env st2.data 91 = buf :=
    (hgw 91 600 (by simp [eqSegRes])).trans ((word_of_wordAt hw8).trans (by simp))
  have g92 := (hgw 92 608 (by simp [eqSegRes])).trans (word_of_wordAt hw16)
  set g' := gC [] [] eqSegRes env st2.data
  have hN90 : (g' 90).toNat = N := by rw [g90, toNat_ofNat_lt hN64]
  have hsz : (eqSegM c).size = N := ProverAsm.Mle.eqTable_size _
  have hmL : (eqSegM c).toList.length = N := by rw [Array.length_toList, hsz]
  -- The dispatch's writes and gifts: `eq`'s `Vec` in the frame, outer memory or unmapped.
  let Wx : BitVec 64 → Prop := fun p ↦ InRange (c.base + BitVec.ofNat 64 592) 24 p ∨ D p ∨
    ∃ i < c.X.T, InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 p
  have hDout : ∀ p, D p ∨ (∃ i < c.X.T, InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 p) →
      OutT c p ∨ Unm c.m0 p := fun p hp ↦ by
    rcases hp with hp | ⟨i, hi, hin⟩
    · rcases Disp.W_since hrun1.started hp with h | h | ⟨i, hi, hin⟩
      · exact .inl (.inl (.inr (.inr (.inl h))))
      · exact .inl (.inl (.inr (.inr (.inr (.inl h)))))
      · exact prov_outT (hrun1.linesFrom i hi p hin)
    · exact prov_outT (hrun1.linesFrom i hi p hin)
  have hWx : ∀ p, Wx p → InLim env [cstk, (0, 592, 616)] p ∨ (∃ b ∈ bl, InRange b.1 b.2 p) ∨
      OutT c p ∨ Unm c.m0 p := fun p hp ↦ by
    rcases hp with hp | hp
    · left
      obtain ⟨t, ht1, ht2, rfl⟩ := frame_of_inRange hp
      refine ⟨(0, 592, 616), by simp, c.base, 2016, hb0, ?_, ?_⟩
      · show c.base.toNat + 592 ≤ _
        rw [toNat_add_ofNat _ _ (by omega)]; omega
      · show _ < c.base.toNat + 616
        rw [toNat_add_ofNat _ _ (by omega)]; omega
    · exact .inr (.inr (hDout p hp))
  have hs2 : SameOutside st1.data.dmem st2.data.dmem
      (fun p ↦ σc.own p ∨ scratch st1.data c.S p ∨ Wx p ∨ (st1.data.dmem.get? p).isNone) :=
    hf2.2.2.2.1.mono fun p hp ↦ by
      rcases hp with hp | (hp | hp | hp) | hp | hp
      · exact .inl hp
      · exact .inr (.inl hp)
      · exact .inr (.inr (.inl (.inl hp)))
      · exact .inr (.inr (.inl (.inr (.inl hp))))
      · exact .inr (.inr (.inl (.inr (.inr hp))))
      · exact .inr (.inr (.inr hp))
  -- What the call keeps: frame bytes from `360` off `eq`'s `Vec`, the run's blocks.
  have hkF : ∀ o n, 360 ≤ o → o + n ≤ 2008 → (o + n ≤ 592 ∨ 616 ≤ o) → ∀ p,
      InRange (fa c o) n p → st2.data.dmem.get? p = st.data.dmem.get? p := by
    intro o n ho hon hout p hp
    have hfp : FrameP c p := frameP_of (by omega) hon hp
    refine (hrun1.callKeep he hr1 hs2 (.inl hfp) fun hx ↦ ?_).trans (hs1 p fun hl ↦
      inLim_off he hb0 (o := o) (n := n) (by omega) (fun q hq ↦ by
        simp only [List.mem_singleton] at hq; subst hq; exact ⟨rfl, .inl (by simp only; omega)⟩)
        hp hl)
    have hst := (frameP_bytes he hfp).1
    have nwO : NoWrap (fa c o) n := by unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega
    have nw592 : NoWrap (fa c 592) 24 := by
      unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega
    rcases hx with hx | hx | hx
    · rcases hout with hout | hout
      · exact ProverX64V3Clmul.Runtime.not_inRange_of_apart (fa_apart hbase hout (by omega))
          nwO nw592 hx hp
      · exact ProverX64V3Clmul.Runtime.not_inRange_of_apart (fa_apart hbase (by omega) hon)
          nw592 nwO hp hx
    · exact hrun1.stackX p (.inl hst) (.inl hx)
    · exact hrun1.stackX p (.inl hst) (.inl (.inr (.inr hx)))
  have hkB : ∀ p, InRegions bl p → st2.data.dmem.get? p = st.data.dmem.get? p := by
    intro p hp
    obtain ⟨b, hb, hin⟩ := hp
    refine (hrun1.callKeep he hr1 hs2 (.inr ⟨b, hb, hin⟩) fun hx ↦ ?_).trans
      (hkB1 p ⟨b, hb, hin⟩)
    rcases hx with hx | hx | hx
    · obtain ⟨t, ht1, ht2, rfl⟩ := frame_of_inRange hx
      exact he.prov_off ((hrun1.blocks b hb).2 _ hin) (he.frame_stack (by omega))
    · exact (hrun1.blOff b hb p hin).1 (.inl hx)
    · exact (hrun1.blOff b hb p hin).1 (.inl (.inr (.inr hx)))
  -- The run after the call: `eq`'s buffer a new block in front.
  have hR : RunT c l' ((buf, 24 * N) :: bl) sp pf pv σ2 st2.data :=
    hrun1.dispatch he hr1 (W := InRange (c.base + BitVec.ofNat 64 592) 24) hf2
      (fun p hp ↦ by obtain ⟨t, ht1, ht2, rfl⟩ := frame_of_inRange hp; exact he.frame_stack (by omega))
      hkeep hdisp (fun i hi p hp ↦ (hnew i hi p hp).imp_right (Or.imp_right fun h ↦ .inr (.inr h))) hsi
      (ProverX64V3Clmul.KeccakGkr.SlotWeights.newLive_of hnl hown hnew) hpos hlive
      (fun p hp ↦ by obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hp; exact hown j hj) hnb
  have hNpos : 0 < 24 * N := by positivity
  have hpos2 : ∀ b ∈ (buf, 24 * N) :: bl, 0 < b.2 := fun b hb ↦
    (List.mem_cons.mp hb).elim (fun he' ↦ he' ▸ hNpos) (hpos b)
  have hdisj2 : ((buf, 24 * N) :: bl).Pairwise fun x y ↦ Apart x.1 x.2 y.1 y.2 := by
    refine List.pairwise_cons.mpr ⟨fun b hb ↦ ?_, hdisj⟩
    have hbl1 := (hrun1.blocks b hb).1
    refine apart_of_bytes hNpos (hpos b hb) fun i hi hin ↦ ?_
    have hq : InRange b.1 b.2 (b.1 + BitVec.ofNat 64 i) := inRange_of_lt _ hi
    obtain ⟨j, hj, hpj⟩ := eq_add_of_inRange hin
    rcases hown j hj with ho | hno
    · rw [← hpj] at ho
      exact live_not_own hla1 hbl1 hq ho
    · rw [← hpj] at hno
      exact not_isNone_of_isSome (live_mapped hla1 hbl1 hq) hno
  -- The ghosts the facts name are `g`'s.
  have hbl' : bl2058 g' = bl2058 g := by
    simp only [bl2058, bl2063, bl2066, hk 35 (by decide) (by decide) (by decide),
      hk 36 (by decide) (by decide) (by decide), hk 38 (by decide) (by decide) (by decide),
      hk 39 (by decide) (by decide) (by decide), hk 43 (by decide) (by decide) (by decide)]
  have hsb : eqSegBl g' = [(buf, 24 * N)] := by rw [eqSegBl, g91, hN90]
  have hptB : (g 38, 24 * (g 39).toNat) ∈ bl := by
    have h39 : g 39 ≠ 0 := fun h0 ↦ by
      have := ptLen_bounds he
      have h' := hptLen.2
      rw [h0] at h'
      have := congrArg BitVec.toNat h'
      rw [toNat_ofNat_lt (by omega)] at this
      simp at this
      omega
    refine List.mem_append_right _ ?_
    rw [bl2058, vecBl_ne h39]
    simp
  have hclB : (g 43, 38400) ∈ bl := List.mem_append_right _ (by simp [bl2058, bl2063])
  have hptN : (g 39).toNat = ptLen c := by
    rw [hptLen.2, toNat_ofNat_lt (by have := ptLen_bounds he; omega)]
  refine ⟨callEffT he hA rfl hAc.entry hrun1 hr1 (List.mem_cons_self) (Wx := Wx) hWx hf2.1
      hs2 hsv.1 _ _ fun q ⟨i, hi, h⟩ ↦ hrun1.linesFrom i hi q h,
    fun q hq ↦ (by cases hq), fresh2_none (by rw [hBc.entry.rs]; exact Nat.le_refl _),
    fun q hq ↦ (by rw [hBc.aliases] at hq; cases hq), fun q hq ↦ ?_,
    fun x h ↦ (covered_cov (gC_gok [] [] eqSegRes env st2.data) e1664_cov (H' := NoH g')
      (fun a h ↦ h) x h).elim .inl fun h ↦ .inr (.inl h), ?_⟩
  · rw [hBc.bounds, List.mem_singleton] at hq
    subst hq
    have h17 : g' 17 = c.base := (hk 17 (by decide) (by decide) (by decide)).trans hA.fixed.base_eq
    exact align0 he (drop_region0 (k := k) hBc h17 st2.data)
  have hkd : ∀ j, j < 90 → g' j = g j := fun j hj ↦ hk j (by omega) (by omega) (by omega)
  have hrunB : MidRunT c pl (eqSegBl g') g' st2.data := by
    refine ⟨a, l', pv, σ2, sp, pf, haeq, haai, ?_, ?_, ?_, ?_, hwh⟩
    · rw [hsb, hbl']; exact hR
    · rw [hsb, hbl']; exact hpos2
    · rw [hsb, hbl']; exact hdisj2
    · exact movedAt_held (F := fun p ↦ InRange (fa c 512) 24 p ∨ InRange (fa c 360) 72 p) hmv
        (fun _ h ↦ .inl h) (fun _ h ↦ .inr h) (bl := bl) (fun _ h ↦ List.mem_append_left _ h)
        fun p hp ↦ hp.elim (fun hp ↦ hp.elim
          (hkF 512 24 (by decide) (by decide) (by decide) p)
          (hkF 360 72 (by decide) (by decide) (by decide) p)) (hkB p)
  have hpt2 : SliceAt 24 8 (F192At (fun _ ↦ True)) st2.data.dmem (g' 38).toNat (pointM c) := by
    rw [hkd 38 (by decide)]
    refine sliceE_agree hpt fun i hi ↦ hkB _ ⟨_, hptB, ?_⟩
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact inRange_of_lt _ (by rw [hptN]; rw [hptLen.1] at hi; omega)
  have hcl2 : SliceAt 24 8 (F192At (fun _ ↦ True)) st2.data.dmem (g' 43).toNat
      c.output.weights := by
    rw [hkd 43 (by decide)]
    refine sliceE_agree hcl fun i hi ↦ hkB _ ⟨_, hclB, ?_⟩
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact inRange_of_lt _ (by rw [hwL] at hi; omega)
  have hmu2 : SliceAt 24 8 (F192At (fun _ ↦ True)) st2.data.dmem (fr c 1560) (firstM c).mu := by
    have hmuL : (firstM c).mu.length = 16 := muM_length he
    refine sliceE_agree hmu fun i hi ↦ ?_
    rw [hmuL] at hi
    rw [ofNat_fr, add_add_ofNat]
    exact hkF 1576 384 (by decide) (by decide) (by decide) _
      (by rw [← add_add_ofNat]; exact inRange_of_lt _ hi)
  have hpb : PEnd c pl eqSegBl g' st2.data :=
    { df := hdf2, g30 := (hkd 30 (by decide)).trans h30, g31 := (hkd 31 (by decide)).trans h31,
      g37 := (hkd 37 (by decide)).trans hsegLen, run := hrunB, point := hpt2,
      pointLen := ⟨hptLen.1, (hkd 39 (by decide)).trans hptLen.2⟩, clone := hcl2,
      weightsLen := hwL, mu := hmu2 }
  have hl92 : g' 92 = BitVec.ofNat 64 (eqSegM c).size := by rw [g92, hsz]
  have hl90 : (g' 90).toNat = (eqSegM c).size := by rw [hN90, hsz]
  have hne : g' 91 ≠ 0 ∧ (g' 91).toNat % 8 = 0 := by rw [g91]; exact ⟨hbne, hbal⟩
  refine ⟨hpb, ?_, ⟨hl92, hl90⟩, hne,
    (congrArg BitVec.toNat (hkd 67 (by decide))).trans h67,
    ⟨(congrArg BitVec.toNat (hkd 64 (by decide))).trans hcv.1,
      (congrArg BitVec.toNat (hkd 65 (by decide))).trans hcv.2.1,
      (congrArg BitVec.toNat (hkd 66 (by decide))).trans hcv.2.2⟩, hval⟩
  -- `eq_table(segment)`'s entries
  have hnw : buf.toNat + 24 * N ≤ 2 ^ 64 := (hf2.2.2.1.2.2 _ hlive).2.1
  rw [g91]
  refine ⟨fun h0 ↦ hbne (BitVec.eq_of_toNat_eq (by simpa using h0)), hbal,
    by rw [hmL]; exact hnw, fun x hx ↦ ?_⟩
  rw [hmL] at hx
  have hv := hvals x hx
  have hx' : (eqSegM c).toList[x] = ProverAsm.Mle.eqWeight (segment c) x := by
    rw [← ProverAsm.Mle.eqTable_getD (segment c) (i := x) hx]
    have hs : x < (LeanVM.Prover.eqTable (segment c)).size := by
      rw [ProverAsm.Mle.eqTable_size]; exact hx
    simp [eqSegM, Array.getD]
    intro h
    omega
  rw [hx', BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact f192At_of_eAt hv

end

#guard_axioms eq_step

end ProverX64V3Clmul.KeccakGkr.Prove
