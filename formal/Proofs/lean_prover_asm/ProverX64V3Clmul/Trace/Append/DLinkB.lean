module

public import ProverX64V3Clmul.Trace.Append.DLinkPool
public import ProverX64V3Clmul.Trace.Append.DLinkRows

/-!
# A table's dispatch's end, linked: `JPre` (x86-64)

`AppendPre.jpre`: at the end of table `tb`'s dispatch (`drain`'s call or the inline path), memory `d`
and the runtime at `σd`, what the dispatch leaves (`DFin`: the link before the table at the memory
`dS` it starts from, `DState`, the writes after the copy, the frame's words the publication writes,
`IN_TASK` set) gives `JPre` for the step's context `AGhost.bctx`: the step's hypotheses (`BHyp`), the
link after the table but its pool (`linkNP_of_move`), the clauses on what the step writes and frees,
the job's rows and the workers' lines (`AppendPre.drows`), what is kept and the pool's clauses
(`AppendPre.dpool`).
-/

namespace ProverX64V3Clmul.Trace.Append

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverX64V3Clmul.Execute.RowSetAppend ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec

@[expose] public section

/-! ## The frame's words the publication keeps -/

theorem Tbl.fw_off (tb : Tbl) {o : Nat} (ho : o = 16 ∨ o = 80 ∨ o = 152) :
    ∀ i < 8, ¬ tb.FwOff (o + 8 + i) := by
  intro i hi h
  unfold Tbl.FwOff at h
  rcases ho with rfl | rfl | rfl <;> cases tb <;> simp [Tbl.fws] at h <;> omega

theorem Tbl.fw_off_nk {tb : Tbl} (hk : tb ≠ .kec) {o : Nat} (ho : o = 88 ∨ o = 128) :
    ∀ i < 8, ¬ tb.FwOff (o + 8 + i) := by
  intro i hi h
  unfold Tbl.FwOff at h
  rcases ho with rfl | rfl <;> cases tb <;> simp [Tbl.fws] at h hk <;> omega

theorem Tbl.fw_off_nx {tb : Tbl} (hx : tb ≠ .xor) : ∀ i < 8, ¬ tb.FwOff (8 + 8 + i) := by
  intro i hi h
  unfold Tbl.FwOff at h
  cases tb <;> simp [Tbl.fws] at h hx <;> omega

/-- **A frame word the publication does not write** survives memory changes in `W` whose frame bytes
are the publication's frame words or the futex wake's stack. -/
theorem WordAt.of_pub {tb : Tbl} {S Sw : Nat} {F : BitVec 64} (hF : FrameFit S F) (hsw : Sw ≤ S)
    {d d' : DataMem} {W : BitVec 64 → Prop} (hso : SameOutside d d' W)
    (hW : ∀ q, W q → low F S q → frameW tb F q ∨ wakeSt F Sw q) {o v : Nat} (ho : o + 8 ≤ 168)
    (hno : ∀ i < 8, ¬ tb.FwOff (o + 8 + i)) (h : WordAt d (slot F o) 8 v) : WordAt d' (slot F o) 8 v :=
  h.of_agree fun i hi ↦ hso _ fun hq ↦ by
    rcases hW _ hq (hF.slot_low (by omega)) with h | h
    · obtain ⟨-, hoff⟩ := off_of_frameW hF h
      rw [off_slot F (by omega)] at hoff
      exact hno i hi hoff
    · exact slot_not_wakeSt hF hsw (by omega) h

theorem scratchRet_of_scratch {m : MachineData} {S : Nat} {q : BitVec 64} (h : scratch m S q) :
    scratchRet m S q := by
  unfold scratch scratchRet InRange at *; omega

/-! ## The table's `Rows` -/

theorem sfH_toNat {sf : BitVec 64} {H o : Nat} (h : sf.toNat + H + 32 ≤ 2 ^ 64) (ho : o < 32) :
    (sf + BitVec.ofNat 64 (H + o)).toNat = sf.toNat + H + o := by
  rw [toNat_add_ofNat _ _ (by omega)]; omega

theorem sfH0_toNat {sf : BitVec 64} {H : Nat} (h : sf.toNat + H + 32 ≤ 2 ^ 64) :
    (sf + BitVec.ofNat 64 H).toNat = sf.toNat + H := by
  rw [toNat_add_ofNat _ _ (by omega)]

/-- A byte of the table's `Rows` (its chunks' `Vec` and length, 32 bytes at `sf + H`). -/
theorem rows_byte {sf : BitVec 64} {H o i : Nat} (h : o + i < 32) :
    InRange (sf + BitVec.ofNat 64 H) 32 (sf + BitVec.ofNat 64 (H + o) + BitVec.ofNat 64 i) := by
  rw [add_ofNat_add_ofNat, show H + o + i = H + (o + i) by omega, ← add_ofNat_add_ofNat]
  exact inRange_off0 h (by decide)

/-- The table's length is no byte of its chunks' `Vec`'s header. -/
theorem lenA_not_hdr {sf : BitVec 64} {H i : Nat} (h : sf.toNat + H + 32 ≤ 2 ^ 64) (hi : i < 8) :
    ¬ hdr (sf + BitVec.ofNat 64 H) (sf + BitVec.ofNat 64 (H + 24) + BitVec.ofNat 64 i) := by
  intro hq
  unfold hdr at hq
  rw [add_ofNat_add_ofNat, show H + 24 + i = H + (24 + i) by omega,
    Runtime.inRange_iff (by rw [sfH0_toNat h]; omega), sfH0_toNat h, sfH_toNat h (by omega)] at hq
  omega

section
variable [Kraken.Labels]

/-- **The step's context at table `tb`'s join**: the frame, `IN_TASK`, the `RowSet`, the parts' word
`pp` (`F + 88`), the table's `Rows`, its rows' end and old length, the chunks' `Vec` `hc` with its
`chunksOf E` chunks, `dst` at `dp` with as many, the tasks' `Vec` `hv`. -/
def AGhost.bctx (A : AGhost) (tb : Tbl) (pp : BitVec 64) (hv hc : VecHdr) (dp : BitVec 64) : BCtx :=
  ⟨A.F, A.it, A.sf, pp, tb.H, (A.g tb).start + (A.g tb).Q.rowsBefore (A.g tb).Q.P 0, (A.g tb).start,
    hc.ptr, chunksOf ((A.g tb).start + (A.g tb).Q.rowsBefore (A.g tb).Q.P 0),
    chunksOf ((A.g tb).start + (A.g tb).Q.rowsBefore (A.g tb).Q.P 0), dp, hv.cap.toNat, hv.ptr⟩

end

section
variable [Host]

/-- **What table `tb`'s dispatch leaves at its end**, memory `d`, the runtime at `σd`, from the
dispatch's entry `mE` and the memory `dS` it starts from (mapped where `mE` is; `dS` is `mE`'s but for
`XOR`, which starts after the prologue): the link before the table at `dS`, the runtime's GOT slots
there; the workers' array at `mE` as at the run's entry; what the dispatch leaves (`DState`, its TLS
word `IN_TASK`'s address but for `XOR`); from the copy's end `dC`, memory kept and changed only in `W`
(the frame and the stack below it, `IN_TASK`, the pool's memory, the runtime's and the unmapped; in the
frame, the publication's words and the futex wake's stack), the runtime moved to `σd` (the same live
blocks, owning only what it owned or the unmapped) and in place, the workers' array kept; the
publication's frame words (`PFrame`) and `IN_TASK` set (`ItSet`). -/
structure DFin (rt : Runtime) (S Sw : Nat) (A : AGhost) (m0 : MachineData) (tb : Tbl) (mE : MachineData)
    (dS : DataMem) (σL : RtState) (tls : BitVec 64) (σT : RtState) (hv : VecHdr) (dT : DataMem) (σ : RtState)
    (hc : VecHdr) (cp : Nat → BitVec 64) (dp : BitVec 64) (dC : DataMem) (W : BitVec 64 → Prop)
    (σd : RtState) (d : DataMem) : Prop where
  link : Link rt S tb.idx A m0 σL dS
  gsL : GotSlots σL dS
  mapped : ∀ q, (dS.get? q).isSome ↔ (mE.dmem.get? q).isSome
  arrE : 2 ≤ A.T → ∀ q, InRange A.wp (workerBytes * A.T) q → mE.dmem.get? q = m0.dmem.get? q
  ds : DState tb rt S mE σL dS A.F (A.Kd tb) (A.Zd tb) (A.Krd tb) (A.Bd tb) (A.g tb).Q (A.g tb).start tls A.sf
    (A.g tb).c0 (A.g tb).cp0 (A.g tb).hc0 σT hv dT σ hc cp dp dC d
  tls : tb ≠ .xor → tls = A.it
  hσ : σd.live = σ.live ∧ ∀ q, σd.own q → σ.own q ∨ (dC.get? q).isNone
  rt : RtAt rt σd d
  kept : Kept dC d
  same : SameOutside dC d W
  w : ∀ q, W q → low A.F S q ∨ InRange A.it 1 q ∨ (2 ≤ A.T ∧ PoolMem A.p A.wp A.T dC q) ∨ σ.own q ∨
    (dC.get? q).isNone
  wLow : ∀ q, W q → low A.F S q → frameW tb A.F q ∨ wakeSt A.F Sw q
  arr : 2 ≤ A.T → ∀ q, InRange A.wp (workerBytes * A.T) q → d.get? q = dC.get? q
  pfr : PFrame A.F (chunksOf ((A.g tb).start + (A.g tb).Q.rowsBefore (A.g tb).Q.P 0)) dp d
  it : ItSet tb A.F A.it d

namespace AppendPre

variable {rt : Runtime} {S Sw Sd : Nat} {A : AGhost} {m0 : MachineData}
  (hpre : AppendPre rt S Sw Sd A m0)
include hpre

/-- **`JPre` at table `tb`'s dispatch's end** (`DFin`), for the step's context `AGhost.bctx` with the
parts' word at `F + 88` and the job's layout `tblLayout`. -/
theorem jpre (tb : Tbl) {mE : MachineData} {dS : DataMem} {σL : RtState} {tls : BitVec 64} {σT : RtState}
    {hv : VecHdr} {dT : DataMem} {σ : RtState} {hc : VecHdr} {cp : Nat → BitVec 64} {dp : BitVec 64}
    {dC : DataMem} {W : BitVec 64 → Prop} {σd : RtState} {d : DataMem}
    (h : DFin rt S Sw A m0 tb mE dS σL tls σT hv dT σ hc cp dp dC W σd d) (md : MachineData)
    (hmd : md.dmem = d) :
    JPre rt S Sd tb A m0 σd (A.bctx tb (BitVec.ofNat 64 (wordOf d (slot A.F 88) 8)) hv hc dp)
      (tblLayout A.F (A.g tb).Q (A.g tb).start hv.ptr dp
        (chunksOf ((A.g tb).start + (A.g tb).Q.rowsBefore (A.g tb).Q.P 0)) cp (A.g tb).src (A.g tb).bytes) d := by
  -- The dispatch's values.
  set Q := (A.g tb).Q with hQ
  set E := (A.g tb).start + Q.rowsBefore Q.P 0 with hE
  set C := chunksOf E with hCdef
  set old := (A.g tb).hc0.block 24 with hold
  obtain ⟨-, hF224, -, -⟩ := hpre.pro.nums
  have hF : FrameFit S A.F := (hpre.thyp tb).frame
  have hsw : Sw ≤ S := (hpre.pub tb).sw
  have hl := h.link
  have hlp := h.ds.loop
  have ha := h.ds.ast
  have hsf := hpre.sfNw tb
  have hnS : ∀ {q : BitVec 64}, (mE.dmem.get? q).isNone → (dS.get? q).isNone := fun {q} hq ↦ by
    cases e : dS.get? q with
    | none => rfl
    | some v =>
      have := (h.mapped q).mp (by rw [e]; rfl)
      rw [Option.isNone_iff_eq_none] at hq; rw [hq] at this; cases this
  have hdm : ∀ {q : BitVec 64}, (dS.get? q).isNone → (m0.dmem.get? q).isNone := kept_isNone hl.kept
  -- The workers' array, at the copy's end as at the start.
  have hpa : 2 ≤ A.T → ∀ q, InRange A.wp (workerBytes * A.T) q → dC.get? q = dS.get? q := fun h2 q hq ↦
    have hp := hpre.pool_ds tb h2 hl h.ds ⟨h2, .inr (.inl hq)⟩
    (hp.2.2.2.2.2.trans hp.2.2.1).trans ((h.arrE h2 q hq).trans (hl.poolArr h2 q hq).symm)
  have hpm : 2 ≤ A.T → ∀ q, PoolMem A.p A.wp A.T dC q ↔ PoolMem A.p A.wp A.T m0.dmem q := fun h2 q ↦
    poolMem_congr (fun q hq ↦ (hpa h2 q hq).trans (hl.poolArr h2 q hq)) q
  have hm : DMove S A tb σL dS σd d := dmove_of_dstate h.ds h.mapped h.kept h.same h.w hpa h.hσ
  -- The old buffer is live at the start.
  have hbufL : ∀ q, InRegions old q → InLive σL q := fun q ⟨b, hb, hin⟩ ↦ by
    obtain ⟨t, ht, hbt⟩ := A.of_mem_Bd ((hpre.rtab tb).bBuf b hb)
    exact ⟨b, hl.bLive t ht b hbt, hin⟩
  -- Bytes off the runtime and the live blocks at the start stay off them.
  have hnotLive : ∀ q, (dS.get? q).isSome → ¬ σL.own q → ¬ InLive σL q → ¬ InLive σd q :=
    fun q h1 h2 h3 ⟨b, hb, hin⟩ ↦ by
      by_cases hbL : b ∈ σL.live
      · exact h3 ⟨b, hbL, hin⟩
      · rcases hm.grow b hb hbL q hin with h4 | h4 | h4
        · exact h2 h4
        · exact isSome_not_isNone h1 h4
        · exact h3 (hbufL q h4)
  have hnotOwn : ∀ q, (dS.get? q).isSome → ¬ σL.own q → ¬ InRegions old q → ¬ σd.own q :=
    fun q h1 h2 h3 ho ↦ by
      rcases hm.own q ho with h4 | h4 | h4
      · exact h2 h4
      · exact isSome_not_isNone h1 h4
      · exact h3 h4
  -- A byte a table from this one keeps: data memory at the start, not the runtime's, not low.
  have hKt : ∀ t q, tb.idx ≤ t.idx → (A.g t).K q → (dS.get? q).isSome ∧ ¬ σL.own q ∧ ¬ low A.F S q :=
    fun t q ht hq ↦ ⟨hl.kept q ((hpre.thyp .xor).keepMapped q ⟨t, Nat.zero_le _, hq⟩), hl.own t ht q hq,
      (hpre.thyp .xor).keepLow q ⟨t, Nat.zero_le _, hq⟩⟩
  -- What the resize keeps: off the runtime, in no live block, data memory.
  have hKr : ∀ q, A.Krd tb q → ¬ σd.own q ∧ ¬ InLive σd q ∧ (d.get? q).isSome := fun q hq ↦ by
    obtain ⟨h1, h2, h3, h4⟩ := ha.rs.keep q hq
    have hmC : (dC.get? q).isSome := by rw [h1]; exact h2
    refine ⟨fun ho ↦ ?_, fun hl' ↦ h4 ((inLive_congr h.hσ.1).mp hl'), h.kept q hmC⟩
    rcases h.hσ.2 q ho with h5 | h5
    · exact h3 h5
    · exact isSome_not_isNone hmC h5
  -- The frame and the stack below it.
  have hlow : ∀ q, low A.F S q → ¬ σd.own q ∧ ¬ InLive σd q ∧ (d.get? q).isSome := fun q hq ↦
    ⟨(hm.low q hq).1, (hm.low q hq).2, h.kept q (ha.rs.lowOk q hq).1⟩
  -- The table's `Rows`: a footprint byte in no live block.
  have hRows : ∀ q, InRange (A.sf + BitVec.ofNat 64 tb.H) 32 q →
      (A.g tb).FP q ∧ ¬ low A.F S q ∧ ¬ σd.own q ∧ ¬ InLive σd q ∧ (d.get? q).isSome ∧ ¬ InRegions old q :=
    fun q hq ↦ by
      have hfp := hpre.fpHdr tb q hq
      obtain ⟨h1, h2, h3⟩ := hKt tb q le_rfl (hpre.fpK tb q hfp)
      have hz : ¬ InLive σL q := hl.zLive tb le_rfl q (hpre.zRows tb q hq)
      have hno : ¬ InRegions old q := fun ho ↦ hz (hbufL q ho)
      exact ⟨hfp, h3, hnotOwn q h1 h2 hno, hnotLive q h1 h2 hz, hm.kept q h1, hno⟩
  -- A footprint byte of the table off its header and its old buffer: as at the run's entry.
  have hFPkeep : ∀ q, (A.g tb).FP q → ¬ hdr (A.sf + BitVec.ofNat 64 tb.H) q → ¬ InRegions old q →
      d.get? q = m0.dmem.get? q := fun q hq hh hb ↦ by
    obtain ⟨h1, h2, h3⟩ := hKt tb q le_rfl (hpre.fpK tb q hq)
    refine (hm.same q fun hw ↦ ?_).trans (hl.fp tb le_rfl q hq)
    rcases hw with h4 | h4 | h4 | h4 | h4 | h4 | ⟨h2', h4⟩
    · exact h3 h4
    · exact h2 h4
    · exact isSome_not_isNone h1 h4
    · exact hh h4
    · exact hb h4
    · exact hpre.fpIt tb q hq h4
    · exact hpre.fpPool h2' tb q hq ((poolMem_congr (hl.poolArr h2') q).mp h4)
  -- What the step writes and reads in the frame: the publication keeps the words it does not write.
  obtain ⟨mT, hmT, hfr⟩ := h.ds.tfr
  subst hmT
  have hfw : ∀ {o v : Nat}, o + 8 ≤ 168 → (∀ i < 8, ¬ tb.FwOff (o + 8 + i)) → WordAt mT.dmem (slot A.F o) 8 v →
      WordAt d (slot A.F o) 8 v := fun ho hno hw ↦
    WordAt.of_pub hF hsw h.same h.wLow ho hno
      (hw.of_agree fun i hi ↦ ha.frame _ (slot_inRange (by omega) hF.hi))
  -- A header byte: as at the copy's end.
  have hdrd : ∀ q, hdr (A.sf + BitVec.ofNat 64 tb.H) q → d.get? q = dC.get? q := fun q hq ↦ by
    have hq32 : InRange (A.sf + BitVec.ofNat 64 tb.H) 32 q := by unfold hdr InRange at *; omega
    obtain ⟨hfp, hnl, -⟩ := hRows q hq32
    obtain ⟨h1, h2, -⟩ := ha.rs.hdrOk q hq
    refine h.same q fun hw ↦ ?_
    rcases h.w q hw with h4 | h4 | ⟨h2', h4⟩ | h4 | h4
    · exact hnl h4
    · exact hpre.fpIt tb q hfp h4
    · exact hpre.fpPool h2' tb q hfp ((hpm h2' q).mp h4)
    · exact h2 h4
    · exact isSome_not_isNone h1 h4
  -- The chunks' `Vec`s: the buffer's bytes, live, the old buffer's or fresh.
  have hbuf : ∀ q, InRegions (hc.block 24) q →
      InLive σd q ∧ (InRegions old q ∨ σL.own q ∨ (dS.get? q).isNone) := fun q hq ↦ by
    obtain ⟨b, hb, hin⟩ := hq
    have hbσ := (ha.live b hb).1
    refine ⟨⟨b, by rw [h.hσ.1]; exact hbσ, hin⟩, ?_⟩
    by_cases hbT : b ∈ σT.live
    · by_cases ho : InRegions old q
      · exact .inl ho
      · exact absurd ⟨b, hb, hin⟩ (ha.fixed q ⟨b, hbT, hin⟩ ho).2.1
    · rcases ha.growR b hbσ hbT q hin with h1 | h1 | h1
      · rcases hlp.ownL q h1 with h2 | h2
        · exact .inr (.inl h2)
        · exact .inr (.inr (hnS h2))
      · exact .inr (.inr (hnS h1))
      · exact .inl h1
  have hCcap : C ≤ hc.cap.toNat := ha.capC
  have hcpq : ∀ q, InRange hc.ptr (24 * C) q → InRegions (hc.block 24) q := fun q hq ↦ by
    have hcap : hc.cap ≠ 0 := fun e ↦ by unfold InRange at hq; rw [e] at hCcap; simp at hCcap; omega
    exact ⟨(hc.ptr, 24 * hc.cap.toNat), by
        simp only [VecHdr.block, hcap, ↓reduceIte, List.mem_singleton],
      by unfold InRange at hq ⊢; exact Nat.lt_of_lt_of_le hq (by omega)⟩
  -- `dst`: live, the old buffer's or fresh, none of the buffer's, nor of a block of the tasks' end.
  have hdstq : ∀ q, InRange dp (8 * C) q → InLive σd q ∧
      (InRegions old q ∨ σL.own q ∨ (dS.get? q).isNone) ∧ ¬ InRegions (hc.block 24) q ∧
      ¬ (InLive σT q ∧ ¬ InRegions old q) := fun q hq ↦ by
    refine ⟨(inLive_congr h.hσ.1).mpr (h.ds.dst.live q hq), ?_, (h.ds.dstOk q hq).1, (h.ds.dstOk q hq).2⟩
    rcases h.ds.dstF q hq with h1 | h1 | h1
    · rcases hlp.ownL q h1 with h2 | h2
      · exact .inr (.inl h2)
      · exact .inr (.inr (hnS h2))
    · exact .inr (.inr (hnS h1))
    · exact .inl h1
  -- The tasks' block: live at the tasks' end, none of the old buffer's, fresh.
  have hvb : hv.cap ≠ 0 → (hv.ptr, 32 * hv.cap.toNat) ∈ hv.block 32 := fun hcap ↦ by
    simp only [VecHdr.block, hcap, ↓reduceIte, List.mem_singleton]
  have htq : hv.cap ≠ 0 → ∀ q, InRange hv.ptr (32 * hv.cap.toNat) q →
      InLive σT q ∧ ¬ InRegions old q ∧ (σL.own q ∨ (dS.get? q).isNone) := fun hcap q hq ↦ by
    have hfr' : σL.own q ∨ (mE.dmem.get? q).isNone := hlp.freshT q ⟨_, hvb hcap, hq⟩
    refine ⟨⟨_, (hlp.live _ (hvb hcap)).1, hq⟩, fun ho ↦ ?_, hfr'.imp id hnS⟩
    have hlv := hbufL q ho
    rcases hfr' with h1 | h1
    · exact hlv.not_own hlp.laL h1
    · exact isSome_not_isNone (hlv.mapped hlp.laL) h1
  have htLive : hv.cap ≠ 0 → (hv.ptr, 32 * hv.cap.toNat) ∈ σd.live := fun hcap ↦ by
    have hpos : 0 < 32 * hv.cap.toNat := by
      have : hv.cap.toNat ≠ 0 := fun e ↦ hcap (BitVec.eq_of_toNat_eq (by simpa using e))
      omega
    rw [h.hσ.1]
    refine ha.blk _ (hlp.live _ (hvb hcap)).1 fun hb ↦ ?_
    exact (htq hcap hv.ptr (inRange_self hpos)).2.1 ⟨_, hb, inRange_self hpos⟩
  -- The step's context and its bytes.
  set X := A.bctx tb (BitVec.ofNat 64 (wordOf d (slot A.F 88) 8)) hv hc dp with hX
  have hXr1 : ∀ q, InRange X.r1 24 q → InRange (A.sf + BitVec.ofNat 64 tb.H) 32 q := fun q hq ↦ by
    have e : X.r1 = A.sf + BitVec.ofNat 64 tb.H + BitVec.ofNat 64 8 := by
      show A.sf + BitVec.ofNat 64 (tb.H + 8) = _
      rw [add_ofNat_add_ofNat]
    rw [e] at hq
    exact inRange_shift hq (by omega) (by decide)
  have hXlenA : ∀ q, InRange X.lenA 8 q → InRange (A.sf + BitVec.ofNat 64 tb.H) 32 q := fun q hq ↦ by
    have e : X.lenA = A.sf + BitVec.ofNat 64 tb.H + BitVec.ofNat 64 24 := by
      show A.sf + BitVec.ofNat 64 (tb.H + 24) = _
      rw [add_ofNat_add_ofNat]
    rw [e] at hq
    exact inRange_shift hq (by omega) (by decide)
  -- The bytes the step frees: `dst`'s and the tasks' block, live, fresh.
  have hFreed : ∀ q, X.Freed q → InLive σd q ∧ (InRegions old q ∨ σL.own q ∨ (dS.get? q).isNone) ∧
      ¬ InRegions (hc.block 24) q := fun q hq ↦ by
    rcases hq with ⟨-, hq⟩ | ⟨hcap, hq⟩
    · obtain ⟨a1, a2, a3, -⟩ := hdstq q hq
      exact ⟨a1, a2, a3⟩
    · have hcap' : hv.cap ≠ 0 := fun e ↦ hcap (by show hv.cap.toNat = 0; rw [e]; rfl)
      obtain ⟨a1, a2, a3⟩ := htq hcap' q hq
      exact ⟨⟨_, htLive hcap', hq⟩, a3.elim (fun h ↦ .inr (.inl h)) fun h ↦ .inr (.inr h),
        fun hb ↦ (ha.fixed q a1 a2).2.1 hb⟩
  have hcpNw : hc.ptr.toNat + 24 * C ≤ 2 ^ 64 := by
    by_cases hcap : hc.cap = 0
    · rw [hcap] at hCcap; simp at hCcap; have := hc.ptr.isLt; omega
    · have := (buf_live ha.live hcap).2.2; unfold NoWrap at this; omega
  -- The step's writes but `IN_TASK`: the table's length or a chunk's length word.
  have hWb : ∀ q, X.W q → ¬ InRange A.it 1 q → InRange X.lenA 8 q ∨ InRegions (hc.block 24) q := by
    rintro q (hq | hq | ⟨c, -, hc', hq⟩) hit
    · exact absurd hq hit
    · exact .inl hq
    · exact .inr (hcpq q (lenW_in X hc' hcpNw hq))
  -- A live byte, the old buffer's or fresh: neither the saved registers', a later table's footprint
  -- nor the pool's memory.
  have hF3 : ∀ q, InLive σd q → (InRegions old q ∨ σL.own q ∨ (dS.get? q).isNone) →
      ¬ upper A.F q ∧ ((∀ t, tb.idx < t.idx → ¬ (A.g t).FP q) ∧
        (2 ≤ A.T → ¬ PoolMem A.p A.wp A.T m0.dmem q)) := fun q hlv hfr3 ↦ by
    refine ⟨fun hu ↦ ?_, fun t ht hq ↦ ?_, fun h2 hp ↦ ?_⟩
    rotate_left 2
    · -- The pool's memory: live at the start, none of the old buffer's.
      obtain ⟨hL, hno, -⟩ := hpre.pool_ds tb h2 hl h.ds hp
      rcases hfr3 with h3 | h3 | h3
      · exact hno h3
      · exact hL.not_own hlp.laL h3
      · exact isSome_not_isNone ((h.mapped q).mpr (hL.mapped hlp.laL)) h3
    · have hn := upper_nums hF224 hu
      have hmS : (dS.get? q).isSome := hl.kept q (hpre.pro.mapped (by have := hF.lo; omega) hn.2)
      have hfr := hl.frame q (.inr hu)
      exact hnotLive q hmS hfr.1 hfr.2 hlv
    · obtain ⟨h1, h2, -⟩ := hKt t q (by omega) (hpre.fpK t q hq)
      rcases hfr3 with h3 | h3 | h3
      · exact hpre.fpWr tb t q ht hq (.inr (.inl h3))
      · exact h2 h3
      · exact isSome_not_isNone h1 h3
  -- A byte the runtime may hand out: one the run may write and that may be handed out.
  have hFr : ∀ q, (InRegions old q ∨ σL.own q ∨ (dS.get? q).isNone) → A.FreshN (tb.idx + 1) m0 q := by
    rintro q (h1 | h1 | h1)
    · exact .inr ⟨tb, by omega, h1⟩
    · exact (hl.ownSub q h1).succ
    · exact .inl (.inr (.inl (hdm h1)))
  -- The step's writes, three kinds.
  have hW3 : ∀ q, X.W q → InRange A.it 1 q ∨ InRange X.lenA 8 q ∨ InRegions (hc.block 24) q := by
    intro q hq
    by_cases hit : InRange A.it 1 q
    · exact .inl hit
    · exact .inr (hWb q hq hit)
  -- `IN_TASK`: a byte the resize keeps.
  have hitK : ∀ q, InRange A.it 1 q → A.Krd tb q := fun q hq ↦ (hpre.pub tb).pubK q (.inr (.inl hq))
  -- A byte off the runtime at the start, data memory, none of the old buffer's: off the runtime.
  have hOffLS : ∀ q, (dS.get? q).isSome → ¬ σL.own q → ¬ InRegions old q → ¬ σd.own q ∧ (d.get? q).isSome :=
    fun q h1 h2 h3 ↦ ⟨hnotOwn q h1 h2 h3, hm.kept q h1⟩
  -- A later table's kept byte: off the runtime, data memory.
  have hKlater : ∀ t, tb.idx < t.idx → ∀ q, (A.g t).K q → ¬ σd.own q ∧ (d.get? q).isSome := fun t ht q hq ↦
    let h3 := hKt t q (by omega) hq
    hOffLS q h3.1 h3.2.1 (hpre.kBuf tb t q ht hq)
  -- The saved registers' words: off the runtime, data memory.
  have hUp : ∀ q, upper A.F q → ¬ σd.own q ∧ (d.get? q).isSome := fun q hq ↦ by
    have hn := upper_nums hF224 hq
    have hmS : (dS.get? q).isSome := hl.kept q (hpre.pro.mapped (by have := hF.lo; omega) hn.2)
    have hfr0 := hl.frame q (.inr hq)
    exact hOffLS q hmS hfr0.1 fun ho ↦ hfr0.2 (hbufL q ho)
  -- A byte of the chunks' `Vec`s: live, so off the runtime and data memory.
  have hcpLive : ∀ q, InRange X.cp (24 * X.C) q → InLive σd q := fun q hq ↦ (hbuf q (hcpq q hq)).1
  have hr := hpre.drows tb (C := C) (X := X) rfl hl h.ds hm (fun _ ↦ hnS) h.gsL h.hσ ⟨rfl, rfl, rfl, rfl⟩
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  -- The pool's clauses.
  have hoffP : 2 ≤ A.T → ∀ q, InRange A.p poolBytes q ∨ InRange A.wp (workerBytes * A.T) q ∨ Statics q →
      ¬ σd.own q ∧ (d.get? q).isSome := fun h2 q hq ↦ by
    have hlv : PoolMem A.p A.wp A.T m0.dmem q → InLive σd q := fun hp ↦
      (inLive_congr h.hσ.1).mpr (hpre.pool_ds tb h2 hl h.ds hp).2.2.2.1
    rcases hq with hq | hq | hq
    · exact ⟨(hlv ⟨h2, .inl hq⟩).not_own h.rt.2.1, (hlv ⟨h2, .inl hq⟩).mapped h.rt.2.1⟩
    · exact ⟨(hlv ⟨h2, .inr (.inl hq)⟩).not_own h.rt.2.1, (hlv ⟨h2, .inr (.inl hq)⟩).mapped h.rt.2.1⟩
    · exact ⟨(hKr q (hpre.stat_krd tb hq)).1, (hKr q (hpre.stat_krd tb hq)).2.2⟩
  have hdp : 2 ≤ A.T → DPool S A σd d := fun h2 ↦ hpre.dpool h2 (hoffP h2)
  -- The frame's words.
  have hit8 : WordAt d (slot A.F 8) 8 A.it.toNat := by
    by_cases hx : tb = .xor
    · exact h.it.2 hx
    · have := hfr.wtls
      rw [h.tls hx] at this
      exact hfw (by omega) (Tbl.fw_off_nx hx) this
  have hmF : ∀ {o i : Nat}, o + i < 168 → (d.get? (slot A.F o + BitVec.ofNat 64 i)).isSome := fun h1 ↦
    (hlow _ (hF.slot_low h1)).2.2
  -- The machine at the join's end: RSP the frame, the direction flag clear.
  let m : MachineData := { md with regs := md.regs.set64 .rsp A.F, df := false }
  have hrspm : rspOf m = A.F := show (md.regs.set64 .rsp A.F).get64 .rsp = A.F from get64_set64_self _ _ _
  have hrtm : RtAt rt σd m.dmem := by show RtAt rt σd md.dmem; rw [hmd]; exact h.rt
  have hscr : ∀ q, scratchRet m (S + 8) q → low A.F S q := fun q hq ↦ by
    unfold scratchRet at hq; rw [hrspm] at hq
    unfold low InRange at *; omega
  have hbhyp : BHyp rt S σd X m := by
    refine
      { rsp := hrspm
        df := rfl
        wtls := hmd ▸ hit8
        wsf := hmd ▸ hfw (by omega) (Tbl.fw_off tb (by simp)) hfr.wsf
        wpp := hmd ▸ ⟨fun i hi ↦ hmF (by omega), by
          show wordOf d (slot A.F 88) 8 = (BitVec.ofNat 64 (wordOf d (slot A.F 88) 8)).toNat
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := wordOf_lt' d (slot A.F 88) 8; simpa using this)]⟩
        wend := hmd ▸ hfw (by omega) (Tbl.fw_off tb (by simp)) hfr.wend
        wdcap := hmd ▸ h.pfr.dcap
        wdptr := hmd ▸ h.pfr.dptr
        wtcap := hmd ▸ h.ds.tasks.1
        wtptr := hmd ▸ h.ds.tasks.2.1
        wcp := ?_
        wC := ?_
        wstart := ?_
        hC := rfl
        hstart := Nat.le_add_right _ _
        hE := hpre.rows tb
        frame := hF
        frameMapped := fun i hi ↦ hmd ▸ (hlow _ (hF.frame_low hi)).2.2
        hdrNw := hsf
        hdrMapped := fun i hi ↦ hmd ▸ (hRows _ (hXr1 _ (inRange_off0 hi (by decide)))).2.2.2.2.1
        tlsMapped := by
          have := (h.it.1).1 0 (by decide)
          rw [add_ofNat_zero] at this
          exact hmd ▸ this
        tlsNw := BitVec.isLt _
        cpNw := hcpNw
        cpMapped := fun i hi ↦ hmd ▸ (hbuf _ (hcpq _ (inRange_off0 hi (by omega)))).1.mapped h.rt.2.1
        apR1 := hF.apart (by decide) fun i hi hl' ↦
          (hRows _ (hXr1 _ (inRange_off0 hi (by decide)))).2.1 hl'
        apTls := hF.apart (by decide) fun i hi hl' ↦
          hpre.krd_not_low tb ((hpre.pub tb).pubK _ (.inr (.inl (inRange_off0 hi (by decide))))) hl'
        apCp := fun hC0 ↦ hF.apart (Nat.mul_pos (by decide) hC0) fun i hi hl' ↦
          (hlow _ hl').2.1 (hbuf _ (hcpq _ (inRange_off0 hi (by omega)))).1
        r1Tls := apart_of_not_inRange (by decide) (by decide) fun i hi hin ↦
          hpre.fpIt tb _ (hRows _ (hXr1 _ hin)).1 (inRange_off0 hi (by decide))
        r1Cp := fun hC0 ↦ apart_of_not_inRange (by decide) (Nat.mul_pos (by decide) hC0) fun i hi hin ↦
          (hRows _ (hXr1 _ hin)).2.2.2.1 (hbuf _ (hcpq _ (inRange_off0 hi (by omega)))).1
        tlsCp := fun hC0 ↦ apart_of_not_inRange (by decide) (Nat.mul_pos (by decide) hC0) fun i hi hin ↦ by
          have e : hc.ptr + BitVec.ofNat 64 i = A.it := eq_of_inRange_one hin
          exact (hKr _ (by rw [e]; exact (hpre.pub tb).pubK _ (.inr (.inl (inRange_self (by decide)))))).2.1
            (hbuf _ (hcpq _ (inRange_off0 hi (by omega)))).1
        gotF := fun l hl' i hi hin ↦ (hpre.thyp tb).got l hl' i hi (hF.low_of_frame hin)
        pre := ?_
        wKeep := ?_
        gotW := ?_
        frameKeep := ?_
        stackFree := fun q hq hf ↦ (hlow q (hscr q hq)).2.1 (hFreed q hf).1
        dLive := fun hd ↦ by rw [h.hσ.1]; exact h.ds.dstLive hd
        tLive := fun ht' ↦ htLive fun e ↦ ht' (by show hv.cap.toNat = 0; rw [e]; rfl)
        dt := ?_ }
    · -- The chunks' pointer, count and the table's length.
      have e8 : X.r1 = A.sf + BitVec.ofNat 64 tb.H + 8#64 := by
        show A.sf + BitVec.ofNat 64 (tb.H + 8) = _
        rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_ofNat_add_ofNat]
      rw [hmd, e8]
      exact ha.vec.2.of_agree fun i hi ↦ hdrd _ (by
        rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_ofNat_add_ofNat]
        exact inRange_off0 (by omega) (by decide))
    · have e16 : X.r1 + BitVec.ofNat 64 8 = A.sf + BitVec.ofNat 64 tb.H + 16#64 := by
        show A.sf + BitVec.ofNat 64 (tb.H + 8) + BitVec.ofNat 64 8 = _
        rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, add_ofNat_add_ofNat, add_ofNat_add_ofNat,
          show tb.H + 8 + 8 = tb.H + 16 by omega]
      rw [hmd, e16]
      exact ha.len.of_agree fun i hi ↦ hdrd _ (by
        rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, add_ofNat_add_ofNat]
        exact inRange_off0 (by omega) (by decide))
    · -- The table's length: a footprint byte the dispatch does not write.
      rw [hmd]
      refine (hpre.len tb).of_agree fun i hi ↦ ?_
      have hq := rows_byte (sf := A.sf) (H := tb.H) (o := 24) (i := i) (by omega)
      exact hFPkeep _ (hRows _ hq).1 (lenA_not_hdr hsf hi) (hRows _ hq).2.2.2.2.2
    · -- The runtime's precondition, RSP the frame.
      have hlo := hF.lo
      have hhi := hF.hi
      refine ⟨⟨by rw [hrspm]; omega, by rw [hrspm]; omega, fun i hi ↦ ?_⟩, hrtm.1, hrtm.2.1,
        fun q hq ↦ (hlow q (hscr q hq)).1, hrtm.2.2, fun l hl' i hi hq ↦ ?_⟩
      · have hq : scratchRet m (S + 8) (rspOf m - BitVec.ofNat 64 (S + 8) + BitVec.ofNat 64 i) :=
          inRange_off0 hi (by omega)
        exact hmd ▸ (hlow _ (hscr _ hq)).2.2
      · refine (hpre.thyp tb).got l hl' i hi ?_
        have := hscr _ hq
        exact this
    · -- What the step writes is kept by a `free`.
      intro q hq
      rcases hW3 q hq with h1 | h1 | h1
      · obtain ⟨a1, a2, a3⟩ := hKr q (hitK q h1)
        exact ⟨a1, fun hf ↦ a2 (hFreed q hf).1, fun hs ↦ hpre.krd_not_low tb (hitK q h1)
          (hscr q (scratchRet_of_scratch hs)), hmd ▸ a3⟩
      · obtain ⟨-, a1, a2, a3, a4, -⟩ := hRows q (hXlenA q h1)
        exact ⟨a2, fun hf ↦ a3 (hFreed q hf).1, fun hs ↦ a1 (hscr q (scratchRet_of_scratch hs)), hmd ▸ a4⟩
      · have hlv := (hbuf q h1).1
        exact ⟨hlv.not_own h.rt.2.1, fun hf ↦ (hFreed q hf).2.2 h1,
          fun hs ↦ (hlow q (hscr q (scratchRet_of_scratch hs))).2.1 hlv, hmd ▸ hlv.mapped h.rt.2.1⟩
    · -- The step's writes are none of the GOT's slots.
      intro l hl' i hi hw
      have hself : GotApart (gotAddr l + BitVec.ofNat 64 i) 1 → False := fun hg ↦
        hg l hl' i hi (inRange_self (by decide))
      rcases hW3 _ hw with h1 | h1 | h1
      · exact (hpre.pub tb).pub.itGot l hl' i hi h1
      · exact hself (hpre.gotFP tb _ (hRows _ (hXlenA _ h1)).1)
      · exact hself ((hbuf _ h1).1.gotApart h.rt.2.2)
    · -- The frame's words: kept by a `free`.
      intro q hq
      have hlq := hF.low_of_frame (frame_of_inRange hF hq)
      obtain ⟨a1, a2, a3⟩ := hlow q hlq
      refine ⟨a1, fun hf ↦ a2 (hFreed q hf).1, fun hs ↦ ?_, hmd ▸ a3⟩
      unfold ProverAsm.Runtime.scratch at hs
      rw [hrspm] at hs
      have h1 := hF.lowBase
      have h2 := hF.hi
      have h3 := hF.lo
      replace hq : InRange A.F 168 q := hq
      rw [Runtime.inRange_iff (by omega)] at hq
      rw [Runtime.inRange_iff (by rw [h1]; omega), h1] at hs
      omega
    · -- `dst` and the tasks' block, two blocks.
      intro hd ht' e
      have hC0 : 0 < C := Nat.pos_of_ne_zero hd
      have hcap : hv.cap ≠ 0 := fun e' ↦ ht' (by show hv.cap.toNat = 0; rw [e']; rfl)
      have hin : InRange dp (8 * C) dp := inRange_self (by omega)
      have hp : hv.ptr = dp := congrArg Prod.fst e
      obtain ⟨-, -, -, a4⟩ := hdstq dp hin
      obtain ⟨b1, b2, -⟩ := htq hcap dp (by rw [← hp]; exact inRange_self (by
        have : hv.cap.toNat ≠ 0 := fun e'' ↦ hcap (BitVec.eq_of_toNat_eq (by simpa using e''))
        omega))
      exact a4 ⟨b1, b2⟩
  -- The frame's words the later tables read.
  have hnk : tb.idx + 1 ≤ Tbl.kec.idx → tb ≠ .kec := fun h' e ↦ by subst e; simp [Tbl.idx] at h'
  have hent : Q.ent Q.P = A.Q0.ent A.Q0.P := by
    unfold Parts.ent; rw [hpre.pp tb, hpre.P tb]
  have hlink : LinkNP rt S (tb.idx + 1) A m0 σd d :=
    hpre.linkNP_of_move tb hl hm
      (fun h2 q hq ↦ ((h.arr h2 q hq).trans (hpa h2 q hq)).trans (hl.poolArr h2 q hq))
      (fun hk ↦ by
        have := hfw (by omega) (Tbl.fw_off_nk (hnk hk) (by simp)) (hfr.wpp (hnk hk))
        rwa [hpre.pp tb] at this)
      (fun hk ↦ by
        have := hfw (by omega) (Tbl.fw_off_nk (hnk hk) (by simp)) hfr.last
        rwa [hent] at this)
      (by
        have := hfw (by omega) (Tbl.fw_off tb (by simp)) hfr.wP
        rwa [hpre.P tb] at this)
  -- A low byte, in no frame word the step reads, is not kept.
  have hLowJ : ∀ q, low A.F S q → (∀ o ∈ bSlots ++ [128, 152], ¬ InRange (slot A.F o) 8 q) →
      ¬ JKeep (tb.idx + 1) A X q := by
    intro q hq hno hk
    have hns : ¬ InLive σd q := (hlow q hq).2.1
    rcases hk with ((⟨o, ho, h1⟩ | h1 | h1 | h1 | h1) | ⟨t, -, h1⟩ | h1 | h1 | h1 | ⟨h2, h1⟩ | h1)
    · exact hno o (List.mem_append_left _ ho) h1
    · exact (hRows q (hXr1 q h1)).2.1 hq
    · exact (hRows q (hXlenA q h1)).2.1 hq
    · exact hpre.krd_not_low tb (hitK q h1) hq
    · exact hns (hcpLive q h1)
    · exact (hpre.thyp .xor).keepLow q ⟨t, Nat.zero_le _, hpre.fpK t q h1⟩ hq
    · have := low_nums hF hq; have := upper_nums hF224 h1; omega
    · exact hno 128 (by simp) h1
    · exact hno 152 (by simp) h1
    · exact hpre.pool_not_low h2 ⟨h2, .inr (.inl h1)⟩ hq
    · exact hpre.krd_not_low tb ((hpre.pub tb).pubK q (.inl h1)) hq
  -- Two frame bytes at different offsets differ.
  have hslotNe : ∀ {o i o' i' : Nat}, o + i < 168 → o' + i' < 168 → o + i ≠ o' + i' →
      slot A.F o + BitVec.ofNat 64 i ≠ slot A.F o' + BitVec.ofNat 64 i' := fun h1 h2 hne e ↦ by
    rw [slot_add_eq, slot_add_eq] at e
    have := congrArg BitVec.toNat e
    rw [hF.slot_toNat (by omega), hF.slot_toNat (by omega)] at this
    omega
  have hjb : ∀ (o : Nat), o ∈ bSlots ++ [128, 152] → o + 8 ≤ 160 ∧ (o + 8 ≤ 32 ∨ 48 ≤ o) := by
    intro o ho; simp [bSlots] at ho; omega
  refine
    { bhyp := ⟨m, hmd, hbhyp⟩
      hX := ⟨rfl, rfl, rfl, rfl⟩
      link := hlink
      kcl := fun q hq ↦ ?_
      wMay := fun q hq ↦ ?_
      freedMay := fun q hq ↦ hFr q (hFreed q hq).2.1
      hc := Q.tpos_consecutive _
      apart := hr.apart
      rows := hr.rows
      lines := hr.lines
      lineSrc := hr.lineSrc
      keepRt := fun q hq ↦ ?_
      keepK := hKlater
      got := hr.got
      jOwn := hr.jOwn
      jStack := hr.jStack
      jSpill := hr.jSpill
      sd := (hpre.pub tb).sd
      lowMay := fun q hq ↦ ?_
      lowKeep := fun q hq ↦ ?_
      frameMapped := fun q hq ↦ hq.elim (fun h' ↦ (hlow q h').2.2) fun h' ↦ (hUp q h').2
      fn := hF224
      poolOff := fun h2 ↦ (hdp h2).poolOff
      poolKeep := fun h2 q hq hk ↦ ?_
      frameG := hpre.frameG
      frameP := fun h2 ↦ (hdp h2).frameP
      poolG := fun h2 ↦ (hdp h2).poolG
      poolW := fun h2 ↦ (hdp h2).poolW
      poolS := fun h2 ↦ (hdp h2).poolS }
  · -- The step's writes but `IN_TASK` and its frees.
    rcases hq with ⟨hw, hit⟩ | hf
    · rcases hWb q hw hit with h1 | h1
      · have hR := hXlenA q h1
        have hfp := (hRows q hR).1
        refine ⟨fun hu ↦ (hpre.k_off ⟨tb, le_rfl, hpre.fpK tb q hfp⟩).1 (hpre.upper_232 hu),
          fun t ht hq' ↦ hpre.fpWr tb t q ht hq' (.inl hR), fun h2 hp ↦ hpre.fpPool h2 tb q hfp hp⟩
      · exact hF3 q (hbuf q h1).1 (hbuf q h1).2
    · exact hF3 q (hFreed q hf).1 (hFreed q hf).2.1
  · -- The step's writes: ones the run may write.
    rcases hW3 q hq with h1 | h1 | h1
    · exact .inr (.inr (.inr (.inr h1)))
    · exact .inr (.inr (.inr (.inl (.inl ⟨tb, .inl (hXlenA q h1)⟩))))
    · exact (hFr q (hbuf q h1).2).appMay
  · -- What the join keeps: off the runtime, data memory.
    rcases hq with ((⟨o, ho, h1⟩ | h1 | h1 | h1 | h1) | ⟨t, ht, h1⟩ | h1 | h1 | h1 | ⟨h2, h1⟩ | h1)
    · have hlq : low A.F S q := by
        obtain ⟨j, hj, rfl⟩ := eq_off_of_inRange h1
        simp [bSlots] at ho
        exact hF.slot_low (by omega)
      exact ⟨(hlow q hlq).1, (hlow q hlq).2.2⟩
    · obtain ⟨-, -, a2, -, a4, -⟩ := hRows q (hXr1 q h1); exact ⟨a2, a4⟩
    · obtain ⟨-, -, a2, -, a4, -⟩ := hRows q (hXlenA q h1); exact ⟨a2, a4⟩
    · exact ⟨(hKr q (hitK q h1)).1, (hKr q (hitK q h1)).2.2⟩
    · exact ⟨(hcpLive q h1).not_own h.rt.2.1, (hcpLive q h1).mapped h.rt.2.1⟩
    · exact hKlater t (by omega) q (hpre.fpK t q h1)
    · exact hUp q h1
    · have hlq : low A.F S q := by
        obtain ⟨j, hj, rfl⟩ := eq_off_of_inRange h1
        exact hF.slot_low (by omega)
      exact ⟨(hlow q hlq).1, (hlow q hlq).2.2⟩
    · have hlq : low A.F S q := by
        obtain ⟨j, hj, rfl⟩ := eq_off_of_inRange h1
        exact hF.slot_low (by omega)
      exact ⟨(hlow q hlq).1, (hlow q hlq).2.2⟩
    · exact hoffP h2 q (.inr (.inl h1))
    · have hk := (hpre.pub tb).pubK q (.inl h1); exact ⟨(hKr q hk).1, (hKr q hk).2.2⟩
  · -- The frame and the stack below it: the call's stack.
    obtain ⟨-, -, hSF, hrsp0⟩ := hpre.pro.nums
    have := low_nums hF hq
    refine .inr (.inr (.inl ?_))
    rw [KeccakGkr.scratch_iff (by omega)]
    omega
  · -- `drain`'s stack and the spill slot: low, none of the step's frame words.
    rcases hq with hq | ⟨-, hq⟩
    · refine hLowJ q (wakeSt_low hF (hpre.pub tb).sd hq) fun o ho hin ↦ ?_
      obtain ⟨j, hj, rfl⟩ := eq_off_of_inRange hin
      exact slot_not_wakeSt hF (hpre.pub tb).sd (by have := hjb o ho; omega) hq
    · obtain ⟨j, hj, rfl⟩ := eq_off_of_inRange hq
      refine hLowJ _ (hF.slot_low (by omega)) fun o ho hin ↦ ?_
      obtain ⟨j', hj', e⟩ := eq_off_of_inRange hin
      have := hjb o ho
      exact hslotNe (by omega) (by omega) (by omega) e
  · -- The `Pool`: none of what the join keeps.
    obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hpre.pool_off_keep tb h2 (X := X) rfl rfl rfl rfl
      (fun q' hq' hp ↦ (hpre.pool_ds tb h2 hl h.ds hp).2.2.2.2.1 (hcpq q' hq')) hq
    rcases hk with h1 | ⟨t, -, h1⟩ | h1 | h1 | h1 | ⟨-, h1⟩ | h1
    · exact a1 h1
    · exact a2 t h1
    · exact a3 h1
    · exact a4 h1
    · exact a5 h1
    · exact a6 h1
    · exact a7 h1

end AppendPre

end

end

end ProverX64V3Clmul.Trace.Append
