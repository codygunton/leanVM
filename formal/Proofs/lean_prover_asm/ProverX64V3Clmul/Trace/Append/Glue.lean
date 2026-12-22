module

public import ProverX64V3Clmul.Trace.Append.Publish

/-!
# The `SET` dispatch's phases joined, in `RowSet::append` (x86-64)

The tasks (`Tasks.lean`) end at `.LBB507_222` (`TEnd`), where the resize (`Resize.lean`) starts
(`RStart`). `tend_rstart` builds the resize's start (`RCtx`, `RTabCtx`) from `TEnd` and the table's
chunks as the dispatch's entry `m0` holds them (`RTab`): the bytes the resize keeps `Kr` and the
table's header are among the bytes `Z` in no live block, the table's buffer and chunks among the
blocks `B` that stay live.
-/

namespace ProverX64V3Clmul.Trace.Append

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

/-! ## From the tasks to the resize -/

/-- The resize's start at `.LBB507_222`: the frame `F`, the `RowSet` `sf` (the `SET` table's
chunks' header at `sf + H`), the TLS word `tls`, `end` `E`, the table's `c0` chunks at `cp0`, the
runtime at `σ0`, memory `d0`, the chunks' `Vec` `hc0`. -/
def RTabCtx (F sf tls : BitVec 64) (E c0 : Nat) (cp0 : Nat → BitVec 64) (σ0 : RtState) (d0 : DataMem)
    (hc0 : VecHdr) : RCtx :=
  ⟨F, sf, sf + BitVec.ofNat 64 setTab.H, setTab.cb, tls, E, c0, cp0, σ0, d0, hc0⟩

/-- **The `SET` table's chunks at the dispatch's entry** `m0`, the table's header at `hb`: its
`Vec` `hc0` holding `c0` chunk `Vec`s, chunk `c` at `cp0 c`, no more than `start`'s rows fill; the
header not wrapping around and apart from the runtime's GOT slots and from the resize's bytes `Kr`;
the header and `Kr` among the bytes `Z` in no live block, the buffer and the chunks among the blocks
`B` that stay live. -/
structure RTab [Kraken.Labels] (m0 : MachineData) (Kr Z : BitVec 64 → Prop) (B : List (BitVec 64 × Nat))
    (start : Nat) (hb : BitVec 64) (c0 : Nat) (cp0 : Nat → BitVec 64) (hc0 : VecHdr) : Prop where
  vec : RawVecAt m0.dmem hb hc0
  len : WordAt m0.dmem (hb + 16#64) 8 c0
  c0cap : c0 ≤ hc0.cap.toNat
  cap63 : 24 * hc0.cap.toNat < 2 ^ 63
  ptrs : ∀ c < c0, WordAt m0.dmem (centry hc0.ptr c + 8#64) 8 (cp0 c).toNat
  chunkNe : ∀ c < c0, (cp0 c, setTab.cb) ≠ (hc0.ptr, 24 * hc0.cap.toNat)
  c0le : c0 ≤ chunksOf start
  gotHdr : GotApart hb 24
  hdrNw : NoWrap hb 24
  keepHdr : ∀ q, Kr q → ¬ hdr hb q
  zHdr : ∀ q, hdr hb q → Z q
  zKr : ∀ q, Kr q → Z q
  bBuf : ∀ b ∈ hc0.block 24, b ∈ B
  bChunks : ∀ c < c0, (cp0 c, setTab.cb) ∈ B

theorem chunksOf_mono {E E' : Nat} (h : E ≤ E') : chunksOf E ≤ chunksOf E' :=
  Nat.div_le_div_right (by omega)

/-- A byte of a block of `B` is kept. -/
theorem THyp.k_of_B [Kraken.Labels] {S : Nat} {m0 : MachineData} {F : BitVec 64} {K Z : BitVec 64 → Prop}
    {B : List (BitVec 64 × Nat)} {Q : Parts} {start : Nat} (hy : THyp S m0 F K Z B Q start)
    {b : BitVec 64 × Nat} (hb : b ∈ B) {q : BitVec 64} (hq : InRange b.1 b.2 q) : K q := by
  have := (hy.bKeep b hb).2 _ hq
  rwa [← addr_of_sub] at this

section
variable [Host]

/-- **The resize's start from the tasks' end**: at `.LBB507_222`, with the `SET` table's chunks
of the dispatch's entry (`RTab`), the resize's hypotheses hold (`RHyp`, `RFacts`, `RInit`) at
`RStart`, `end` past the tasks' rows; the tasks as `TEnd` left them. -/
theorem tend_rstart {k k' : Nat} (hp : Placed setSeg k) (hps : Placed setTab.seg k') {rt : Runtime}
    {S : Nat} {m0 : MachineData} {F : BitVec 64} {K Z Kr : BitVec 64 → Prop}
    {B : List (BitVec 64 × Nat)} {Q : Parts} {start : Nat} {tls sf : BitVec 64} {c0 : Nat}
    {cp0 : Nat → BitVec 64} {hc0 : VecHdr} (hy : THyp S m0 F K Z B Q start)
    (ht : RTab m0 Kr Z B start (sf + BitVec.ofNat 64 setTab.H) c0 cp0 hc0) {st : MachineState}
    (h : TEnd k rt S m0 F K Z B Q start tls sf st) :
    ∃ σ hv, LoopRt rt S m0 F K Z B σ hv st.data.dmem ∧
      TFrame Q F tls sf hv (Q.idx Q.P 0) (start + Q.rowsBefore Q.P 0) st.data ∧
      DoneAt st.data.dmem hv.ptr Q start Q.P 0 ∧
      let X := RTabCtx F sf tls (start + Q.rowsBefore Q.P 0) c0 cp0 σ st.data.dmem hc0
      RHyp S X.F Kr X.hb ∧ RFacts setTab X ∧ RInit rt S m0 Kr X X.d0 ∧ RStart k' X st := by
  obtain ⟨hpc, σ, hv, hl, hfr, hdone⟩ := h
  refine ⟨σ, hv, hl, hfr, hdone, ?_⟩
  intro X
  have hzK : ∀ q, Z q → K q := hy.zKeep
  -- A kept byte: as at the entry, data memory, not the runtime's, in no live block when in `Z`.
  have hkeep : ∀ q, Z q → st.data.dmem.get? q = m0.dmem.get? q ∧ (m0.dmem.get? q).isSome ∧
      ¬ σ.own q ∧ ¬ InLive σ q := fun q hq ↦
    ⟨(hl.keep q (hzK q hq)).1, hy.keepMapped q (hzK q hq), (hl.keep q (hzK q hq)).2.1, hl.zLive q hq⟩
  have hkw : ∀ {a : BitVec 64} {v : Nat}, (∀ i < 8, K (a + BitVec.ofNat 64 i)) →
      WordAt m0.dmem a 8 v → WordAt st.data.dmem a 8 v := fun ha hw ↦
    hw.of_agree fun i hi ↦ (hl.keep _ (ha i hi)).1
  have hhdr : ∀ {o : Nat}, o + 8 ≤ 24 → ∀ i < 8,
      K (X.hb + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun {o} ho i hi ↦ by
    refine hzK _ (ht.zHdr _ ?_)
    rw [add_ofNat_add_ofNat]
    exact inRange_off0 (by omega) (by decide)
  have hry : RHyp S X.F Kr X.hb :=
    ⟨hy.frame, hy.got, ht.gotHdr, ht.hdrNw, fun q hq ↦ hy.keepLow q (hzK q (ht.zHdr q hq)),
      fun q hq ↦ hy.keepLow q (hzK q (ht.zKr q hq)), ht.keepHdr⟩
  have hbuf : ∀ {q : BitVec 64}, InRegions (hc0.block 24) q → K q := fun ⟨b, hb, hin⟩ ↦
    hy.k_of_B (ht.bBuf b hb) hin
  have hlm := hl.rt.2.1.2.2
  refine ⟨hry, ⟨hfr.wend, hfr.wsf, hfr.wtls,
    Nat.le_trans ht.c0le (chunksOf_mono (Nat.le_add_right _ _)), rfl, rfl⟩, ⟨⟨hl.rt,
      fun q hq ↦ ⟨(hl.lowOk q hq).1, (hl.lowOk q hq).2.1, hl.lowLive q hq⟩,
      fun q hq ↦ ?_, fun q hq ↦ hkeep q (ht.zKr q hq), hl.kept⟩, ⟨?_, ?_⟩, ?_, ht.c0cap, ht.cap63,
      fun b hb ↦ ⟨hl.bLive b (ht.bBuf b hb), (hlm b (hl.bLive b (ht.bBuf b hb))).1,
        (hlm b (hl.bLive b (ht.bBuf b hb))).2.1⟩, fun c hc ↦ ?_,
      fun c hc ↦ hl.bLive _ (ht.bChunks c hc), ht.chunkNe⟩, ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hkeep q (ht.zHdr q hq)
    exact ⟨show (st.data.dmem.get? q).isSome by rw [h1]; exact h2, h3, h4⟩
  · have := hkw (a := X.hb + BitVec.ofNat 64 0) (hhdr (o := 0) (by omega))
      (by rw [add_ofNat_zero]; exact ht.vec.1)
    rwa [add_ofNat_zero] at this
  · exact hkw (hhdr (o := 8) (by omega)) ht.vec.2
  · exact hkw (hhdr (o := 16) (by omega)) ht.len
  · have hc' : c < c0 := hc
    refine hkw (fun i hi ↦ hbuf ?_) (ht.ptrs c hc')
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_ofNat_add_ofNat]
    exact centry_inBlock (by have := ht.c0cap; omega) (by omega) ht.cap63
  · exact ⟨hpc.trans ((hp.label (j := 55) rfl).symm.trans (hps.label (j := 0) rfl)), hfr.rsp, hfr.df,
      rfl⟩

end

end

end ProverX64V3Clmul.Trace.Append
