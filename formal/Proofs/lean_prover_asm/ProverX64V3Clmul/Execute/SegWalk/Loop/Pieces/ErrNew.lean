module

public import ProverX64V3Clmul.Execute.SegWalk.Loop.Pieces.Env
public import ProverX64V3Clmul.Execute.SegWalk.OnStep
public import ProverX64V3Clmul.Execute.SegWalk.Callees
public import ProverX64V3Clmul.Execute.SegWalk.Handler
public import ProverAsm.Heavy
public import ProverX64V3Clmul.Execute.WalkMem.ErrCopy

/-!
# `walk::<Segment>`'s loop after `ExecError::new` (x86-64)

The loop's head and the handlers fail through `ExecError::new(out, program, pc, &fault)`, `out`
and the fault in the frame. The call takes the runtime from `σ` to `σ'` and hands out the error's
site `String` (`ErrNewPost`); it writes only `out`, its own stack and the runtime's memory.

- `SegOn.of_rt`: code on the segment's machine, under a runtime that owns none of the read-only
  data and keeps its bytes, the machine held under it.
- `Held.of_rt`: the loop's objects under a runtime that keeps the live blocks and owns nothing new
  that was mapped, memory agreeing on what `Held` reads.
- `On.errNewPre`: the call's precondition (`ExecErrorNewSpec`'s), from the loop's state and the
  walk's frame writes.
- `On.of_errNew`: back from the call, the loop holds the state with the new runtime, a `Step`
  handing out the error's blocks `eb` (none the loop's, none `TABLE`'s, which the call does not
  touch), and the error at `out` (`NewErrAt`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart' not_isNone_of_isSome)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

public section

variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σ' : RtState} {sa : BitVec 64}
  {h : SegHdrs} {s : SegMem GPow} {pg : Nat → BitVec 64} {pgt ga : BitVec 64} {n : Nat}
  {gh : GPowHdr} {tb : Option GPowHdr} {m0 m1 : MachineData}

/-- **Code on the segment's machine under a new runtime**: the runtime's precondition for `σ'` at
the same RSP, the machine held under `σ'`, the read-only data none of `σ'`'s and its bytes kept. -/
theorem SegOn.of_rt (O : SegOn rt S σ sa h s pg pgt ga n gh tb m0)
    (hrt : RtPre rt S σ' m1) (hr : rspOf m1 = rspOf m0) (hdf : m1.df = false)
    (hH : SegHeld σ' m1.dmem sa h s pg pgt ga n gh tb)
    (hro : ∀ p, RoByte p → ¬ σ'.own p ∧ m1.dmem.get? p = m0.dmem.get? p) :
    SegOn rt S σ' sa h s pg pgt ga n gh tb m1 := by
  have stk : ∀ {a : BitVec 64} {k : Nat}, Apart a k (rspOf m0 - BitVec.ofNat 64 S) (S + 8) →
      Apart a k (rspOf m1 - BitVec.ofNat 64 S) (S + 8) := fun h ↦ by rw [hr]; exact h
  have hca : ∀ {a : BitVec 64} {k : Nat}, ConstArea σ m0 S a k →
      (∀ i < k, RoByte (a + BitVec.ofNat 64 i)) → ConstArea σ' m1 S a k := fun hc hr' ↦
    ⟨hc.1, stk hc.2.1, fun i hi ↦ (hro _ (hr' i hi)).1⟩
  have hbytes : ∀ {a : BitVec 64} {bs : List UInt8}, BytesAt m0.dmem a bs →
      (∀ i < bs.length, RoByte (a + BitVec.ofNat 64 i)) → BytesAt m1.dmem a bs :=
    fun hb hr' i hi ↦ by rw [(hro _ (hr' i hi)).2]; exact hb i hi
  obtain ⟨hl, ⟨hfr, he, het⟩, hfa⟩ := O.consts
  have rLk : ∀ l ∈ lookupLabels, ∀ i < 16, RoByte (addrOf l + BitVec.ofNat 64 i) := fun l hl i hi ↦
    .inl (.inl ⟨l, hl, inRange_off0 hi⟩)
  have rFr : ∀ i < 6144, RoByte (addrOf Field.Inv.frobLabel + BitVec.ofNat 64 i) := fun i hi ↦
    .inl (.inr (.inl (inRange_off0 hi)))
  have rEr : ∀ i < 8, RoByte (errnoSlot + BitVec.ofNat 64 i) := fun i hi ↦ .inl (.inr (.inr (inRange_off0 hi)))
  have rVt : ∀ i < 8, RoByte (addrOf vtableLabel + 32#64 + BitVec.ofNat 64 i) := fun i hi ↦
    .inr (.inl (inRange_off0 hi))
  have rPl : ∀ x ∈ poolRegions, ∀ i < x.2, RoByte (x.1 + BitVec.ofNat 64 i) := fun x hx i hi ↦
    .inr (.inr (.inl ⟨x, hx, inRange_off0 hi⟩))
  have consts : HintsConsts σ' m1 S := by
    refine ⟨fun l hlm ↦ ?_, ⟨fun j hj i hi ↦ ?_, ⟨fun i hi ↦ by rw [(hro _ (rEr i hi)).2]; exact he.1 i hi, hca he.2 rEr⟩, het⟩, hca hfa rFr⟩
    · obtain ⟨hb, hal, hc⟩ := hl l hlm
      exact ⟨hbytes hb (fun i hi ↦ rLk l hlm i (by simpa [Field.Inv.spillBytes] using hi)), hal,
        hca hc (rLk l hlm)⟩
    · refine kword_of_agree (hfr j hj i hi) fun t ht ↦ (hro _ (.inl (.inr (.inl ?_)))).2
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact inRange_off0 (by omega)
  refine ⟨hrt, hdf, hH, consts,
    ⟨⟨⟨fun i hi ↦ ?_, ?_⟩, O.vtable.1.2⟩, hca O.vtable.2 rVt⟩, O.constsOff,
    ⟨stk O.tableOff.1, fun x hx b hb ↦ stk (O.tableOff.2 x hx b hb)⟩, fun r hr ↦ stk (O.stack r hr),
    fun c hc ↦ stk (O.emptyStack c hc), ?_, ?_, ?_, O.poolsOff⟩
  · rw [(hro _ (rVt i hi)).2]; exact O.vtable.1.1.1 i hi
  · obtain ⟨hm, hw⟩ := O.vtable.1.1
    rw [← hw]
    unfold wordOf
    congr 1
    refine List.map_congr_left fun i hi ↦ ?_
    rw [(hro _ (rVt i (List.mem_range.1 hi))).2]
  · obtain ⟨hpl, hu, hua, hur⟩ := O.pools
    have hU : (addrOf unwrittenLabel, 32) ∈ poolRegions := by simp [poolRegions]
    refine ⟨fun l hlm ↦ ?_, hbytes hu (fun i hi ↦ rPl _ hU i (by simpa using hi)),
      hca hua (rPl _ hU), hur⟩
    obtain ⟨hb, hal, hc, hr'⟩ := hpl l hlm
    have hx : (addrOf l, 16) ∈ poolRegions := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hlm
      rcases hlm with rfl | rfl <;> simp [poolRegions]
    exact ⟨hbytes hb (fun i hi ↦ rPl _ hx i (by simpa [poolBytes] using hi)), hal,
      hca hc (rPl _ hx), hr'⟩
  · obtain ⟨hpa, hpd, hcp⟩ := O.cachePools
    have rC : ∀ x ∈ HashTable.poolRegions SegWalk.cachePools, ∀ i < x.2,
        RoByte (x.1 + BitVec.ofNat 64 i) :=
      fun x hx i hi ↦ .inr (.inr (.inr (.inl ⟨x, hx, inRange_off0 hi⟩)))
    refine ⟨fun q hq ↦ ?_, hpd, fun x hx ↦ ⟨hca (hcp x hx).1 (rC x hx), (hcp x hx).2⟩⟩
    have hx : ((Kraken.label! q.1).toBitVec, q.2.length) ∈
        HashTable.poolRegions SegWalk.cachePools := List.mem_map.2 ⟨q, hq, rfl⟩
    exact ⟨hbytes (hpa q hq).1 (rC _ hx), (hpa q hq).2⟩
  · obtain ⟨hpa, hcp⟩ := O.segConsts
    have rS : ∀ x ∈ HashTable.poolRegions SegWalk.segConsts, ∀ i < x.2,
        RoByte (x.1 + BitVec.ofNat 64 i) :=
      fun x hx i hi ↦ .inr (.inr (.inr (.inr ⟨x, hx, inRange_off0 hi⟩)))
    refine ⟨fun q hq ↦ ?_, fun x hx ↦ ⟨hca (hcp x hx).1 (rS x hx), (hcp x hx).2⟩⟩
    have hx : ((Kraken.label! q.1).toBitVec, q.2.length) ∈
        HashTable.poolRegions SegWalk.segConsts := List.mem_map.2 ⟨q, hq, rfl⟩
    exact ⟨hbytes (hpa q hq).1 (rS _ hx), (hpa q hq).2⟩

end

end ProverX64V3Clmul.Execute.SegWalk

namespace ProverX64V3Clmul.Execute.SegWalk.Loop

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun
open ProverX64V3Clmul.Hints (inRange_off0 tableNew TableMem vtableLabel GPowHdr)
open ProverX64V3Clmul.KeccakGkr (Frame not_inRange_of_apart' not_isNone_of_isSome isNone_of_kept
  toNat_sub_of_le)
open ProverX64V3Clmul.Execute.LoopEnv (inRegions_mono)

public section

variable [Kraken.Labels] {c : Ctx} {s : LS}

omit [Kraken.Labels] in
/-- Four bytes written little-endian are the word, below `2 ^ 32`. -/
theorem wordAt4_of_bytes {d : DataMem} {a x : BitVec 64} (hx : x.toNat < 2 ^ 32)
    (h : BytesAt d a ((List.range 4).map (NativeRustcX64.Sym.byteOf x))) : WordAt d a 4 x.toNat :=
  ProverAsm.Runtime.wordAt_of_digits (by simpa using hx) fun i hi ↦ by
    have := h i (by simpa using hi)
    simp only [List.getElem_map, List.getElem_range] at this
    rw [this, ProverAsm.Runtime.LibcWitness.byteOf_eq]

omit [Kraken.Labels] in
/-- A block of the taken streams', rows' or Keccak steps' is a block of the loop's. -/
theorem LS.mem_blocks_rest {y : Region} (hy : y ∈ s.hs.block 40 ++ rowBlocks s.rs ++ s.lb) :
    y ∈ s.blocks := by
  rcases List.mem_append.mp hy with hy | hy
  · rcases List.mem_append.mp hy with hy | hy
    · exact LS.hs_blocks hy
    · exact LS.rows_blocks hy
  · exact LS.lb_blocks hy

/-- The loop's state under the runtime's state `σ'`. -/
@[expose] def LS.withRt (s : LS) (σ' : RtState) : LS := { s with σ := σ' }

omit [Kraken.Labels] in
/-- The callees' stack, as `Held` and the shared reads state it. -/
theorem Ctx.win_eq (c : Ctx) :
    c.R - BitVec.ofNat 64 (c.hS + 8) = c.R - 8#64 - BitVec.ofNat 64 c.hS := by
  rw [BitVec.ofNat_add]
  ring

/-- **A jump table's byte is data memory.** -/
theorem segJt_mapped {d : DataMem} (h : SegJtAt d) {r : Region} (hr : r ∈ segJtRegions)
    {p : BitVec 64} (hp : InRange r.1 r.2 p) : (d.get? p).isSome := by
  have hr' : r = (addrOf (segJtLabel 0), 4 * (segJtTargets 0).length) ∨
      r = (addrOf (segJtLabel 1), 4 * (segJtTargets 1).length) := by
    simpa [segJtRegions] using hr
  obtain ⟨t, ht, rfl⟩ : ∃ t < 2, r = (addrOf (segJtLabel t), 4 * (segJtTargets t).length) := by
    rcases hr' with rfl | rfl
    · exact ⟨0, by decide, rfl⟩
    · exact ⟨1, by decide, rfl⟩
  obtain ⟨j, hj, rfl⟩ : ∃ j < 4 * (segJtTargets t).length,
      p = addrOf (segJtLabel t) + BitVec.ofNat 64 j :=
    ⟨(p - addrOf (segJtLabel t)).toNat, hp, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; abel⟩
  obtain ⟨v, hv, -⟩ := h t ht (j / 4) (by omega)
  have := hv.1 (j % 4) (Nat.mod_lt _ (by decide))
  rwa [← add_ofNat_add, show 4 * (j / 4) + j % 4 = j by omega] at this

/-- **`Held` under a new runtime**: memory agreeing on what `Held` reads (`heldReads`,
`heldFrame`) and the step count; the frame under the new runtime (`FrameOk`); the runtime keeping
the live blocks and owning nothing new that was mapped. -/
theorem Held.of_rt {d : DataMem} (H : Held c s d) {d' : DataMem} {σ' : RtState} (hk : Kept d d')
    (hag : ∀ p, heldReads c s d p → d'.get? p = d.get? p)
    (hfr : ∀ p, heldFrame c p → d'.get? p = d.get? p)
    (hst : WordAt d' (c.slot 1384) 8 s.r.steps) (htk : TakenAt c s d')
    (hlive : ∀ b ∈ s.σ.live, b ∈ σ'.live) (hown : ∀ p, σ'.own p → s.σ.own p ∨ (d.get? p).isNone)
    (hF : FrameOk σ' d' c.R c.sa s.h s.mem c.pg c.pgt c.ga c.n c.gh s.tb) :
    Held c (s.withRt σ') d' := by
  have H1 : Held c s d' :=
    H.agreeR (b := s.mem.seg.abandoned) (f := s.r.bytecodeCount) hk hag hfr hst htk
  -- A byte the runtime comes to own was its own or unmapped.
  have hno : ∀ {p : BitVec 64}, ¬ s.σ.own p → (d.get? p).isSome → ¬ σ'.own p := fun h1 h2 ho ↦
    (hown _ ho).elim h1 (not_isNone_of_isSome h2)
  have hmapR : ∀ r ∈ c.fixedRegs ++ s.blocks, ∀ p, InRange r.1 r.2 p → (d.get? p).isSome := by
    intro r hr p hp
    obtain ⟨j, hj, rfl⟩ : ∃ j < r.2, p = r.1 + BitVec.ofNat 64 j :=
      ⟨(p - r.1).toNat, hp, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; abel⟩
    rcases List.mem_append.1 hr with hr | hr
    · exact H.mapped r hr j hj
    · exact (H.live r hr).2.1 j hj
  exact
  { H1 with
    frame := hF
    rows := { H1.rows with live := fun b hb ↦ ⟨hlive _ (H1.rows.live b hb).1, (H1.rows.live b hb).2⟩ }
    live := fun b hb ↦ ⟨hlive _ (H1.live b hb).1, (H1.live b hb).2⟩
    notOwned := fun p ⟨r, hr, hp⟩ ↦ hno (H.notOwned p ⟨r, hr, hp⟩) (hmapR r hr p hp)
    readsOk := fun p hp ↦ ⟨hno (H.readsOk p hp).1 (H.readsOk p hp).2.1, (H1.readsOk p hp).2⟩
    sites := ⟨H1.sites.1, fun q hq ↦ by
      have hq' : sitesFoot d (BitVec.ofNat 64 c.ph.program.toNat) q :=
        sitesFoot_of_agree (fun q hq ↦ hag q (.inr (.inr (.inr (.inr (.inr (.inl hq))))))) hq
      exact ⟨hno (H.sites.2 q hq').1 (SitesAt.foot_mapped H.sites.1 hq'), (H1.sites.2 q hq).2⟩⟩
    jt := ⟨H1.jt.1, fun r hr ↦ ⟨(H1.jt.2 r hr).1, fun p ⟨r', hr', hp⟩ ↦ by
      rw [List.mem_singleton.1 hr'] at hp
      exact hno ((H.jt.2 r hr).2.1 p ⟨r, List.mem_singleton_self _, hp⟩)
        (segJt_mapped H.jt.1 hr hp), (H1.jt.2 r hr).2.2⟩⟩
    errConsts := ⟨H1.errConsts.1, fun r hr ↦ ⟨(H1.errConsts.2 r hr).1, fun p ⟨r', hr', hp⟩ ↦ by
      rw [List.mem_singleton.1 hr'] at hp
      exact hno ((H.errConsts.2 r hr).2.1 p ⟨r, List.mem_singleton_self _, hp⟩)
        (H.err_mapped hr hp), (H1.errConsts.2 r hr).2.2⟩⟩
    kconsts := ⟨H1.kconsts.1, fun r hr ↦ ⟨(H1.kconsts.2 r hr).1, fun p ⟨r', hr', hp⟩ ↦ by
      rw [List.mem_singleton.1 hr'] at hp
      exact hno ((H.kconsts.2 r hr).2.1 p ⟨r, List.mem_singleton_self _, hp⟩)
        (H.kc_mapped hr hp), (H1.kconsts.2 r hr).2.2⟩⟩ }

/-! ## The frame and the callees' stack -/

section
variable {m0 m : MachineData}

omit [Kraken.Labels] in
/-- A slot's address. -/
theorem slot_toNat (hnw : NoWrap (c.R - 8#64) frameRegBytes) {o : Nat} (ho : o + 8 < frameRegBytes) :
    (c.slot o).toNat = (c.R - 8#64).toNat + (o + 8) := by
  have hF : frameRegBytes = 2808 := rfl
  unfold NoWrap at hnw
  rw [← c.slot_eq, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := o + 8) (by omega),
    Nat.mod_eq_of_lt (by omega)]

omit [Kraken.Labels] in
/-- A slot's bytes are the frame's. -/
theorem slot_inFrame (hnw : NoWrap (c.R - 8#64) frameRegBytes) {o n : Nat}
    (hle : o + 8 + n ≤ frameRegBytes) (hn : 0 < n) {p : BitVec 64} (hp : InRange (c.slot o) n p) :
    c.inFrame p := by
  obtain ⟨h1, h2⟩ := slot_range hnw hle hn hp
  have hnw' := hnw
  unfold NoWrap at hnw'
  show InRange (c.R - 8#64) frameRegBytes p
  rw [ProverX64V3Clmul.Runtime.inRange_iff hnw']
  omega

/-- **The callees' stack is none of the frame's**, the call from `R - 8`. -/
theorem On.frame_not_scratch (h : On c s m0) (hrsp : rspOf m = c.R - 8#64) {p : BitVec 64}
    (hp : c.inFrame p) : ¬ scratch m c.hS p := by
  have hT := h.on.rt.1.1
  rw [h.rsp] at hT
  have hnw : NoWrap (c.R - 8#64) frameRegBytes :=
    (h.loop_ok _ (List.mem_append_left _ List.mem_cons_self)).2
  unfold NoWrap at hnw
  have e8 : (c.R - 8#64).toNat = c.R.toNat - 8 := toNat_sub_of_le (S := 8) (by omega)
  have eS : (c.R - 8#64 - BitVec.ofNat 64 c.hS).toNat = c.R.toNat - 8 - c.hS := by
    rw [toNat_sub_of_le (by rw [e8]; omega), e8]
  intro hs
  unfold scratch at hs
  rw [hrsp, ProverX64V3Clmul.Runtime.inRange_iff (by rw [eS]; omega), eS] at hs
  have hp' : InRange (c.R - 8#64) frameRegBytes p := hp
  rw [ProverX64V3Clmul.Runtime.inRange_iff hnw, e8] at hp'
  omega

omit [Kraken.Labels] in
/-- The callees' stack lies in the window `Held` keeps its regions off. -/
theorem scratch_win (hrsp : rspOf m = c.R - 8#64) {p : BitVec 64} (hp : scratch m c.hS p) :
    InRange (c.R - 8#64 - BitVec.ofNat 64 c.hS) (c.hS + 16) p := by
  unfold scratch at hp
  rw [hrsp] at hp
  exact LoopEnv.inRange_mono (by omega) hp

/-- **A byte off the callees' stack and the frame, the callees' return slot `R`**: a byte of the
walk's own stack below `R + 8` off the callees' (`scratchRet` from `R - 8`) is the frame's. -/
theorem On.retWin_frame (h : On c s m0) (hrsp : rspOf m = c.R - 8#64) {p : BitVec 64}
    (hp : scratchRet m0 (c.hS + 8) p) (hn : ¬ scratchRet m c.hS p) : c.inFrame p := by
  have hT := h.on.rt.1.1
  have htop := h.on.rt.1.2.1
  rw [h.rsp] at hT htop
  have hnw : NoWrap (c.R - 8#64) frameRegBytes :=
    (h.loop_ok _ (List.mem_append_left _ List.mem_cons_self)).2
  unfold NoWrap at hnw
  have e8 : (c.R - 8#64).toNat = c.R.toNat - 8 := toNat_sub_of_le (S := 8) (by omega)
  have hF : frameRegBytes = 2808 := rfl
  unfold scratchRet at hp hn
  rw [h.rsp] at hp
  rw [hrsp] at hn
  have e1 : (c.R - BitVec.ofNat 64 (c.hS + 8)).toNat = c.R.toNat - (c.hS + 8) := toNat_sub_of_le hT
  have e2 : (c.R - 8#64 - BitVec.ofNat 64 c.hS).toNat = c.R.toNat - 8 - c.hS := by
    rw [toNat_sub_of_le (by rw [e8]; omega), e8]
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e1]; omega), e1] at hp
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e2]; omega), e2] at hn
  show InRange (c.R - 8#64) frameRegBytes p
  rw [ProverX64V3Clmul.Runtime.inRange_iff hnw, e8, hF]
  omega

end

section
variable {m : MachineData}

omit [Kraken.Labels] in
/-- A byte the pieces keep in the frame is the frame's. -/
theorem inFrame_of_keep (hnw : NoWrap (c.R - 8#64) frameRegBytes) {st : Bool} {p : BitVec 64}
    (hp : slotBytes c p ∨ heldFrame c p ∨ (st ∧ InRange (c.slot 1384) 8 p)) : c.inFrame p := by
  obtain ⟨r, hr, h1, h2⟩ := keep_range hnw hp
  have hle : ∀ r ∈ keepRanges st, r.1 + r.2 ≤ frameRegBytes := by cases st <;> decide
  have := hle r hr
  have hnw' := hnw
  unfold NoWrap at hnw'
  show InRange (c.R - 8#64) frameRegBytes p
  rw [ProverX64V3Clmul.Runtime.inRange_iff hnw']
  omega

/-- **A byte of the frame is none of the read-only data's** the segment's calls read. -/
theorem On.frame_not_ro (h : On c s m) {p : BitVec 64} (hq : c.inFrame p) : ¬ RoByte p := by
  have O := h.on
  have hF := h.held.frame
  have hnwF : NoWrap (frameReg c.R).1 (frameReg c.R).2 := hF.noWrap
  have off : ∀ {x : Region}, NoWrap x.1 x.2 → Apart x.1 x.2 (frameReg c.R).1 (frameReg c.R).2 →
      ¬ InRange x.1 x.2 p := fun hnw hap hin ↦ not_inRange_of_apart' hnw hnwF hap hin hq
  rintro ((⟨l, hl, hin⟩ | hin | hin) | hin | ⟨x, hx, hin⟩ | ⟨x, hx, hin⟩ | ⟨x, hx, hin⟩)
  · exact off (x := (addrOf l, 16)) (O.consts.1 l hl).2.2.1
      (hF.lookups l hl _ List.mem_cons_self) hin
  · exact off (x := (addrOf Field.Inv.frobLabel, 6144)) O.consts.2.2.1 hF.frob hin
  · exact off (x := (Hints.errnoSlot, 8)) O.consts.2.1.2.1.2.1 hF.errno hin
  · exact off (x := (addrOf vtableLabel + 32#64, 8)) O.vtable.1.2 hF.vtable hin
  · refine off ?_ (hF.pools x (List.mem_append_left _ hx)) hin
    simp only [poolRegions, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact (O.pools.1 _ (by simp)).2.2.1.1
    · exact (O.pools.1 _ (by simp)).2.2.1.1
    · exact O.pools.2.2.1.1
  · exact off (O.cachePools.2.2 x hx).1.1 (hF.pools x (List.mem_append_right _ hx)) hin
  · exact off (O.segConsts.2 x hx).1.1 (hF.segConsts x hx) hin

end

/-! ## `ExecError::new` from the loop -/

section
variable {m0 m m' : MachineData}

/-- **`ExecError::new`'s precondition from the loop**: from the loop's state `s` at `m0`, the walk
writes frame bytes `W0` and calls `ExecError::new` (RSP `R - 8`) with `out` (RDI) the slot `oo`,
the fault (RCX) the slot `of`, apart, and the program (RSI). -/
theorem On.errNewPre (h : On c s m0) (hrsp : rspOf m = c.R - 8#64) (hdf : m.df = false)
    (hk0 : Kept m0.dmem m.dmem) {W0 : BitVec 64 → Prop} (hs0 : SameOutside m0.dmem m.dmem W0)
    (hW0 : ∀ p, W0 p → c.inFrame p)
    {oo of : Nat} (hrdi : reg m .rdi = c.slot oo) (hoo : oo + 8 + errBytes ≤ frameRegBytes)
    (hrcx : reg m .rcx = c.slot of) (hof : of + 8 + faultBytes ≤ frameRegBytes)
    (hap : oo + errBytes ≤ of ∨ of + faultBytes ≤ oo) (hrsi : reg m .rsi = c.ph.program) :
    ErrNewPre c.rt c.hS s.σ m := by
  have H := h.held
  have hPc := SegOn.call h.on H.frame h.rsp h.align hrsp hdf hk0
    (fun p hp ↦ hs0 p fun hw ↦ hp (hW0 p hw))
  have hnw : NoWrap (c.R - 8#64) frameRegBytes :=
    (h.loop_ok _ (List.mem_append_left _ List.mem_cons_self)).2
  have hT := h.on.rt.1.1
  rw [h.rsp] at hT
  have hfr : frameReg c.R ∈ c.fixedRegs ++ s.blocks := List.mem_append_left _ List.mem_cons_self
  have e8 : (c.R - 8#64).toNat = c.R.toNat - 8 := toNat_sub_of_le (S := 8) (by omega)
  have hE : errBytes = 104 := rfl
  have hFa : faultBytes = 72 := rfl
  have hF : frameRegBytes = 2808 := rfl
  have hnw' := hnw
  unfold NoWrap at hnw'
  have mapped : ∀ {o n : Nat}, o + 8 + n ≤ frameRegBytes → Mapped m.dmem (c.slot o) n := by
    intro o n hle i hi
    rw [← c.slot_eq, ← add_ofNat_add]
    exact hk0 _ (H.mapped _ List.mem_cons_self _ (by show o + 8 + i < frameRegBytes; omega))
  have hto := slot_toNat hnw (o := oo) (by omega)
  have htf := slot_toNat hnw (o := of) (by omega)
  have hstk : (rspOf m - BitVec.ofNat 64 c.hS).toNat = c.R.toNat - 8 - c.hS := by
    rw [hrsp, toNat_sub_of_le (by rw [e8]; omega), e8]
  -- The callee's stack and return slot: the bytes below the loop's frame.
  have hscr : rspOf m - BitVec.ofNat 64 c.hS = c.R - 8#64 - BitVec.ofNat 64 c.hS := by rw [hrsp]
  have hstkR : c.R - 8#64 - BitVec.ofNat 64 c.hS = c.R - BitVec.ofNat 64 (c.hS + 8) := by
    rw [BitVec.ofNat_add]; abel
  -- The sites' bytes: off the frame, so as at `m0`.
  have hsag : ∀ q, sitesFoot m0.dmem c.ph.program q → m.dmem.get? q = m0.dmem.get? q :=
    fun q hq ↦ hs0 q fun hw ↦ (H.sites.2 q (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; exact hq)).2.1
      ⟨_, List.mem_append_left _ List.mem_cons_self, hW0 q hw⟩
  have hs := H.sites.1
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at hs
  refine ⟨hPc.rt, hdf, hPc.align, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hrdi]; exact mapped hoo
  · rw [hrdi]; unfold NoWrap; rw [hto]; omega
  · rintro p ⟨r, hr, hp⟩
    rw [List.mem_singleton.1 hr, hrdi] at hp
    exact H.notOwned p ⟨_, hfr, slot_inFrame hnw hoo (by decide) hp⟩
  · intro l hl i hi hp
    rw [hrdi] at hp
    exact H.got _ hfr l hl i hi (slot_inFrame hnw hoo (by decide) hp)
  · rw [hrdi]; unfold Apart; rw [hto, hstk]; omega
  · rw [hrcx]; exact mapped hof
  · rw [hrcx]; unfold NoWrap; rw [htf]; omega
  · rw [hrcx]; unfold Apart; rw [htf, hstk]; omega
  · intro i hi
    rw [hrcx]
    exact H.notOwned _ ⟨_, hfr, slot_inFrame hnw hof (by decide) (inRange_off0 hi)⟩
  · rw [hrcx, hrdi]; unfold Apart; rw [hto, htf]; omega
  · rw [hrsi]
    exact SitesAt.of_foot hs hsag
  · intro q hq
    rw [hrsi] at hq
    have hq0 := sitesFoot_of_agree hsag hq
    obtain ⟨hown, -, -, hstq⟩ :=
      H.sites.2 q (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; exact hq0)
    refine ⟨hown, fun hin ↦ hstq ?_⟩
    unfold scratchRet at hin
    rw [hscr, hstkR] at hin
    exact LoopEnv.inRange_mono (by omega) hin
  · intro pr hpr
    exact Hints.BytesAt.of_agree (H.errConsts.1 pr hpr) fun i hi ↦ hs0 _ fun hw ↦
      H.err_off (List.mem_map_of_mem hpr) (inRange_off0 hi) (hW0 _ hw)
  · intro r hr
    obtain ⟨hnwr, hno, -, -, hst⟩ := H.errConsts.2 r hr
    refine ⟨hnwr, ?_, fun i hi ↦ hno _ ⟨r, List.mem_singleton_self _, inRange_off0 hi⟩⟩
    rw [hscr]
    unfold Apart at hst ⊢
    omega

/-- **The loop after `ExecError::new`**: from the loop's state `s` at `m0`, the walk writes frame
bytes `W0` off what the loop keeps there and calls `ExecError::new` (RSP `R - 8`) into `out` (RDI),
frame bytes off what the loop keeps; the call returns in `ErrNewPost`, memory kept (`hkc`), RSP back at `R`. Then the
loop holds the state with the callee's runtime `σ'`, the run from `m0` is a `Step` handing out the
error's blocks `eb`, which no block live before holds, and `out` holds the error. -/
theorem On.of_errNew (h : On c s m0) (hrsp : rspOf m = c.R - 8#64) (hdf : m.df = false)
    (hk0 : Kept m0.dmem m.dmem) {W0 : BitVec 64 → Prop} (hs0 : SameOutside m0.dmem m.dmem W0)
    (hW0 : ∀ p, W0 p → c.inFrame p ∧
      ¬ (slotBytes c p ∨ heldFrame c p ∨ (true ∧ InRange (c.slot 1384) 8 p)))
    (hout : ∀ p, InRange (reg m .rdi) errBytes p → c.inFrame p ∧
      ¬ (slotBytes c p ∨ heldFrame c p ∨ (true ∧ InRange (c.slot 1384) 8 p)))
    {f : Nat → Option UInt8} (hpost : ErrNewPost c.rt c.hS s.σ f m m') (hkc : Kept m.dmem m'.dmem)
    (hrsp' : rspOf m' = c.R) (hr15 : reg m .r15 = reg m0 .r15) :
    ∃ (σ' : RtState) (eb : List Region), On c (s.withRt σ') m' ∧
      Step c s (s.withRt σ') eb m0 m' ∧ NewErrAt m'.dmem (reg m .rdi) f (u32Arg m .rdx) eb ∧
      (∀ b ∈ eb, b ∉ s.σ.live) ∧
      ∀ p, c.inFrame p → ¬ W0 p → ¬ InRange (reg m .rdi) errBytes p →
        m'.dmem.get? p = m0.dmem.get? p := by
  obtain ⟨hdf', σ', eb, hrp, hno, hnew, hswap, hhand, hhkE⟩ := hpost
  have H := h.held
  have O := h.on
  have hPc := SegOn.call O H.frame h.rsp h.align hrsp hdf hk0
    (fun p hp ↦ hs0 p fun hw ↦ hp (hW0 p hw).1)
  have hfr : frameReg c.R ∈ c.fixedRegs ++ s.blocks := List.mem_append_left _ List.mem_cons_self
  have hFm : ∀ p, c.inFrame p → ¬ s.σ.own p ∧ (m0.dmem.get? p).isSome := fun p hp ↦
    ⟨H.notOwned p ⟨_, hfr, hp⟩, H.frame_mapped hp |>.1⟩
  -- The runs: the walk's frame writes, then the call.
  have F0 : Frame c.rt s.σ s.σ W0 (fun _ ↦ False) m0 m :=
    ProverX64V3Clmul.Execute.SegWalk.Frame.of_safe O.rt.2.1 O.rt.2.2.1 O.rt.2.2.2.2.1 hk0 hs0
      (fun p hp ↦ (hFm p (hW0 p hp).1).1) fun l hl i hi hp ↦ H.got _ hfr l hl i hi (hW0 _ hp).1
  have F1 := ProverX64V3Clmul.KeccakGkr.Frame.of_post hrp
  obtain ⟨-, hinv, hla, hsame, hown0, hgs⟩ := F0.trans F1
  have hk : Kept m0.dmem m'.dmem := fun p hp ↦ hkc p (hk0 p hp)
  -- The writes: the frame and the callees' stack; the runtime owns nothing new that was mapped.
  set X : BitVec 64 → Prop := fun p ↦ c.inFrame p ∨ scratch m c.hS p with hX
  have hsX : SameOutside m0.dmem m'.dmem (fun p ↦ s.σ.own p ∨ X p ∨ (m0.dmem.get? p).isNone) :=
    fun p hp ↦ hsame p fun hh ↦ hp (by
      rcases hh with hh | (hh | hh) | (hh | hh) | hh
      · exact .inl hh
      · exact .inr (.inl (.inl (hW0 p hh).1))
      · exact .inr (.inl (.inr hh))
      · exact hh.elim
      · exact .inr (.inl (.inl (hout p hh).1))
      · exact .inr (.inr hh))
  have hown : ∀ p, σ'.own p → s.σ.own p ∨ (m0.dmem.get? p).isNone := fun p ho ↦ by
    rcases hown0 p ho with hh | hh | hh | hh
    · exact .inl hh
    · exact .inr hh
    · exact hh.elim
    · exact absurd ho (hno p ⟨_, List.mem_singleton_self _, hh⟩)
  have F : Frame c.rt s.σ σ' X (fun _ ↦ False) m0 m' :=
    ⟨fun p _ hp ↦ hk p hp, hinv, hla, fun p hp ↦ hsX p fun hh ↦ hp (hh.elim .inl fun h ↦ h.elim (.inr ∘ .inl)
      (.inr ∘ .inr ∘ .inr)), fun p hp ↦ (hown p hp).elim .inl (.inr ∘ .inl), hgs⟩
  -- What the loop reads, off the frame and the callees' stack, mapped and not the runtime's, is
  -- kept.
  have keep : ∀ p, ¬ s.σ.own p → (m0.dmem.get? p).isSome → ¬ c.inFrame p →
      ¬ InRange (c.R - 8#64 - BitVec.ofNat 64 c.hS) (c.hS + 16) p →
      m'.dmem.get? p = m0.dmem.get? p := fun p h1 h2 h3 h4 ↦ hsX p fun hh ↦ by
    rcases hh with hh | (hh | hh) | hh
    · exact h1 hh
    · exact h3 hh
    · exact h4 (scratch_win hrsp hh)
    · exact not_isNone_of_isSome h2 hh
  have hwin : c.R - BitVec.ofNat 64 (c.hS + 8) = c.R - 8#64 - BitVec.ofNat 64 c.hS := c.win_eq
  have hnwW : NoWrap (c.R - 8#64 - BitVec.ofNat 64 c.hS) (c.hS + 16) := by
    have := ProverX64V3Clmul.Execute.SegWalk.stack_noWrap O.rt.1
    rwa [h.rsp, hwin] at this
  have offW : ∀ {r : Region}, NoWrap r.1 r.2 →
      Apart r.1 r.2 (c.R - 8#64 - BitVec.ofNat 64 c.hS) (c.hS + 16) → ∀ p, InRange r.1 r.2 p →
      ¬ InRange (c.R - 8#64 - BitVec.ofNat 64 c.hS) (c.hS + 16) p :=
    fun hnw hap p hp hq ↦ not_inRange_of_apart' hnw hnwW hap hp hq
  have hblkK : ∀ r ∈ c.fixedRegs.tail ++ s.blocks, ∀ p, InRange r.1 r.2 p →
      m'.dmem.get? p = m0.dmem.get? p := by
    intro r hr p hin
    have hr' : r ∈ c.fixedRegs ++ s.blocks := by
      rcases List.mem_append.1 hr with hr | hr
      · exact List.mem_append_left _ (List.mem_of_mem_tail hr)
      · exact List.mem_append_right _ hr
    have hrR : r ∈ s.regions c := by
      rcases List.mem_append.1 hr' with hr | hr
      · exact List.mem_append_left _ (List.mem_append_left _ hr)
      · exact List.mem_append_right _ hr
    have hmap : (m0.dmem.get? p).isSome := by
      obtain ⟨j, hj, rfl⟩ : ∃ j < r.2, p = r.1 + BitVec.ofNat 64 j :=
        ⟨(p - r.1).toNat, hin, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; abel⟩
      rcases List.mem_append.1 hr' with hr | hr
      · exact H.mapped r hr j hj
      · exact (H.live r hr).2.1 j hj
    have hnf : ¬ c.inFrame p := by
      rcases List.mem_append.1 hr with hr | hr
      · intro hf
        have hd := H.disj
        rw [regions_cons] at hd
        obtain ⟨hnw, hpw⟩ := hd
        have hmem : r ∈ ([(c.res, walkResBytes), (c.ra, runBytes), (c.la, 24)] ++
            segRegions c.sa c.ga c.pgt c.n c.pg s.h c.gh s.mem.mem.g) ++ s.blocks :=
          List.mem_append_left _ (List.mem_append_left _ hr)
        exact not_inRange_of_apart' (hnw _ List.mem_cons_self) (hnw _ (List.mem_cons_of_mem _ hmem))
          (List.rel_of_pairwise_cons hpw hmem) hf hin
      · exact H.blocks_off ⟨r, hr, hin⟩
    exact keep p (H.notOwned p ⟨r, hr', hin⟩) hmap hnf
      (offW (H.disj.1 r hrR) (H.stack r (by
        rcases List.mem_append.1 hr with hr | hr
        · exact List.mem_append_right _ hr
        · exact List.mem_append_left _ hr)) p hin)
  have hagR : ∀ p, heldReads c s m0.dmem p → m'.dmem.get? p = m0.dmem.get? p := by
    intro p hp
    rcases hp with hr | ⟨r, hr, hin⟩ | hin | hin | ⟨r, hr, hin⟩ | hq | ⟨r, hr, hin⟩ | ⟨r, hr, hin⟩
    · obtain ⟨h1, h2, -, h4⟩ := H.readsOk p hr
      exact keep p h1 h2 (H.reads_off hr) (by rw [← hwin]; exact h4)
    · exact hblkK r (List.mem_append_right _ (LS.mem_blocks_rest hr)) p hin
    · exact hblkK (c.ra, runBytes) (List.mem_append_left _ (by simp [Ctx.fixedRegs])) p hin
    · exact hblkK (c.la, 24) (List.mem_append_left _ (by simp [Ctx.fixedRegs])) p hin
    · obtain ⟨hnw, hown', -, -, -, hst⟩ := H.jt.2 r hr
      exact keep p (hown' p ⟨r, List.mem_singleton_self _, hin⟩) (segJt_mapped H.jt.1 hr hin)
        (H.jt_off hr hin) (offW hnw hst p hin)
    · obtain ⟨h1, h2, -, h4⟩ := H.sites.2 p hq
      exact keep p h1 (SitesAt.foot_mapped H.sites.1 hq) (fun hf ↦ h2 ⟨_, List.mem_append_left _
        List.mem_cons_self, hf⟩) (by rw [← hwin]; exact h4)
    · obtain ⟨hnw, hown', -, -, hst⟩ := H.errConsts.2 r hr
      exact keep p (hown' p ⟨r, List.mem_singleton_self _, hin⟩) (H.err_mapped hr hin)
        (H.err_off hr hin) (offW hnw hst p hin)
    · obtain ⟨hnw, hown', -, -, hst⟩ := H.kconsts.2 r hr
      exact keep p (hown' p ⟨r, List.mem_singleton_self _, hin⟩) (H.kc_mapped hr hin)
        (H.kc_off hr hin) (offW hnw hst p hin)
  -- The frame's bytes the loop keeps.
  have hagF : ∀ p, c.inFrame p → ¬ W0 p → ¬ InRange (reg m .rdi) errBytes p →
      m'.dmem.get? p = m0.dmem.get? p := fun p hf hw ho ↦ hsame p fun hh ↦ by
    rcases hh with hh | (hh | hh) | (hh | hh) | hh
    · exact (hFm p hf).1 hh
    · exact hw hh
    · exact h.frame_not_scratch hrsp hf hh
    · exact hh
    · exact ho hh
    · exact not_isNone_of_isSome (hFm p hf).2 hh
  have hnwF : NoWrap (c.R - 8#64) frameRegBytes :=
    (h.loop_ok _ (List.mem_append_left _ List.mem_cons_self)).2
  have hkeepF : ∀ p, (slotBytes c p ∨ heldFrame c p ∨ (true ∧ InRange (c.slot 1384) 8 p)) →
      m'.dmem.get? p = m0.dmem.get? p := fun p hp ↦
    hagF p (inFrame_of_keep hnwF hp) (fun hw ↦ (hW0 p hw).2 hp) fun ho ↦ (hout p ho).2 hp
  -- The segment's machine under the new runtime.
  have hlive : ∀ b ∈ s.σ.live, b ∈ σ'.live := fun b hb ↦ (hswap b).2 (.inl ⟨hb, fun h ↦ by cases h⟩)
  have hG : ∀ p, Foot c.sa s.h s.mem c.pg c.pgt c.ga c.n c.gh s.tb p →
      ¬ InRange (reg m .rdi) errBytes p := fun p hp hin ↦
    foot_not_frame O.held H.frame hp (hout p hin).1
  have hSH : SegHeld σ' m'.dmem c.sa s.h s.mem c.pg c.pgt c.ga c.n c.gh s.tb :=
    (hPc.held.agree hkc fun p hp ↦ hPc.toSegOn.foot_same hrp hp (hG p hp)).of_rt hlive
      fun p hp ho ↦ by
        rcases hrp.2.2.2.2.1 p ho with h1 | h1 | h1
        · exact h1
        · exact absurd h1 (not_isNone_of_isSome (hPc.toSegOn.foot hp).2.2)
        · exact absurd h1 (hG p hp)
  have hrt : RtPre c.rt (c.hS + 8) σ' m' :=
    ProverX64V3Clmul.KeccakGkr.RtPre.at_frame (j := 0) O.rt F (fun _ h ↦ h.elim)
      (by rw [hrsp', h.rsp, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero])
  have hro : ∀ p, SegWalk.RoByte p → ¬ σ'.own p ∧ m'.dmem.get? p = m0.dmem.get? p := by
    intro p hp
    obtain ⟨x, hin, hmap, hca, -⟩ := O.ro hp
    obtain ⟨j, hj, rfl⟩ : ∃ j < x.2, p = x.1 + BitVec.ofNat 64 j :=
      ⟨(p - x.1).toNat, hin, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; abel⟩
    have h1 : ¬ s.σ.own (x.1 + BitVec.ofNat 64 j) := hca.2.2 j hj
    have h2 := hmap j hj
    have hap := hca.2.1
    rw [h.rsp, hwin, show c.hS + 8 + 8 = c.hS + 16 by omega] at hap
    exact ⟨fun ho ↦ (hown _ ho).elim h1 (not_isNone_of_isSome h2),
      keep _ h1 h2 (fun hf ↦ h.frame_not_ro hf hp) (offW hca.1 hap _ hin)⟩
  have hOn : SegOn c.rt (c.hS + 8) σ' c.sa s.h s.mem c.pg c.pgt c.ga c.n c.gh s.tb m' :=
    O.of_rt hrt (hrsp'.trans h.rsp.symm) hdf' hSH hro
  -- The loop's objects under the new runtime.
  have hF : FrameOk σ' m'.dmem c.R c.sa s.h s.mem c.pg c.pgt c.ga c.n c.gh s.tb :=
    { H.frame with
      mapped := fun i hi ↦ hk _ (H.frame.mapped i hi)
      notOwned := fun p hp ho ↦ by
        obtain ⟨r, hr, hin⟩ := hp
        rw [List.mem_singleton.1 hr] at hin
        exact (hown p ho).elim (hFm p hin).1 (not_isNone_of_isSome (hFm p hin).2) }
  have htk : TakenAt c s m'.dmem := H.taken.agree fun p hp ↦ by
    rcases hp with hp | hp | hp
    · exact hagR p (.inr (.inl (inRegions_mono
        (fun _ hb ↦ List.mem_append_left _ (List.mem_append_left _ hb)) hp)))
    · obtain ⟨r, hr, hin⟩ := hp
      exact hblkK r (List.mem_append_right _ (LS.hc_blocks hr)) p hin
    · exact hagR p (.inl hp)
  have hHeld : Held c (s.withRt σ') m'.dmem :=
    H.of_rt hk hagR (fun p hp ↦ hkeepF p (.inr (.inl hp)))
      (H.steps.of_agree fun i hi ↦ hkeepF _ (.inr (.inr ⟨rfl, inRange_off0 hi⟩))) htk hlive hown hF
  have hOn' : On c (s.withRt σ') m' :=
    { rsp := hrsp'
      align := h.align
      df := hdf'
      on := hOn
      held := hHeld
      slots := h.slots.agree rfl rfl fun p hp ↦ hkeepF p (.inl hp)
      r15 := ((hrp.1.1 .r15 rfl).trans hr15).trans h.r15 }
  -- The run: a step handing out the error's blocks.
  have hStep : Step c s (s.withRt σ') eb m0 m' :=
    { frame := F.mono (fun p hp ↦ hp.elim (fun hf ↦ .inl ⟨_, List.mem_cons_self, hf⟩) fun hs ↦
          .inr (.inr (.inr (by
            rw [hwin]
            unfold scratch at hs
            rw [hrsp] at hs
            exact LoopEnv.inRange_mono (by omega) hs)))) fun _ h ↦ h.elim
      live := fun b ↦ by
        show b ∈ σ'.live ↔ _ ∨ b ∈ s.h.blocks ++ s.blocks ++ tableNew s.tb s.tb ++ eb
        rw [tableNew_self, List.append_nil, hswap b]
        constructor
        · rintro (⟨hb, -⟩ | hb)
          · by_cases hb' : b ∈ s.h.blocks ++ s.blocks
            · exact .inr (List.mem_append_left _ hb')
            · exact .inl ⟨hb, hb'⟩
          · exact .inr (List.mem_append_right _ hb)
        · rintro (⟨hb, -⟩ | hb)
          · exact .inl ⟨hb, fun h ↦ by cases h⟩
          · rcases List.mem_append.1 hb with hb | hb
            · refine .inl ⟨?_, fun h ↦ by cases h⟩
              rcases List.mem_append.1 hb with hb | hb
              · exact (O.held.live b hb).1
              · exact (H.live b hb).1
            · exact .inr hb
      handed := fun b hb ↦ by
        have hb' : b ∈ (s.h.blocks ++ s.blocks) ++ eb := by
          have e : (s.withRt σ').h.blocks ++ (s.withRt σ').blocks ++
              tableNew s.tb (s.withRt σ').tb ++ eb = (s.h.blocks ++ s.blocks) ++ eb := by
            show s.h.blocks ++ s.blocks ++ tableNew s.tb s.tb ++ eb = _
            rw [tableNew_self, List.append_nil]
          rw [← e]; exact hb
        rcases List.mem_append.1 hb' with hb' | hb'
        · exact .inl hb'
        · obtain ⟨hm, hnw, hall⟩ := hhand b hb'
          refine .inr ⟨hm, hnw, fun i hi ↦ ?_⟩
          obtain ⟨h1, h2, h3⟩ := hall i hi
          refine ⟨?_, h2, fun hs ↦ ?_⟩
          · rcases h1 with h1 | h1 | h1
            · exact .inl h1
            · exact .inr (.inl (isNone_of_kept hk0 h1))
            · exact h1.elim
          · by_cases hn : scratchRet m c.hS (b.1 + BitVec.ofNat 64 i)
            · exact h3 hn
            · have hf := h.retWin_frame hrsp hs hn
              rcases h1 with h1 | h1 | h1
              · exact (hFm _ hf).1 h1
              · exact not_isNone_of_isSome (hk0 _ (hFm _ hf).2) h1
              · exact h1
      table := fun _ ↦ rfl
      g := rfl
      empty := fun _ he ↦ he
      taken := ⟨rfl, rfl, rfl, rfl⟩
      hole := (HoleKept.of_sameOutside hs0 fun p hp ↦ (hFm p (hW0 p hp).1).2).trans hhkE }
  -- The error's blocks: none live before.
  have hfresh : ∀ b ∈ eb, b ∉ s.σ.live := by
    intro b hb hbl
    have hpos : 0 < b.2 := by
      obtain ⟨cap, ptr, -, -, -, heb, -⟩ := hnew
      rcases heb with ⟨-, rfl⟩ | ⟨hc, rfl⟩
      · cases hb
      · rw [List.mem_singleton.mp hb]; exact Nat.pos_of_ne_zero hc
    have hla := hPc.rt.2.2.1
    rcases ((hhand b hb).2.2 0 hpos).1 with ho | hu | hf
    · exact hla.1 b hbl 0 hpos ho
    · exact not_isNone_of_isSome ((hla.2.2 b hbl).1 0 hpos) hu
    · exact hf
  exact ⟨σ', eb, hOn', hStep, hnew, hfresh, hagF⟩

/-- The fixed regions and the segment's machine's are apart from the loop's blocks. -/
theorem Held.cross {d : DataMem} (H : Held c s d) :
    ∀ r ∈ c.fixedRegs ++ segRegions c.sa c.ga c.pgt c.n c.pg s.h c.gh s.mem.mem.g,
      ∀ b ∈ s.blocks, Apart r.1 r.2 b.1 b.2 := by
  have hp : List.Pairwise (fun a b : Region ↦ Apart a.1 a.2 b.1 b.2)
      ((c.fixedRegs ++ segRegions c.sa c.ga c.pgt c.n c.pg s.h c.gh s.mem.mem.g) ++ s.blocks) :=
    H.disj.2
  exact (List.pairwise_append.mp hp).2.2

/-- The fixed regions are apart from the segment's machine's. -/
theorem Held.fixed_seg {d : DataMem} (H : Held c s d) : ∀ r ∈ c.fixedRegs,
    ∀ x ∈ segRegions c.sa c.ga c.pgt c.n c.pg s.h c.gh s.mem.mem.g, Apart r.1 r.2 x.1 x.2 := by
  have hp : List.Pairwise (fun a b : Region ↦ Apart a.1 a.2 b.1 b.2)
      ((c.fixedRegs ++ segRegions c.sa c.ga c.pgt c.n c.pg s.h c.gh s.mem.mem.g) ++ s.blocks) :=
    H.disj.2
  exact (List.pairwise_append.mp (List.pairwise_append.mp hp).1).2.2

omit [Kraken.Labels] in
theorem LS.mod_self (s : LS) : s.mod s.r.steps s.mem.seg.abandoned s.r.bytecodeCount = s := rfl

/-- **A byte of a fixed region is none the segment's machine reads.** -/
theorem On.foot_not_fixed {m : MachineData} (h : On c s m) {b : Region} (hb : b ∈ c.fixedRegs)
    {p : BitVec 64} (hp : Foot c.sa s.h s.mem c.pg c.pgt c.ga c.n c.gh s.tb p)
    (hq : InRange b.1 b.2 p) : False := by
  have H := h.held
  have O := h.on.held
  have hbR : b ∈ c.fixedRegs ++ s.blocks := List.mem_append_left _ hb
  have hnwb : NoWrap b.1 b.2 := H.disj.1 b (List.mem_append_left _ (List.mem_append_left _ hb))
  rcases hp with ⟨r, hr, hin⟩ | (hin | ⟨x, hx, b', hb', hin⟩) | ⟨e, he, hin⟩
  · exact not_inRange_of_apart' hnwb (O.disj.1 r hr) (H.fixed_seg b hb r hr) hq hin
  · exact not_inRange_of_apart' hnwb O.table.2.1 (H.offTable b hbR).1 hq hin
  · have ht := O.table
    rw [hx] at ht
    exact not_inRange_of_apart' hnwb (ht.2.2.2.2.2.2.2.2.1.1 b' (List.mem_cons_of_mem _ hb'))
      ((H.offTable b hbR).2 x hx b' hb') hq hin
  · exact not_inRange_of_apart' hnwb (O.empty e he).1 (H.emptyOff e he b hbR).symm hq hin

/-- **A byte of the result is none of the frame's.** -/
theorem Held.res_off {d : DataMem} (H : Held c s d) {p : BitVec 64}
    (hp : InRange c.res walkResBytes p) : ¬ c.inFrame p := fun hf ↦ by
  have hd := H.disj
  rw [regions_cons] at hd
  obtain ⟨hnw, hpw⟩ := hd
  have hmem : (c.res, walkResBytes) ∈ ([(c.res, walkResBytes), (c.ra, runBytes), (c.la, 24)] ++
      segRegions c.sa c.ga c.pgt c.n c.pg s.h c.gh s.mem.mem.g) ++ s.blocks :=
    List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)
  exact not_inRange_of_apart' (hnw _ List.mem_cons_self) (hnw _ (List.mem_cons_of_mem _ hmem))
    (List.rel_of_pairwise_cons hpw hmem) hf hp

/-- **A byte of frame scratch**: the frame's, none of the fixed locals, what `Held` reads there or
the step count. -/
abbrev FrameScratch (c : Ctx) (p : BitVec 64) : Prop :=
  c.inFrame p ∧ ¬ slotBytes c p ∧ ¬ heldFrame c p ∧ ¬ InRange (c.slot 1384) 8 p

/-- **The loop after writes in the result and in frame scratch `X`**: the loop still at `s`, and
every step to `m` a step to `m'`. -/
theorem On.of_res {m m' : MachineData} (h : On c s m) (hrsp : rspOf m' = c.R)
    (hdf : m'.df = false) (hr15 : reg m' .r15 = reg m .r15) (hk : Kept m.dmem m'.dmem)
    {X : BitVec 64 → Prop} (hX : ∀ p, X p → FrameScratch c p)
    (hs : SameOutside m.dmem m'.dmem (fun p ↦ InRange c.res walkResBytes p ∨ X p)) :
    On c s m' ∧ ∀ {s0 : LS} {eb : List Region} {m0 : MachineData}, Step c s0 s eb m0 m →
      Step c s0 s eb m0 m' := by
  have H := h.held
  have O := h.on
  have hmem : (c.res, walkResBytes) ∈ c.fixedRegs := List.mem_cons_of_mem _ List.mem_cons_self
  have hfix : (c.res, walkResBytes) ∈ c.fixedRegs ++ s.blocks := List.mem_append_left _ hmem
  have hfixF : frameReg c.R ∈ c.fixedRegs ++ s.blocks := List.mem_append_left _ List.mem_cons_self
  have F : Frame c.rt s.σ s.σ (fun p ↦ InRange c.res walkResBytes p ∨ X p) (fun _ ↦ False) m m' :=
    ProverX64V3Clmul.Execute.SegWalk.Frame.of_safe O.rt.2.1 O.rt.2.2.1 O.rt.2.2.2.2.1 hk hs
      (fun p hp ↦ hp.elim (fun hp ↦ H.notOwned p ⟨_, hfix, hp⟩)
        fun hp ↦ H.notOwned p ⟨_, hfixF, (hX p hp).1⟩)
      fun l hl i hi hp ↦ hp.elim (H.got _ hfix l hl i hi) fun hp ↦ H.got _ hfixF l hl i hi (hX _ hp).1
  -- A byte off the result and the frame is `m`'s; so is one off the result that `X` misses.
  have hagF : ∀ p, ¬ InRange c.res walkResBytes p → ¬ c.inFrame p →
      m'.dmem.get? p = m.dmem.get? p := fun p hr hf ↦ hs p fun hw ↦ hw.elim hr fun hx ↦ hf (hX p hx).1
  have hag : ∀ p, ¬ InRange c.res walkResBytes p → ¬ X p → m'.dmem.get? p = m.dmem.get? p :=
    fun p hr hx ↦ hs p fun hw ↦ hw.elim hr hx
  have hrt : RtPre c.rt (c.hS + 8) s.σ m' :=
    ProverX64V3Clmul.KeccakGkr.RtPre.at_frame (j := 0) O.rt F (fun _ h ↦ h.elim)
      (by rw [hrsp, h.rsp, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero])
  have hro : ∀ p, SegWalk.RoByte p → ¬ s.σ.own p ∧ m'.dmem.get? p = m.dmem.get? p := by
    intro p hp
    obtain ⟨x, hin, -, hca, -⟩ := O.ro hp
    obtain ⟨j, hj, rfl⟩ : ∃ j < x.2, p = x.1 + BitVec.ofNat 64 j :=
      ⟨(p - x.1).toNat, hin, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; abel⟩
    exact ⟨hca.2.2 j hj, hagF _ (fun hr ↦ H.fixedRo _ (List.mem_cons_self) _ hr hp)
      fun hf ↦ h.frame_not_ro hf hp⟩
  have hSH := O.held.agree hk fun p hp ↦ hagF p (fun hr ↦ h.foot_not_fixed hmem hp hr)
    fun hf ↦ h.foot_not_fixed List.mem_cons_self hp hf
  have hOn : SegOn c.rt (c.hS + 8) s.σ c.sa s.h s.mem c.pg c.pgt c.ga c.n c.gh s.tb m' :=
    O.of_rt hrt (hrsp.trans h.rsp.symm) hdf hSH hro
  have hnw : NoWrap c.res walkResBytes := H.disj.1 _ (List.mem_append_left _
    (List.mem_append_left _ hmem))
  have hblk : ∀ y ∈ s.blocks, ∀ p, InRange y.1 y.2 p → ¬ InRange c.res walkResBytes p :=
    fun y hyb p hin hr ↦ not_inRange_of_apart' hnw (H.disj.1 y (List.mem_append_right _ hyb))
      (H.cross _ (List.mem_append_left _ hmem) y hyb) hr hin
  have hnwF : NoWrap (c.R - 8#64) frameRegBytes :=
    (h.loop_ok _ (List.mem_append_left _ List.mem_cons_self)).2
  have hra : (c.ra, runBytes) ∈ c.fixedRegs :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hla : (c.la, 24) ∈ c.fixedRegs :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hd : List.Pairwise (fun a b : Region ↦ Apart a.1 a.2 b.1 b.2) c.fixedRegs :=
    (List.pairwise_append.mp (List.pairwise_append.mp H.disj.2).1).1
  have hd' := List.pairwise_cons.mp (List.pairwise_cons.mp hd).2
  have hreg : (c.res, walkResBytes) ∈ s.regions c :=
    List.mem_append_left _ (List.mem_append_left _ hmem)
  have hnr : ∀ p, heldReads c s m.dmem p → ¬ InRange c.res walkResBytes p := by
    intro p hp hr
    rcases hp with hp | ⟨y, hy, hin⟩ | hin | hin | ⟨r, hr', hin⟩ | hq | ⟨r, hr', hin⟩ |
      ⟨r, hr', hin⟩
    · exact H.reads p ⟨_, c.loopRegs_own s _ (List.mem_append_left _ hmem), hr⟩ hp
    · exact hblk y (LS.mem_blocks_rest hy) p hin hr
    · exact not_inRange_of_apart' hnw (H.disj.1 _ (List.mem_append_left _ (List.mem_append_left _
        hra))) (hd'.1 _ List.mem_cons_self) hr hin
    · exact not_inRange_of_apart' hnw (H.disj.1 _ (List.mem_append_left _ (List.mem_append_left _
        hla))) (hd'.1 _ (List.mem_cons_of_mem _ List.mem_cons_self)) hr hin
    · obtain ⟨hnwr, -, -, hap, -, -⟩ := H.jt.2 r hr'
      exact not_inRange_of_apart' hnw hnwr (hap _ hreg).symm hr hin
    · exact (H.sites.2 p hq).2.1 ⟨(c.res, walkResBytes), hreg, hr⟩
    · obtain ⟨hnwr, -, hap, -, -⟩ := H.errConsts.2 r hr'
      exact not_inRange_of_apart' hnw hnwr (hap _ hreg).symm hr hin
    · obtain ⟨hnwr, -, hap, -, -⟩ := H.kconsts.2 r hr'
      exact not_inRange_of_apart' hnw hnwr (hap _ hreg).symm hr hin
  have hHeld : Held c (s.mod s.r.steps s.mem.seg.abandoned s.r.bytecodeCount) m'.dmem := H.agreeR (n := s.r.steps) (b := s.mem.seg.abandoned)
    (f := s.r.bytecodeCount) hk
    (fun p hp ↦ hagF p (hnr p hp) fun hf ↦ H.frame_not_reads hf hp)
    (fun p hp ↦ hag p (fun hr ↦ H.res_off hr (inFrame_of_keep (st := true) hnwF (.inr (.inl hp))))
      fun hx ↦ (hX p hx).2.2.1 hp)
    (H.steps.of_agree fun i hi ↦ hag _ (fun hr ↦ H.res_off hr
      (inFrame_of_keep (st := true) hnwF (.inr (.inr ⟨rfl, inRange_off0 hi⟩))))
      fun hx ↦ (hX _ hx).2.2.2 (inRange_off0 hi))
    (H.taken.agree fun p hp ↦ by
      rcases hp with hp | hp | hp
      · exact hagF p (hnr p (.inr (.inl (inRegions_mono
          (fun _ hb ↦ List.mem_append_left _ (List.mem_append_left _ hb)) hp))))
          (H.blocks_off (inRegions_mono (fun _ ↦ LS.hs_blocks) hp))
      · obtain ⟨r, hr, hin⟩ := hp
        exact hagF p (hblk r (LS.hc_blocks hr) p hin)
          (H.blocks_off (inRegions_mono (fun _ ↦ LS.hc_blocks) ⟨r, hr, hin⟩))
      · exact hagF p (hnr p (.inl hp)) (H.reads_off hp))
  rw [LS.mod_self] at hHeld
  have hsl : Slots c s m'.dmem := h.slots.agree rfl rfl fun p hp ↦ hag p (fun hr ↦
    H.res_off hr (inFrame_of_keep (st := true) hnwF (.inl hp))) fun hx ↦ (hX p hx).2.1 hp
  have hOn' : On c s m' :=
    { rsp := hrsp
      align := h.align
      df := hdf
      on := hOn
      held := hHeld
      slots := hsl
      r15 := hr15.trans h.r15 }
  refine ⟨hOn', fun hst ↦ ?_⟩
  refine ⟨(ProverX64V3Clmul.KeccakGkr.Frame.trans hst.frame F).mono (fun p hp ↦ ?_)
    (fun p hp ↦ ?_), hst.live, fun b hb ↦ ?_, hst.table, hst.g, hst.empty, hst.taken,
    hst.hole.trans (HoleKept.of_sameOutside hs fun p hp ↦ hp.elim
      (fun hr ↦ mapped_byte (H.mapped _ hmem) hr)
      fun hx ↦ mapped_byte (H.mapped _ List.mem_cons_self) (hX p hx).1)⟩
  · rcases hp with hp | hp | hp
    · exact hp
    · exact .inl ⟨_, hmem, hp⟩
    · exact .inl ⟨_, List.mem_cons_self, (hX p hp).1⟩
  · rcases hp with hp | hp
    · exact hp
    · exact hp.elim
  · rcases hst.handed b hb with h1 | h1
    · exact .inl h1
    · exact .inr ⟨fun i hi ↦ hk _ (h1.1 i hi), h1.2.1, h1.2.2⟩

omit [Kraken.Labels] in
/-- **The error at `out` copied**: memory whose `errBytes` at `res` are those at `out` holds the
`ErrAt` at `res`, owning the same blocks. -/
theorem _root_.ProverX64V3Clmul.Execute.SegRun.ErrAt.copy {d d' : DataMem} {out res : BitVec 64}
    {eb : List Region} (h : ErrAt d out eb)
    (hc : ∀ i < errBytes, d'.get? (res + BitVec.ofNat 64 i) = d.get? (out + BitVec.ofNat 64 i)) :
    ErrAt d' res eb := by
  obtain ⟨cap, ptr, tag, cap', ptr', hcap, hlt, hptr, htag, hw5, hne, heb⟩ := h
  have cp : ∀ {o n v : Nat}, o + n ≤ errBytes → WordAt d (out + BitVec.ofNat 64 o) n v →
      WordAt d' (res + BitVec.ofNat 64 o) n v := fun hle hw ↦
    WalkMem.wordAt_copy (fun i hi ↦ hc _ (by omega)) hw
  have h0 : ∀ a : BitVec 64, a + BitVec.ofNat 64 0 = a := fun a ↦ BitVec.add_zero a
  have hcap' := cp (o := 0) (n := 8) (v := cap) (by decide) (by rw [h0]; exact hcap)
  rw [h0] at hcap'
  exact ⟨cap, ptr, tag, cap', ptr', hcap', hlt, cp (o := 8) (n := 8) (by decide) hptr,
    cp (o := 24) (n := 4) (by decide) htag, fun h5 ↦ ⟨cp (o := 32) (n := 8) (by decide) (hw5 h5).1,
      cp (o := 40) (n := 8) (by decide) (hw5 h5).2⟩, hne, heb⟩

/-- **An error copied to the result**: from the loop at `s` at `m`, a walk's leaf whose RSP is `R`,
R15 kept, which wrote only the result's 104 bytes and frame scratch `fr` (`writesWithin`), the
result's those of the error at `out` (`hres`; the exit copies them from the frame or from
registers that hold them): the loop still at `s`, every step to `m` a step to the leaf, the error
at the result, and the frame kept but `fr`. -/
theorem On.err_exit_res {m m' : MachineData} (h : On c s m) {ex : List Region} {ro : List Nat}
    {ret : BitVec 64} (hwf : (c.env m ex ro ret).WFRo) {S : NativeRustcX64.Sym.SState}
    (hm : NativeRustcX64.Sym.Match (c.env m ex ro ret) S m')
    (hrsp : S.reg .rsp = some (.ptr 0 8)) (hr15 : S.reg .r15 = some (.reg .r15))
    {fr : List (Nat × Nat × Nat)}
    (hww : NativeRustcX64.Sym.writesWithin S ((1, 0, 104) :: fr) = true)
    (hfr : ∀ p, limW (c.env m ex ro ret) fr p → FrameScratch c p) {out : BitVec 64}
    {eb : List Region} (herr : ErrAt m.dmem out eb)
    (hres : ∀ i < errBytes,
      m'.dmem.get? (c.res + BitVec.ofNat 64 i) = m.dmem.get? (out + BitVec.ofNat 64 i)) :
    On c s m' ∧ (∀ {s0 : LS} {eb0 : List Region} {m0 : MachineData}, Step c s0 s eb0 m0 m →
      Step c s0 s eb0 m0 m') ∧ ErrAt m'.dmem c.res eb ∧
      ∀ p, c.inFrame p → ¬ limW (c.env m ex ro ret) fr p → m'.dmem.get? p = m.dmem.get? p := by
  set env := c.env m ex ro ret with henv
  have hb1 : env.regions[1]? = some (c.res, walkResBytes) := rfl
  have hk : Kept m.dmem m'.dmem := hm.kept_ro hwf
  have hs : SameOutside m.dmem m'.dmem (limW env ((1, 0, 104) :: fr)) :=
    hm.sameOutside_within hwf hww
  have hmem : (c.res, walkResBytes) ∈ c.fixedRegs := List.mem_cons_of_mem _ List.mem_cons_self
  have hnwR : NoWrap c.res walkResBytes := (h.loop_ok _ (List.mem_append_left _ hmem)).2
  -- A byte the leaf wrote is the result's or in `fr`.
  have hres' : ∀ p, limW env ((1, 0, 104) :: fr) p → InRange c.res walkResBytes p ∨ limW env fr p := by
    rintro p ⟨q, hq, b, sz, hb, h1, h2⟩
    rcases List.mem_cons.mp hq with hq | hq
    swap
    · exact .inr ⟨q, hq, b, sz, hb, h1, h2⟩
    refine .inl ?_
    rw [hq] at hb h1 h2
    have hb' : (c.res, walkResBytes) = (b, sz) := Option.some.inj (hb1.symm.trans hb)
    have hbr : b = c.res := (congrArg Prod.fst hb').symm
    rw [hbr] at h1 h2
    have hnwR' := hnwR
    unfold NoWrap at hnwR'
    rw [ProverX64V3Clmul.Runtime.inRange_iff hnwR']
    have : walkResBytes = 104 := rfl
    simp only at h1 h2
    omega
  have hrs : rspOf m' = c.R := by
    have := hm.regs .rsp _ hrsp
    show m'.regs.get64 .rsp = c.R
    rw [this]
    exact (LoopEnv.env_ptr c.loopRegs_frame 8).trans (BitVec.sub_add_cancel _ _)
  obtain ⟨hon, hst⟩ := h.of_res hrs (hm.df.trans h.df) (hm.regs _ _ hr15) hk hfr (hs.mono hres')
  exact ⟨hon, hst, herr.copy hres, fun p hp hnf ↦ hs p fun hl ↦
    (hres' p hl).elim (fun hr ↦ h.held.res_off hr hp) hnf⟩

/-- **The error copied to the result from the frame** (`On.err_exit_res`): the leaf copied the
result's 104 bytes from the frame's bytes at `o` (`copiesAt`), where a `NewErrAt` lies whose tag
is not `5`. -/
theorem On.err_exit {m m' : MachineData} (h : On c s m) {ex : List Region} {ro : List Nat}
    {ret : BitVec 64} (hwf : (c.env m ex ro ret).WFRo) {S : NativeRustcX64.Sym.SState}
    (hm : NativeRustcX64.Sym.Match (c.env m ex ro ret) S m')
    (hrsp : S.reg .rsp = some (.ptr 0 8)) (hr15 : S.reg .r15 = some (.reg .r15))
    (hww : NativeRustcX64.Sym.writesWithin S [(1, 0, 104)] = true) {o : Nat}
    (hcp : WalkMem.copiesAt S.mem 1 0 104 o = true) (ho : o + 104 ≤ frameRegBytes)
    {out : BitVec 64} (hout : out = c.R - 8#64 + BitVec.ofNat 64 o)
    {f : Nat → Option UInt8} {pc t : Nat} {eb : List Region} (hnew : NewErrAt m.dmem out f pc eb)
    (ht : WordAt m.dmem (out + 24#64) 4 t) (h5 : t ≠ 5) :
    On c s m' ∧ (∀ {s0 : LS} {eb0 : List Region} {m0 : MachineData}, Step c s0 s eb0 m0 m →
      Step c s0 s eb0 m0 m') ∧ ErrAt m'.dmem c.res eb := by
  have hb1 : (c.env m ex ro ret).regions[1]? = some (c.res, walkResBytes) := rfl
  have hb0 : (c.env m ex ro ret).base 0 = c.R - 8#64 := Ctx.env_base c.loopRegs_frame
  have hmapF := (h.loop_ok _ (List.mem_append_left _ List.mem_cons_self)).1
  have hcopy := WalkMem.Match.copy_bytes hm hcp hb1 (by decide) fun i (hi : i < 104) ↦ by
    rw [hb0]; exact hmapF (o + i) (show o + i < frameRegBytes by omega)
  obtain ⟨hon, hst, herr, -⟩ := h.err_exit_res hwf hm hrsp hr15 (fr := []) hww
    (fun _ ⟨_, hq, _⟩ ↦ absurd hq List.not_mem_nil)
    (WalkMem.ErrAt.of_copy hnew ht h5 fun _ _ ↦ rfl) fun i hi ↦ by
      have e := hcopy i hi
      rw [Nat.zero_add, hb0] at e
      rw [e, hout, BitVec.add_assoc, ← BitVec.ofNat_add]
      rfl
  exact ⟨hon, hst, herr⟩

/-- **Blocks no live block is are none the loop holds**: neither the segment's, the loop's, nor
`TABLE`'s (`ErrSt`'s and the handlers' error clause), for any start's table `tb0`. -/
theorem On.not_held {m : MachineData} (h : On c s m) {eb : List Region}
    (hf : ∀ b ∈ eb, b ∉ s.σ.live) (tb0 : Option GPowHdr) :
    ∀ b ∈ eb, b ∉ s.h.blocks ++ s.blocks ++ tableNew tb0 s.tb := by
  intro b hb hin
  refine hf b hb ?_
  rcases List.mem_append.1 hin with hin | hin
  · rcases List.mem_append.1 hin with hin | hin
    · exact (h.on.held.live b hin).1
    · exact (h.held.live b hin).1
  · have ht := h.on.held.table
    cases htb : s.tb with
    | none => rw [htb] at hin; cases tb0 <;> cases hin
    | some g =>
      rw [htb] at ht hin
      have hg : b ∈ g.blocks ProverAsm.Model.Hints.babyTable := by
        cases tb0
        · exact hin
        · cases hin
      exact (ht.2.2.2.2.2.2.2.1 b hg).1

end

end

#guard_axioms ProverX64V3Clmul.Execute.SegWalk.Loop.On.of_errNew
#guard_axioms ProverX64V3Clmul.Execute.SegWalk.Loop.On.errNewPre

end ProverX64V3Clmul.Execute.SegWalk.Loop
