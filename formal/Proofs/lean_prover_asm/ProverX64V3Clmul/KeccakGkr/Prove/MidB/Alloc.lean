module

public import ProverX64V3Clmul.KeccakGkr.Prove.MidState
public import ProverX64V3Clmul.KeccakGkr.Prove.Copy
public import ProverAsm.Heavy

/-!
# `Witness::prove`'s run across an allocation and a copy into its blocks (x86-64)

The statements (c) of `MidState`: `alloc_run` (`AllocStmt`) and `alloc_null` (`AllocNullStmt`).

`RunT` (`TailRun`) across the runtime calls and writes of the stretches that allocate and fill new
blocks, each called from the frame (RSP `2000` below the entry's):

- `RunT.rtCall`: a runtime call that gives the runtime nothing and keeps every live block; the
  run's blocks may grow by blocks now live whose bytes were the runtime's or unmapped;
- `RunT.alloc`, `RunT.allocNull`, `RunT.allocated`: an allocation (`Allocated`, the success of
  `malloc`, `__rust_alloc`, `__rust_alloc_zeroed`) that hands out a block, which joins the run's
  blocks, or fails;
- `RunT.pairwise_new`: the block handed out is apart from the run's blocks;
- `RunT.write`: writes on the stack or in the run's blocks;
- `RunT.memcpy`: a `memcpy` whose destination is on the stack or in the run's blocks (a new one).
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier LeanVM.Protocol.Compile
open ProverX64V3Clmul.Mle.FillTab (Disp DispAt)
open ProverX64V3Clmul.KeccakGkr.SlotWeights (Frame.drop_born since_give)

public section

variable [Kraken.Labels] {c : Call} {lines : Nat → BitVec 64 × Nat} {bl : List Region}
  {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σc σ2 : RtState} {d d' : MachineData}

/-- **A runtime call that gives the runtime nothing and keeps every live block**, called from `d`
(RSP `2000` below the entry's): the run with the blocks `bl'`, each one of `bl` or a block live
after the call whose bytes were the runtime's or unmapped before it. -/
theorem RunT.rtCall (he : Entry c) (h : RunT c lines bl sp pf pv σc d)
    (hr : rspOf d = rspOf c.m0 - BitVec.ofNat 64 2000)
    (hpost : RtPost c.rt c.S σc σ2 (fun _ ↦ False) d d') (hlive : ∀ b ∈ σc.live, b ∈ σ2.live)
    (hnew : ∀ b ∈ σ2.live, b ∈ σc.live ∨ ∀ p, InRange b.1 b.2 p → σc.own p ∨ (d.dmem.get? p).isNone)
    {bl' : List Region}
    (hbl' : ∀ b ∈ bl', b ∈ bl ∨
      (b ∈ σ2.live ∧ ∀ p, InRange b.1 b.2 p → σc.own p ∨ (d.dmem.get? p).isNone)) :
    RunT c lines bl' sp pf pv σ2 d' := by
  have hf := Frame.of_post hpost
  have hla := h.frame.2.2.1
  have hsame := hf.2.2.2.1
  -- What the call may change is none of the shared bytes.
  have hnS : ∀ q, (σc.own q ∨ scratch d c.S q ∨ False ∨ (d.dmem.get? q).isNone) →
      ¬c.X.Shared lines d.dmem q := fun q hq hs ↦ by
    rcases hq with hq | hq | hq | hq
    · exact (h.disp.own q hs).1 hq
    · exact h.stackX q (.inl (he.scratch_call hr hq)) hs
    · exact hq.elim
    · exact not_isNone_of_isSome (h.disp.mapped q hs) hq
  have hsh : ∀ q, c.X.Shared lines d'.dmem q ↔ c.X.Shared lines d.dmem q :=
    Disp.shared_congr fun hT q hq ↦ hsame q fun hc ↦ hnS q hc (Disp.shared_of_array hT hq)
  -- A byte the runtime's or unmapped before the call is none of the transcript's or its blocks'.
  have hbornPs : ∀ p, (σc.own p ∨ (d.dmem.get? p).isNone) →
      ¬InRange (reg c.m0 .rdx) psSize p ∧ ¬InRegions (hT c pv).blocks p := fun p hp ↦
    ⟨fun hin ↦ he.ps_not_prov hin (h.born hp), fun ⟨q, hq, hqin⟩ ↦ by
      have hql := psAt_live h.ps q hq
      rcases hp with hp | hp
      · exact live_not_own hla hql hqin hp
      · exact not_isNone_of_isSome (live_mapped hla hql hqin) hp⟩
  -- The transcript and its blocks: none of what the call changes.
  have hpsW : ∀ p, (σc.own p ∨ scratch d c.S p ∨ False ∨ (d.dmem.get? p).isNone) →
      ¬InRange (reg c.m0 .rdx) psSize p ∧ ¬InRegions (hT c pv).blocks p := fun p hp ↦ by
    rcases hp with hp | hp | hp | hp
    · exact hbornPs p (.inl hp)
    · have hst := he.scratch_call hr hp
      refine ⟨fun hin ↦ (he.psBytes_off (.inl hin)).1 hst, fun hin ↦ ?_⟩
      rcases hT_blocks hin with h' | h'
      · exact he.prov_off (h.pvFrom p h') hst
      · exact (he.psBytes_off (.inr h')).1 hst
    · exact hp.elim
    · exact hbornPs p (.inr hp)
  refine ⟨(h.frame.trans hf).mono
      (fun p hp ↦ hp.elim id fun hs ↦ .inl (.inl (he.scratch_call hr hs)))
      (fun _ hp ↦ hp.elim id False.elim),
    fun q hq hpos hpf hnl ↦ hlive q (h.keep q hq hpos hpf hnl),
    fun b hb hnb ↦ (hnew b hb).elim (fun h' ↦ h.newLive b h' hnb) fun h' p hp ↦ h.born (h' p hp), fun b hb ↦ ?_,
    fun b hb p hp ↦ ?_,
    h.disp.of_run hf (fun q hq ↦ hsame q fun hc ↦ hnS q hc hq) (fun _ hq ↦ hq.elim) (fun i hi hpos ↦ hlive _ ((h.disp.tls i hi).2.1 hpos))
      fun b hb ↦ (hnew b hb).imp_right fun hn q hq ↦ hnS q ((hn q hq).elim .inl fun h' ↦ .inr (.inr (.inr h'))),
    h.linesFrom, fun q hq ↦ by rw [hsh]; exact h.stackX q hq,
    psAt_keep h.ps hsame hpsW fun q hq ↦ hlive q (psAt_live h.ps q hq), h.pvFrom,
    fun hT ↦ since_give (h.since hT) hf (fun _ hq ↦ hq.elim) (ProverX64V3Clmul.Runtime.PoolAt.array (h.disp.pool hT).pool).2
      (fun q hq ↦ hsame q fun hc ↦ hnS q hc (Disp.shared_of_workers hT hq)) fun q hq ↦ hsame q fun hc ↦ hnS q hc (h.disp.shared_of_id hq)⟩
  · rcases hbl' b hb with hb | ⟨hl, hn⟩
    · exact ⟨hlive b (h.blocks b hb).1, (h.blocks b hb).2⟩
    · exact ⟨hl, fun p hp ↦ h.born (hn p hp)⟩
  · rw [hsh]
    rcases hbl' b hb with hb | ⟨-, hn⟩
    · exact h.blOff b hb p hp
    · refine ⟨fun hs ↦ hnS p ?_ hs, (hbornPs p (hn p hp)).1, (hbornPs p (hn p hp)).2⟩
      rcases hn p hp with h' | h'
      · exact .inl h'
      · exact .inr (.inr (.inr h'))

/-- **An allocation that hands out the block `(p, n)`**, called from `d` (RSP `2000` below the
entry's): the run with the new block in front. -/
theorem RunT.alloc (he : Entry c) (h : RunT c lines bl sp pf pv σc d)
    (hr : rspOf d = rspOf c.m0 - BitVec.ofNat 64 2000)
    (hpost : RtPost c.rt c.S σc σ2 (fun _ ↦ False) d d') {p : BitVec 64} {n : Nat}
    (hh : Handed c.S σc σ2 (fun _ ↦ False) d d' p n) (hl : σ2.live = (p, n) :: σc.live) :
    RunT c lines ((p, n) :: bl) sp pf pv σ2 d' := by
  have hb0 : ∀ q, InRange p n q → σc.own q ∨ (d.dmem.get? q).isNone := fun q hq ↦ by
    obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hq
    exact (hh.2.2 i hi).1.imp_right fun h ↦ h.elim id False.elim
  refine h.rtCall he hr hpost (fun b hb ↦ by rw [hl]; exact List.mem_cons_of_mem _ hb) (fun b hb ↦ ?_) fun b hb ↦ ?_
  · rw [hl] at hb
    exact (List.mem_cons.mp hb).elim (fun e ↦ .inr (e ▸ hb0)) .inl
  · rcases List.mem_cons.mp hb with rfl | hb
    · exact .inr ⟨by rw [hl]; exact List.mem_cons_self, hb0⟩
    · exact .inl hb

/-- **An allocation that failed**, called from `d` (RSP `2000` below the entry's): the run with the
same blocks. -/
theorem RunT.allocNull (he : Entry c) (h : RunT c lines bl sp pf pv σc d)
    (hr : rspOf d = rspOf c.m0 - BitVec.ofNat 64 2000)
    (hpost : RtPost c.rt c.S σc σ2 (fun _ ↦ False) d d') (hl : σ2.live = σc.live) :
    RunT c lines bl sp pf pv σ2 d' :=
  h.rtCall he hr hpost (fun b hb ↦ by rw [hl]; exact hb) (fun b hb ↦ .inl (by rw [hl] at hb; exact hb)) fun _ hb ↦ .inl hb

/-- **An allocation** (`Allocated`), called from `d` (RSP `2000` below the entry's): it failed (a
null result) and the run has the same blocks, or it handed out the block `(p, n)` (nonzero,
aligned) and the run has it in front. -/
theorem RunT.allocated (he : Entry c) (h : RunT c lines bl sp pf pv σc d)
    (hr : rspOf d = rspOf c.m0 - BitVec.ofNat 64 2000) {p : BitVec 64} {n : Nat}
    {align : BitVec 64 → Prop} (ha : Allocated c.rt c.S σc σ2 d d' p n align) :
    (p = 0 ∧ RunT c lines bl sp pf pv σ2 d') ∨
      (p ≠ 0 ∧ align p ∧ Handed c.S σc σ2 (fun _ ↦ False) d d' p n ∧
        RunT c lines ((p, n) :: bl) sp pf pv σ2 d') := by
  obtain ⟨hpost, ⟨h0, hl⟩ | ⟨hne, hh, hal, hl⟩⟩ := ha
  · exact .inl ⟨h0, h.allocNull he hr hpost hl⟩
  · exact .inr ⟨hne, hal, hh, h.alloc he hr hpost hh hl⟩

/-- **The block handed out is apart from the run's blocks**: with the run's blocks of positive size
and apart, so are they with the new block (of positive size) in front. -/
theorem RunT.pairwise_new (h : RunT c lines bl sp pf pv σc d) {p : BitVec 64} {n : Nat}
    (hh : Handed c.S σc σ2 (fun _ ↦ False) d d' p n) (hn : 0 < n) (hpos : ∀ b ∈ bl, 0 < b.2)
    (hdisj : bl.Pairwise fun x y ↦ Apart x.1 x.2 y.1 y.2) :
    ((p, n) :: bl).Pairwise fun x y ↦ Apart x.1 x.2 y.1 y.2 := by
  refine List.pairwise_cons.mpr ⟨fun b hb ↦ ?_, hdisj⟩
  have hla := h.frame.2.2.1
  have hbl := (h.blocks b hb).1
  -- A byte of `b` is live, so neither the runtime's nor unmapped; the new block's bytes were.
  refine apart_of_bytes hn (hpos b hb) fun i hi hin ↦ ?_
  have hq : InRange b.1 b.2 (b.1 + BitVec.ofNat 64 i) := inRange_of_lt _ hi
  obtain ⟨j, hj, hpj⟩ := eq_add_of_inRange hin
  rcases (hh.2.2 j hj).1 with ho | hno | hf
  · rw [← hpj] at ho
    exact live_not_own hla hbl hq ho
  · rw [← hpj] at hno
    exact not_isNone_of_isSome (live_mapped hla hbl hq) hno
  · exact hf

/-- **Writes on the stack or in the run's blocks** (the function's own, or a callee's that writes
only there): the run's state is kept, the blocks being none of the dispatch's shared bytes and
missing the transcript and its blocks. -/
theorem RunT.write (he : Entry c) (h : RunT c lines bl sp pf pv σc d) (hk : Kept d.dmem d'.dmem)
    {W : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem W)
    (hW : ∀ p, W p → scratchRet c.m0 c.n p ∨ ∃ b ∈ bl, InRange b.1 b.2 p) :
    RunT c lines bl sp pf pv σc d' := by
  have hrt : RtAt c.rt σc d.dmem := h.frame.rtAt
  have f2 : ProverX64V3Clmul.KeccakGkr.Frame c.rt σc σc W (fun _ ↦ False) d d' := by
    refine Frame.of_same hrt hk hs (fun p hp ho ↦ ?_) fun l hl i hi hp ↦ ?_
    · rcases hW p hp with hst | ⟨b, hb, hin⟩
      · exact he.prov_off (h.born (.inl ho)) hst
      · exact (Frame.live_off h.frame (h.blocks b hb).1 hin).1 ho
    · rcases hW _ hp with hst | ⟨b, hb, hin⟩
      · exact he.rt.2.2.2.2.2 l hl i hi hst
      · exact (Frame.live_off h.frame (h.blocks b hb).1 hin).2 l hl i hi rfl
  -- A shared byte, a byte of the transcript or of its blocks, is not written.
  have hnW : ∀ q, (c.X.Shared lines d.dmem q ∨ InRange (reg c.m0 .rdx) psSize q ∨
      InRegions (hT c pv).blocks q) → ¬W q := fun q hq hw ↦ by
    rcases hW q hw with hst | ⟨b, hb, hin⟩
    · rcases hq with hq | hq | hq
      · exact h.stackX q (.inl hst) hq
      · exact (he.psBytes_off (.inl hq)).1 hst
      · rcases hT_blocks hq with h' | h'
        · exact he.prov_off (h.pvFrom q h') hst
        · exact (he.psBytes_off (.inr h')).1 hst
    · obtain ⟨h1, h2, h3⟩ := h.blOff b hb q hin
      rcases hq with hq | hq | hq
      · exact h1 hq
      · exact h2 hq
      · exact h3 hq
  have hsh : ∀ q, c.X.Shared lines d'.dmem q ↔ c.X.Shared lines d.dmem q :=
    Disp.shared_congr fun hT q hq ↦ hs q (hnW q (.inl (Disp.shared_of_array hT hq)))
  refine ⟨Frame.drop_born ((h.frame.trans f2).mono (fun _ h ↦ h) fun _ h ↦ h.elim id False.elim)
      fun p hp ↦ ?_, h.keep, h.newLive, h.blocks,
    fun b hb p hp ↦ by rw [hsh]; exact h.blOff b hb p hp,
    h.disp.of_kept hk fun q hq ↦ hs q (hnW q (.inl hq)),
    h.linesFrom, fun q hq ↦ by rw [hsh]; exact h.stackX q hq,
    psAt_keep h.ps hs (fun p hp ↦ ⟨fun h1 ↦ hnW p (.inr (.inl h1)) hp,
      fun h1 ↦ hnW p (.inr (.inr h1)) hp⟩) (psAt_live h.ps), h.pvFrom,
    fun hT ↦ (h.since hT).trans (h.disp.since_write hT hk fun q hq ↦ hs q (hnW q (.inl hq)))⟩
  -- A written byte of a block was the runtime's, unmapped or given at the entry.
  rcases hW p hp with hst | ⟨b, hb, hin⟩
  · exact .inl (.inl (.inl hst))
  · rcases (h.blocks b hb).2 p hin with h' | h' | h' | h'
    · exact .inr (.inl h')
    · exact .inr (.inr (.inl h'))
    · exact .inr (.inr (.inr (.inl h')))
    · exact .inr (.inr (.inr (.inr h')))

/-- **A `memcpy`** called from `d` (RSP `2000` below the entry's) whose destination is on the stack
or in the run's blocks (a block just handed out): the run's state is kept. The bytes copied are
`memcpy_post`'s. -/
theorem RunT.memcpy (he : Entry c) (h : RunT c lines bl sp pf pv σc d)
    (hr : rspOf d = rspOf c.m0 - BitVec.ofNat 64 2000) (hpost : UpToScratch c.S MemcpyPost d d')
    (hD : ∀ p, InRange (reg d .rdi) (reg d .rdx).toNat p →
      scratchRet c.m0 c.n p ∨ ∃ b ∈ bl, InRange b.1 b.2 p) :
    RunT c lines bl sp pf pv σc d' :=
  have hm := memcpy_post hpost
  h.write he hm.2.2.2 hm.1 fun p hp ↦ hp.elim (hD p) fun hs ↦ .inl (he.scratch_call hr hs)

end

/-! ## The statements (c) -/

public section

/-- **(c) The run across an allocation that hands out a block.** -/
theorem alloc_run [Kraken.Labels] : AllocStmt :=
  fun he h hr hpost hh hl ↦ h.alloc he hr hpost hh hl

/-- **(c) The run across a failed allocation.** -/
theorem alloc_null [Kraken.Labels] : AllocNullStmt :=
  fun he h hr hpost hl ↦ h.allocNull he hr hpost hl

end

#guard_axioms alloc_run
#guard_axioms alloc_null

end ProverX64V3Clmul.KeccakGkr.Prove
