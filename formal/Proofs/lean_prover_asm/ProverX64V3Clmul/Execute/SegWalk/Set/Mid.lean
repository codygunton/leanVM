module

public import ProverX64V3Clmul.Execute.SegWalk.Set.Contract
public import ProverX64V3Clmul.Execute.SegWalk.Arith.MidOf

/-!
# `walk::<Segment>`'s `Set` handler (x86-64): the state between its pieces

The handler's pieces meet at their entry cuts:

| piece | directives | model |
|---|---|---|
| `cells` | 4650 (`_838`) to 4669 (`_842`) | `cell_at(fp, o)`, `ExecError::new`, exit 10452 |
| `put` | 4669 (`_842`) to 5390 (`_972`) | `put(c, k)` (`over`, `grow_one<Event>`, `spread`) |
| `row` | 5390 (`_972`) to the back edge 9534 | `bump(c)`, `row(2)` |

Between them (`Mid`): RSP `R`, the direction flag clear, the frame's bytes outside `fw` as at the
entry (`OpEnd`); the segment's machine at `s` stepped from the entry (`SegStep`), the rows' tables
in place (`RowsAt`), the machine on its segment (`SegOn`, `FrameOk`), the segment's pointer at
`0(%rsp)` and `ArithFrame`'s words (the pending counts' and the fixups' `RawVec`s). The cell `c`
is at `64(%rsp)` (`PutPre`); at `row`'s entry also at `48(%rsp)`, and `c + 1` at `96(%rsp)`
(`RowPre`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Set

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.Arith (ArithFrame RowsOff frame_range frame_in rows_of_step)
open LeanVM LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (maxCells)

@[expose] public section

/-- **Between the handler's pieces**, at `m`, the segment's machine at `s`: as `Arith.Mid`, without
the arith handler's words. -/
structure Mid [Kraken.Labels] (c : OpCtx) (s : SegMem GPow) (m : MachineData) : Prop
    extends OpEnd c (fw c) m where
  step : ∃ σ' h' tb', SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.W
      σ' h' s tb' c.m0 m ∧ RowsAt σ' m.dmem c.R s.seg c.rs ∧
    SegOn c.rt (c.S + 8) σ' c.sa h' s c.pg c.pgt c.ga c.n c.gh tb' m ∧
    FrameOk σ' m.dmem c.R c.sa h' s c.pg c.pgt c.ga c.n c.gh tb' ∧
    (∀ l ∈ lookupLabels, OffTable tb' [(addrOf l, 16)]) ∧ RowsOff c h' s tb'
  /-- The handler's entry, for chaining a piece's step to `step`. -/
  entry : rspOf c.m0 = c.R ∧ LiveApart c.σ c.m0.dmem ∧ BlocksLive c.σ c.m0.dmem c.h.blocks
  /-- The segment's own ranges, which no step of the model changes. -/
  own : s.seg.own = c.s.seg.own
  /-- The entry's own cells in its pages (`HFrame.ownPaged`). -/
  ownPaged : ∀ t, c.s.own t = true → t < pageCells * c.n
  align : c.R.toNat % 16 = 0
  segW : WordAt m.dmem c.R 8 c.sa.toNat
  pendW : WordAt m.dmem (c.R + 176#64) 8 (c.sa + 48#64).toNat
  fixW : WordAt m.dmem (c.R + 488#64) 8 (c.sa + 24#64).toNat

/-- The value's lanes in R13, R12, R14, as the dispatch leaves the op's words at `8`, `16`, `24`. -/
def ValRegs (m : MachineData) (v : E) : Prop :=
  reg m .r13 = v.c0.lane.toBitVec ∧ reg m .r12 = v.c1.lane.toBitVec ∧
    reg m .r14 = v.c2.lane.toBitVec

/-- **At `put`'s entry** (directive 4669, `.LBB520_842`): the cell `c` below `MAX_CELLS` at
`64(%rsp)`, the value in R13, R12, R14, R10 the segment, the pending counts drained. -/
structure PutPre [Kraken.Labels] (c : OpCtx) (ac : Nat) (s : SegMem GPow) (v : E)
    (m : MachineData) : Prop extends Mid c s m where
  acLt : ac < maxCells
  acW : WordAt m.dmem (c.R + 64#64) 8 ac
  val : ValRegs m v
  r10 : reg m .r10 = c.sa
  nbump : s.seg.nbump = 0
  fit : CountsFit 1 s

/-- **At `row`'s entry** (directive 5390, `.LBB520_972`): the cell `c` at `64(%rsp)` and
`48(%rsp)`, `c + 1` at `96(%rsp)` (`ensure`'s bound). -/
structure RowPre [Kraken.Labels] (c : OpCtx) (ac : Nat) (s : SegMem GPow) (m : MachineData) : Prop
    extends Mid c s m where
  acLt : ac < maxCells
  acW : WordAt m.dmem (c.R + 64#64) 8 ac
  acW48 : WordAt m.dmem (c.R + 48#64) 8 ac
  ac1W : WordAt m.dmem (c.R + 96#64) 8 (ac + 1)
  nbump : s.seg.nbump = 0
  fit : CountsFit 1 s

end

/-! ## `Mid` from the frame's writes alone -/

public section

variable [Host] {c : OpCtx}

/-- A word of the frame at `R + o` outside `64(%rsp)`'s bytes, kept. -/
theorem word_kept64 (H : HFrame c.toHCtx) {d d' : DataMem}
    (hs : SameOutside d d' (InRange (c.R + 64#64) 8))
    {o n v : Nat} (hn : 0 < n) (hon : o + n ≤ 2800) (hsep : o + n ≤ 64 ∨ 72 ≤ o)
    (hw : WordAt d (c.R + BitVec.ofNat 64 o) n v) : WordAt d' (c.R + BitVec.ofNat 64 o) n v :=
  hw.of_agree fun i hi ↦ hs _ fun hx ↦ by
    have h1 := frame_in H (o := 64) (k := 8) (by decide) (by decide) hx
    have h2 := frame_in H hn hon (inRange_off0 (b := c.R + BitVec.ofNat 64 o) hi)
    omega

/-- **`Mid` from the frame's write of `64(%rsp)` alone**: memory changed since the handler's entry
only there, RSP `R`, the direction flag clear, R15 the entry's: the segment's machine still
`c.s`. -/
theorem mid_of_frame (H : OpPre c) (hF : ArithFrame c) {m : MachineData}
    (hrsp : rspOf m = c.R) (hdf : m.df = false) (hr15 : reg m .r15 = reg c.m0 .r15)
    (hk : Kept c.m0.dmem m.dmem) (hs : SameOutside c.m0.dmem m.dmem (InRange (c.R + 64#64) 8)) :
    Mid c c.s m := by
  have HF := H.toHFrame
  have hin : ∀ p, InRange (c.R + 64#64) 8 p → InRange (frameReg c.R).1 (frameReg c.R).2 p :=
    (frame_range HF (o := 64) (k := 8) (by decide) (by decide)).2.2
  have hsF : SameOutside c.m0.dmem m.dmem (InRange (frameReg c.R).1 (frameReg c.R).2) :=
    fun p hp ↦ hs p fun hx ↦ hp (hin p hx)
  have hOn : SegOn c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb m :=
    SegOn.of_frame H.on H.frame (by rw [hrsp, H.rsp]) hdf hk hsF
  have hstep : SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.W
      c.σ c.h c.s c.tb c.m0 m :=
    SegStep.of_writes (X := InRange (frameReg c.R).1 (frameReg c.R).2) H.on.rt.2.1 H.on.rt.2.2.1
      H.on.rt.2.2.2.2.1 H.on.held.live hk hsF (fun p hp ↦ .inr (.inr hp))
      (fun p hp ↦ H.frame.notOwned p ⟨_, List.mem_singleton_self _, hp⟩)
      (fun l hl i hi hp ↦ H.frame.got l hl i hi hp)
      (H.on.held.agree hk fun p hp ↦ hsF p (foot_not_frame H.on.held H.frame hp)) rfl
      fun p hp ↦ mapped_byte H.frame.mapped hp
  have hrows : RowsAt c.σ m.dmem c.R c.s.seg c.rs := by
    refine H.rows.agree (fun p hp ↦ hs p fun hx ↦ ?_) fun b hb ↦ (H.rows.live b hb).1
    have h64 := frame_in HF (o := 64) (k := 8) (by decide) (by decide) hx
    rcases hp with hp | ⟨b, hb, hpb⟩
    · have := frame_in HF (o := 1152) (k := 304) (by decide) (by decide) (rowsArea_wide hp)
      omega
    · exact ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' (H.rows.live b hb).2.2 H.frame.noWrap
        (H.rows.frame b hb) hpb (hin p hx)
  have hFr : FrameOk c.σ m.dmem c.R c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb :=
    { H.frame with mapped := fun i hi ↦ hk _ (H.frame.mapped i hi) }
  have h0 : WordAt m.dmem c.R 8 c.sa.toNat := by
    have e : c.R = c.R + BitVec.ofNat 64 0 := (BitVec.add_zero _).symm
    have := H.locals.seg
    rw [e] at this ⊢
    exact word_kept64 HF hs (by decide) (by decide) (.inl (by decide)) this
  exact {
    rsp := hrsp
    df := hdf
    keep := fun p _ hfw ↦ hs p fun hx ↦ hfw (.inr ⟨(64, 8), by simp, hx⟩)
    r15 := hr15
    step := ⟨c.σ, c.h, c.tb, hstep, hrows, hOn, hFr, H.lookupsOff,
      ⟨H.rowsSeg, H.rowsEmpty, H.rowsTable, H.rowsStack⟩⟩
    entry := ⟨H.rsp, H.on.rt.2.2.1, H.on.held.live⟩
    own := rfl
    ownPaged := H.ownPaged
    align := H.align
    segW := h0
    pendW := word_kept64 HF hs (o := 176) (by decide) (by decide) (by decide) hF.1
    fixW := word_kept64 HF hs (o := 488) (by decide) (by decide) (by decide) hF.2.1 }

end

/-! ## `Mid` across a piece's step -/

public section

variable [Host] {c : OpCtx} {s s' : SegMem GPow} {m m' : MachineData}
  {σ1 σ2 : RtState} {h1 h2 : SegHdrs} {tb1 tb2 : Option GPowHdr} {W : BitVec 64 → Prop}

/-- **`Mid` across a piece's step** (`Arith.Mid.of_step`'s, for `Set`'s `fw`). -/
theorem Mid.of_step (M : Mid c s m)
    (hs0 : SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.W
      σ1 h1 s tb1 c.m0 m)
    (hra : RowsAt σ1 m.dmem c.R s.seg c.rs)
    (hOn : SegOn c.rt (c.S + 8) σ1 c.sa h1 s c.pg c.pgt c.ga c.n c.gh tb1 m)
    (hF : FrameOk σ1 m.dmem c.R c.sa h1 s c.pg c.pgt c.ga c.n c.gh tb1)
    (hlk : ∀ l ∈ lookupLabels, OffTable tb1 [(addrOf l, 16)]) (hro : RowsOff c h1 s tb1)
    (hs : SegStep c.rt (c.S + 8) σ1 c.sa h1 s c.pg c.pgt c.ga c.n c.gh tb1 W σ2 h2 s' tb2 m m')
    (hW : ∀ p, W p → scratchRet c.m0 (c.S + 8) p ∨
      (InRange (frameReg c.R).1 (frameReg c.R).2 p ∧ ¬ rowsArea c.R p))
    (hWro : ∀ p, W p → ¬ RoByte p)
    (hown : s'.seg.own = s.seg.own) (hrows : s'.seg.rows = s.seg.rows)
    (hrsp : rspOf m' = c.R) (hdf : m'.df = false) (hr15 : reg m' .r15 = reg m .r15)
    (hkeep : ∀ p, InRange (frameReg c.R).1 (frameReg c.R).2 p → ¬ fw c p →
      m'.dmem.get? p = m.dmem.get? p)
    (hsegW : WordAt m'.dmem c.R 8 c.sa.toNat)
    (hpendW : WordAt m'.dmem (c.R + 176#64) 8 (c.sa + 48#64).toNat)
    (hfixW : WordAt m'.dmem (c.R + 488#64) 8 (c.sa + 24#64).toNat) :
    Mid c s' m' := by
  obtain ⟨hR0, hla0, hbl0⟩ := M.entry
  have hrspm : rspOf m = c.R := M.rsp
  have hst : SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.W
      σ2 h2 s' tb2 c.m0 m' := by
    refine (SegStep.trans hla0 hbl0 hs0 hs M.own fun p h1 h2 ↦ ?_).mono fun p hp ↦ ?_
    · exact absurd (by unfold scratchRet at h1 ⊢; rw [hrspm, ← hR0]; exact h1) h2
    · rcases hp with hp | hp
      · exact hp
      · rcases hW p hp with h | ⟨h, -⟩
        · exact .inl h
        · exact .inr h
  have hstk : ∀ b ∈ rowBlocks c.rs, Apart b.1 b.2 (rspOf c.m0 - BitVec.ofNat 64 (c.S + 8))
      (c.S + 8 + 8) := fun b hb ↦ by
    have e : rspOf c.m0 - BitVec.ofNat 64 (c.S + 8) = c.R - 8#64 - BitVec.ofNat 64 c.S := by
      rw [hR0, BitVec.ofNat_add]
      ring
    rw [e]
    exact hro.stack b hb
  have hstkNW : NoWrap (rspOf c.m0 - BitVec.ofNat 64 (c.S + 8)) (c.S + 8 + 8) := by
    have := ProverX64V3Clmul.Execute.SegWalk.stack_noWrap hOn.rt.1
    rwa [hrspm, ← hR0] at this
  have hW' : ∀ p, W p → ¬ rowsArea c.R p ∧ ¬ InRegions (rowBlocks c.rs) p := fun p hp ↦ by
    rcases hW p hp with h | ⟨h, hna⟩
    · refine ⟨fun ha ↦ ?_, fun ⟨b, hb, hpb⟩ ↦ ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart'
        (hra.live b hb).2.2 hstkNW (hstk b hb) hpb h⟩
      have hS := hOn.rt.1.1
      rw [hrspm] at hS
      have e1 : (rspOf c.m0 - BitVec.ofNat 64 (c.S + 8)).toNat = c.R.toNat - (c.S + 8) := by
        rw [hR0]; exact ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by omega)
      have h1 := (ProverX64V3Clmul.Runtime.inRange_iff hstkNW).1 h
      rw [e1] at h1
      have hnwF : NoWrap (frameReg c.R).1 (frameReg c.R).2 := hF.noWrap
      have e8 : (c.R - 8#64).toNat = c.R.toNat - 8 :=
        ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)
      unfold NoWrap frameReg frameRegBytes at hnwF
      dsimp only at hnwF
      rw [e8] at hnwF
      have e2 : (c.R + 1152#64).toNat = c.R.toNat + 1152 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have h2 := (ProverX64V3Clmul.Runtime.inRange_iff (by rw [e2]; omega)).1 (rowsArea_wide ha)
      rw [e2] at h2
      omega
    · exact ⟨hna, fun ⟨b, hb, hpb⟩ ↦ ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart'
        (hra.live b hb).2.2 hF.noWrap (hra.frame b hb) hpb h⟩
  obtain ⟨hra', hro'⟩ := rows_of_step hs hOn.held hOn.rt.2.2.1 hF hra hro hrows hW'
  obtain ⟨hF', hlk'⟩ := FrameOk.of_step hOn hF hlk hs
  have hOn' : SegOn c.rt (c.S + 8) σ2 c.sa h2 s' c.pg c.pgt c.ga c.n c.gh tb2 m' :=
    SegOn.of_step hOn hs (by rw [hrsp, hrspm]) hdf hWro
  exact {
    rsp := hrsp
    df := hdf
    keep := fun p hp hfw ↦ (hkeep p hp hfw).trans (M.keep p hp hfw)
    r15 := hr15.trans M.r15
    step := ⟨σ2, h2, tb2, hst, hra', hOn', hF', hlk', hro'⟩
    entry := M.entry
    own := hown.trans M.own
    ownPaged := M.ownPaged
    align := M.align
    segW := hsegW
    pendW := hpendW
    fixW := hfixW }

end

end ProverX64V3Clmul.Execute.SegWalk.Set
