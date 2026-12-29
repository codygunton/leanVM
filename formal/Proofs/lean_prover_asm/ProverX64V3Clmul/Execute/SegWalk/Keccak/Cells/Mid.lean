module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Cuts
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Cells.Cuts
public import ProverX64V3Clmul.Execute.SegWalk.Arith.MidOf
public import ProverX64V3Clmul.Execute.SegWalk.CellsKit.Steps

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64), the cells: `Mid` from the frame's writes

Up to the reads, the handler writes only its frame, in `cw`'s ranges. `mid_of_cw`: memory changed
since the entry only there, RSP `R`, the direction flag clear, R15 the entry's, gives `Mid` at
the entry's machine (`Arith.mid_of_frame`'s argument for `cw`): `cw` lies in the handler's writes
`fw`, off the rows' area, the segment's word at `0`, `fp`'s at `64`, the frame's words `Frame`
names, and off `keccak_steps`, which lies outside the frame.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Cells

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.CellsKit (CW cw_frame)
open ProverX64V3Clmul.Execute.SegWalk.Arith (frame_range frame_in)
open ProverX64V3Clmul.Execute.WalkMem (lanesBytes)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open LeanVM.Semantics (KeccakState KeccakFlags)

public section

variable [Host] {c : OpCtx}

omit [Host] in
theorem cw_ok : CellsKit.cwOk cw = true := by decide

/-- A byte of `cw`'s ranges as numbers: in one of them, from `R`. -/
theorem cw_in (H : HFrame c.toHCtx) {p : BitVec 64} (h : CW c.toHCtx cw p) :
    ∃ q ∈ cw, c.R.toNat + q.1 ≤ p.toNat ∧ p.toNat < c.R.toNat + q.1 + q.2 := by
  obtain ⟨q, hq, hp⟩ := h
  have h0 := CellsKit.cw_mem cw_ok hq
  exact ⟨q, hq, frame_in H h0.1 (by have := h0.2; unfold CellsKit.frameBytes at this; omega) hp⟩

/-- A byte of the frame at `R + o` (`o + n ≤ 2800`) as numbers, both ways. -/
theorem frame_iff (H : HFrame c.toHCtx) {o n : Nat} (hn : 0 < n) (hon : o + n ≤ 2800)
    {p : BitVec 64} :
    InRange (c.R + BitVec.ofNat 64 o) n p ↔
      c.R.toNat + o ≤ p.toNat ∧ p.toNat < c.R.toNat + o + n := by
  obtain ⟨hnw, he, -⟩ := frame_range H hn hon
  rw [ProverX64V3Clmul.Runtime.inRange_iff hnw, he]

/-- The frame ranges the handler writes (`fwOffs`) hold `cw`'s. -/
theorem cw_fw (H : HFrame c.toHCtx) {p : BitVec 64} (h : CW c.toHCtx cw p) : fw c p := by
  obtain ⟨q, hq, h1, h2⟩ := cw_in H h
  have hsub : ∀ q ∈ cw, ∃ w ∈ fwOffs, 0 < w.2 ∧ w.1 + w.2 ≤ 2800 ∧ w.1 ≤ q.1 ∧
      q.1 + q.2 ≤ w.1 + w.2 := by decide
  obtain ⟨w, hw, hw0, hw1, hw2, hw3⟩ := hsub q hq
  exact .inr ⟨w, hw, (frame_iff H hw0 hw1).2 ⟨by omega, by omega⟩⟩

/-- A word of the frame at `R + o` apart from `cw`'s ranges, kept. -/
theorem word_kept (H : HFrame c.toHCtx) {d d' : DataMem}
    (hs : ∀ p, ¬ CW c.toHCtx cw p → d'.get? p = d.get? p) {o n v : Nat} (hn : 0 < n)
    (hon : o + n ≤ 2800) (hsep : ∀ q ∈ cw, o + n ≤ q.1 ∨ q.1 + q.2 ≤ o)
    (hw : WordAt d (c.R + BitVec.ofNat 64 o) n v) : WordAt d' (c.R + BitVec.ofNat 64 o) n v :=
  hw.of_agree fun i hi ↦ hs _ fun hx ↦ by
    obtain ⟨q, hq, h1, h2⟩ := cw_in H hx
    have h3 := (frame_iff H hn hon).1 (inRange_off0 (b := c.R + BitVec.ofNat 64 o) hi)
    rcases hsep q hq with h | h <;> omega

/-- **`Mid` from the frame's writes alone**: memory changed since the handler's entry only in
`cw`'s ranges, RSP `R`, the direction flag clear, R15 the entry's: the segment's machine still
`c.s`. -/
theorem mid_of_cw {mo : Vector Nat 4} {tail b8 cap out : Nat} {x : Vector Nat 2}
    {flags : KeccakFlags} {la : BitVec 64} {hk : VecHdr} {ks : Array KeccakState}
    (H : Pre c mo tail b8 cap out x flags la hk ks) {m : MachineData}
    (hrsp : rspOf m = c.R) (hdf : m.df = false) (hr15 : reg m .r15 = reg c.m0 .r15)
    (hk0 : Kept c.m0.dmem m.dmem)
    (hs : ∀ p, ¬ CW c.toHCtx cw p → m.dmem.get? p = c.m0.dmem.get? p) :
    Mid c la hk c.s m := by
  have HF := H.toHFrame
  have hcwF : ∀ p, CW c.toHCtx cw p → InRange (frameReg c.R).1 (frameReg c.R).2 p :=
    fun p hp ↦ cw_frame HF cw_ok hp
  have hsF : SameOutside c.m0.dmem m.dmem (InRange (frameReg c.R).1 (frameReg c.R).2) :=
    fun p hp ↦ hs p fun hx ↦ hp (hcwF p hx)
  have hOn : SegOn c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb m :=
    SegOn.of_frame H.on H.frame (by rw [hrsp, H.rsp]) hdf hk0 hsF
  have hstep : SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.W
      c.σ c.h c.s c.tb c.m0 m :=
    SegStep.of_writes (X := InRange (frameReg c.R).1 (frameReg c.R).2) H.on.rt.2.1 H.on.rt.2.2.1
      H.on.rt.2.2.2.2.1 H.on.held.live hk0 hsF (fun p hp ↦ .inr (.inr hp))
      (fun p hp ↦ H.frame.notOwned p ⟨_, List.mem_singleton_self _, hp⟩)
      (fun l hl i hi hp ↦ H.frame.got l hl i hi hp)
      (H.on.held.agree hk0 fun p hp ↦ hsF p (foot_not_frame H.on.held H.frame hp)) rfl
      fun p hp ↦ mapped_byte H.frame.mapped hp
  have hrows : RowsAt c.σ m.dmem c.R c.s.seg c.rs := by
    refine H.rows.agree (fun p hp ↦ hs p fun hx ↦ ?_) fun b hb ↦ (H.rows.live b hb).1
    obtain ⟨q, hq, h1, h2⟩ := cw_in HF hx
    rcases hp with (hp | hp) | ⟨b, hb, hpb⟩
    · have := (frame_iff HF (o := 1152) (n := 160) (by decide) (by decide)).1 hp
      have hsep : ∀ q ∈ cw, 1152 + 160 ≤ q.1 ∨ q.1 + q.2 ≤ 1152 := by decide
      rcases hsep q hq with h | h <;> omega
    · have := (frame_iff HF (o := 1424) (n := 32) (by decide) (by decide)).1 hp
      have hsep : ∀ q ∈ cw, 1424 + 32 ≤ q.1 ∨ q.1 + q.2 ≤ 1424 := by decide
      rcases hsep q hq with h | h <;> omega
    · exact ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' (H.rows.live b hb).2.2 H.frame.noWrap
        (H.rows.frame b hb) hpb (hcwF p hx)
  have hFr : FrameOk c.σ m.dmem c.R c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb :=
    { H.frame with mapped := fun i hi ↦ hk0 _ (H.frame.mapped i hi) }
  -- `keccak_steps`' header and block lie outside the frame.
  have hL := H.lanes
  have hnwL : ∀ b ∈ (la, 24) :: hk.block lanesBytes, NoWrap b.1 b.2 := by
    intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact hL.noWrap
    · exact (hL.live b hb).2.2
  have hout : ∀ b ∈ (la, 24) :: hk.block lanesBytes, ∀ p, InRange b.1 b.2 p →
      m.dmem.get? p = c.m0.dmem.get? p := fun b hb p hp ↦ hs p fun hx ↦
    ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' (hnwL b hb) H.frame.noWrap (hL.frame b hb)
      hp (hcwF p hx)
  have h0 : WordAt m.dmem c.R 8 c.sa.toNat := by
    have e : c.R = c.R + BitVec.ofNat 64 0 := (BitVec.add_zero _).symm
    have := H.locals.seg
    rw [e] at this ⊢
    exact word_kept HF hs (by decide) (by decide) (by decide) this
  exact {
    rsp := hrsp
    df := hdf
    keep := fun p _ hfw ↦ hs p fun hx ↦ hfw (cw_fw HF hx)
    r15 := hr15
    step := ⟨c.σ, c.h, c.tb, hstep, hrows, hOn, hFr, H.lookupsOff,
      ⟨H.rowsSeg, H.rowsEmpty, H.rowsTable, H.rowsStack⟩,
      fun b hb ↦ ⟨(hL.live b hb).1, fun i hi ↦ hk0 _ ((hL.live b hb).2.1 i hi),
        (hL.live b hb).2.2⟩,
      fun b hb r hr ↦ by
        have htn : tableNew c.tb c.tb = [] := by cases c.tb <;> rfl
        rw [htn, List.append_nil] at hr
        exact hL.seg b (List.mem_cons_of_mem _ hb) r (mem_segRegions hr)⟩
    entry := ⟨H.rsp, H.on.rt.2.2.1, H.on.held.live⟩
    own := rfl
    ranges := .refl _
    rowsEq := rfl
    align := H.align
    segW := h0
    fpW := word_kept HF hs (o := 64) (by decide) (by decide) (by decide) H.locals.fpW
    lanes := fun p hp ↦ hp.elim (hout _ List.mem_cons_self p)
      fun ⟨b, hb, hpb⟩ ↦ hout b (List.mem_cons_of_mem _ hb) p hpb }

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Cells
