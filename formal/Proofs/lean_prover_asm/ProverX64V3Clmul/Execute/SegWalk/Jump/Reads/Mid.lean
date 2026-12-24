module

public import ProverX64V3Clmul.Execute.SegWalk.Jump.Cells.Contract
public import ProverX64V3Clmul.Execute.SegWalk.Jump.Mid
public import ProverX64V3Clmul.Execute.SegWalk.Arith.MidOf
public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Frame

/-!
# `walk::<Segment>`'s `Jump` handler (x86-64), `reads`: the state at the reads' entry

`cells` writes only `Arith.cellsW` (`48(%rsp)`, `112(%rsp)`), both `fw`'s, and leaves the machine
`c.s` as at the entry: `mid_of_cells` gives `Mid c c.s m` at the reads' entry. `Mid.pre` turns any
`Mid` into `RowKit`'s piece precondition (`RC.Pre`), over the context `Mid.rc`, so that the reads
run on `RowKit`'s cuts.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Jump

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.Arith (cellsW frame_in frame_range)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

public section

variable [Host] {c : OpCtx}

omit [Host] in
/-- `cellsW`'s bytes are `fw`'s. -/
theorem cellsW_fw {p : BitVec 64} (h : cellsW c p) : fw c p := by
  rcases h with h | h
  · exact .inr ⟨(48, 8), by simp, h⟩
  · refine .inr ⟨(112, 8), by simp, ?_⟩
    show InRange (c.R + BitVec.ofNat 64 112) 8 p
    unfold InRange at h ⊢
    exact Nat.lt_of_lt_of_le h (by decide)

/-- `cellsW`'s bytes as numbers: `R + 48` to `R + 56`, and `R + 112`. -/
theorem cellsW_in (H : HFrame c.toHCtx) {p : BitVec 64} (h : cellsW c p) :
    (c.R.toNat + 48 ≤ p.toNat ∧ p.toNat < c.R.toNat + 56) ∨ p.toNat = c.R.toNat + 112 := by
  rcases h with h | h
  · have := frame_in H (by decide) (by decide) h; omega
  · have := frame_in H (by decide) (by decide) h; omega

/-- `cellsW`'s bytes are the frame's. -/
theorem cellsW_frame (H : HFrame c.toHCtx) {p : BitVec 64} (h : cellsW c p) :
    InRange (frameReg c.R).1 (frameReg c.R).2 p := by
  rcases h with h | h
  · exact (frame_range H (by decide) (by decide)).2.2 p h
  · exact (frame_range H (by decide) (by decide)).2.2 p h

/-- A word of the frame at `R + o` off `cellsW`'s bytes, kept by `cells`. -/
theorem cells_word (H : HFrame c.toHCtx) {d d' : DataMem}
    (hs : ∀ p, ¬ cellsW c p → d'.get? p = d.get? p)
    {o n v : Nat} (hn : 0 < n) (hon : o + n ≤ 2800) (hsep : o + n ≤ 48 ∨ (56 ≤ o ∧ o + n ≤ 112) ∨ 113 ≤ o)
    (hw : WordAt d (c.R + BitVec.ofNat 64 o) n v) : WordAt d' (c.R + BitVec.ofNat 64 o) n v :=
  hw.of_agree fun i hi ↦ hs _ fun hx ↦ by
    have h1 := cellsW_in H hx
    have h2 := frame_in H hn hon (inRange_off0 (b := c.R + BitVec.ofNat 64 o) hi)
    omega

/-- **`Mid` at the reads' entry**: `cells` changed only `cellsW`, the machine `c.s`. -/
theorem mid_of_cells (H : OpPre c) (hF : JumpFrame c) {ac ad af : Nat} {m : MachineData}
    (hD : CellsDone c ac ad af m) : Mid c c.s m := by
  have HF := H.toHFrame
  have hk := hD.kept
  have hsF : SameOutside c.m0.dmem m.dmem (InRange (frameReg c.R).1 (frameReg c.R).2) :=
    fun p hp ↦ hD.same p fun hx ↦ hp (cellsW_frame HF hx)
  have hOn : SegOn c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb m :=
    SegOn.of_frame H.on H.frame (by rw [hD.rsp, H.rsp]) hD.df hk hsF
  have hstep : SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.W
      c.σ c.h c.s c.tb c.m0 m :=
    SegStep.of_writes (X := InRange (frameReg c.R).1 (frameReg c.R).2) H.on.rt.2.1 H.on.rt.2.2.1
      H.on.rt.2.2.2.2.1 H.on.held.live hk hsF (fun p hp ↦ .inr (.inr hp))
      (fun p hp ↦ H.frame.notOwned p ⟨_, List.mem_singleton_self _, hp⟩)
      (fun l hl i hi hp ↦ H.frame.got l hl i hi hp)
      (H.on.held.agree hk fun p hp ↦ hsF p (foot_not_frame H.on.held H.frame hp)) rfl
      fun p hp ↦ mapped_byte H.frame.mapped hp
  have hrows : RowsAt c.σ m.dmem c.R c.s.seg c.rs := by
    refine H.rows.agree (fun p hp ↦ hD.same p fun hx ↦ ?_) fun b hb ↦ (H.rows.live b hb).1
    have hin := cellsW_in HF hx
    rcases hp with hp | ⟨b, hb, hpb⟩
    · have := frame_in HF (o := 1152) (k := 304) (by decide) (by decide) (rowsArea_wide hp)
      omega
    · exact ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' (H.rows.live b hb).2.2 H.frame.noWrap
        (H.rows.frame b hb) hpb (cellsW_frame HF hx)
  have hFr : FrameOk c.σ m.dmem c.R c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb :=
    { H.frame with mapped := fun i hi ↦ hk _ (H.frame.mapped i hi) }
  have kw := fun {o n v : Nat} (hn : 0 < n) (hon : o + n ≤ 2800) (hsep : o + n ≤ 48 ∨ (56 ≤ o ∧ o + n ≤ 112) ∨ 113 ≤ o)
    (hw : WordAt c.m0.dmem (c.R + BitVec.ofNat 64 o) n v) ↦ cells_word HF hD.same hn hon hsep hw
  have hseg : WordAt m.dmem c.R 8 c.sa.toNat := by
    have e : c.R = c.R + BitVec.ofNat 64 0 := (BitVec.add_zero _).symm
    have h := H.locals.seg
    rw [e] at h ⊢
    exact kw (by decide) (by decide) (by decide) h
  exact {
    rsp := hD.rsp
    df := hD.df
    keep := fun p _ hfw ↦ hD.same p fun hx ↦ hfw (cellsW_fw hx)
    r15 := hD.r15
    step := ⟨c.σ, c.h, c.tb, hstep, hrows, hOn, hFr, H.lookupsOff,
      ⟨H.rowsSeg, H.rowsEmpty, H.rowsTable, H.rowsStack⟩⟩
    entry := ⟨H.rsp, H.on.rt.2.2.1, H.on.held.live⟩
    own := rfl
    align := H.align
    segW := hseg
    pendW := kw (o := 176) (by decide) (by decide) (by decide) hF.1.1
    fixW := kw (o := 488) (by decide) (by decide) (by decide) hF.1.2.1
    progW := kw (o := 88) (by decide) (by decide) (by decide) hF.1.2.2
    cacheW := kw (o := 496) (by decide) (by decide) (by decide) hF.2
    fpW := kw (o := 124) (by decide) (by decide) (by decide) H.opLocals.fp32 }

/-! ## `RowKit`'s precondition -/

variable {s : SegMem GPow} {m : MachineData}

/-- **The piece's context at a `Mid`**: `Mid`'s step's runtime, tables and `TABLE`. -/
@[expose] noncomputable def Mid.rc (M : Mid c s m) : RowKit.RC :=
  ⟨c, fw c, s, m, M.step.choose, M.step.choose_spec.choose, M.step.choose_spec.choose_spec.choose⟩

theorem Mid.rc_c (M : Mid c s m) : M.rc.c = c := rfl
theorem Mid.rc_s (M : Mid c s m) : M.rc.s = s := rfl
theorem Mid.rc_m (M : Mid c s m) : M.rc.m = m := rfl

/-- **`RowKit`'s precondition at a `Mid`**, the loop's pc in the frame (kept from the entry). -/
theorem Mid.pre (H : OpPre c) (M : Mid c s m) : M.rc.Pre := by
  obtain ⟨hs, hra, hon, hfr, hlk, hro⟩ := M.step.choose_spec.choose_spec.choose_spec
  refine ⟨⟨M.toOpEnd, hra, hon, hfr, hlk, hro, M.own, H.ownPaged, M.align, M.segW, M.pendW,
    M.fixW, ?_⟩, H, hs, M.entry⟩
  -- the pc (`12(%rsp)`), outside `fw`
  refine H.opLocals.pc32.of_agree fun i hi ↦ ?_
  have e : c.R + 12#64 + BitVec.ofNat 64 i = c.R + BitVec.ofNat 64 (12 + i) := by
    rw [show (12#64 : BitVec 64) = BitVec.ofNat 64 12 from rfl, BitVec.add_assoc,
      ← BitVec.ofNat_add]
  rw [e]
  have hfr' := frame_range H.toHFrame (o := 12 + i) (k := 1) (by decide) (by omega)
  have hp : InRange (c.R + BitVec.ofNat 64 (12 + i)) 1 (c.R + BitVec.ofNat 64 (12 + i)) := by
    have := inRange_off0 (b := c.R + BitVec.ofNat 64 (12 + i)) (n := 1) (i := 0) (by decide)
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  refine M.keep _ (hfr'.2.2 _ hp) fun hw ↦ ?_
  have hin := frame_in H.toHFrame (o := 12 + i) (k := 1) (by decide) (by omega) hp
  rcases hw with hw | ⟨q, hq, hw⟩
  · -- the return slot, below `R`
    have hT := H.on.rt.1.1
    rw [H.rsp] at hT
    have hnw : NoWrap (c.R - 8#64) 8 := by
      have := H.frame.noWrap
      unfold NoWrap at this ⊢
      unfold frameReg frameRegBytes at this
      dsimp only at this
      omega
    rw [ProverX64V3Clmul.Runtime.inRange_iff hnw,
      ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)] at hw
    omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false, show rowsOff 4 = 1280 from rfl] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      · have := frame_in H.toHFrame (by decide) (by decide) hw
        simp only [errBytes, faultBytes] at this
        omega

end

end ProverX64V3Clmul.Execute.SegWalk.Jump
