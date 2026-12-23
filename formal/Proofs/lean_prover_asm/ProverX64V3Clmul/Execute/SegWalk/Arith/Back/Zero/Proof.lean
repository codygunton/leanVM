module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Zero.Call
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Zero.Step
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Pieces
public import ProverX64V3Clmul.Execute.SegWalk.Arith.MidOf

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `back`'s zero error: `ZeroSpec`

From the zero's error path (10497) under `ZeroPre` (`Mid` at the machine `m` after `get(k)`):
the path runs over the handler's context at `m` (`zctx`: `Mid`'s step's runtime, tables and
`TABLE`, the machine `s`), so `Zero.Call` gives the error exit (9807) with `ZOut`. There the
handler ends (`OpErrOut`): the frame's bytes outside `fw` as at `m`, so as at the entry; the
step to `m` and the call composed (`opStep_of_err`); the rows kept by the call, which writes
none of their bytes.

`ExecError::new` reads the program's sites and the strings, which `Mid`'s step keeps
(`PieceCore.sitesOff_step`, `PieceCore.errConstsAt_step`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Back

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.KeccakGkr (not_isNone_of_isSome)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH ErrBody out_frame not_out)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Zero (ZOut DirtyN zctx)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

public section

variable [Host] {k : Nat} {c : OpCtx}

omit [Host] in
/-- **A dirty byte of the zero's path**, as a number: in the frame's first 540 bytes. -/
theorem dirty_lt {R p : BitVec 64} (hp : DirtyN R p) :
    R.toNat - 8 ≤ p.toNat ∧ p.toNat < R.toNat - 8 + 540 := by
  obtain ⟨q, hq, h1, h2⟩ := hp
  simp only [Cells.dirtyRs, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> dsimp only at h1 h2 <;> omega

/-- **A dirty byte of the zero's path is `fw`'s**: the return slot, `48(%rsp)`, the tag, the error,
the fault's tag. -/
theorem dirty_fw (H : OpPre c) {p : BitVec 64} (hp : DirtyN c.R p) : fw c p := by
  obtain ⟨q, hq, h1, h2⟩ := hp
  have hT := H.on.rt.1.1
  rw [H.rsp] at hT
  have hfr : ∀ {o n : Nat}, 0 < n → o + n ≤ 2800 → c.R.toNat + o ≤ p.toNat →
      p.toNat < c.R.toNat + o + n → InRange (c.R + BitVec.ofNat 64 o) n p := fun hn hon a b ↦ by
    obtain ⟨hnw, he, -⟩ := frame_range H.toHFrame hn hon
    rw [ProverX64V3Clmul.Runtime.inRange_iff hnw, he]
    omega
  simp only [Cells.dirtyRs, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> dsimp only at h1 h2
  · left
    have hnw : NoWrap (c.R - 8#64) 8 := by
      have := H.frame.noWrap
      unfold NoWrap at this ⊢
      unfold frameReg frameRegBytes at this
      dsimp only at this
      omega
    rw [ProverX64V3Clmul.Runtime.inRange_iff hnw,
      ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)]
    omega
  · exact .inr ⟨(48, 8), by simp, hfr (by decide) (by decide) (by omega) (by omega)⟩
  · exact .inr ⟨(112, 1), by simp, hfr (by decide) (by decide) (by omega) (by omega)⟩
  · exact .inr ⟨(192, errBytes), by simp, hfr (by decide) (by decide) (by omega)
      (by simp only [errBytes]; omega)⟩
  · exact .inr ⟨(528, 4), by simp, hfr (by decide) (by decide) (by omega) (by omega)⟩

/-- A frame byte of `fw` as a number: from `R - 8` to `R + 2080`, and in one of its ranges. -/
theorem fw_num (H : OpPre c) {p : BitVec 64} (hp : fw c p) :
    (c.R.toNat - 8 ≤ p.toNat ∧ p.toNat < c.R.toNat) ∨
      ∃ q ∈ [(24, 24), (48, 8), (64, 16), (96, 8), (112, 1), (144, 32), (192, errBytes), (472, 8),
        (528, 4), (rowsOff 0, 64), (2048, 32)],
        c.R.toNat + q.1 ≤ p.toNat ∧ p.toNat < c.R.toNat + q.1 + q.2 := by
  have hT := H.on.rt.1.1
  rw [H.rsp] at hT
  rcases hp with hw | ⟨q, hq, hw⟩
  · left
    have hnw : NoWrap (c.R - 8#64) 8 := by
      have := H.frame.noWrap
      unfold NoWrap at this ⊢
      unfold frameReg frameRegBytes at this
      dsimp only at this
      omega
    rw [ProverX64V3Clmul.Runtime.inRange_iff hnw,
      ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)] at hw
    omega
  · right
    refine ⟨q, hq, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact frame_in H.toHFrame (by decide) (by decide) hw

/-- **The zero's error**, `ExecError::new`'s contract given. -/
theorem zero_spec (hp : Placed code k) (hE : ExecErrorNewSpec c.rt c.S) :
    ZeroSpec k c := by
  intro ac s m H hF hZ
  have M := hZ.toMid
  obtain ⟨σ1, h1, tb1, hs0, hra, hOn, hFr, hlk, hro⟩ := M.step
  set z := zctx c σ1 h1 s tb1 m with hz
  have HZ : HFrame z := ⟨M.rsp, hOn, M.align, hFr, hlk⟩
  have hT := H.on.rt.1.1
  rw [H.rsp] at hT
  have e8 : (c.R - 8#64).toNat = c.R.toNat - 8 :=
    ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)
  -- The words the path reads: the program (`88(%rsp)`), the pc (`12`), kept since the entry.
  have kw : ∀ {o n v : Nat}, 0 < n → o + n ≤ 2800 → (o + n ≤ 24 ∨ (80 ≤ o ∧ o + n ≤ 96)) →
      WordAt c.m0.dmem (c.R + BitVec.ofNat 64 o) n v →
      WordAt m.dmem (c.R + BitVec.ofNat 64 o) n v :=
    fun {o n v} hn hon hsep hw ↦ hw.of_agree fun i hi ↦ by
      obtain ⟨hnw, he, hin⟩ := frame_range H.toHFrame hn hon
      have hpi := inRange_off0 (b := c.R + BitVec.ofNat 64 o) hi
      refine M.keep _ (hin _ hpi) fun hw ↦ ?_
      have hpn := (ProverX64V3Clmul.Runtime.inRange_iff hnw).1 hpi
      rw [he] at hpn
      rcases fw_num H hw with h | ⟨q, hq, h⟩
      · omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [errBytes, show rowsOff 0 = 1152 from rfl] at h <;> omega
  have hprog : WordAt m.dmem (c.R + 88#64) 8 c.prog :=
    kw (o := 88) (by decide) (by decide) (by decide) hF.2.2
  have hpc : WordAt m.dmem (c.R + 12#64) 4 c.pc :=
    kw (o := 12) (by decide) (by decide) (by decide) H.opLocals.pc32
  have hA := Zero.entry_at (k := k) HZ M.df hprog hpc
  refine hA.walk hp Zero.wZ ⟨rfl, trivial⟩ ⟨fun st1 hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc1⟩ := hl
  refine (Zero.zero_call (z := z) hE HZ
    (fun m' hr hd ↦ ⟨(H.toHCore.sitesOff_step hs0 hr hd).1, (H.toHCore.sitesOff_step hs0 hr hd).2,
      H.toHCore.errConstsAt_step hs0 hr hd⟩) hA hm hpc1).bind fun st2 h2 ↦ ?_
  rcases h2 with hA2 | hs
  · refine (Zero.zero_exit (z := z) hp HZ hA2).mono fun st3 ⟨hpc3, hO⟩ ↦ .inl ⟨hpc3, ?_⟩
    obtain ⟨σ2, eb, hfr, hH, hls, hfresh, hst⟩ := hO.body
    have hpos := ErrAt.pos hst.1
    have hlv : ∀ z ∈ h1.blocks ++ rowBlocks c.rs ++ tableNew c.tb tb1, z ∈ σ1.live := by
      intro z hz
      rcases List.mem_append.1 hz with hz | hz
      · rcases List.mem_append.1 hz with hz | hz
        · exact (hOn.held.live z hz).1
        · exact (hra.live z hz).1
      · obtain ⟨-, x, hx, hzx⟩ := mem_tableNew hz
        exact SegHeld.table_live (hx ▸ hOn.held) hzx
    have hnot := fresh_not_mem hOn.rt.2.2.1 hlv hpos fun b hb p hp ↦ (hfresh b hb).fresh hp
    -- A frame byte the path did not dirty: as at `m`.
    have frameByte : ∀ p, InRange (frameReg c.R).1 (frameReg c.R).2 p → ¬ DirtyN c.R p →
        st3.data.dmem.get? p = m.dmem.get? p := fun p hpF hnd ↦ by
      have hpe : c.R - 8#64 + BitVec.ofNat 64 (p - (c.R - 8#64)).toNat = p := base_off _ _
      have hi : (p - (c.R - 8#64)).toNat < CellsKit.frameBytes + 8 := hpF
      refine hO.same p fun h ↦ ?_
      rcases h with h | h | h
      · exact hnd h
      · exact out_frame HZ _ hi (by
          rw [show z.R - 8#64 + BitVec.ofNat 64 (p - (c.R - 8#64)).toNat = p from hpe]; exact h)
      · have hmF := hFr.mapped _ hi
        rw [show (frameReg c.R).1 = c.R - 8#64 from rfl, hpe] at hmF
        exact not_isNone_of_isSome hmF h
    -- A row block: none of the bytes the path changed.
    have rowByte : ∀ b ∈ rowBlocks c.rs, ∀ p, InRange b.1 b.2 p →
        st3.data.dmem.get? p = m.dmem.get? p := fun b hb p hpb ↦ by
      obtain ⟨hσ, hmap, hnw⟩ := hra.live b hb
      have hpe : b.1 + BitVec.ofNat 64 (p - b.1).toNat = p := base_off _ _
      have hi : (p - b.1).toNat < b.2 := hpb
      refine hO.same p fun h ↦ ?_
      rcases h with h | h | h
      · have hd := dirty_lt (R := c.R) h
        have hpF : InRange (frameReg c.R).1 (frameReg c.R).2 p := by
          have hnw' : NoWrap (c.R - 8#64) frameRegBytes := hFr.noWrap
          show InRange (c.R - 8#64) frameRegBytes p
          rw [ProverX64V3Clmul.Runtime.inRange_iff hnw', e8]
          unfold frameRegBytes
          omega
        exact ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' hnw hFr.noWrap
          (hra.frame b hb) hpb hpF
      · refine not_out HZ hnw (fun i hi ho ↦ not_own_of_live hOn.rt.2.2.1 hσ
            (inRange_off0 hi) ho)
          (by
            have := hro.stack b hb
            show Apart b.1 b.2 (c.R - 8#64 - BitVec.ofNat 64 c.S) c.S
            unfold Apart at *; omega)
          (fun r hr ↦ hro.seg b hb r (by
            have hr' : r ∈ pageRegs c.pg c.n ++ h1.blocks := hr
            rcases List.mem_append.1 hr' with h | h <;> simp [segRegions, h]))
          (fun r hr ↦ by rw [List.mem_singleton.1 hr]; exact hro.table b hb) _ hi
          (by rw [show b.1 + BitVec.ofNat 64 (p - b.1).toNat = p from hpe]; exact h)
      · have := hmap _ hi
        rw [hpe] at this
        exact not_isNone_of_isSome this h
    -- A row block is no table's.
    have notTab : ∀ {h' : SegHdrs} {s' : SegMem GPow} {tb' : Option GPowHdr},
        RowsOff c h' s' tb' → ∀ b ∈ rowBlocks c.rs, b ∉ h'.blocks := fun ho b hb hbh ↦ by
      have := apart_self_pos (ho.seg b hb b (mem_segRegions hbh))
      have := rowBlocks_pos hb
      omega
    have hrows : RowsAt σ2 st3.data.dmem c.R s.seg c.rs :=
      hra.agree (fun p hp ↦ hp.elim (fun ha ↦ frameByte p (rowsArea_frame ha) fun hd ↦ by
          have := dirty_lt hd
          have := frame_in H.toHFrame (o := 1152) (k := 304) (by decide) (by decide)
            (rowsArea_wide ha)
          omega) fun ⟨b, hb, hpb⟩ ↦ rowByte b hb p hpb)
        fun b hb ↦ (hls b).2 (.inl ⟨(hra.live b hb).1, notTab hro b hb⟩)
    have hfr' : ProverX64V3Clmul.KeccakGkr.Frame c.rt σ1 σ2
        (fun p ↦ SegW c.sa h1 s.seg c.pg c.n p ∨ TableMem tb1 p ∨ c.W p) (InRegions h1.blocks)
        m st3.data :=
      ProverX64V3Clmul.KeccakGkr.Frame.mono hfr (fun p hp ↦ by
        rcases hp with hp | hp | hp | hp
        · exact .inl hp
        · exact .inr (.inl hp)
        · refine .inr (.inr (.inl ?_))
          have e : rspOf m = rspOf c.m0 := M.rsp.trans M.entry.1.symm
          have hp' : InRange (rspOf m - BitVec.ofNat 64 (c.S + 8)) (c.S + 8 + 8) p := hp
          rw [e] at hp'
          exact hp'
        · exact .inr (.inr (.inr hp))) fun _ h ↦ h
    have hstep := opStep_of_err M.entry.2.1 M.entry.2.2 hs0 M.own (by rw [M.rsp, M.entry.1]) hfr'
      hH hls (fun b hb ↦ .inr ((hfresh b hb).mono_gift fun _ h ↦ h.elim)) (rb := rowBlocks c.rs)
      (fun b hb ↦ ⟨(H.rows.live b hb).1, notTab ⟨H.rowsSeg, H.rowsEmpty, H.rowsTable, H.rowsStack⟩
        b hb, rowBlocks_pos hb⟩) fun b hb z hz ↦ by
        rcases List.mem_append.1 hb with hb | hb
        · rcases List.mem_append.1 hz with hz | hz
          · exact hro.seg b hb z (mem_segRegions hz)
          · obtain ⟨-, x, hx, hzx⟩ := mem_tableNew hz
            exact (hro.table b hb).2 x hx z hzx
        · exact hOn.held.apart_fresh hOn.rt.2.2.1 (o := []) (fun _ h ↦ by cases h) hz
            (fun _ h ↦ by cases h) (hfresh b hb).2.1 (hpos b hb)
            fun p hp ↦ ((hfresh b hb).fresh hp).elim .inl (.inr ∘ .inl)
    exact {
      rsp := hO.rsp
      df := hO.df
      r15 := hO.r15.trans M.r15
      keep := fun p hpF hfw ↦ (frameByte p hpF fun hd ↦ hfw (dirty_fw H hd)).trans
        (M.keep p hpF hfw)
      err := ⟨σ2, h1, s, tb1, c.rs, eb, hstep, hrows, hst.1, hst.2, hnot⟩
      regs := trivial }
  · exact .done _ (.inr hs)

end

#guard_axioms zero_spec

end ProverX64V3Clmul.Execute.SegWalk.Arith.Back
