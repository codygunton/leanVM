module

public import ProverX64V3Clmul.Execute.SegWalk.CellsKit.Err
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Rows

/-!
# `walk::<Segment>`'s cell-address checks (x86-64): a handler's error exit

A piece at the handler's entry (`z = c.toHCtx`, `OpPre c`) ends at its error exit with
`OpErrOut` (`op_err_out`): the handler's end so far (`op_end`, the dirty ranges the handler's
writes `fwl`), the machine and the rows unchanged and held under the runtime after the call, the
error's blocks handed out (`opErrOut_of`), the rows in place from the cut's frame (`rows_at`), the
registers the exit copies from (`errExitRegs_of`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.CellsKit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (not_isNone_of_isSome)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH ErrBody frame_sub out_frame not_out
  outOfMemoryTag)

public section

variable [Host] {k : Nat} {c : OpCtx}

/-- **The rows at an exit cut over `rs`**: the rows' area and blocks are no byte the piece or a
callee changed (in no dirty range, `dirtyOk`'s below the rows' area; not the callees' outer
memory; mapped), and the blocks stay live. -/
theorem rows_at (H : OpPre c) {dl : List (Nat × Nat × Nat)} {fwl : List (Nat × Nat)}
    (hdl : dirtyOk dl fwl = true) {B : Cut2} (hrs : B.rs = rs) (hd : B.dirty = dl)
    {P : (Nat → BitVec 64) → MachineData → Prop} {x : Nat} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 8 (Out c.toHCtx) NoH B P g st) (hg : Gh c.toHCtx x g)
    {σ' : RtState} (hlive : ∀ b ∈ rowBlocks c.rs, b ∈ σ'.live) :
    RowsAt σ' st.data.dmem c.R c.s.seg c.rs := by
  have hreg : (B.envAt k g st.data).regions = [(c.R - 8#64, frameBytes + 8)] := by
    rw [regions_rs (k := k) hrs, hg.base]
  have e8 := base_toNat H.toHFrame
  -- A dirty byte is below `R + 1152`, the rows' area.
  have hdirty : ∀ p, InLim (B.envAt k g st.data) dl p → p.toNat < c.R.toNat - 8 + 1160 := by
    rintro p ⟨q, hq, b, sz, hb, h1, h2⟩
    obtain ⟨hq0, hq1, -⟩ := dirty_mem hdl hq
    rw [hreg, hq0] at hb
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    omega
  refine H.rows.agree (fun p hp ↦ hA.frame p fun h ↦ ?_) hlive
  rcases hp with hp | ⟨b, hb, hin⟩
  · -- the rows' area: in the frame, above the dirty ranges
    have hp := rowsArea_wide hp
    have hsub := frame_sub H.toHFrame (j := 1160) (n := 304) (by decide) (by decide) (by decide)
    have hpF := hsub.2.2 p hp
    have hp' : c.R.toNat - 8 + 1160 ≤ p.toNat := by
      have := (ProverX64V3Clmul.Runtime.inRange_iff hsub.1).1 hp
      rw [hsub.2.1] at this
      exact this.1
    have hi : (p - (c.R - 8#64)).toNat < frameBytes + 8 := hpF
    have hpe : c.R - 8#64 + BitVec.ofNat 64 (p - (c.R - 8#64)).toNat = p := base_off _ _
    rcases h with h | h | h | h
    · rw [hd] at h
      have := hdirty p h
      omega
    · exact h
    · exact out_frame H.toHFrame _ hi (by rw [hpe]; exact h)
    · have hm := H.frame.mapped _ hi
      rw [show (frameReg c.R).1 = c.R - 8#64 from rfl, hpe] at hm
      exact not_isNone_of_isSome hm h
  · -- a row block: apart from the frame, the callees' memory, mapped
    obtain ⟨hσ, hmap, hnw⟩ := H.rows.live b hb
    have hpe : b.1 + BitVec.ofNat 64 (p - b.1).toNat = p := base_off _ _
    have hi : (p - b.1).toNat < b.2 := hin
    rcases h with h | h | h | h
    · rw [hd] at h
      obtain ⟨q, hq, b', sz, hb', h1, h2⟩ := h
      obtain ⟨hq0, hq1, -⟩ := dirty_mem hdl hq
      rw [hreg, hq0] at hb'
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      have hpF : InRange (frameReg c.R).1 (frameReg c.R).2 p := by
        have hnw' : NoWrap (c.R - 8#64) frameRegBytes := H.frame.noWrap
        show InRange (c.R - 8#64) frameRegBytes p
        rw [ProverX64V3Clmul.Runtime.inRange_iff hnw']
        simp only [frameRegBytes, frameBytes] at *
        omega
      exact ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' hnw H.frame.noWrap
        (H.rows.frame b hb) hin hpF
    · exact h
    · refine not_out H.toHFrame hnw (fun i hi ho ↦ not_own_of_live H.on.rt.2.2.1 hσ
          (inRange_off0 hi) ho)
        (by have := H.rowsStack b hb; unfold Apart at *; omega)
        (fun r hr ↦ H.rowsSeg b hb r (by
          rcases List.mem_append.1 hr with h | h <;> simp [segRegions, h]))
        (fun r hr ↦ by rw [List.mem_singleton.1 hr]; exact H.rowsTable b hb) _ hi
        (by rw [hpe]; exact h)
    · have := hmap _ hi
      rw [hpe] at this
      exact not_isNone_of_isSome this h

/-- **The error exit `e`** from the handler's end, the body, the rows and the exit's registers. -/
theorem opErrOut_of (H : OpPre c) {fw : BitVec 64 → Prop} {tag e : Nat} {m : MachineData}
    (hE : OpEnd c fw m) (hb : ErrBody c.toHCtx tag m)
    (hrows : ∀ σ' : RtState, (∀ b ∈ rowBlocks c.rs, b ∈ σ'.live) →
      RowsAt σ' m.dmem c.R c.s.seg c.rs) (hR : ErrExitRegs c e m) :
    OpErrOut c fw tag e m := by
  obtain ⟨σ', eb, hfr, hH, hls, hfresh, hhk, hres⟩ := hb
  have hrl : ∀ b ∈ rowBlocks c.rs, b ∈ c.σ.live := fun b hb ↦ (H.rows.live b hb).1
  have hpos := ErrAt.pos hres.1
  have hnot : ∀ b ∈ eb, b ∉ c.h.blocks ++ rowBlocks c.rs ++ tableNew c.tb c.tb :=
    fresh_not_mem H.on.rt.2.2.1 (fun z hz ↦ by
      rw [tableNew_self, List.append_nil] at hz
      rcases List.mem_append.1 hz with hz | hz
      · exact (H.on.held.live z hz).1
      · exact hrl z hz) hpos fun b hb p hp ↦ (hfresh b hb).fresh hp
  have hlive' : ∀ b ∈ rowBlocks c.rs, b ∈ σ'.live := fun b hb ↦ by
    rw [hls b]
    by_cases hh : b ∈ c.h.blocks
    · exact .inr (List.mem_append_left _ (List.mem_append_left _ hh))
    · exact .inl ⟨hrl b hb, hh⟩
  refine { hE with
    err := ⟨σ', c.h, c.s, c.tb, c.rs, eb, ⟨hfr.mono (fun p hp ↦ ?_)
      (fun p hp ↦ .inl hp), hH, rfl, fun _ ↦ rfl, fun b ↦ ?_, fun b hb ↦ ?_, fun b hb ↦ ?_,
      fun _ he ↦ he, fun b hb z hz ↦ ?_, hhk⟩, hrows σ' hlive', hres.1, hres.2, hnot,
      rfl⟩
    regs := hR }
  · rcases hp with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
  · -- the live blocks: the rows' kept
    rw [hls b, tableNew_self]
    simp only [List.append_nil, List.mem_append, not_or]
    constructor
    · rintro (⟨hσ, hh⟩ | hh | he)
      · by_cases hr : b ∈ rowBlocks c.rs
        · exact .inr (.inr (.inl hr))
        · exact .inl ⟨hσ, hh, hr⟩
      · exact .inr (.inl hh)
      · exact .inr (.inr (.inr he))
    · rintro (⟨hσ, hn, -⟩ | hh | hr | he)
      · exact .inl ⟨hσ, hn⟩
      · exact .inr (.inl hh)
      · by_cases hh : b ∈ c.h.blocks
        · exact .inr (.inl hh)
        · exact .inl ⟨hrl b hr, hh⟩
      · exact .inr (.inr he)
  · -- the new blocks: the error's, handed out
    rw [List.mem_append] at hb
    rcases hb with hb | hb
    · exact .inl (List.mem_append_left _ hb)
    · rcases List.mem_append.1 hb with hb | hb
      · exact .inl (List.mem_append_right _ hb)
      · obtain ⟨hm, hnw, hall⟩ := hfresh b hb
        exact .inr ⟨hm, hnw, fun i hi ↦ ⟨((hall i hi).1).imp_right (·.imp_right False.elim),
          (hall i hi).2⟩⟩
  · rw [tableNew_self] at hb
    cases hb
  · -- the rows' blocks and the error's apart from the machine's
    rw [tableNew_self, List.append_nil] at hz
    rcases List.mem_append.1 hb with hb | hb
    · exact H.rowsSeg b hb z (mem_segRegions hz)
    · exact H.on.held.apart_fresh (tb := c.tb) H.on.rt.2.2.1 (o := []) (fun _ h ↦ by cases h)
        (List.mem_append_left _ hz) (fun _ h ↦ by cases h) (hfresh b hb).2.1 (hpos b hb)
        fun p hp ↦ ((hfresh b hb).fresh hp).elim .inl (.inr ∘ .inl)

/-- **At the error exit `e`** (`err_exit`'s), the handler ends with `OpErrOut` for its writes
`fwl`: `OutOfMemory`, the error stored. -/
theorem op_err_out (H : OpPre c) {dl : List (Nat × Nat × Nat)} {fwl : List (Nat × Nat)}
    (hdl : dirtyOk dl fwl = true) {e : Nat} {src : ErrSrc} (hsrc : exitSrc e = some src)
    {x : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hB : At2 k c.m0 8 (Out c.toHCtx) NoH (exitErr dl e)
      (fun g d ↦ Gh c.toHCtx x g ∧ d.df = false) g st)
    (hbody : ErrBody c.toHCtx outOfMemoryTag st.data) (hR : src.Holds c.R st.data) :
    OpErrOut c (frameW c fwl) (faultTag .outOfMemory) e st.data :=
  opErrOut_of H (op_end H.toHFrame hdl rfl rfl rfl rfl hB hB.p.1 hB.p.2) hbody
    (fun _ hl ↦ rows_at H hdl rfl rfl hB hB.p.1 hl) (errExitRegs_of hsrc hR)

end

end ProverX64V3Clmul.Execute.SegWalk.CellsKit
