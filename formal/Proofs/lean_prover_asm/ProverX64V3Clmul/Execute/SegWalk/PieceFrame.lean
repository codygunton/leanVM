module

public import ProverX64V3Clmul.Execute.SegWalk.ObsKit.Ends
import Mathlib.Tactic.IntervalCases

/-!
# A piece over a handler's context after steps from its entry (x86-64)

A handler whose path runs as a piece over its own context `c` (`At2` from the handler's entry
`c.m0`) after a step to a later machine: the frame condition and the kept words, for the handler's
frame writes `fwRs` (`PutEach.frameW`).

- `step_changed`, `same_at`: a byte a step from the handler's entry changed is outer memory, was
  not data memory, or lies in the segment or the frame; a byte outside them is kept;
- `fw_inLim`, `frame_at`: `At2`'s frame after a step, the handler's writes among a cut's dirty
  ranges;
- `kept_fw`: a frame word outside the handler's writes is kept;
- `cW_wp`: the handler's writes are a piece's over the whole frame.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.PieceFrame

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out)
open ProverX64V3Clmul.Execute.SegWalk.PutKit (PCtx WP)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

public section

variable [Host] {c : HCtx}

/-- **A byte a step from the handler's entry changed** is outer memory, was not data memory, or
lies in the segment or the frame. -/
theorem step_changed (H : HFrame c) {σ' : RtState} {h' : SegHdrs} {s' : SegMem GPow}
    {tb' : Option GPowHdr} {m : MachineData}
    (hs : SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.W σ' h' s' tb'
      c.m0 m) {p : BitVec 64} (hne : m.dmem.get? p ≠ c.m0.dmem.get? p) :
    Out c p ∨ Unm c.m0 p ∨ InRange c.sa 272 p ∨ InRange (frameReg c.R).1 (frameReg c.R).2 p := by
  by_contra hn
  simp only [not_or] at hn
  obtain ⟨hO, hU, hS, hF⟩ := hn
  apply hne
  refine hs.frame.2.2.2.1 p fun h ↦ ?_
  rcases h with h | (h | h | h) | h | h
  · exact hO (.inl h)
  · rcases h with h | h | h
    · exact hS h
    · exact hO (.inr (.inr (.inl h)))
    · exact hO (.inr (.inr (.inr (.inl h))))
  · rcases h with h | ⟨x, hx, hpx⟩
    · exact hO (.inr (.inr (.inr (.inr (.inl h)))))
    · cases htb : c.tb with
      | some y =>
        have e : tb' = c.tb := hs.table (by rw [htb]; rfl)
        exact hO (.inr (.inr (.inr (.inr (.inr ⟨x, e.symm.trans hx, hpx⟩)))))
      | none =>
        obtain ⟨b, hb, hpb⟩ := hpx
        have hbn : b ∈ tableNew c.tb tb' := by rw [htb, hx]; exact hb
        rcases (SegWalk.handed_byte (hs.tableHanded b hbn) hpb).1 with h | h | h
        · exact hO (.inl h)
        · exact hU h
        · exact hO (.inr (.inr (.inl h)))
  · rcases h with h | h
    · have hT1 := H.on.rt.1.1
      have hT2 := H.on.rt.1.2.1
      rw [H.rsp] at hT1 hT2
      obtain ⟨w1, w2, -⟩ := FrameAddress.window_iff (p := p) hT1 hT2
      unfold scratchRet at h
      rw [H.rsp, w1] at h
      by_cases hlt : p.toNat < c.R.toNat - 8
      · exact hO (.inr (.inl (w2.2 ⟨by omega, hlt⟩)))
      · exact hF (FrameAddress.frame_of H (by omega) (by simp only [frameRegBytes]; omega)
          (by omega))
    · exact hF h
  · exact hO (.inr (.inr (.inl h)))
  · exact hU h

/-- **A byte outside the outer memory, the segment and the frame**, data memory at the entry, is
kept by a step from the handler's entry. -/
theorem same_at (H : HFrame c) {σ' : RtState} {h' : SegHdrs} {s' : SegMem GPow}
    {tb' : Option GPowHdr} {m : MachineData}
    (hs : SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.W σ' h' s' tb'
      c.m0 m) {p : BitVec 64} (hO : ¬ Out c p) (hm : (c.m0.dmem.get? p).isSome)
    (hS : ¬ InRange c.sa 272 p) (hF : ¬ InRange (frameReg c.R).1 (frameReg c.R).2 p) :
    m.dmem.get? p = c.m0.dmem.get? p := by
  by_contra hne
  rcases step_changed H hs hne with h | h | h | h
  · exact hO h
  · exact ProverX64V3Clmul.KeccakGkr.not_isNone_of_isSome hm h
  · exact hS h
  · exact hF h

/-- **The handler's frame writes as a cut's dirty ranges**: region 0 the frame from `R - 8`,
region 1 the segment; the return slot and each range of `fwRs` (within the first 2800 bytes from
`R`) among `D`'s. -/
theorem fw_inLim {fwRs : List (Nat × Nat)} (H : HFrame c) {env : Env} (h0 : env.regions[0]? = some (c.R - 8#64, 2808))
    {D : List (Nat × Nat × Nat)} (hD0 : (0, 0, 8) ∈ D)
    (hD : ∀ r ∈ fwRs, (0, r.1 + 8, r.1 + 8 + r.2) ∈ D ∧ 0 < r.2 ∧ r.1 + r.2 ≤ 2800)
    {p : BitVec 64} (h : PutEach.frameW c fwRs p) : InLim env D p := by
  have hnwF : NoWrap (c.R - 8#64) 2808 := H.frame.noWrap
  have hT := H.on.rt.1.1
  rw [H.rsp] at hT
  have e8 : (c.R - 8#64).toNat = c.R.toNat - 8 :=
    ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)
  unfold NoWrap at hnwF
  rw [e8] at hnwF
  rcases h with h | ⟨r, hr, h⟩
  · refine ⟨(0, 0, 8), hD0, _, _, h0, ?_⟩
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e8]; omega)] at h
    dsimp only
    omega
  · obtain ⟨hmem, hpos, hle⟩ := hD r hr
    refine ⟨_, hmem, _, _, h0, ?_⟩
    have e := ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (a := c.R) (i := r.1) (by omega)
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e]; omega), e] at h
    dsimp only
    rw [e8]
    omega

/-- **`At2`'s frame after a step from the handler's entry**: a cut over the frame and the segment
whose dirty ranges `D` hold the segment and the handler's frame writes, the frame outside them
the entry's. -/
theorem frame_at {fwRs : List (Nat × Nat)} (H : HFrame c) {σ' : RtState} {h' : SegHdrs} {s' : SegMem GPow}
    {tb' : Option GPowHdr} {m : MachineData}
    (hs : SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.W σ' h' s' tb'
      c.m0 m)
    (hk : ∀ p, InRange (frameReg c.R).1 (frameReg c.R).2 p → ¬ PutEach.frameW c fwRs p →
      m.dmem.get? p = c.m0.dmem.get? p)
    {env : Env} (h0 : env.regions[0]? = some (c.R - 8#64, 2808))
    (h1 : env.regions[1]? = some (c.sa, 272)) {D : List (Nat × Nat × Nat)} (hD0 : (0, 0, 8) ∈ D)
    (hD1 : (1, 0, 272) ∈ D)
    (hD : ∀ r ∈ fwRs, (0, r.1 + 8, r.1 + 8 + r.2) ∈ D ∧ 0 < r.2 ∧ r.1 + r.2 ≤ 2800)
    {Y : BitVec 64 → Prop} :
    SameOutside c.m0.dmem m.dmem (fun a ↦ InLim env D a ∨ Y a ∨ Out c a ∨ Unm c.m0 a) := by
  intro p hp
  by_contra hne
  rcases step_changed H hs hne with h | h | h | h
  · exact hp (.inr (.inr (.inl h)))
  · exact hp (.inr (.inr (.inr h)))
  · have hnwS : NoWrap c.sa 272 := H.on.held.disj.1 _ List.mem_cons_self
    refine hp (.inl ⟨(1, 0, 272), hD1, _, _, h1, ?_⟩)
    rw [ProverX64V3Clmul.Runtime.inRange_iff hnwS] at h
    dsimp only
    omega
  · by_cases hfw : PutEach.frameW c fwRs p
    · exact hp (.inl (fw_inLim H h0 hD0 hD hfw))
    · exact hne (hk p h hfw)

/-- **The handler's writes are the piece's**: the callees' stack, the return slot, the frame. -/
theorem cW_wp (H : HFrame c) {t : Nat} {v : LeanVM.Parameters.E} {ex : List (Nat × BitVec 64)}
    {p : BitVec 64} (h : c.W p) : WP ⟨c, t, v, ex⟩ [(0, 2800)] p := by
  rcases h with h | h
  · exact .inl h
  · have hnwF : NoWrap (c.R - 8#64) 2808 := H.frame.noWrap
    have hT := H.on.rt.1.1
    rw [H.rsp] at hT
    have e8 : (c.R - 8#64).toNat = c.R.toNat - 8 :=
      ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)
    unfold NoWrap at hnwF
    rw [e8] at hnwF
    have hp := (ProverX64V3Clmul.Runtime.inRange_iff (a := c.R - 8#64) (n := 2808)
      (by rw [e8]; omega)).1 h
    rw [e8] at hp
    by_cases hlt : p.toNat < c.R.toNat
    · refine .inr (.inl ?_)
      show InRange (c.R - 8#64) 8 p
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e8]; omega), e8]
      omega
    · refine .inr (.inr ⟨(0, 2800), List.mem_singleton_self _, ?_⟩)
      have e : (c.R + BitVec.ofNat 64 0).toNat = c.R.toNat + 0 := by
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; rfl
      show InRange (c.R + BitVec.ofNat 64 0) 2800 p
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e]; omega), e]
      omega

end

public section

variable [Host] {c : HCtx}

/-- **A frame word outside the handler's writes** is kept where the frame is kept outside them. -/
theorem kept_fw {fwRs : List (Nat × Nat)} (H : HFrame c) {m : MachineData}
    (hk : ∀ p, InRange (frameReg c.R).1 (frameReg c.R).2 p → ¬ PutEach.frameW c fwRs p →
      m.dmem.get? p = c.m0.dmem.get? p)
    (hfw : ∀ r ∈ fwRs, 0 < r.2 ∧ r.1 + r.2 ≤ 2800)
    {o n v : Nat} (hon : o + n ≤ 2800) (hav : ∀ r ∈ fwRs, o + n ≤ r.1 ∨ r.1 + r.2 ≤ o)
    (hv : WordAt c.m0.dmem (c.R + BitVec.ofNat 64 o) n v) :
    WordAt m.dmem (c.R + BitVec.ofNat 64 o) n v := by
  have hnwF : NoWrap (c.R - 8#64) 2808 := H.frame.noWrap
  have hT := H.on.rt.1.1
  rw [H.rsp] at hT
  have e8 : (c.R - 8#64).toNat = c.R.toNat - 8 :=
    ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)
  unfold NoWrap at hnwF
  rw [e8] at hnwF
  have eA : ∀ a, a < 2800 → (c.R + BitVec.ofNat 64 a).toNat = c.R.toNat + a := fun a ha ↦
    ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega)
  refine WordAt.of_agree hv fun i hi ↦ hk _ ?_ ?_
  · have e : (c.R + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat = c.R.toNat + (o + i) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, eA _ (by omega)]
    show InRange (c.R - 8#64) 2808 _
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e8]; omega), e8, e]
    omega
  · have e : (c.R + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat = c.R.toNat + (o + i) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, eA _ (by omega)]
    rintro (h | ⟨r, hr, h⟩)
    · rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e8]; omega), e8, e] at h
      omega
    · have hr' := hav r hr
      have hle : 0 < r.2 ∧ r.1 + r.2 ≤ 2800 := hfw r hr
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [eA _ (by omega)]; omega),
        eA _ (by omega), e] at h
      omega

end

end ProverX64V3Clmul.Execute.SegWalk.PieceFrame
