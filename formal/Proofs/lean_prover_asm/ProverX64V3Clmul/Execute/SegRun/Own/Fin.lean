module

public import ProverX64V3Clmul.Execute.SegRun.Own.Result
public import ProverX64V3Clmul.KeccakGkr.Frame
import Elf.X64.Sym.Cfg.RtPost

/-!
# `Prediction::own` (x86-64): the result and the frees

- `frame_of`: from the entry to a cut or leaf whose writes are in the frame and the result, the
  runtime's `Frame` (`KeccakGkr.Frame`), the result its only gift;
- `own_post`: such a `Frame` with the result's words in place is `OwnPost`;
- `RtNow.free`: the runtime after `free` of one of the function's blocks;
- `fin_step`: at the result, the return with no cursors, else `free(B)` to `tail`;
- `tail_step`: the tail call of `free(A)` returns to the caller with `OwnPost`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Own

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Execute.PredictionOwn (code)
open ProverX64V3Clmul.KeccakGkr (Frame Frame.trans Frame.mono Frame.get_eq RtPre.of_frame
  RtPost.of_frame free_call scratch_iff)
open ProverX64V3Clmul.Runtime (retOf_congr)

public section

variable {A : Type} {c : Call A}

theorem tail_rs : tail.rs = baseRs ++ [] := rfl
theorem tail_labels : tail.labels = baseLabels := rfl
theorem fin_labels : fin.labels = baseLabels := rfl

/-! ## Frames -/

/-- A `Frame` whose gifts are other gifts, the runtime's or not data memory. -/
theorem frame_shrink [Kraken.Labels] {rt : Runtime} {σ σ' : RtState} {W G G' : BitVec 64 → Prop}
    {m m' : MachineData} (h : Frame rt σ σ' W G m m')
    (hG : ∀ p, G p → G' p ∨ σ.own p ∨ (m.dmem.get? p).isNone) : Frame rt σ σ' W G' m m' := by
  obtain ⟨hk, hinv, hla, hs, ho, hgs⟩ := h
  refine ⟨hk, hinv, hla, fun p hp => hs p fun h => hp ?_, fun p hp => ?_, hgs⟩
  · rcases h with h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · rcases hG p h with h | h | h
      · exact .inr (.inr (.inl h))
      · exact .inl h
      · exact .inr (.inr (.inr h))
    · exact .inr (.inr (.inr h))
  · rcases ho p hp with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · rcases hG p h with h | h | h
      · exact .inr (.inr h)
      · exact .inl h
      · exact .inr (.inl h)

section
variable [Kraken.Labels]

/-- A byte in a range of a function's block is heapish. -/
theorem RtNow.heapish_in {σ' : RtState} {bl : List (BitVec 64 × Nat)} {d : MachineData}
    (hrt : RtNow c σ' bl d) {q : BitVec 64 × Nat} (hq : q ∈ bl) {a : BitVec 64}
    (h : InRange q.1 q.2 a) : Heapish c a := by
  have hnw := (hrt.handed q hq).2.1
  unfold NoWrap at hnw
  rw [inRange_iff hnw] at h
  obtain ⟨i, hi, rfl⟩ := addr_of_range h.1 h.2
  exact hrt.heapish hq i hi

/-- **The runtime after `free`** of the function's block `q`. -/
theorem RtNow.free {σ' σ'' : RtState} {q : BitVec 64 × Nat} {bl : List (BitVec 64 × Nat)}
    {d1 d2 : MachineData} {S : Nat} (hrt : RtNow c σ' (q :: bl) d1) (hk : Kept c.m0.dmem d1.dmem)
    (hpost : RtPost c.rt S σ' σ'' (InRange q.1 q.2) d1 d2) (hlive : σ''.live = σ'.live.erase q)
    (hh : HoleKept d1 d2) : RtNow c σ'' bl d2 := by
  have hl : σ''.live = bl ++ c.σ.live := by
    rw [hlive, hrt.live, List.cons_append, List.erase_cons_head]
  refine ⟨hpost.rtAt, fun p hp => ?_, hl, fun b hb => ?_,
    hrt.hole.trans hh, hrt.threads.trans hpost.threads⟩
  · rcases hpost.2.2.2.2.1 p hp with h | h | h
    · exact hrt.own p h
    · exact .inr (unm_of_kept hk h)
    · exact hrt.heapish_in (List.mem_cons_self ..) h
  · obtain ⟨h1, h2, h3⟩ := hrt.handed b (List.mem_cons_of_mem _ hb)
    have hbl : b ∈ σ''.live := by rw [hl]; exact List.mem_append_left _ hb
    exact ⟨mapped_kept hpost.1.2 h1, h2, fun i hi => ⟨(h3 i hi).1, hpost.2.2.1.1 b hbl i hi,
      (h3 i hi).2.2⟩⟩

end

section
variable [Kraken.Labels] (he : Entry c)
include he

/-- The result is off the function's stack and return address. -/
theorem out_off_stack {i : Nat} (hi : i < 16) :
    ¬scratchRet c.m0 (c.S + ownFrame) (c.out + BitVec.ofNat 64 i) := by
  obtain ⟨h1, h2, h3, h4⟩ := he.rsp_toNat
  have hnw := he.outNoWrap
  have hap := he.outStack
  unfold NoWrap at hnw
  unfold Apart at hap
  rw [h3] at hap
  unfold scratchRet
  show ¬InRange _ _ (reg c.m0 .rdi + BitVec.ofNat 64 i)
  rw [inRange_iff (by rw [h3]; omega), h3, toNat_add_ofNat _ _ (by omega)]
  omega

/-- A gift in the result is off the function's stack. -/
theorem out_gift {p : BitVec 64} (h : InRange c.out 16 p) : ¬scratchRet c.m0 (c.S + ownFrame) p := by
  have hnw := he.outNoWrap
  unfold NoWrap at hnw
  rw [inRange_iff hnw] at h
  obtain ⟨i, hi, rfl⟩ := addr_of_range h.1 h.2
  exact out_off_stack he hi

/-- **The writes to the frame and the result** of a cut's environment `E`: on the function's
stack, or the result. -/
theorem inLim_res {E : Env} (h0 : E.regions[0]? = some (c.base, frameSize + 8))
    (h1 : E.regions[1]? = some (c.out, 16)) {L : List (Nat × Nat × Nat)}
    (hL : ∀ q ∈ L, q = (0, 0, frameSize) ∨ q = (1, 0, 16)) {a : BitVec 64} (h : InLim E L a) :
    scratch c.m0 (c.S + ownFrame) a ∨ InRange c.out 16 a := by
  obtain ⟨r1, r2, r3, r4⟩ := he.rsp_toNat
  obtain ⟨q, hq, b, sz, hb, ha1, ha2⟩ := h
  rcases hL q hq with rfl | rfl
  · rw [h0] at hb
    cases hb
    refine .inl ((scratch_iff (by omega)).mpr ?_)
    simp only [frameSize] at r4 ha1 ha2 ⊢
    have : ownFrame = 128 := rfl
    omega
  · rw [h1] at hb
    cases hb
    have hnw := he.outNoWrap
    unfold NoWrap at hnw
    exact .inr ((inRange_iff hnw).mpr ⟨by simpa using ha1, by simpa using ha2⟩)

/-- **The runtime's `Frame` from the entry**: to a state with the runtime at `σ'`, whose memory
changed only in `R` (the frame and the result), in heapish bytes, in outer memory or where the
entry had no data memory. -/
theorem frame_of {σ' : RtState} {bl : List (BitVec 64 × Nat)} {d : MachineData}
    (hrt : RtNow c σ' bl d) (hk : Kept c.m0.dmem d.dmem) {R : BitVec 64 → Prop}
    (hR : ∀ a, R a → scratch c.m0 (c.S + ownFrame) a ∨ InRange c.out 16 a)
    (hs : SameOutside c.m0.dmem d.dmem (fun a => R a ∨ Heapish c a ∨ Out c a ∨ Unm c.m0 a)) :
    Frame c.rt c.σ σ' (scratch c.m0 (c.S + ownFrame)) (InRange c.out 16) c.m0 d := by
  obtain ⟨r1, r2, r3, r4⟩ := he.rsp_toNat
  refine ⟨hk, hrt.at'.1, hrt.at'.2.1, fun p hp => hs p fun h => hp ?_, fun p hp => ?_, hrt.at'.2.2,
    hrt.threads⟩
  · rcases h with h | h | h | h
    · rcases hR p h with h | h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
    · rcases h with h | h
      · exact .inl h
      · exact .inr (.inr (.inr h))
    · rcases h with h | h
      · exact .inl h
      · refine .inr (.inl ?_)
        unfold scratch
        unfold InRange at h ⊢
        omega
    · exact .inr (.inr (.inr h))
  · rcases hrt.own p hp with h | h
    · exact .inl h
    · exact .inr (.inl h)

/-- **`OwnPost`** from the runtime's `Frame` to `d`, its bytes heapish and its live blocks the
caller's, the callee-saved registers kept, the result's two words `resLoV`, `resHiV` at the
result, the hole left alone. -/
theorem own_post {σ' : RtState} {d : MachineData}
    (hsv : ∀ r, calleeSaved r = true → d.regs.get64 r = c.m0.regs.get64 r)
    (hf : Frame c.rt c.σ σ' (scratch c.m0 (c.S + ownFrame)) (InRange c.out 16) c.m0 d)
    (hown : ∀ p, σ'.own p → Heapish c p) (hlive : σ'.live = c.σ.live) {g : Nat → BitVec 64}
    (h25 : g 25 = BitVec.ofNat 64 (wordOf c.m0.dmem (c.pr + BitVec.ofNat 64 24) 8))
    (h26 : g 26 = BitVec.ofNat 64 (wordOf c.m0.dmem (c.pr + BitVec.ofNat 64 88) 8))
    (hlo : ∀ i < 8, d.dmem.get? (c.out + BitVec.ofNat 64 i) = some (Sym.byteOf (resLoV c g) i))
    (hhi : ∀ i < 8, d.dmem.get? (c.out + 8#64 + BitVec.ofNat 64 i) =
      some (Sym.byteOf (resHiV c g) i))
    (hdf : d.df = false) (hh : HoleKept c.m0 d) : OwnPost c.rt c.S c.σ c.p c.m0 d := by
  have hlow : ProverAsm.Model.Segments.low < 2 ^ 32 := by decide
  have m0 : max (fp32 c.p (reg c.m0 .rdx).toNat) ProverAsm.Model.Segments.low < 2 ^ 32 := by
    have : fp32 c.p (reg c.m0 .rdx).toNat < 2 ^ 32 := Nat.mod_lt _ (by decide)
    omega
  have m2 : max (nf32 c.p (reg c.m0 .rdx).toNat) ProverAsm.Model.Segments.low < 2 ^ 32 := by
    have : nf32 c.p (reg c.m0 .rdx).toNat < 2 ^ 32 := Nat.mod_lt _ (by decide)
    omega
  exact ⟨σ', RtPost.of_frame hsv hf fun _ h => h, fun a ha => hown a ha,
    fun b => by rw [hlive],
    own32_words hlo hhi m0 m2 (resLoV_toNat he h25 h26) (resHiV_toNat he h25 h26), hdf, hh⟩

end

/-! ## The result's terms -/

theorem eval_a2S [Kraken.Labels] (E : Env) : a2S.eval E = minus2 (E.vars Reg64.rdx.idx) := by
  simp only [a2S, Sym.eval, BinOp.apply, low_W64, ext_W64]
  rfl

theorem eval_b2S [Kraken.Labels] (E : Env) : b2S.eval E = minus2 (E.vars Reg64.rcx.idx) := by
  simp only [b2S, Sym.eval, BinOp.apply, low_W64, ext_W64]
  rfl

section
variable [Host] {k : Nat}

/-- **The result's terms** at a cut: `resLoV` and `resHiV` of its ghosts. -/
theorem eval_res [Kraken.Labels] {B : Cut2} {g : Nat → BitVec 64} {d : MachineData}
    (hfx : Fixed c.m0 frameSize g) :
    resLo.eval (B.envAt k g d) = resLoV c g ∧ resHi.eval (B.envAt k g d) = resHiV c g := by
  have hx : (B.envAt k g d).vars Reg64.rdx.idx = reg c.m0 .rdx := hfx.regs .rdx
  have hy : (B.envAt k g d).vars Reg64.rcx.idx = reg c.m0 .rcx := hfx.regs .rcx
  refine ⟨?_, ?_⟩
  · rw [eval_resLo, eval_a2S, eval_b2S, hx, hy]; rfl
  · rw [eval_resHi, eval_a2S, eval_b2S, hx, hy]; rfl

end

end

end ProverX64V3Clmul.Execute.SegRun.Own
