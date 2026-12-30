module

public import ProverX64V3Clmul.Execute.SegWalk.Deref.Mid
public import ProverX64V3Clmul.Execute.SegWalk.Arith.MidOf
public import ProverX64V3Clmul.Execute.SegWalk.ErrStep
public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Frame

/-!
# `walk::<Segment>`'s `Deref` handler (x86-64): `Mid` across a piece's step

- `fwL`, `fw_eq`: `fw`'s frame ranges;
- `Mid.nums`: the frame's place as numbers;
- `not_fw`, `kept_word`: a frame byte, a frame word, off `fw`'s ranges (by numbers);
- `Mid.of_step`: `Mid` after a piece's step (`Set.Mid.of_step`'s, for `Deref`'s `fw` and the
  machine's counts), the words `Mid` keeps outside `fw` carried by `hkeep`;
- `Mid.of_frame`: `Mid` after writes to the frame alone (off the rows' area), the machine kept.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Deref

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.Arith (RowsOff rows_of_step)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- `fw`'s frame ranges (offset from `R`, length). -/
def fwL : List (Nat × Nat) :=
  [(24, 16), (48, 8), (64, 8), (96, 8), (112, 8), (144, 1), (160, 8), (192, errBytes),
    (528, 32), (rowsOff 3, 32)]

theorem fw_eq (c : OpCtx) : fw c = frameW c fwL := rfl

/-- `fw`'s frame ranges but the read's count's (`160`): what the pieces after the read write. -/
def fwLR : List (Nat × Nat) :=
  [(24, 16), (48, 8), (64, 8), (96, 8), (112, 8), (144, 1), (192, errBytes), (528, 32),
    (rowsOff 3, 32)]

/-- What the pieces after the read write in the frame: `fw` but `160(%rsp)`. -/
def fwR (c : OpCtx) : BitVec 64 → Prop := frameW c fwLR

end

public section

variable {c : OpCtx}

theorem fwR_fw {p : BitVec 64} (h : fwR c p) : fw c p := by
  rcases h with h | ⟨q, hq, h⟩
  · exact .inl h
  · exact .inr ⟨q, (by decide : ∀ q ∈ fwLR, q ∈ fwL) q hq, h⟩

/-- **A frame byte off the ranges `l`** (and off the return slot below `R`) is not `frameW c l`'s. -/
theorem not_fw {l : List (Nat × Nat)} (hl : ∀ q ∈ l, 0 < q.2 ∧ q.1 + q.2 ≤ 2800)
    (h8 : 8 ≤ c.R.toNat) (htop : c.R.toNat + 2800 ≤ 2 ^ 64) {o : Nat} (ho : o < 2800)
    (hsep : ∀ q ∈ l, o < q.1 ∨ q.1 + q.2 ≤ o) : ¬ frameW c l (c.R + BitVec.ofNat 64 o) := by
  have eo : ∀ j, j < 2800 → (c.R + BitVec.ofNat 64 j).toNat = c.R.toNat + j := fun j hj ↦ by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show c.R.toNat + j < 2 ^ 64 by omega)]
  rintro (hw | ⟨q, hq, hw⟩)
  · have e8 : (c.R - 8#64).toNat = c.R.toNat - 8 :=
      ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) h8
    have hnw : NoWrap (c.R - 8#64) 8 := by unfold NoWrap; rw [e8]; omega
    rw [ProverX64V3Clmul.Runtime.inRange_iff hnw, e8, eo o ho] at hw
    omega
  · have hs := hsep q hq
    have hq2 := hl q hq
    have hnw : NoWrap (c.R + BitVec.ofNat 64 q.1) q.2 := by
      unfold NoWrap; rw [eo q.1 (by omega)]; omega
    rw [ProverX64V3Clmul.Runtime.inRange_iff hnw, eo q.1 (by omega), eo o ho] at hw
    omega

/-- A frame byte `R + j` is in the frame's region. -/
theorem frame_byte {j : Nat} (hj : j < 2800) :
    InRange (frameReg c.R).1 (frameReg c.R).2 (c.R + BitVec.ofNat 64 j) := by
  have e : c.R + BitVec.ofNat 64 j - (c.R - 8#64) = BitVec.ofNat 64 (j + 8) := by
    rw [BitVec.ofNat_add]
    ring
  show ((c.R + BitVec.ofNat 64 j) - (c.R - 8#64)).toNat < frameRegBytes
  rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  unfold frameRegBytes
  omega

/-- **A frame word off the ranges `l`, kept** by memory that agrees on the frame off them. -/
theorem kept_word {l : List (Nat × Nat)} (hl : ∀ q ∈ l, 0 < q.2 ∧ q.1 + q.2 ≤ 2800) (h8 : 8 ≤ c.R.toNat) (htop : c.R.toNat + 2800 ≤ 2 ^ 64) {d d' : DataMem}
    (hkeep : ∀ p, InRange (frameReg c.R).1 (frameReg c.R).2 p → ¬ frameW c l p →
      d'.get? p = d.get? p)
    {o n v : Nat} (hon : o + n ≤ 2800) (hsep : ∀ q ∈ l, o + n ≤ q.1 ∨ q.1 + q.2 ≤ o)
    (hw : WordAt d (c.R + BitVec.ofNat 64 o) n v) : WordAt d' (c.R + BitVec.ofNat 64 o) n v :=
  hw.of_agree fun i hi ↦ by
    have e : c.R + BitVec.ofNat 64 o + BitVec.ofNat 64 i = c.R + BitVec.ofNat 64 (o + i) := by
      rw [BitVec.ofNat_add, BitVec.add_assoc]
    rw [e]
    exact hkeep _ (frame_byte (by omega)) (not_fw hl h8 htop (by omega) fun q hq ↦ by
      have := hsep q hq; omega)

variable [Host] {s s' : SegMem GPow} {m m' : MachineData}

/-- **What the piece takes of the run**, from the handler's entry; `hroom`: the segment's lists have room. -/
theorem Mid.hin {E : RunCfg} (M : Mid c s m) (H : OpPre c) (hI : HIn E c.toHCtx) {σ1 : RtState} {h1 : SegHdrs} {tb1 : Option GPowHdr}
    (hs : SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.W σ1 h1 s tb1 c.m0 m)
    (hroom : Room E s 1 1) : HIn E (RowKit.pctx c σ1 h1 s tb1 m) :=
  hI.of_segStep H.toPieceCore hs M.ranges hroom

/-- **The frame's place at a `Mid`**, as numbers. -/
theorem Mid.nums (M : Mid c s m) : 8 ≤ c.R.toNat ∧ c.R.toNat + 2800 ≤ 2 ^ 64 := by
  obtain ⟨σ', h', tb', -, -, hOn, hFr, -⟩ := M.step
  have hT := hOn.rt.1.1
  rw [M.rsp] at hT
  have e8 : (c.R - 8#64).toNat = c.R.toNat - 8 :=
    ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)
  have hnw : NoWrap (frameReg c.R).1 (frameReg c.R).2 := hFr.noWrap
  unfold NoWrap frameReg frameRegBytes at hnw
  dsimp only at hnw
  rw [e8] at hnw
  exact ⟨by omega, by omega⟩

variable {σ1 σ2 : RtState} {h1 h2 : SegHdrs} {tb1 tb2 : Option GPowHdr} {W : BitVec 64 → Prop}

/-- **`Mid` across a piece's step** (`Set.Mid.of_step`'s, for `Deref`'s `fw`): from `Mid` at `m`
with its step's witnesses, a step to `m'` whose writes `W` are the callees' stack or frame bytes
off the rows' area, the own ranges and the rows kept, `nbump = 1` and `CountsFit 2` after, RSP,
the direction flag and R15 kept, the frame kept off `fw` and at `160(%rsp)` (`fwR`): `Mid` at
`m'`. -/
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
    (hown : s'.seg.own = s.seg.own) (hr : SegMem.SameRanges s s') (hcs : CacheSound s') (hrows : s'.seg.rows = s.seg.rows)
    (hnb : s'.seg.nbump = 1) (hfit : CountsFit 2 s')
    (hrsp : rspOf m' = c.R) (hdf : m'.df = false) (hr15 : reg m' .r15 = reg m .r15)
    (hkeep : ∀ p, InRange (frameReg c.R).1 (frameReg c.R).2 p → ¬ fwR c p →
      m'.dmem.get? p = m.dmem.get? p) :
    Mid c s' m' := by
  obtain ⟨hR0, hla0, hbl0⟩ := M.entry
  obtain ⟨h8, htop⟩ := M.nums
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
  have kw := fun {o n v : Nat} (hon : o + n ≤ 2800) (hsep : ∀ q ∈ fwLR, o + n ≤ q.1 ∨ q.1 + q.2 ≤ o)
    (hw : WordAt m.dmem (c.R + BitVec.ofNat 64 o) n v) ↦ kept_word (l := fwLR) (by decide) h8 htop hkeep hon hsep hw
  have hseg : WordAt m'.dmem c.R 8 c.sa.toNat := by
    have e : c.R = c.R + BitVec.ofNat 64 0 := (BitVec.add_zero _).symm
    have h := M.segW
    rw [e] at h ⊢
    exact kw (by decide) (by decide) h
  exact {
    rsp := hrsp
    df := hdf
    keep := fun p hp hfw ↦ (hkeep p hp fun h ↦ hfw (fwR_fw h)).trans (M.keep p hp hfw)
    r15 := hr15.trans M.r15
    step := ⟨σ2, h2, tb2, hst, hra', hOn', hF', hlk', hro'⟩
    entry := M.entry
    own := hown.trans M.own
    ranges := M.ranges.trans hr
    cache := hcs
    ownPaged := M.ownPaged
    nbump := hnb
    fit := hfit
    rows := by rw [hrows]; exact M.rows
    align := M.align
    segW := hseg
    pendW := kw (o := 176) (by decide) (by decide) M.pendW
    fixW := kw (o := 488) (by decide) (by decide) M.fixW
    progW := kw (o := 88) (by decide) (by decide) M.progW
    cacheW := kw (o := 496) (by decide) (by decide) M.cacheW
    fpW := kw (o := 124) (by decide) (by decide) M.fpW
    cntW := kw (o := 160) (by decide) (by decide) M.cntW }

/-- **`Mid` after writes to the frame alone**: memory changed since `m` only in frame bytes off
the rows' area, RSP, the direction flag and R15 kept, the frame kept off `fwR`: `Mid` at `m'`, the
machine still `s`. -/
theorem Mid.of_frame (M : Mid c s m) (hk : Kept m.dmem m'.dmem)
    (hsF : SameOutside m.dmem m'.dmem
      fun p ↦ InRange (frameReg c.R).1 (frameReg c.R).2 p ∧ ¬ rowsArea c.R p)
    (hrsp : rspOf m' = c.R) (hdf : m'.df = false) (hr15 : reg m' .r15 = reg m .r15)
    (hkeep : ∀ p, InRange (frameReg c.R).1 (frameReg c.R).2 p → ¬ fwR c p →
      m'.dmem.get? p = m.dmem.get? p) :
    Mid c s m' := by
  obtain ⟨σ1, h1, tb1, hs0, hra, hOn, hFr, hlk, hro⟩ := M.step
  have HZ : HFrame (RowKit.pctx c σ1 h1 s tb1 m) :=
    ⟨M.rsp, hOn, M.align, hFr, hlk, ownPaged_of_own M.ownPaged M.own⟩
  have hs : SegStep c.rt (c.S + 8) σ1 c.sa h1 s c.pg c.pgt c.ga c.n c.gh tb1
      (fun p ↦ InRange (frameReg c.R).1 (frameReg c.R).2 p ∧ ¬ rowsArea c.R p)
      σ1 h1 s tb1 m m' :=
    SegStep.of_writes hOn.rt.2.1 hOn.rt.2.2.1 hOn.rt.2.2.2.2.1 hOn.held.live hk hsF
      (fun p hp ↦ .inr hp) (fun p hp ↦ hFr.notOwned p ⟨_, List.mem_singleton_self _, hp.1⟩)
      (fun l hl i hi hp ↦ hFr.got l hl i hi hp.1)
      (hOn.held.agree hk fun p hp ↦ hsF p fun h ↦ foot_not_frame hOn.held hFr hp h.1) rfl
      fun p hp ↦ mapped_byte hFr.mapped hp.1
  exact M.of_step hs0 hra hOn hFr hlk hro hs (fun p hp ↦ .inr hp)
    (fun p hp ↦ W_ro HZ (.inr hp.1)) rfl (.refl s) M.cache rfl M.nbump M.fit hrsp hdf hr15 hkeep

end

end ProverX64V3Clmul.Execute.SegWalk.Deref
