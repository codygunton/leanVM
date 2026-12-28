module

public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.Fin

/-!
# `Mem::spread` (x86-64): the frame's facts kept

The frame's facts (`Saved0`, `VFrame`, `TodoAt`, the result's slot, a word) hold in a memory that
agrees on the frame from offset `8` (`FrameAgree`), and on the stack's block for `TodoAt`:

- `leaf_frameAgree`: a leaf that writes the frame only below `lo`;
- `call_frameAgree`: a callee's run at RSP at the frame's base or above, nothing of the stack given;
- `FrameAgree.word`, `Saved0.agree`, `VFrame.agree`, `StackAt.agree`, `TodoAt.agree`;
- `leaf_off_frame`: a leaf that writes only the frame keeps every byte off it.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.Spread

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (Frame not_inRange_of_apart' scratch_iff)
open ProverX64V3Clmul.Execute.SegWalk (inRange_of_lt base_off)
open ProverAsm.Statement.RawVec (RawVecAt)

@[expose] public section

/-- `d'` agrees with `d` on the frame from offset `lo`. -/
def FrameAgree (c : SCtx) (lo : Nat) (d d' : DataMem) : Prop :=
  ∀ o, lo ≤ o → o < frameBytes → d'.get? (c.F + BitVec.ofNat 64 o) = d.get? (c.F + BitVec.ofNat 64 o)

end

public section

variable {c : SCtx} {lo : Nat} {d d' d'' : DataMem}

theorem FrameAgree.trans (h1 : FrameAgree c lo d d') (h2 : FrameAgree c lo d' d'') :
    FrameAgree c lo d d'' := fun o h h' ↦ (h2 o h h').trans (h1 o h h')

theorem FrameAgree.mono {lo' : Nat} (h : FrameAgree c lo d d') (hl : lo ≤ lo') :
    FrameAgree c lo' d d' := fun o h1 h2 ↦ h o (by omega) h2

theorem FrameAgree.of_eq (h : d' = d) : FrameAgree c lo d d' := fun _ _ _ ↦ by rw [h]

/-- **A word of the frame** at or past `lo`. -/
theorem FrameAgree.word (h : FrameAgree c lo d d') {o n v : Nat} (hlo : lo ≤ o)
    (hon : o + n ≤ frameBytes) (hw : WordAt d (c.F + BitVec.ofNat 64 o) n v) :
    WordAt d' (c.F + BitVec.ofNat 64 o) n v :=
  WordAt.of_agree hw fun i hi ↦ by rw [addr_add]; exact h _ (by omega) (by omega)

theorem Saved0.agree (h : FrameAgree c lo d d') (hlo : lo ≤ 304) (hs : Saved0 c d) :
    Saved0 c d' :=
  ⟨fun j hj ↦ h.word (by omega) (by unfold frameBytes; omega) (hs.1 j hj), fun i hi ↦
    (h _ (by omega) (by unfold frameBytes; omega)).trans (hs.2 i hi)⟩

theorem VFrame.agree (h : FrameAgree c lo d d') (hlo : lo ≤ 80) (hs : VFrame c d) : VFrame c d' :=
  ⟨h.word (o := 96) (by omega) (by decide) hs.1, h.word (o := 88) (by omega) (by decide) hs.2.1,
    h.word (o := 80) (by omega) (by decide) hs.2.2⟩

/-- A word of a `Vec<u32>`'s block. -/
theorem vec_word {th : VecHdr} {n i : Nat} (hi : i < n) (hn : n ≤ th.cap.toNat)
    (hag : ∀ q, InRegions (th.block 4) q → d'.get? q = d.get? q) {v : Nat}
    (hw : WordAt d (th.ptr + BitVec.ofNat 64 (4 * i)) 4 v) :
    WordAt d' (th.ptr + BitVec.ofNat 64 (4 * i)) 4 v :=
  WordAt.of_agree hw fun j hj ↦ hag _ ⟨(th.ptr, 4 * th.cap.toNat), by
    rw [VecHdr.block_of_ne fun h0 ↦ by rw [h0] at hn; simp at hn; omega]
    exact List.mem_singleton_self _, by rw [addr_add]; exact inRange_of_lt _ (by omega)⟩

theorem StackAt.agree {th : VecHdr} {todo : List Nat} (h : FrameAgree c lo d d') (hlo : lo ≤ 32)
    (hag : ∀ q, InRegions (th.block 4) q → d'.get? q = d.get? q) (hs : StackAt c th todo d) :
    StackAt c th todo d' := by
  obtain ⟨⟨h1, h2⟩, hl, hc, hw⟩ := hs
  have e : c.F + 32#64 + 8#64 = c.F + BitVec.ofNat 64 40 := by rw [BitVec.add_assoc]; rfl
  rw [e] at h2
  refine ⟨⟨h.word (o := 32) hlo (by decide) h1, ?_⟩, hl, hc, fun i hi ↦ vec_word hi hl hag (hw i hi)⟩
  rw [e]
  exact h.word (o := 40) (by omega) (by decide) h2

theorem TodoAt.agree {th : VecHdr} {todo : List Nat} (h : FrameAgree c lo d d') (hlo : lo ≤ 16)
    (hag : ∀ q, InRegions (th.block 4) q → d'.get? q = d.get? q) (hs : TodoAt c th todo d) :
    TodoAt c th todo d' :=
  ⟨hs.1.agree h (by omega) hag, h.word (o := 16) hlo (by decide) hs.2⟩

variable [Kraken.Labels] {env : Env} {S : SState} {st : MachineData}

/-- **A leaf that writes the frame only below `lo`** agrees with the walk's start from `lo`. -/
theorem leaf_frameAgree (hm : Match env S st) (h0 : env.regions[0]? = some (c.F, frameBytes))
    (hw : ∀ w ∈ S.mem, w.r = 0 → w.off + w.n ≤ lo) : FrameAgree c lo env.mem0 st.dmem :=
  fun o h1 h2 ↦ by
    rw [hm.mem 0 c.F frameBytes h0 o h2, memByte,
      findWrite_none fun w hw' hr ↦ .inl (by have := hw w hw' hr; omega)]

/-- **A leaf that writes only the frame** keeps every byte off it. -/
theorem leaf_off_frame (hm : Match env S st) (hwf : env.WFRo)
    (h0 : env.regions[0]? = some (c.F, frameBytes))
    (hw : ∀ w ∈ S.mem, w.r = 0 ∧ w.off + w.n ≤ frameBytes) {q : BitVec 64}
    (hq : ¬ InRange c.F frameBytes q) : st.dmem.get? q = env.mem0.get? q :=
  hm.get?_mem0_ro hwf fun ⟨w, hw', b, sz, hb, h1, h2⟩ ↦ hq (by
    have hww := hw w hw'
    rw [hww.1, h0, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    have := hww.2
    exact (Sym.inRange_iff (hwf.noWrap 0 _ _ h0)).mpr ⟨by omega, by omega⟩)

variable {s : St} {tmp : List Region} {m m' : MachineData} {σ' : RtState} {G : BitVec 64 → Prop}

/-- **A callee's run** at RSP at the frame's base or above, nothing of the stack given, keeps the
frame from its RSP. -/
theorem SInv.call_frameAgree (h : SInv c s tmp m) (hP : c.Pre)
    (hF : Frame c.rt s.σ σ' (scratch m c.S) G m m') (hG : ∀ q, G q → ¬ scratchRet c.m0 c.T q)
    (hS : c.S ≤ (rspOf m).toNat) (hr : rspOf m = c.F + BitVec.ofNat 64 lo) (hlo : lo ≤ 352) :
    FrameAgree c lo m.dmem m'.dmem := fun o h1 h2 ↦ by
  have hnw : c.F.toNat + 360 ≤ 2 ^ 64 := hP.base.frameNw
  have hin : InRange c.F frameBytes (c.F + BitVec.ofNat 64 o) := inRange_of_lt _ h2
  refine h.call_stack hP hF hG hS (hP.frame_in hin) ?_
  rw [hr, KeccakGkr.toNat_add_of_lt (by omega), KeccakGkr.toNat_add_of_lt (by unfold frameBytes at h2; omega)]
  omega

end

end ProverX64V3Clmul.Execute.WalkMem.Spread
