module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.ErrKit.AtL
public import ProverX64V3Clmul.Execute.SegWalk.Arith.MidOf
import ProverX64V3Clmul.Execute.WalkMem.Disp

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64): from `ExecError::new` to an error exit

After `ExecError::new` (`err_call_at`, from a cut over the state `m` of an error path, `AtL`), the
walk tests the error's `Ok` niche and goes to the error exit `e` without writing memory. There the
handler ends with `Keccak.ErrOut`: `err_out`, from the exit's leaf (`Match` of the cut after the
call, no writes, RSP `R`, R15 the entry's), the cut's dirty ranges among the handler's writes and
off the rows' tables (`dirtyK`), the error at `errOff e`, the registers the exit copies from
(`RegsAt`: the error's first word and its `u32` at `8`, loaded from the frame).

- `lanesStep_agree`: `keccak_steps`' step, where memory agrees on its 24 bytes and its block.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.ErrKit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open LeanVM LeanVM.Parameters LeanVM.Semantics
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.WalkMem (lanesBytes)
open ProverX64V3Clmul.Execute.SegWalk.Arith (RowsOff rowsArea_frame frame_in)
open ProverX64V3Clmul.Execute.SegWalk.Loop (LanesStep)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart' isNone_of_kept not_isNone_of_isSome)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH out_frame frame_byte)
open ProverX64V3Clmul.Execute.SegWalk.CellsKit (rs frameBytes regions_rs)

@[expose] public section

/-- **A cut's dirty ranges for an error path**: in region 0 (the frame from `R - 8`), off the rows'
tables (`R + 1152` to `R + 1312`, `R + 1424` to `R + 1456`), each the return slot or inside a range
of the handler's writes (`fwOffs`). -/
def dirtyK (dl : List (Nat × Nat × Nat)) : Bool :=
  dl.all fun q ↦ q.1 == 0 && decide (q.2.2 ≤ frameBytes + 8) &&
    (decide (q.2.2 ≤ 1160) || decide (1464 ≤ q.2.1)) &&
    ((decide (q.2.2 ≤ 8)) ||
      fwOffs.any fun w ↦ decide (w.1 + 8 ≤ q.2.1) && decide (q.2.2 ≤ w.1 + 8 + w.2))

/-- **The registers an error exit copies the error from**, the error at `eo(%rsp)`: `wr` its first
word, `ur`'s low half its `u32` at `8`. -/
def RegsAt (c : OpCtx) (eo : Nat) (wr ur : Reg64) (m : MachineData) : Prop :=
  WordAt m.dmem (c.R + BitVec.ofNat 64 eo) 8 (reg m wr).toNat ∧
    WordAt m.dmem (c.R + BitVec.ofNat 64 (eo + 8)) 4 ((reg m ur).setWidth 32).toNat

end

public section

/-- `a + x + z` as `a + (x + z)`. -/
theorem addr_add3 (a : BitVec 64) (x z : Nat) :
    a + BitVec.ofNat 64 x + BitVec.ofNat 64 z = a + BitVec.ofNat 64 (x + z) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- **`keccak_steps`' step where memory agrees** on its 24 bytes and its block after. -/
theorem lanesStep_agree {d d1 d2 : DataMem} {la : BitVec 64} {hk hk' : VecHdr}
    {ks ks' : Array KeccakState} (h : LanesStep d d1 la hk hk' ks ks')
    (hag : ∀ p, InRange la 24 p ∨ InRegions (hk'.block lanesBytes) p →
      d2.get? p = d1.get? p) :
    LanesStep d d2 la hk hk' ks ks' := by
  rcases h with ⟨rfl, rfl, hk0⟩ | ⟨lanes, rfl, hv, hcap, hw, hpre⟩
  · exact .inl ⟨rfl, rfl, fun p hp ↦ (hag p hp).trans (hk0 p hp)⟩
  · have hsz : ks.size + 1 ≤ hk'.cap.toNat := by
      have := hv.2.2.2
      simpa using this
    have hne : hk'.cap ≠ 0 := fun h0 ↦ by rw [h0] at hsz; simp at hsz
    have hblk : ∀ i < lanesBytes * hk'.cap.toNat, InRegions (hk'.block lanesBytes)
        (hk'.ptr + BitVec.ofNat 64 i) := fun i hi ↦
      ⟨(hk'.ptr, lanesBytes * hk'.cap.toNat), by
        simp only [VecHdr.block, hne, ↓reduceIte, List.mem_singleton], inRange_off0 hi⟩
    have hla : ∀ {a : BitVec 64} {n v : Nat}, (∀ i < n, InRange la 24 (a + BitVec.ofNat 64 i)) →
        WordAt d1 a n v → WordAt d2 a n v := fun hin hw ↦
      hw.of_agree fun i hi ↦ hag _ (.inl (hin i hi))
    have hlaO : ∀ o i, o + i < 24 → InRange la 24 (la + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
      fun o i h ↦ by
        rw [addr_add3]
        exact inRange_off0 h
    refine .inr ⟨lanes, rfl, ⟨?_, ?_, ?_, hv.2.2.2⟩, hcap, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · exact hla (fun i hi ↦ inRange_off0 (by omega)) hv.1
    · exact hla (fun i hi ↦ hlaO 8 i (by omega)) hv.2.1
    · exact hla (fun i hi ↦ hlaO 16 i (by omega)) hv.2.2.1
    · refine (hw i hi).of_agree fun j hj ↦ ?_
      rw [addr_add3]
      refine hag _ (.inr (hblk _ ?_))
      have : lanesBytes * (ks.size + 1) ≤ lanesBytes * hk'.cap.toNat := Nat.mul_le_mul_left _ hsz
      unfold lanesBytes at this ⊢
      omega
    · refine (hag _ (.inr (hblk i ?_))).trans (hpre i hi)
      have : lanesBytes * (ks.size + 1) ≤ lanesBytes * hk'.cap.toNat := Nat.mul_le_mul_left _ hsz
      unfold lanesBytes at this hi ⊢
      omega

end

public section

variable [Host] {k : Nat} {c : OpCtx} {la : BitVec 64} {hk hk' : VecHdr}
  {ks ks' : Array KeccakState} {σ1 : RtState} {h1 : SegHdrs} {s : SegMem GPow}
  {tb1 : Option GPowHdr} {rs' : Nat → RowTable} {m : MachineData}

omit [Host] in
/-- The handler's writes lie in the frame, none empty. -/
theorem fwOffs_ok : ∀ w ∈ fwOffs, w.1 + w.2 ≤ 2800 ∧ 0 < w.2 := by decide

/-- **A dirty byte of a cut over the frame** (`dirtyK`): a frame byte, one of the handler's writes
(`fw`), none of the rows' tables'. -/
theorem dirty_of (H : HFrame c.toHCtx) {dl : List (Nat × Nat × Nat)} (hdl : dirtyK dl = true)
    {env : Env} (hreg : env.regions = [(c.R - 8#64, frameBytes + 8)]) {p : BitVec 64}
    (hp : InLim env dl p) :
    InRange (frameReg c.R).1 (frameReg c.R).2 p ∧ fw c p ∧ ¬ rowsArea c.R p := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := hp
  have hq' := List.all_eq_true.mp hdl q hq
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.any_eq_true] at hq'
  obtain ⟨⟨⟨hq0, hqn⟩, hrw⟩, hfw⟩ := hq'
  rw [hreg, hq0] at hb
  simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  have hT := H.on.rt.1.1
  rw [H.rsp] at hT
  have e8 : (c.R - 8#64).toNat = c.R.toNat - 8 :=
    ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)
  rw [e8] at h1 h2
  have hnwF : NoWrap (c.R - 8#64) frameRegBytes := H.frame.noWrap
  have hF : InRange (frameReg c.R).1 (frameReg c.R).2 p := by
    show InRange (c.R - 8#64) frameRegBytes p
    rw [ProverX64V3Clmul.Runtime.inRange_iff hnwF, e8]
    unfold frameRegBytes
    simp only [frameBytes] at hqn
    omega
  refine ⟨hF, ?_, fun hra ↦ ?_⟩
  · rcases hfw with hlo | ⟨w, hw, hlo, hhi⟩
    · refine .inl ?_
      have hnw : NoWrap (c.R - 8#64) 8 := by
        unfold NoWrap at hnwF ⊢; unfold frameRegBytes at hnwF; omega
      rw [ProverX64V3Clmul.Runtime.inRange_iff hnw, e8]
      omega
    · have hwlt : w.1 + w.2 ≤ 2800 ∧ 0 < w.2 := fwOffs_ok w hw
      obtain ⟨nw, e, -⟩ := FrameAddress.frame_sub H (j := w.1 + 8) (n := w.2) (by omega)
        (by unfold frameRegBytes; omega) hwlt.2
      rw [Nat.add_sub_cancel] at nw e
      exact .inr ⟨w, hw, by rw [ProverX64V3Clmul.Runtime.inRange_iff nw, e]; omega⟩
  · rcases hra with hra | hra
    · have := frame_in H (o := 1152) (k := 160) (by decide) (by decide) hra
      omega
    · have := frame_in H (o := 1424) (k := 32) (by decide) (by decide) hra
      omega

/-- **A frame word off the handler's writes** (`fwOffs`) is kept from the entry to the
handler's end so far. -/
theorem kept_word (H : OpPre c) (hO : OpEnd c (fw c) m) {o n v : Nat} (hn : 0 < n)
    (hon : o + n ≤ 2800) (hfw : ∀ w ∈ fwOffs, o + n ≤ w.1 ∨ w.1 + w.2 ≤ o)
    (hw : WordAt c.m0.dmem (c.R + BitVec.ofNat 64 o) n v) :
    WordAt m.dmem (c.R + BitVec.ofNat 64 o) n v := by
  have HF := H.toHFrame
  have hT := H.on.rt.1.1
  rw [H.rsp] at hT
  obtain ⟨nw, e, hin⟩ := Arith.frame_range HF hn hon
  refine hw.of_agree fun i hi ↦ hO.keep _ (hin _ (inRange_off0 hi)) fun hf ↦ ?_
  have hp := (ProverX64V3Clmul.Runtime.inRange_iff nw).1 (inRange_off0 (b := c.R +
    BitVec.ofNat 64 o) hi)
  rw [e] at hp
  rcases hf with hf | ⟨w, hw', hf⟩
  · have hnw : NoWrap (c.R - 8#64) 8 := by
      have := HF.frame.noWrap
      unfold NoWrap at this ⊢
      unfold frameReg frameRegBytes at this
      dsimp only at this
      omega
    rw [ProverX64V3Clmul.Runtime.inRange_iff hnw,
      ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)] at hf
    omega
  · have := frame_in HF (fwOffs_ok w hw').2 (fwOffs_ok w hw').1 hf
    rcases hfw w hw' with h | h <;> omega

/-- **`keccak_steps`' 24 bytes after a run**: data memory, none of the runtime's (the run's
`OpStep` from the entry, `LanesPre`). -/
theorem la_byte (H : OpPre c) (L : LanesPre c la hk ks)
    (A : AtL c la hk ks σ1 h1 s tb1 rs' hk' ks' m) {p : BitVec 64} (hp : InRange la 24 p) :
    (c.m0.dmem.get? p).isSome ∧ ¬ σ1.own p := by
  have HF := H.toHFrame
  have hpe : la + BitVec.ofNat 64 (p - la).toNat = p := base_off _ _
  have hi : (p - la).toNat < 24 := hp
  -- mapped: one of the header's three words
  have hmap : (c.m0.dmem.get? p).isSome := by
    obtain ⟨h0, h8, h16, -⟩ := L.hdr
    rw [← hpe]
    by_cases h1 : (p - la).toNat < 8
    · exact h0.1 _ h1
    by_cases h2 : (p - la).toNat < 16
    · have := h8.1 ((p - la).toNat - 8) (by omega)
      rwa [addr_add3 la 8, show 8 + ((p - la).toNat - 8) = (p - la).toNat by omega] at this
    · have := h16.1 ((p - la).toNat - 16) (by omega)
      rwa [addr_add3 la 16, show 16 + ((p - la).toNat - 16) = (p - la).toNat by omega]
        at this
  have hmem : (la, 24) ∈ (la, 24) :: hk.block lanesBytes := List.mem_cons_self
  -- none of the entry's segment's writes: `FrameAddress.not_out` and the segment's 272 bytes
  have hnot := FrameAddress.not_out HF L.noWrap
    (fun i hi ho ↦ L.notOwned _ ⟨_, List.mem_singleton_self _, inRange_off0 hi⟩ ho)
    (by have := L.stack _ hmem; dsimp only at this; unfold Apart at this ⊢; omega)
    (fun r hr ↦ L.seg _ hmem r (by
      rcases List.mem_append.1 hr with h | h <;> simp [segRegions, h]))
    (fun r hr ↦ by rw [List.mem_singleton.1 hr]; exact L.table _ hmem) _ hi
  rw [hpe] at hnot
  have hseg : ¬ SegW c.sa c.h c.s.seg c.pg c.n p := by
    rintro (h | h | h)
    · exact not_inRange_of_apart' L.noWrap (H.on.held.disj.1 (c.sa, segBytes)
        (by simp [segRegions])) (L.seg _ hmem (c.sa, segBytes) (by simp [segRegions])) hp h
    · exact hnot (.inr (.inr (.inl h)))
    · exact hnot (.inr (.inr (.inr (.inl h))))
  have hrb : ¬ InRegions (rowBlocks c.rs ++ hk.block lanesBytes) p := by
    rintro ⟨r, hr, hpr⟩
    rcases List.mem_append.1 hr with hr | hr
    · exact not_inRange_of_apart' L.noWrap (H.rows.live r hr).2.2 (L.rows _ hmem r hr) hp hpr
    · exact not_inRange_of_apart' L.noWrap (L.live r hr).2.2
        (List.rel_of_pairwise_cons L.disj.2 hr) hp hpr
  exact ⟨hmap, A.step.not_own hmap (fun ho ↦ hnot (.inl ho)) hseg hrb⟩

/-- **A block live at `m`, apart from the frame and the callees' stack**: its bytes are none of
the runtime's, the stack's or the frame's, and data memory, so that `Keep` keeps them. -/
theorem block_keep (H : OpPre c) (A : AtL c la hk ks σ1 h1 s tb1 rs' hk' ks' m) {b : Region}
    (hl : b ∈ σ1.live) (hmap : Mapped m.dmem b.1 b.2) (hnw : NoWrap b.1 b.2)
    (hF : Apart b.1 b.2 (frameReg c.R).1 (frameReg c.R).2)
    (hS : Apart b.1 b.2 (c.R - 8#64 - BitVec.ofNat 64 c.S) (c.S + 16)) {d : MachineData}
    (hk : Keep (zAt c σ1 h1 s tb1 m) d) {p : BitVec 64} (hp : InRange b.1 b.2 p) :
    d.dmem.get? p = m.dmem.get? p := by
  refine hk p (not_own_of_live A.on.rt.2.2.1 hl hp) (fun hb ↦ ?_)
    (not_inRange_of_apart' hnw A.frame.noWrap hF hp) ?_
  · have hbn : NoWrap (c.R - 8#64 - BitVec.ofNat 64 c.S) c.S := FrameAddress.below_nw H.toHFrame
    exact not_inRange_of_apart' hnw hbn (by unfold Apart at hS ⊢; omega) hp
      (show InRange (c.R - 8#64 - BitVec.ofNat 64 c.S) c.S p from hb)
  · have := hmap _ (show (p - b.1).toNat < b.2 from hp)
    rwa [base_off] at this

/-- **At the error exit `e` after `ExecError::new`**: from the cut after the call
(`afterErrAt dl ret eo`, `PQ` over the context at `m`, `AtL`), at `st'` with the memory of the cut's
state `st`, RSP `R`, the direction flag clear, R15 the entry's, the registers the exit copies from:
the handler ends with `ErrOut`, the error at `errOff e`. -/
theorem err_out_core (H : OpPre c) (L : LanesPre c la hk ks)
    (A : AtL c la hk ks σ1 h1 s tb1 rs' hk' ks' m)
    {Q : (Nat → BitVec 64) → Prop} (hQ : ∀ {g}, Q g → g 17 = c.R - 8#64)
    {dl : List (Nat × Nat × Nat)} (hdl : dirtyK dl = true) {ret eo t : Nat}
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m 8 (Out (zAt c σ1 h1 s tb1 m)) NoH (afterErrAt dl ret eo)
      (PQ (zAt c σ1 h1 s tb1 m) eo Q t) g st)
    (hsame : ∀ p, st'.data.dmem.get? p = st.data.dmem.get? p) (hrspE : rspOf st'.data = c.R)
    (hdfE : st'.data.df = false) (hr15E : reg st'.data .r15 = reg c.m0 .r15) {e : Nat}
    (he : errOff e = eo) (hR : ErrExitRegs c e st'.data) :
    ErrOut c (fw c) la hk ks t e st'.data := by
  have HZ : HFrame (zAt c σ1 h1 s tb1 m) := A.hframe H
  have hT := H.on.rt.1.1
  rw [H.rsp] at hT
  obtain ⟨hq, -, -, hbody, hkeep⟩ := hA.p
  have hreg : ((afterErrAt dl ret eo).envAt k g st.data).regions =
      [(c.R - 8#64, frameBytes + 8)] := by
    rw [regions_rs (k := k) rfl, hQ hq]
  -- A frame byte off the cut's dirty ranges: as at `m`.
  have frameByte : ∀ p, InRange (frameReg c.R).1 (frameReg c.R).2 p →
      ¬ InLim ((afterErrAt dl ret eo).envAt k g st.data) dl p →
      st'.data.dmem.get? p = m.dmem.get? p := fun p hpF hnd ↦ by
    have hpe : c.R - 8#64 + BitVec.ofNat 64 (p - (c.R - 8#64)).toNat = p := base_off _ _
    have hi : (p - (c.R - 8#64)).toNat < frameBytes + 8 := hpF
    refine (hsame p).trans (hA.frame p fun h ↦ ?_)
    rcases h with h | h | h | h
    · exact hnd h
    · exact h
    · exact out_frame HZ _ hi (by
        have e : (zAt c σ1 h1 s tb1 m).R - 8#64 +
            BitVec.ofNat 64 (p - (c.R - 8#64)).toNat = p := hpe
        rw [e]; exact h)
    · have hmF := A.frame.mapped _ hi
      rw [show (frameReg c.R).1 = c.R - 8#64 from rfl, hpe] at hmF
      exact not_isNone_of_isSome hmF h
  have hdirty := fun {p} (hp : InLim ((afterErrAt dl ret eo).envAt k g st.data) dl p) ↦
    dirty_of (c := cAt c σ1 h1 s tb1 m) HZ hdl hreg hp
  -- The handler's end.
  have hOE : OpEnd c (fw c) st'.data :=
    { rsp := hrspE
      df := hdfE
      keep := fun p hpF hfw ↦ (frameByte p hpF fun hd ↦ hfw (hdirty hd).2.1).trans
        (A.keep p hpF hfw)
      r15 := hr15E }
  -- The body after the call, at the exit.
  obtain ⟨σ2, eb, hfr, hH, hls, hfresh, hhk, hst⟩ := hbody.of_same hsame
  have hrsp0 : rspOf m = rspOf c.m0 := A.rsp.trans H.rsp.symm
  have hf' : ProverX64V3Clmul.KeccakGkr.Frame c.rt σ1 σ2
      (fun p ↦ SegW c.sa h1 s.seg c.pg c.n p ∨ TableMem tb1 p ∨ (c.W p ∨ InRange la 24 p))
      (InRegions h1.blocks) m st'.data :=
    ProverX64V3Clmul.KeccakGkr.Frame.mono hfr (fun p hp ↦ by
      rcases hp with hp | hp | hp
      · exact .inl hp
      · exact .inr (.inl hp)
      · refine .inr (.inr (.inl ?_))
        rcases (show scratchRet m (c.S + 8) p ∨ InRange (frameReg c.R).1 (frameReg c.R).2 p
          from hp) with hp | hp
        · left
          unfold scratchRet at hp ⊢
          rw [← hrsp0]
          exact hp
        · exact .inr hp) fun _ h ↦ h
  have hlive1 : ∀ b ∈ rowBlocks rs' ++ hk'.block lanesBytes, b ∈ σ1.live := fun b hb ↦ by
    rcases List.mem_append.1 hb with hb | hb
    · exact (A.rows.live b hb).1
    · exact (A.lanesLive b hb).1
  have hpos1 : ∀ b ∈ rowBlocks rs' ++ hk'.block lanesBytes, 0 < b.2 := fun b hb ↦ by
    rcases List.mem_append.1 hb with hb | hb
    · exact rowBlocks_pos hb
    · exact lanes_pos hb
  have hnot1 : ∀ b ∈ rowBlocks rs' ++ hk'.block lanesBytes, b ∉ h1.blocks := fun b hb hbh ↦ by
    have := apart_self_pos (A.step.apart b hb b (List.mem_append_left _ hbh))
    have := hpos1 b hb
    omega
  have hposE := ErrAt.pos hst.1
  have hap : ∀ b ∈ rowBlocks rs' ++ hk'.block lanesBytes ++ eb,
      ∀ r ∈ h1.blocks ++ tableNew c.tb tb1, Apart b.1 b.2 r.1 r.2 := by
    intro b hb r hr
    rcases List.mem_append.1 hb with hb | hb
    · exact A.step.apart b hb r hr
    · exact A.on.held.apart_fresh A.on.rt.2.2.1 (o := []) (fun _ h ↦ by cases h) hr
        (fun _ h ↦ by cases h) (hfresh b hb).2.1 (hposE b hb)
        fun p hp ↦ ((hfresh b hb).fresh hp).elim .inl (.inr ∘ .inl)
  have hst2 := OpStep.err A.step A.own hrsp0 hf' hH hls
    (fun b hb ↦ .inr ((hfresh b hb).mono_gift fun _ h ↦ h.elim))
    (fun b hb ↦ ⟨hlive1 b hb, hnot1 b hb⟩) hap hhk
  -- The rows' tables and blocks, and `keccak_steps`, as at `m`.
  have hrows : RowsAt σ2 st'.data.dmem c.R s.seg rs' := by
    refine A.rows.agree (fun p hp ↦ ?_) fun b hb ↦
      (hls b).2 (.inl ⟨hlive1 b (List.mem_append_left _ hb), hnot1 b (List.mem_append_left _ hb)⟩)
    rcases hp with ha | ⟨b, hb, hpb⟩
    · exact frameByte p (rowsArea_frame ha) fun hd ↦ (hdirty hd).2.2 ha
    · obtain ⟨hl, hmp, hnw⟩ := A.rows.live b hb
      exact (hsame p).trans (block_keep H A hl hmp hnw (A.rows.frame b hb)
        (A.rowsOff.stack b hb) hkeep hpb)
  have hlanes : LanesStep c.m0.dmem st'.data.dmem la hk hk' ks ks' := by
    refine lanesStep_agree A.lanes fun p hp ↦ (hsame p).trans ?_
    rcases hp with hp | ⟨b, hb, hpb⟩
    · have hmem : (la, 24) ∈ (la, 24) :: hk.block lanesBytes := List.mem_cons_self
      obtain ⟨hmap, hno⟩ := la_byte H L A hp
      refine hkeep p hno (fun hbl ↦ ?_) (not_inRange_of_apart' L.noWrap A.frame.noWrap
        (L.frame _ hmem) hp) (A.step.frame.1 p hmap)
      exact not_inRange_of_apart' L.noWrap
        (show NoWrap (c.R - 8#64 - BitVec.ofNat 64 c.S) c.S from FrameAddress.below_nw H.toHFrame)
        (by have := L.stack _ hmem; dsimp only at this; unfold Apart at this ⊢; omega) hp hbl
    · obtain ⟨hl, hmp, hnw⟩ := A.lanesLive b hb
      exact block_keep H A hl hmp hnw (A.lanesApart b hb).1 (A.lanesApart b hb).2 hkeep hpb
  -- The error's blocks: none of the live ones.
  have hL : ∀ z ∈ h1.blocks ++ rowBlocks rs' ++ hk'.block lanesBytes ++ tableNew c.tb tb1,
      z ∈ σ1.live := by
    intro z hz
    simp only [List.mem_append] at hz
    rcases hz with ((hz | hz) | hz) | hz
    · exact (A.on.held.live z hz).1
    · exact hlive1 z (List.mem_append_left _ hz)
    · exact hlive1 z (List.mem_append_right _ hz)
    · obtain ⟨-, x, hx, hzx⟩ := mem_tableNew hz
      exact SegHeld.table_live (hx ▸ A.on.held) hzx
  have hnew := fresh_not_mem A.on.rt.2.2.1 hL hposE fun b hb p hp ↦ (hfresh b hb).fresh hp
  obtain ⟨hea, het⟩ := hst
  exact { hOE with
    err := ⟨σ2, h1, s, tb1, rs', hk', ks', eb, hst2, hrows, hlanes, A.lanesRows,
      by rw [he]; exact hea, by rw [he]; exact het, hnew, A.own⟩
    regs := hR }

/-- **The registers an exit's leaf copies the error from**, the error at `eo(%rsp)`: `wr` ghost
40 (the error's first word), `ur` its `u32` at `8` loaded from the frame, the leaf writing
nothing. -/
theorem regsAt_of_leaf (H : OpPre c) (A : AtL c la hk ks σ1 h1 s tb1 rs' hk' ks' m)
    {Q : (Nat → BitVec 64) → Prop} (hQ : ∀ {g}, Q g → g 17 = c.R - 8#64)
    {dl : List (Nat × Nat × Nat)} {ret eo t : Nat} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m 8 (Out (zAt c σ1 h1 s tb1 m)) NoH (afterErrAt dl ret eo)
      (PQ (zAt c σ1 h1 s tb1 m) eo Q t) g st)
    {S : SState} (hm : Match ((afterErrAt dl ret eo).envAt k g st.data) S st'.data)
    (hsame : ∀ p, st'.data.dmem.get? p = st.data.dmem.get? p)
    (heo : 8 ≤ eo ∧ eo + 8 + errBytes ≤ frameRegBytes)
    {wr ur : Reg64} (hwr : S.reg wr = some (.var 40))
    (hur : S.reg ur = some (.load 0 (eo + 16) 4)) : RegsAt c eo wr ur st'.data := by
  have hT := H.on.rt.1.1
  rw [H.rsp] at hT
  have hq := hA.p.1
  have hreg : ((afterErrAt dl ret eo).envAt k g st.data).regions =
      [(c.R - 8#64, frameBytes + 8)] := by
    rw [regions_rs (k := k) rfl, hQ hq]
  have hb0 : ((afterErrAt dl ret eo).envAt k g st.data).base 0 = c.R - 8#64 :=
    Env.base_eq (by rw [hreg]; rfl)
  have hkn := hA.m.known ⟨0, eo + 8, 8, .var 40⟩ (by exact List.mem_singleton_self _)
  have hw : WordAt st.data.dmem (c.R + BitVec.ofNat 64 eo) 8 (g 40).toNat :=
    wordAt_of_digits (by have := (g 40).isLt; simpa using this) fun i hi ↦ by
      have e : c.R + BitVec.ofNat 64 eo + BitVec.ofNat 64 i =
          ((afterErrAt dl ret eo).envAt k g st.data).base 0 + BitVec.ofNat 64 (eo + 8 + i) := by
        rw [hb0, show eo + 8 + i = (eo + i) + 8 by omega, FrameAddress.sub8_add _ _ (by omega),
          Nat.add_sub_cancel, addr_add3]
      rw [e]
      exact (hkn i hi).trans (by rw [ProverAsm.Runtime.LibcWitness.byteOf_eq]; rfl)
  have hf2 := FrameAddress.frame_sub H.toHFrame (j := eo + 16) (n := 4) (by omega)
    (by simp only [errBytes] at heo; omega) (by decide)
  have hu := ProverX64V3Clmul.Execute.WalkMem.wordAt_load
    (env := (afterErrAt dl ret eo).envAt k g st.data) (r := 0) (o := eo + 16) (n := 4) hb0
    (by
      rw [FrameAddress.sub8_add _ (eo + 16) (by omega)]
      exact fun i hi ↦ hA.kept _ (A.step.frame.1 _
        (frame_byte H.toHFrame (hf2.2.2 _ (inRange_off0 hi))).1))
    (by decide)
  rw [FrameAddress.sub8_add _ _ (by omega), show eo + 16 - 8 = eo + 8 by omega] at hu
  have hlt : (((afterErrAt dl ret eo).envAt k g st.data).load 0 (eo + 16) 4).toNat < 2 ^ 32 := by
    rw [← hu.2]
    exact ProverX64V3Clmul.Trace.wordOf_lt' _ _ _
  refine ⟨?_, ?_⟩
  · show WordAt _ _ 8 (st'.data.regs.get64 wr).toNat
    rw [hm.regs wr _ hwr]
    exact hw.of_agree fun i _ ↦ hsame _
  · show WordAt _ _ 4 ((st'.data.regs.get64 ur).setWidth 32).toNat
    rw [hm.regs ur _ hur, BitVec.toNat_setWidth]
    show WordAt _ _ 4 ((((afterErrAt dl ret eo).envAt k g st.data).load 0 (eo + 16) 4).toNat %
      2 ^ 32)
    rw [Nat.mod_eq_of_lt hlt]
    exact hu.of_agree fun i _ ↦ hsame _

/-- **From after `ExecError::new` to the error exit `e`** by a leaf `S` (no writes, RSP `R`, R15
the entry's; `wr` the error's word, ghost 40, `ur` its `u32` at `8`, loaded from the frame):
`err_out_core`, the registers by `regsAt_of_leaf`. -/
theorem err_out (H : OpPre c) (L : LanesPre c la hk ks)
    (A : AtL c la hk ks σ1 h1 s tb1 rs' hk' ks' m)
    {Q : (Nat → BitVec 64) → Prop} (hQ : ∀ {g}, Q g → g 17 = c.R - 8#64)
    {dl : List (Nat × Nat × Nat)} (hdl : dirtyK dl = true) {ret eo t : Nat}
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m 8 (Out (zAt c σ1 h1 s tb1 m)) NoH (afterErrAt dl ret eo)
      (PQ (zAt c σ1 h1 s tb1 m) eo Q t) g st)
    {S : SState} (hm : Match ((afterErrAt dl ret eo).envAt k g st.data) S st'.data)
    (hlim : writesWithin S [] = true) (hrsp : S.reg .rsp = some (.ptr 0 8))
    (hr15 : S.reg .r15 = some (.var 15)) {e : Nat} (he : errOff e = eo)
    (heo : 8 ≤ eo ∧ eo + 8 + errBytes ≤ frameRegBytes)
    {wr ur : Reg64} (hwr : S.reg wr = some (.var 40))
    (hur : S.reg ur = some (.load 0 (eo + 16) 4))
    (hR : RegsAt c eo wr ur st'.data → ErrExitRegs c e st'.data) :
    ErrOut c (fw c) la hk ks t e st'.data := by
  have hT := H.on.rt.1.1
  rw [H.rsp] at hT
  have hreg : ((afterErrAt dl ret eo).envAt k g st.data).regions =
      [(c.R - 8#64, frameBytes + 8)] := by
    rw [regions_rs (k := k) rfl, hQ hA.p.1]
  have hb0 : ((afterErrAt dl ret eo).envAt k g st.data).base 0 = c.R - 8#64 :=
    Env.base_eq (by rw [hreg]; rfl)
  have hsame : ∀ p, st'.data.dmem.get? p = st.data.dmem.get? p := fun p ↦
    hm.sameOutside_within hA.wf hlim p fun ⟨_, hq, _⟩ ↦ by cases hq
  refine err_out_core H L A hQ hdl hA hsame ?_ (hm.df.trans hA.p.2.1)
    (((hm.regs .r15 _ hr15).trans (hA.fixed.regs .r15)).trans A.r15) he
    (hR (regsAt_of_leaf H A hQ hA hm hsame heo hwr hur))
  show st'.data.regs.get64 .rsp = _
  rw [hm.regs .rsp _ hrsp]
  show ((afterErrAt dl ret eo).envAt k g st.data).base 0 + BitVec.ofInt 64 8 = c.R
  rw [hb0]
  exact BitVec.sub_add_cancel _ _

/-- **The cut after `ExecError::new` is the error exit `e`** (the call returns to it): there the
handler ends with `ErrOut` (`err_out_core` at the cut's own state). -/
theorem err_out_here (H : OpPre c) (L : LanesPre c la hk ks)
    (A : AtL c la hk ks σ1 h1 s tb1 rs' hk' ks' m)
    {Q : (Nat → BitVec 64) → Prop} (hQ : ∀ {g}, Q g → g 17 = c.R - 8#64)
    {dl : List (Nat × Nat × Nat)} (hdl : dirtyK dl = true) {ret eo t : Nat}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m 8 (Out (zAt c σ1 h1 s tb1 m)) NoH (afterErrAt dl ret eo)
      (PQ (zAt c σ1 h1 s tb1 m) eo Q t) g st)
    {e : Nat} (he : errOff e = eo) (hR : ErrExitRegs c e st.data) :
    ErrOut c (fw c) la hk ks t e st.data := by
  have hT := H.on.rt.1.1
  rw [H.rsp] at hT
  have hreg : ((afterErrAt dl ret eo).envAt k g st.data).regions =
      [(c.R - 8#64, frameBytes + 8)] := by
    rw [regions_rs (k := k) rfl, hQ hA.p.1]
  have hb0 : ((afterErrAt dl ret eo).envAt k g st.data).base 0 = c.R - 8#64 :=
    Env.base_eq (by rw [hreg]; rfl)
  refine err_out_core H L A hQ hdl hA (fun _ ↦ rfl) ?_ hA.p.2.1
    (((hA.m.regs .r15 _ rfl).trans (hA.fixed.regs .r15)).trans A.r15) he hR
  show st.data.regs.get64 .rsp = _
  rw [hA.m.regs .rsp _ rfl]
  show ((afterErrAt dl ret eo).envAt k g st.data).base 0 + BitVec.ofInt 64 8 = c.R
  rw [hb0]
  exact BitVec.sub_add_cancel _ _

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.ErrKit
