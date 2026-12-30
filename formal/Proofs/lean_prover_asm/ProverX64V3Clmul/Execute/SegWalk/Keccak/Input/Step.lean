module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Input.Frame

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64), the input: `Mid` across a frame step

Before `keccak_steps`' push, the input's walks and `keccak_input` change memory only in frame
bytes inside `fw`, the callees' stack and the runtime's memory (`FrOff`), the runtime's state
kept. `segStep_of_frame`: such a run is a step of the segment's machine that changes nothing of
it. `Mid.of_frame`: `Mid` (with its step's witnesses, `StepAt`) carries over it.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Input

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.WalkMem (lanesBytes)
open ProverX64V3Clmul.Execute.SegWalk.Arith (RowsOff rows_of_step)
open ProverX64V3Clmul.KeccakGkr (not_isNone_of_isSome isNone_of_kept)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open LeanVM.Semantics (KeccakState)

@[expose] public section

/-- **`Mid`'s step with its witnesses**: the runtime `σ'`, the tables `h'`, `TABLE` `tb'`. -/
def StepAt [Kraken.Labels] (c : OpCtx) (hk : VecHdr) (s : SegMem GPow) (m : MachineData)
    (σ' : RtState) (h' : SegHdrs) (tb' : Option GPowHdr) : Prop :=
  SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.W σ' h' s tb' c.m0 m ∧
    RowsAt σ' m.dmem c.R s.seg c.rs ∧
    SegOn c.rt (c.S + 8) σ' c.sa h' s c.pg c.pgt c.ga c.n c.gh tb' m ∧
    FrameOk σ' m.dmem c.R c.sa h' s c.pg c.pgt c.ga c.n c.gh tb' ∧
    (∀ l ∈ lookupLabels, OffTable tb' [(addrOf l, 16)]) ∧ RowsOff c h' s tb' ∧
    BlocksLive σ' m.dmem (hk.block lanesBytes) ∧
    ∀ b ∈ hk.block lanesBytes, ∀ r ∈ h'.blocks ++ tableNew c.tb tb', Apart b.1 b.2 r.1 r.2

end

public section

/-- **A `Vec`'s 24 bytes** are data memory. -/
theorem hdr_mapped {d : DataMem} {a : BitVec 64} {v : VecHdr} {len : Nat} (h : VecHdrAt d a v len) :
    Mapped d a 24 := by
  obtain ⟨h0, h8, h16, -⟩ := h
  intro i hi
  have e : ∀ o j : Nat, a + BitVec.ofNat 64 o + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (o + j) :=
    fun o j ↦ by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  by_cases h1 : i < 8
  · exact h0.1 i h1
  by_cases h2 : i < 16
  · have := h8.1 (i - 8) (by omega)
    rwa [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, e, show 8 + (i - 8) = i by omega]
      at this
  · have := h16.1 (i - 16) (by omega)
    rwa [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, e, show 16 + (i - 16) = i by omega]
      at this

variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {sa : BitVec 64} {h : SegHdrs} {s : SegMem GPow}
  {pg : Nat → BitVec 64} {pgt ga : BitVec 64} {n : Nat} {gh : GPowHdr} {tb : Option GPowHdr}
  {R : BitVec 64} {m m' : MachineData} {X : BitVec 64 → Prop}

/-- **A run that keeps the runtime's state and writes only the stack and the frame** is a step of
the segment's machine that leaves it as it was. -/
theorem segStep_of_frame (O : SegOn rt S σ sa h s pg pgt ga n gh tb m)
    (hF : FrameOk σ m.dmem R sa h s pg pgt ga n gh tb) (hf : ProverX64V3Clmul.KeccakGkr.Frame rt σ σ X (fun _ ↦ False) m m')
    (hX : ∀ p, X p → scratchRet m S p ∨ InRange (frameReg R).1 (frameReg R).2 p)
    (hhk : HoleKept m m') (hk : Kept m.dmem m'.dmem) :
    SegStep rt S σ sa h s pg pgt ga n gh tb X σ h s tb m m' where
  frame := hf.mono (fun _ hp ↦ .inr (.inr hp)) fun _ hp ↦ hp.elim
  held := O.held.agree hk fun p hp ↦ hf.2.2.2.1 p fun hh ↦ by
    obtain ⟨ho, hs, hm⟩ := O.foot hp
    rcases hh with hh | hh | hh | hh
    · exact ho hh
    · rcases hX p hh with h1 | h1
      · exact hs h1
      · exact foot_not_frame O.held hF hp h1
    · exact hh
    · exact not_isNone_of_isSome hm hh
  g := rfl
  table := fun _ ↦ rfl
  live b := by
    rw [tableNew_self, List.append_nil]
    by_cases hb : b ∈ h.blocks
    · exact ⟨fun _ ↦ .inr hb, fun _ ↦ (O.held.live b hb).1⟩
    · exact ⟨fun h' ↦ .inl ⟨h', hb⟩, fun h' ↦ h'.elim (·.1) (absurd · hb)⟩
  handed b hb := .inl hb
  tableHanded b hb := by rw [tableNew_self] at hb; cases hb
  empty := fun _ hc ↦ hc
  hole := hhk

end

public section

variable [Host] {c : OpCtx} {la : BitVec 64} {hk : VecHdr} {ks : Array KeccakState}
  {s : SegMem GPow} {m m' : MachineData}

/-- **`keccak_steps`' bytes are none of the runtime's** after a step from the handler's entry. -/
theorem lanes_not_own (H : OpPre c) (P : LanesPre c la hk ks) {σ1 : RtState} {h1 : SegHdrs}
    {tb1 : Option GPowHdr} {W : BitVec 64 → Prop}
    (hs0 : SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb W σ1 h1 s tb1
      c.m0 m) {p : BitVec 64} (hp : InRange la 24 p ∨ InRegions (hk.block lanesBytes) p) :
    ¬ σ1.own p := by
  have hla0 : LiveApart c.σ c.m0.dmem := H.on.rt.2.2.1
  -- The byte's region: data memory at the entry, none of the runtime's, apart from the tables.
  have hb : ∃ b ∈ (la, 24) :: hk.block lanesBytes, InRange b.1 b.2 p ∧ NoWrap b.1 b.2 ∧
      ¬ c.σ.own p ∧ (c.m0.dmem.get? p).isSome := by
    rcases hp with hp | ⟨b, hb, hp⟩
    · exact ⟨_, List.mem_cons_self, hp, P.noWrap,
        P.notOwned p ⟨_, List.mem_singleton_self _, hp⟩, mapped_byte (hdr_mapped P.hdr) hp⟩
    · exact ⟨b, List.mem_cons_of_mem _ hb, hp, (P.live b hb).2.2,
        not_own_of_live hla0 (P.live b hb).1 hp, mapped_byte (P.live b hb).2.1 hp⟩
  obtain ⟨b, hbm, hpb, hnw, hno, hmap⟩ := hb
  intro ho
  rcases hs0.own ho with h' | h' | ⟨r, hr, hpr⟩
  · exact hno h'
  · exact not_isNone_of_isSome hmap h'
  · exact ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' hnw (H.on.held.disj.1 r (mem_segRegions hr))
      (P.seg b hbm r (mem_segRegions hr)) hpb hpr

/-- **`Mid` across a frame step**: from `Mid` at `m` (its step's witnesses `σ1`, `h1`, `tb1`), a
run to `m'` that keeps the runtime at `σ1` and writes only `FrOff c L` (`L` inside `fw`, off the
rows' area, missing the segment's word at `0` and `fp`'s at `64`); RSP `R`, the direction flag
clear, R15 kept: `Mid` at `m'`, the same witnesses. -/
theorem Mid.of_frame (H : OpPre c) (P : LanesPre c la hk ks) (M : Mid c la hk s m)
    {σ1 : RtState} {h1 : SegHdrs} {tb1 : Option GPowHdr} (hS : StepAt c hk s m σ1 h1 tb1)
    {L : List (Nat × Nat)} (hL : fwOk L = true) (hav : avoids L 0 8 && avoids L 64 8 = true)
    (hf : ProverX64V3Clmul.KeccakGkr.Frame c.rt σ1 σ1 (FrOff c L) (fun _ ↦ False) m m')
    (hrsp : rspOf m' = c.R) (hdf : m'.df = false) (hr15 : reg m' .r15 = reg m .r15)
    (hhk : HoleKept m m') (hkd : Kept m.dmem m'.dmem) :
    Mid c la hk s m' ∧ StepAt c hk s m' σ1 h1 tb1 := by
  obtain ⟨hs0, hra, hOn, hF, hlk, hro, hbl, hap⟩ := hS
  obtain ⟨hR0, hla0, hbl0⟩ := M.entry
  have hrspm : rspOf m = c.R := M.rsp
  simp only [Bool.and_eq_true] at hav
  obtain ⟨hav0, hav64⟩ := hav
  have hW : ∀ p, FrOff c L p → c.W p := fun p hp ↦ (fr_sound H hL hp).2.1
  have hs : SegStep c.rt (c.S + 8) σ1 c.sa h1 s c.pg c.pgt c.ga c.n c.gh tb1 (FrOff c L)
      σ1 h1 s tb1 m m' :=
    segStep_of_frame hOn hF hf (fun p hp ↦ by
      rcases hW p hp with h' | h'
      · refine .inl ?_
        unfold scratchRet at h' ⊢
        rwa [hrspm, ← hR0]
      · exact .inr h') hhk hkd
  have hst : SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.W
      σ1 h1 s tb1 c.m0 m' :=
    (SegStep.trans hla0 hbl0 hs0 hs M.own fun p h1 h2 ↦
      absurd (by unfold scratchRet at h1 ⊢; rw [hrspm, ← hR0]; exact h1) h2).mono
      fun p hp ↦ hp.elim id (hW p)
  have hW' : ∀ p, FrOff c L p → ¬ rowsArea c.R p ∧ ¬ InRegions (rowBlocks c.rs) p :=
    fun p hp ↦ ⟨(fr_sound H hL hp).2.2.1, fun ⟨b, hb, hpb⟩ ↦
      fr_apart H hL (hra.live b hb).2.2 (hra.frame b hb) (hro.stack b hb) hpb hp⟩
  obtain ⟨hra', hro'⟩ := rows_of_step hs hOn.held hOn.rt.2.2.1 hF hra hro rfl hW'
  obtain ⟨hF', hlk'⟩ := FrameOk.of_step hOn hF hlk hs
  have hOn' : SegOn c.rt (c.S + 8) σ1 c.sa h1 s c.pg c.pgt c.ga c.n c.gh tb1 m' :=
    SegOn.of_step hOn hs (by rw [hrsp, hrspm]) hdf fun p hp ↦ W_ro H.toHFrame (hW p hp)
  -- A frame byte the run did not write.
  have frameByte : ∀ p, InRange (frameReg c.R).1 (frameReg c.R).2 p → ¬ FrOff c L p →
      m'.dmem.get? p = m.dmem.get? p := fun p hp hn ↦
    hf.get_eq (hF.notOwned p ⟨_, List.mem_singleton_self _, hp⟩) hn id
      (mapped_byte hF.mapped hp)
  have frameWord : ∀ {o k v : Nat}, o + k ≤ 2800 → 0 < k → avoids L o k = true →
      WordAt m.dmem (c.R + BitVec.ofNat 64 o) k v → WordAt m'.dmem (c.R + BitVec.ofNat 64 o) k v :=
    fun {o k v} hok hk0 hA hw ↦ hw.of_agree fun i hi ↦ by
      have hin : InRange (c.R + BitVec.ofNat 64 o) k (c.R + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
        inRange_off0 hi
      exact frameByte _ ((Arith.frame_range H.toHFrame hk0 hok).2.2 _ hin) (fr_avoid H hok hk0 hA hin)
  refine ⟨{
    rsp := hrsp
    df := hdf
    keep := fun p hp hfw ↦ (frameByte p hp (fr_fw H hL hp hfw)).trans (M.keep p hp hfw)
    r15 := hr15.trans M.r15
    step := ⟨σ1, h1, tb1, hst, hra', hOn', hF', hlk', hro', ?_, hap⟩
    entry := M.entry
    own := M.own
    ranges := M.ranges
    rowsEq := M.rowsEq
    align := M.align
    segW := ?_
    fpW := frameWord (by decide) (by decide) hav64 M.fpW
    lanes := fun p hp ↦ (hf.get_eq (lanes_not_own H P hs0 hp) (fr_lanes H P hL hp) id ?_).trans
      (M.lanes p hp) }, hst, hra', hOn', hF', hlk', hro', ?_, hap⟩
  · exact fun b hb ↦ ⟨(hbl b hb).1, fun i hi ↦ hkd _ ((hbl b hb).2.1 i hi), (hbl b hb).2.2⟩
  · have := frameWord (o := 0) (by decide) (by decide) hav0 (by simpa using M.segW)
    simpa using this
  · rw [M.lanes p hp]
    rcases hp with hp | ⟨b, hb, hp⟩
    · exact mapped_byte (hdr_mapped P.hdr) hp
    · exact mapped_byte (P.live b hb).2.1 hp
  · exact fun b hb ↦ ⟨(hbl b hb).1, fun i hi ↦ hkd _ ((hbl b hb).2.1 i hi), (hbl b hb).2.2⟩

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Input
