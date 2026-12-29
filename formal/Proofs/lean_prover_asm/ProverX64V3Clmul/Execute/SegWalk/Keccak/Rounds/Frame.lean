module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Input.Round
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.ErrKit.Out

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64), the rounds: the state across frame writes

The rounds write only frame words of `fw` (`FrOff c L`, `Input.Frame`), the runtime's state kept.

- `OpStep.extend'`: a run from the handler's entry, then writes of its own `W` that are none of
  the runtime's bytes nor a GOT slot, the machine held after them: one run (`OpStep.extend` with
  the rows' blocks);
- `MidL.of_frame`, `Rounds.of_frame`: the state after `keccak_steps`' push carries over such
  writes, the lanes at `848(%rsp)` those the writes leave (`LanesW`);
- `LanesW.of_frame`: writes off `848(%rsp)` keep the lanes there;
- `rcAt_of`: the round constants are in memory after any run from the entry (`MidL`), since they
  lie off its writes (`Consts`, `Pre.constsOff`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.WalkMem (lanesBytes)
open ProverX64V3Clmul.Execute.SegWalk.Arith (RowsOff rows_of_step)
open ProverX64V3Clmul.Execute.SegWalk.Loop (LanesStep)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart')
open ProverX64V3Clmul.Execute.SegWalk.Keccak.Input (FrOff fwOk avoids fr_sound fr_fw fr_apart
  fr_avoid frame_of_frOff frOff_safe frOff_mapped segStep_of_frame)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open LeanVM.Semantics (KeccakState)

public section

section opStep
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σ1 : RtState} {sa : BitVec 64}
  {h h1 : SegHdrs} {s s1 : SegMem GPow} {pg : Nat → BitVec 64} {pgt ga : BitVec 64} {n : Nat}
  {gh : GPowHdr} {tb tb1 : Option GPowHdr} {W : BitVec 64 → Prop} {rb rb1 : List Region}
  {m0 m m' : MachineData}

/-- **A run, then writes of its own** in `X` (none of the runtime's bytes nor a GOT slot, the
machine held after them): one run. -/
theorem OpStep.extend' (hs : OpStep rt S σ sa h s pg pgt ga n gh tb W rb σ1 h1 s1 tb1 rb1 m0 m)
    (hk : Kept m.dmem m'.dmem) {X : BitVec 64 → Prop} (hw : SameOutside m.dmem m'.dmem X)
    (hX : ∀ p, X p → W p) (hown : ∀ p, X p → ¬ σ1.own p)
    (hgot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ X (gotAddr l + BitVec.ofNat 64 i))
    (hh : SegHeld σ1 m'.dmem sa h1 s1 pg pgt ga n gh tb1) (hhk : HoleKept m m') :
    OpStep rt S σ sa h s pg pgt ga n gh tb W rb σ1 h1 s1 tb1 rb1 m0 m' where
  frame := by
    obtain ⟨hk0, hinv, hla, hso, hown', hgs⟩ := hs.frame
    refine ⟨fun p hno hp ↦ hk p (hk0 p hno hp), rt.inv_frame σ1 _ _ hinv fun p ho ↦
        hw p fun hx ↦ hown p hx ho, ProverX64V3Clmul.Runtime.LiveApart.of_kept hla hk,
      fun p hp ↦ (hw p fun hx ↦ hp (.inr (.inl (.inr (.inr (.inl (hX p hx))))))).trans (hso p hp),
      hown', ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside hgs.1 hw hgot, hgs.2⟩
  held := hh
  g := hs.g
  table := hs.table
  live := hs.live
  handed b hb := (hs.handed b hb).imp_right fun hd ↦
    handed_later hd (fun i hi ↦ hk _ (hd.1 i hi)) fun p hp ↦ (handed_byte hd hp).2.1
  tableHanded b hb := handed_later (hs.tableHanded b hb) (fun i hi ↦ hk _ ((hs.tableHanded b hb).1 i hi)) fun p hp ↦
    (handed_byte (hs.tableHanded b hb) hp).2.1
  empty := hs.empty
  apart := hs.apart
  hole := hs.hole.trans hhk

end opStep

variable [Host] {c : OpCtx} {la : BitVec 64} {hk : VecHdr} {ks : Array KeccakState}
  {lanes : KeccakState} {s : SegMem GPow} {m m' : MachineData}

/-- **A frame word that `L` avoids** is kept by writes in `FrOff c L`. -/
theorem word_of_frame (H : OpPre c) {L : List (Nat × Nat)}
    (hs : SameOutside m.dmem m'.dmem (FrOff c L)) {o n v : Nat} (hon : o + n ≤ 2800) (hn : 0 < n)
    (hA : avoids L o n = true) (hw : WordAt m.dmem (c.R + BitVec.ofNat 64 o) n v) :
    WordAt m'.dmem (c.R + BitVec.ofNat 64 o) n v :=
  hw.of_agree fun _ hi ↦ hs _ (fr_avoid H hon hn hA (inRange_off0 hi))

/-- **`MidL` across frame writes**: from `MidL` at `m`, memory changed only in `FrOff c L` (`L`
inside `fw`, off the rows' area, missing the segment's word at `0`), kept mapped; RSP `R`, the
direction flag clear, R15 kept: `MidL` at `m'`. -/
theorem MidL.of_frame (H : OpPre c) (P : LanesPre c la hk ks) (M : MidL c la hk ks lanes s m)
    {L : List (Nat × Nat)} (hL : fwOk L = true) (hav : avoids L 0 8 = true)
    (hk0 : Kept m.dmem m'.dmem) (hs : SameOutside m.dmem m'.dmem (FrOff c L))
    (hrsp : rspOf m' = c.R) (hdf : m'.df = false) (hr15 : reg m' .r15 = reg m .r15) :
    MidL c la hk ks lanes s m' := by
  obtain ⟨σ1, h1, tb1, hk', hop, hra, hOn, hF, hlk, hro, hls, hbl, hap, hsep, hoff, hno⟩ := M.step
  have hrspm : rspOf m = c.R := M.rsp
  have hf := frame_of_frOff H hOn hF hrspm hL hk0 hs
  have hW : ∀ p, FrOff c L p → c.W p := fun p hp ↦ (fr_sound H hL hp).2.1
  have hR0 : rspOf c.m0 = c.R := M.entry.1
  have hs' : SegStep c.rt (c.S + 8) σ1 c.sa h1 s c.pg c.pgt c.ga c.n c.gh tb1 (FrOff c L)
      σ1 h1 s tb1 m m' :=
    segStep_of_frame hOn hF hf (fun p hp ↦ by
      rcases hW p hp with h' | h'
      · refine .inl ?_
        unfold scratchRet at h' ⊢
        rwa [hrspm, ← hR0]
      · exact .inr h')
      (HoleKept.of_sameOutside hs fun _ hp ↦ frOff_mapped H hOn hF hrspm hL hp) hk0
  have hsafe := frOff_safe H hOn hF hrspm hL
  have hop' := OpStep.extend' hop hk0 hs (fun p hp ↦ .inl (hW p hp)) hsafe.1 hsafe.2 hs'.held
    hs'.hole
  have hW' : ∀ p, FrOff c L p → ¬ rowsArea c.R p ∧ ¬ InRegions (rowBlocks c.rs) p :=
    fun p hp ↦ ⟨(fr_sound H hL hp).2.2.1, fun ⟨b, hb, hpb⟩ ↦
      fr_apart H hL (hra.live b hb).2.2 (hra.frame b hb) (hro.stack b hb) hpb hp⟩
  obtain ⟨hra', hro'⟩ := rows_of_step hs' hOn.held hOn.rt.2.2.1 hF hra hro rfl hW'
  obtain ⟨hF', hlk'⟩ := FrameOk.of_step hOn hF hlk hs'
  have hOn' : SegOn c.rt (c.S + 8) σ1 c.sa h1 s c.pg c.pgt c.ga c.n c.gh tb1 m' :=
    SegOn.of_step hOn hs' (by rw [hrsp, hrspm]) hdf fun p hp ↦ W_ro H.toHFrame (hW p hp)
  -- `keccak_steps`' 24 bytes and its block lie off the frame and the callees' stack.
  have hlanes : ∀ p, InRange la 24 p ∨ InRegions (hk'.block lanesBytes) p →
      m'.dmem.get? p = m.dmem.get? p := fun p hp ↦ hs p fun hfr ↦ by
    rcases hp with hp | ⟨b, hb, hp⟩
    · obtain ⟨h1F, h1T, -, -⟩ := hsep _ List.mem_cons_self
      exact fr_apart H hL P.noWrap h1F h1T hp hfr
    · obtain ⟨h1F, h1T, -, -⟩ := hsep b (List.mem_cons_of_mem _ hb)
      exact fr_apart H hL (hbl b hb).2.2 h1F h1T hp hfr
  have segW : WordAt m'.dmem c.R 8 c.sa.toNat := by
    have := word_of_frame H hs (o := 0) (n := 8) (by decide) (by decide) hav
      (by simpa using M.segW)
    simpa using this
  exact
    { rsp := hrsp
      df := hdf
      keep := fun p hp hfw ↦ (hs p (fr_fw H hL hp hfw)).trans (M.keep p hp hfw)
      r15 := hr15.trans M.r15
      step := ⟨σ1, h1, tb1, hk', hop', hra', hOn', hF', hlk', hro',
        ErrKit.lanesStep_agree hls hlanes,
        fun b hb ↦ ⟨(hbl b hb).1, fun i hi ↦ hk0 _ ((hbl b hb).2.1 i hi), (hbl b hb).2.2⟩,
        hap, hsep, hoff, hno⟩
      entry := M.entry
      own := M.own
      ranges := M.ranges
      ownPaged := M.ownPaged
      rowsEq := M.rowsEq
      align := M.align
      segW := segW
      rowsKept := fun p hp ↦ (hs p fun h ↦ (hW' p h).2 hp).trans (M.rowsKept p hp) }

/-- **The lanes at `848(%rsp)`** are kept by writes in `FrOff c L` off them. -/
theorem LanesW.of_frame (H : OpPre c) {L : List (Nat × Nat)}
    (hs : SameOutside m.dmem m'.dmem (FrOff c L))
    (hA : ∀ i < 25, avoids L (848 + 8 * i) 8 = true) {a : KeccakState} (hw : LanesW c m.dmem a) :
    LanesW c m'.dmem a := fun i hi ↦
  word_of_frame H hs (by omega) (by decide) (hA i hi) (hw i hi)

/-- The words the rounds keep: the segment's at `0`, `fp` at `64`, the flags' at `1076`, `1080`,
`1312`, `1320` and `out` at `1800`, the row's fill at `1792` and counts at `2112`. -/
@[expose] def keptOk (L : List (Nat × Nat)) : Bool :=
  avoids L 0 8 && avoids L 64 8 && avoids L 1076 8 && avoids L 1312 16 && avoids L 1800 8 &&
    avoids L 1792 8 && avoids L 2112 120

/-- **`Rounds` across frame writes**: as `MidL.of_frame`, the writes off the words `keptOk`
names, the lanes `a'` at `848(%rsp)` after them. -/
theorem Rounds.of_frame (H : OpPre c) (P : LanesPre c la hk ks) {out : Nat} {w : List Nat × UInt64}
    {a : KeccakState} (R : Rounds c la hk ks lanes out w s a m) {L : List (Nat × Nat)} (hL : fwOk L = true)
    (hav : keptOk L = true) (hk0 : Kept m.dmem m'.dmem)
    (hs : SameOutside m.dmem m'.dmem (FrOff c L)) (hrsp : rspOf m' = c.R) (hdf : m'.df = false)
    (hr15 : reg m' .r15 = reg m .r15) {a' : KeccakState} (hlw : LanesW c m'.dmem a') :
    Rounds c la hk ks lanes out w s a' m' := by
  simp only [keptOk, Bool.and_eq_true] at hav
  obtain ⟨⟨⟨⟨⟨⟨h0, h64⟩, h1076⟩, h1312⟩, h1800⟩, h1792⟩, h2112⟩ := hav
  have keep : ∀ {o n v : Nat}, o + n ≤ 2800 → 0 < n → avoids L o n = true →
      WordAt m.dmem (c.R + BitVec.ofNat 64 o) n v →
      WordAt m'.dmem (c.R + BitVec.ofNat 64 o) n v := fun hon hn hA hw ↦
    word_of_frame H hs hon hn hA hw
  have sub : ∀ {o n o' n' : Nat}, avoids L o n = true → o ≤ o' → o' + n' ≤ o + n →
      avoids L o' n' = true := fun {o n o' n'} hA h1 h2 ↦ by
    simp only [Input.avoids, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hA ⊢
    intro q hq
    rcases hA q hq with h | h
    · exact .inl (by omega)
    · exact .inr (by omega)
  exact
    { toMidL := R.toMidL.of_frame H P hL h0 hk0 hs hrsp hdf hr15
      lanesW := hlw
      fpW := keep (by decide) (by decide) h64 R.fpW
      flagsW :=
        { w1312 := keep (by decide) (by decide) (sub h1312 (le_refl _) (by omega)) R.flagsW.w1312
          w1076 := keep (by decide) (by decide) (sub h1076 (le_refl _) (by omega)) R.flagsW.w1076
          w1080 := keep (by decide) (by decide) (sub h1076 (by omega) (by omega)) R.flagsW.w1080
          w1320 := keep (by decide) (by decide) (sub h1312 (by omega) (by omega)) R.flagsW.w1320
          outW := keep (by decide) (by decide) h1800 R.flagsW.outW }
      fit := R.fit
      nbump := R.nbump
      rowW := R.rowW.keep (fun o v h1 h2 ↦ keep (by omega) (by decide)
        (sub h2112 h1 (by omega))) fun v ↦ keep (o := 1792) (by decide) (by decide) h1792 }

/-- **The round constants are in memory** after a run from the handler's entry: they lie off its
writes, the rows' blocks and `keccak_steps`. -/
theorem rcAt_of {mo : Vector Nat 4} {tail b8 cap out : Nat} {x : Vector Nat 2}
    {flags : LeanVM.Semantics.KeccakFlags} (P : Pre c mo tail b8 cap out x flags la hk ks)
    (M : MidL c la hk ks lanes s m) : RcAt m.dmem := by
  obtain ⟨σ1, h1, tb1, hk', hop, hra, -⟩ := M.step
  have hmem : ((ProverAsm.Statement.Keccak.rcLabel, 192) : Label × Nat) ∈
      WalkMem.keccakRoLabels :=
      WalkMem.mem_keccakRo_own (by simp [WalkMem.keccakOwnRoLabels])
  obtain ⟨hnw, -, hb⟩ := P.consts.2 _ hmem
  have hRc : RcAt c.m0.dmem := P.consts.1.2.1
  intro i hi
  have hi' : i < 192 := by rwa [WalkMem.rcBytes_length] at hi
  obtain ⟨ho, hW, hseg, htb⟩ := hb i hi'
  have hin : InRange (addrOf ProverAsm.Statement.Keccak.rcLabel) 192
      (addrOf ProverAsm.Statement.Keccak.rcLabel + BitVec.ofNat 64 i) := inRange_off0 hi'
  have hoff : ∀ b ∈ (la, 24) :: rowBlocks c.rs ++ hk.block lanesBytes, NoWrap b.1 b.2 →
      ¬ InRange b.1 b.2 (addrOf ProverAsm.Statement.Keccak.rcLabel + BitVec.ofNat 64 i) :=
    fun b hb hnwb hpb ↦ not_inRange_of_apart' hnw hnwb (P.constsOff _ hmem b hb) hin hpb
  have hrows : ∀ b ∈ rowBlocks c.rs, NoWrap b.1 b.2 := fun b hb ↦ (hra.live b hb).2.2
  show m.dmem.get? (ProverAsm.Statement.TranscriptTier.rcAddr + BitVec.ofNat 64 i) = _
  rw [hop.keeps (p := ProverAsm.Statement.TranscriptTier.rcAddr + BitVec.ofNat 64 i)
    (by rw [hRc i hi]; rfl) ho hseg htb
    (fun h ↦ h.elim hW fun h ↦ hoff _ List.mem_cons_self P.lanes.noWrap h)
    (fun ⟨b, hb, hpb⟩ ↦ by
      rcases List.mem_append.1 hb with hb | hb
      · exact hoff b (List.mem_cons_of_mem _ (List.mem_append_left _ hb)) (hrows b hb) hpb
      · exact hoff b (List.mem_cons_of_mem _ (List.mem_append_right _ hb))
          (P.lanes.live b hb).2.2 hpb)]
  exact hRc i hi

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak
