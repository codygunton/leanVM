module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Writes
public import ProverX64V3Clmul.Execute.SegWalk.FrameAddress.Call
public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Frames

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64): the placed write's runtime calls

The placed write calls into the runtime (`malloc`, `free`, `GenericShunt::next`, `place_value`)
with the machine untouched. `PAt.call`: from `PAt` at `m`, the call's entry `m1` (RSP `R - 8`,
memory changed only in the handler's own writes), the callee's `RtPost` to `m2` with a gift `G` of
frame bytes among the handler's writes (which the runtime does not take) and of the temporary
blocks `old` it takes back, handing out the blocks `new`: `PAt` at `m2` with the temporary blocks
`T` but `old`, then `new`.

- `SegHeld.of_rt'`: the machine under a runtime that keeps its blocks live;
- `PAt.T_src`: a byte of `T` was the runtime's, unmapped or the entry's blocks' at the entry;
- `apart_of_handed`: a handed block is apart from a region of mapped bytes the runtime did not
  own.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open LeanVM LeanVM.Parameters LeanVM.Semantics
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow babyTable)
open ProverX64V3Clmul.Execute.WalkMem (lanesBytes)
open ProverX64V3Clmul.Execute.SegWalk.Arith (RowsOff)
open ProverX64V3Clmul.Execute.SegWalk.Loop (LanesStep)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart' isNone_of_kept not_isNone_of_isSome)

/-! ## The machine under a runtime that keeps its blocks -/

public section

variable [Kraken.Labels] {σ σ' : RtState} {sa : BitVec 64} {h : SegHdrs} {s : SegMem GPow}
  {pg : Nat → BitVec 64} {pgt ga : BitVec 64} {n : Nat} {gh : GPowHdr} {tb : Option GPowHdr}

/-- **The machine under a runtime that keeps the machine's blocks live** (its tables', its g-power
table's, `TABLE`'s) and owns no byte of its footprint it did not own: `SegHeld.of_rt` for a call
that may take back other blocks. -/
theorem SegHeld.of_rt' {d : DataMem} (H : SegHeld σ d sa h s pg pgt ga n gh tb)
    (hlive : ∀ b ∈ σ.live, (b ∈ segRegions sa ga pgt n pg h gh s.mem.g ∨
      ∃ x, tb = some x ∧ b ∈ x.blocks babyTable) → b ∈ σ'.live)
    (hown : ∀ p, Foot sa h s pg pgt ga n gh tb p → σ'.own p → σ.own p) :
    SegHeld σ' d sa h s pg pgt ga n gh tb :=
  { H with
    live := fun b hb ↦ ⟨hlive _ (H.live b hb).1 (.inl (mem_segRegions hb)), (H.live b hb).2⟩
    gLive := fun b hb ↦ ⟨hlive _ (H.gLive b hb).1 (.inl (by
        simp only [segRegions, List.mem_cons, List.mem_append]; tauto)), (H.gLive b hb).2⟩
    table := by
      have ht := H.table
      have hno : NotOwned σ' [(addrOf tableLabel, tableBytes)] := fun p ⟨r, hr, hin⟩ ho ↦ by
        rw [List.mem_singleton.1 hr] at hin
        exact ht.2.2.1 p ⟨_, List.mem_singleton_self _, hin⟩ (hown p (.inr (.inl (.inl hin))) ho)
      cases htb : tb with
      | none => rw [htb] at ht; exact ⟨ht.1, ht.2.1, hno, ht.2.2.2.1, ht.2.2.2.2⟩
      | some x =>
        rw [htb] at ht
        obtain ⟨hm, hnw, -, hgot, hw, hg, hw2, hbl, hdj, hco⟩ := ht
        exact ⟨hm, hnw, hno, hgot, hw, hg, hw2,
          fun b hb ↦ ⟨hlive _ (hbl b hb).1 (.inr ⟨x, htb, hb⟩), (hbl b hb).2⟩, hdj, hco⟩
    notOwned := fun p hp ho ↦ H.notOwned p hp (hown p (.inl hp) ho)
    empty := fun c hc ↦ by
      obtain ⟨h1, h2, h3, h4⟩ := H.empty c hc
      refine ⟨h1, h2, fun p ⟨r, hr, hin⟩ ho ↦ ?_, h4⟩
      rw [List.mem_singleton.1 hr] at hin
      exact h3 p ⟨_, List.mem_singleton_self _, hin⟩ (hown p (.inr (.inr ⟨c, hc, hin⟩)) ho) }

omit [Kraken.Labels] in
/-- **A block handed out of the runtime's or unmapped memory is apart from a region** of mapped
bytes the runtime did not own. -/
theorem apart_of_handed {S : Nat} {m m' : MachineData} {b x : Region}
    (hd : Handed S σ σ' (fun _ ↦ False) m m' b.1 b.2) (hb : 0 < b.2) (hx : NoWrap x.1 x.2)
    (hxp : 0 < x.2) (hxb : ∀ p, InRange x.1 x.2 p → ¬ σ.own p ∧ (m.dmem.get? p).isSome) :
    Apart b.1 b.2 x.1 x.2 :=
  apart_of_bytes hd.2.1 hx hb hxp fun p hpb hpx ↦ by
    obtain ⟨hno, hm⟩ := hxb p hpx
    rcases (handed_byte hd hpb).1 with h | h | h
    · exact hno h
    · exact not_isNone_of_isSome hm h
    · exact h

end

/-! ## `PAt` across a runtime call -/

public section

variable [Host] {c : OpCtx} {la : BitVec 64} {hk hk' : VecHdr} {ks : Array KeccakState}
  {lanes : KeccakState} {T : List Region} {σ1 σ2 : RtState} {h1 : SegHdrs}
  {s : SegMem GPow} {tb1 : Option GPowHdr} {m m1 m2 : MachineData}

/-- **A byte of `T` at the entry**: the runtime's, unmapped, or a byte of the machine's or the
rows' and `keccak_steps`' blocks then (the run handed `T` out, or `T` was among them). -/
theorem PAt.T_src (M : PAt c la hk ks lanes σ1 h1 s tb1 hk' T m) {p : BitVec 64}
    (hp : InRegions T p) :
    c.σ.own p ∨ (c.m0.dmem.get? p).isNone ∨ InRegions c.h.blocks p ∨
      InRegions (rowBlocks c.rs ++ hk.block lanesBytes) p := by
  obtain ⟨b, hb, hpb⟩ := hp
  rcases M.step.handed b (List.mem_append_right _ (List.mem_append_right _ hb)) with hbr | hd
  · rcases List.mem_append.1 hbr with hbr | hbr
    · exact .inr (.inr (.inl ⟨b, hbr, hpb⟩))
    · exact .inr (.inr (.inr ⟨b, hbr, hpb⟩))
  · rcases (handed_byte hd hpb).1 with h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))

omit [Host] in
/-- `scratchRet` depends on RSP alone. -/
theorem scratchRet_congr {m m' : MachineData} {S : Nat} (h : rspOf m = rspOf m') {p : BitVec 64} :
    scratchRet m S p ↔ scratchRet m' S p := by
  unfold scratchRet; rw [h]

/-- The `T` part of a list of temporary blocks, `old` taken back, `new` handed out. -/
abbrev tempsAfter (T old new : List Region) : List Region :=
  T.filter (fun b ↦ decide (b ∉ old)) ++ new

omit [Host] in
/-- Two distinct members of a pairwise apart list are apart. -/
theorem pairwise_apart' {l : List Region} (hl : l.Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2)
    {a b : Region} (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b) : Apart a.1 a.2 b.1 b.2 := by
  induction l with
  | nil => cases ha
  | cons x l ih =>
    rw [List.pairwise_cons] at hl
    rcases List.mem_cons.1 ha with ha | ha <;> rcases List.mem_cons.1 hb with hb | hb
    · exact absurd (ha.trans hb.symm) hne
    · rw [ha]
      exact hl.1 b hb
    · rw [hb]
      exact Or.symm (hl.1 a ha)
    · exact ih hl.2 ha hb

/-- **The machine's regions are not empty.** -/
theorem segRegions_pos {σ : RtState} {d : DataMem} {sa : BitVec 64} {h : SegHdrs}
    {s : SegMem GPow} {pg : Nat → BitVec 64} {pgt ga : BitVec 64} {n : Nat} {gh : GPowHdr}
    {tb : Option GPowHdr} (H : SegHeld σ d sa h s pg pgt ga n gh tb) :
    ∀ r ∈ segRegions sa ga pgt n pg h gh s.mem.g, 0 < r.2 := by
  intro r hr
  simp only [segRegions, List.cons_append, List.mem_cons, List.mem_append, pageRegs,
    List.mem_map, List.mem_range] at hr
  rcases hr with rfl | rfl | rfl | ((⟨i, -, rfl⟩ | hr) | hr)
  · show 0 < segBytes; decide
  · show 0 < gpowBytes; decide
  · show 0 < 8 * n; have := H.pagesPos; omega
  · show 0 < cellBytes * pageCells; decide
  · exact H.pos r hr
  · exact GPowAt.blocks_pos H.gpow H.inv hr

/-- **No frame byte is a byte of the callee's stack** at the call (RSP `R - 8`). -/
theorem frame_scratch_false (M : PAt c la hk ks lanes σ1 h1 s tb1 hk' T m)
    (hr1 : rspOf m1 = c.R - 8#64) {p : BitVec 64}
    (hf : InRange (frameReg c.R).1 (frameReg c.R).2 p) (h : scratch m1 c.S p) : False := by
  have hT1 := M.on.rt.1.1
  have hT2 := M.on.rt.1.2.1
  rw [M.rsp] at hT1 hT2
  have hnwF : NoWrap (frameReg c.R).1 (frameReg c.R).2 := M.frame.noWrap
  unfold scratch at h
  rw [hr1] at h
  have e8 : (c.R - 8#64).toNat = c.R.toNat - 8 :=
    ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)
  have e2 : (c.R - 8#64 - BitVec.ofNat 64 c.S).toNat = c.R.toNat - 8 - c.S := by
    rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by rw [e8]; omega), e8]
  have hnwS : NoWrap (c.R - 8#64 - BitVec.ofNat 64 c.S) c.S := by
    unfold NoWrap; rw [e2]; omega
  have h1 := (ProverX64V3Clmul.Runtime.inRange_iff hnwS).1 h
  have h2 := (ProverX64V3Clmul.Runtime.inRange_iff hnwF).1 hf
  simp only [frameReg] at h2
  rw [e2] at h1
  rw [e8] at h2
  omega

/-- A byte of the callee's stack at the call (RSP `R - 8`) is a byte of the handler's callees'
stack. -/
theorem scratch_ret (M : PAt c la hk ks lanes σ1 h1 s tb1 hk' T m) (hr1 : rspOf m1 = c.R - 8#64)
    {p : BitVec 64} (h : scratch m1 c.S p) : scratchRet m (c.S + 8) p := by
  rcases FrameAddress.scratch_W M.hframe hr1 h with h' | hf
  · exact h'
  · exact (frame_scratch_false M hr1 hf h).elim

/-- **The machine's regions are data memory.** -/
theorem segRegions_mapped {σ : RtState} {d : DataMem} {sa : BitVec 64} {h : SegHdrs}
    {s : SegMem GPow} {pg : Nat → BitVec 64} {pgt ga : BitVec 64} {n : Nat} {gh : GPowHdr}
    {tb : Option GPowHdr} (H : SegHeld σ d sa h s pg pgt ga n gh tb) :
    ∀ r ∈ segRegions sa ga pgt n pg h gh s.mem.g, Mapped d r.1 r.2 := by
  intro r hr
  simp only [segRegions, List.cons_append, List.mem_cons, List.mem_append] at hr
  rcases hr with rfl | rfl | rfl | ((hr | hr) | hr)
  · exact H.mapped _ List.mem_cons_self
  · exact H.mapped _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · exact H.mapped _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  · exact H.mapped _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)))
  · exact (H.live r hr).2.1
  · exact (H.gLive r hr).2.1

/-- **The placed write's state across a runtime call**: `PAt` at `m` (RSP `R`); the call's entry
`m1` (RSP `R - 8`), memory changed since `m` only in the handler's own writes; the callee's
`RtPost` to `m2` with a gift `G` of frame bytes among the handler's writes, off the rows' tables,
which the runtime does not take, and of the temporary blocks `old` it takes back (`LiveSwap`), the
blocks `new` handed out (not empty, apart); RSP `R`, the direction flag clear, R15 and the
segment's word kept: `PAt` at `m2` with the temporary blocks `tempsAfter T old new`. -/
theorem PAt.call (M : PAt c la hk ks lanes σ1 h1 s tb1 hk' T m)
    (hk1 : Kept m.dmem m1.dmem) {X : BitVec 64 → Prop} (hso1 : SameOutside m.dmem m1.dmem X)
    (hX : ∀ p, X p → OwnW c T p) (hr1 : rspOf m1 = c.R - 8#64)
    {G Gr : BitVec 64 → Prop} {old new : List Region} (hrt : RtPostRel c.rt c.S σ1 σ2 G Gr m1 m2) (hk12 : Kept m1.dmem m2.dmem)
    (hGr : ∀ p, Gr p → G p)
    (hG : ∀ p, G p → (InRange (frameReg c.R).1 (frameReg c.R).2 p ∧ fw c p ∧
      ¬ rowsArea c.R p) ∨ InRegions old p)
    (hGo : ∀ p, G p → InRange (frameReg c.R).1 (frameReg c.R).2 p → ¬ σ2.own p)
    (hold : ∀ b ∈ old, b ∈ T) (hls : LiveSwap σ1 σ2 old new)
    (hnew : ∀ b ∈ new, Handed c.S σ1 σ2 (fun _ ↦ False) m1 m2 b.1 b.2 ∧ 0 < b.2)
    (hnd : Disjoint new)
    (hrsp : rspOf m2 = c.R) (hdf : m2.df = false) (hr15 : reg m2 .r15 = reg m .r15)
    (hsegW : WordAt m2.dmem c.R 8 c.sa.toNat) (hhk : HoleKept m1 m2) :
    PAt c la hk ks lanes σ2 h1 s tb1 hk' (tempsAfter T old new) m2 := by
  have HF := M.hframe
  have hla1 := M.on.rt.2.2.1
  have hR0 := M.entry.1
  have hrsp0 : rspOf m = rspOf c.m0 := M.rsp.trans hR0.symm
  have hk02 : Kept m.dmem m2.dmem := fun p hp ↦ hk12 p (hk1 p hp)
  have hH := M.on.held
  -- `T`'s blocks and bytes.
  have hTL : ∀ {b : Region}, b ∈ T → b ∈ (la, 24) :: hk'.block lanesBytes ++ T :=
    fun hb ↦ List.mem_append_right _ hb
  have oldT : ∀ p, InRegions old p → InRegions T p := fun p ⟨b, hb, hpb⟩ ↦ ⟨b, hold b hb, hpb⟩
  have Tpos : ∀ b ∈ T, 0 < b.2 := M.tempsPos
  -- A region of `PAt`'s list, off the callee's stack.
  have Lstk : ∀ b ∈ (la, 24) :: hk'.block lanesBytes ++ T, ∀ p, InRange b.1 b.2 p →
      ¬ scratchRet m (c.S + 8) p := fun b hb p hp hs ↦ by
    have hstk : NoWrap (rspOf m - BitVec.ofNat 64 (c.S + 8)) (c.S + 8 + 8) :=
      ProverX64V3Clmul.Execute.SegWalk.stack_noWrap M.on.rt.1
    refine not_inRange_of_apart' (M.mapped b hb).2.1 hstk ?_ hp hs
    rw [hrsp0, stack_eq hR0]
    exact M.off.stack b hb
  -- Memory kept from `m` to `m2`.
  have keep2 : ∀ p, ¬ OwnW c T p → ¬ σ1.own p → ¬ scratchRet m (c.S + 8) p → ¬ G p →
      (m.dmem.get? p).isSome → m2.dmem.get? p = m.dmem.get? p := fun p h1 h2 h3 h4 h5 ↦
    (hrt.2.2.2.1 p (by
      rintro (h | h | h | h)
      · exact h2 h
      · exact h3 (scratch_ret M hr1 h)
      · exact h4 h
      · exact not_isNone_of_isSome (hk1 p h5) h)).trans (hso1 p fun hx ↦ h1 (hX p hx))
  have notG : ∀ p, G p → ¬ (¬ InRange (frameReg c.R).1 (frameReg c.R).2 p ∧ ¬ InRegions T p) :=
    fun p hp ⟨h1, h2⟩ ↦ by
      rcases hG p hp with ⟨hf, -⟩ | ho
      · exact h1 hf
      · exact h2 (oldT p ho)
  -- The frame of the writes and the call.
  have hXown : ∀ p, X p → ¬ σ1.own p := fun p hp ↦ by
    rcases hX p hp with ⟨hf, -⟩ | ⟨b, hb, hpb⟩
    · exact M.frame.notOwned p ⟨_, List.mem_singleton_self _, hf⟩
    · exact M.L_not_own (hTL hb) hpb
  have hXgot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ X (gotAddr l + BitVec.ofNat 64 i) := by
    intro l hl i hi hp
    rcases hX _ hp with ⟨hf, -⟩ | ⟨b, hb, hpb⟩
    · exact M.frame.got l hl i hi hf
    · exact M.on.rt.2.2.2.2.1.2.1 b (M.live b (List.mem_append_right _ hb)).1 l hl i hi hpb
  have F01 : ProverX64V3Clmul.KeccakGkr.Frame c.rt σ1 σ1 X (fun _ ↦ False) m m1 :=
    Frame.of_safe M.on.rt.2.1 hla1 M.on.rt.2.2.2.2.1 hk1 hso1 hXown hXgot
  have F02 := ProverX64V3Clmul.KeccakGkr.Frame.trans F01
    (ProverX64V3Clmul.KeccakGkr.Frame.of_postRel hrt hGr)
  have F02a : ProverX64V3Clmul.KeccakGkr.Frame c.rt σ1 σ2
      (fun p ↦ (X p ∨ scratch m1 c.S p) ∨ (G p ∧ InRange (frameReg c.R).1 (frameReg c.R).2 p))
      (fun p ↦ InRegions old p ∨ (G p ∧ InRange (frameReg c.R).1 (frameReg c.R).2 p)) m m2 := by
    refine ProverX64V3Clmul.KeccakGkr.Frame.mono F02 (fun p hp ↦ Or.inl hp) fun p hp ↦ ?_
    rcases hp with hp | hp
    · exact hp.elim
    · rcases hG p hp with ⟨hf, -⟩ | ho
      · exact Or.inr ⟨hp, hf⟩
      · exact Or.inl ho
  have F02b : ProverX64V3Clmul.KeccakGkr.Frame c.rt σ1 σ2
      (fun p ↦ (X p ∨ scratch m1 c.S p) ∨ (G p ∧ InRange (frameReg c.R).1 (frameReg c.R).2 p))
      (InRegions old) m m2 :=
    ProverX64V3Clmul.KeccakGkr.Frame.giftW F02a hk02 (fun p hp ↦ Or.inr hp)
      fun p ho hp ↦ (hGo p hp.1 hp.2 ho).elim
  -- The machine's footprint, kept, none of `σ2`'s.
  have footKept : ∀ p, Foot c.sa h1 s c.pg c.pgt c.ga c.n c.gh tb1 p →
      m2.dmem.get? p = m.dmem.get? p := fun p hp ↦ by
    obtain ⟨ho, hsr, hm⟩ := M.on.foot hp
    refine keep2 p (fun h ↦ ?_) ho hsr (fun hg ↦ ?_) hm
    · rcases h with ⟨hf, -⟩ | hT
      · exact foot_not_frame hH M.frame hp hf
      · exact M.T_not_foot hT hp
    · rcases hG p hg with ⟨hf, -⟩ | ho'
      · exact foot_not_frame hH M.frame hp hf
      · exact M.T_not_foot (oldT p ho') hp
  have Tnot : ∀ b ∈ T, b ∉ old → True := fun _ _ _ ↦ trivial
  -- A block of `T` is none of the machine's regions or `TABLE`'s blocks.
  have TnotSeg : ∀ b ∈ T, ∀ r ∈ segRegions c.sa c.ga c.pgt c.n c.pg h1 c.gh s.mem.g, b ≠ r :=
    fun b hb r hr he ↦ by
      have := apart_self_pos (he ▸ M.off.seg b (hTL hb) r hr)
      subst he
      have := Tpos b hb
      omega
  have TnotTab : ∀ b ∈ T, ∀ x, tb1 = some x → ∀ q ∈ x.blocks babyTable, b ≠ q :=
    fun b hb x hx q hq he ↦ by
      have := apart_self_pos (he ▸ (M.off.table b (hTL hb)).2 x hx q hq)
      subst he
      have := Tpos b hb
      omega
  have liveKeep : ∀ b ∈ σ1.live, b ∉ old → b ∈ σ2.live := fun b hb hno ↦
    (hls b).2 (.inl ⟨hb, hno⟩)
  have hH2 : SegHeld σ2 m2.dmem c.sa h1 s c.pg c.pgt c.ga c.n c.gh tb1 :=
    SegHeld.of_rt' (hH.agree hk02 footKept) (fun b hb hm ↦ liveKeep b hb fun ho ↦ by
      rcases hm with hm | ⟨x, hx, hq⟩
      · exact TnotSeg b (hold b ho) b hm rfl
      · exact TnotTab b (hold b ho) x hx b hq rfl)
      fun p hp ho ↦ by
        rcases hrt.2.2.2.2.1 p ho with h | h | h
        · exact h
        · exact absurd h (not_isNone_of_isSome (hk1 p (M.on.foot hp).2.2))
        · exfalso
          rcases hG p h with ⟨hf, -⟩ | ho'
          · exact foot_not_frame hH M.frame hp hf
          · exact M.T_not_foot (oldT p ho') hp
  have hla2 : LiveApart σ2 m2.dmem := hrt.2.2.1
  have hTmem : ∀ {b : Region}, b ∈ tempsAfter T old new ↔ (b ∈ T ∧ b ∉ old) ∨ b ∈ new := by
    intro b
    simp only [tempsAfter, List.mem_append, List.mem_filter, decide_eq_true_eq]
  -- A block of `T` is none of the machine's, the rows', `keccak_steps`' or `TABLE`'s new ones.
  have TnotOther : ∀ b ∈ T, b ∉ h1.blocks ∧ b ∉ rowBlocks c.rs ∧ b ∉ hk'.block lanesBytes ∧
      b ∉ tableNew c.tb tb1 := fun b hb ↦ by
    have hp := Tpos b hb
    refine ⟨fun h ↦ TnotSeg b hb b (mem_segRegions h) rfl, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
    · have := apart_self_pos (M.tempsApart b hb b (List.mem_append_right _ h)); omega
    · have := apart_self_pos (M.tempsApart b hb b
        (List.mem_append_left _ (List.mem_cons_of_mem _ h))); omega
    · have := apart_self_pos (M.step.apart b
        (List.mem_append_right _ hb) b (List.mem_append_right _ h)); omega
  -- A block of `T` live at the entry is one of the entry's.
  have TentryLive : ∀ b ∈ T, b ∈ c.σ.live → b ∈ c.h.blocks ++ (rowBlocks c.rs ++ hk.block lanesBytes) :=
    fun b hb hl ↦ by
      by_contra hne
      have hp := Tpos b hb
      have hb0 : InRange b.1 b.2 b.1 := by simpa using inRange_off0 (b := b.1) (i := 0) hp
      have hlb := M.entry.2.1
      rcases M.T_src ⟨b, hb, hb0⟩ with h | h | ⟨q, hq, hpq⟩ | ⟨q, hq, hpq⟩
      · exact not_own_of_live hlb hl hb0 h
      · have hm : (c.m0.dmem.get? b.1).isSome := by simpa using (hlb.2.2 b hl).1 0 hp
        exact not_isNone_of_isSome hm h
      · have hql := (M.entry.2.2 q hq).1
        have hap := pairwise_apart' hlb.2.1 hl hql fun he ↦ hne (he ▸ List.mem_append_left _ hq)
        exact not_inRange_of_apart' (hlb.2.2 b hl).2.1 (hlb.2.2 q hql).2.1 hap hb0 hpq
      · have hql := M.rbLive q hq
        have hap := pairwise_apart' hlb.2.1 hl hql fun he ↦ hne (he ▸ List.mem_append_right _ hq)
        exact not_inRange_of_apart' (hlb.2.2 b hl).2.1 (hlb.2.2 q hql).2.1 hap hb0 hpq
  have memL : ∀ {b : Region}, b ∈ h1.blocks ++ (rowBlocks c.rs ++ hk'.block lanesBytes ++
      tempsAfter T old new) ++ tableNew c.tb tb1 ↔ b ∈ h1.blocks ∨ b ∈ rowBlocks c.rs ∨
      b ∈ hk'.block lanesBytes ∨ (b ∈ T ∧ b ∉ old) ∨ b ∈ new ∨ b ∈ tableNew c.tb tb1 := by
    intro b; simp only [List.mem_append, hTmem, or_assoc]
  have memL0 : ∀ {b : Region}, b ∈ h1.blocks ++ (rowBlocks c.rs ++ hk'.block lanesBytes ++ T) ++
      tableNew c.tb tb1 ↔ b ∈ h1.blocks ∨ b ∈ rowBlocks c.rs ∨ b ∈ hk'.block lanesBytes ∨
      b ∈ T ∨ b ∈ tableNew c.tb tb1 := by
    intro b; simp only [List.mem_append, or_assoc]
  have memR : ∀ {b : Region}, b ∈ h1.blocks ++ (rowBlocks c.rs ++ hk'.block lanesBytes ++
      tempsAfter T old new) → b ∈ new ∨
        (b ∈ h1.blocks ++ (rowBlocks c.rs ++ hk'.block lanesBytes ++ T) ∧ b ∉ old) := by
    intro b hb
    simp only [List.mem_append, hTmem, or_assoc] at hb
    rcases hb with h | h | h | ⟨h, hno⟩ | h
    · exact .inr ⟨List.mem_append_left _ h, fun ho ↦ (TnotOther b (hold b ho)).1 h⟩
    · exact .inr ⟨List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ h)),
        fun ho ↦ (TnotOther b (hold b ho)).2.1 h⟩
    · exact .inr ⟨List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ h)),
        fun ho ↦ (TnotOther b (hold b ho)).2.2.1 h⟩
    · exact .inr ⟨List.mem_append_right _ (List.mem_append_right _ h), hno⟩
    · exact .inl h
  have hstep : OpStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb
      (fun p ↦ c.W p ∨ InRange la 24 p) (rowBlocks c.rs ++ hk.block lanesBytes) σ2 h1 s tb1
      (rowBlocks c.rs ++ hk'.block lanesBytes ++ tempsAfter T old new) c.m0 m2 := by
    refine {
      frame := ProverX64V3Clmul.Execute.SegWalk.Frame.mono_src
        (ProverX64V3Clmul.KeccakGkr.Frame.trans M.step.frame F02b) (fun p hp ↦ ?_) (fun p hp ↦ ?_)
      held := hH2
      g := M.step.g
      table := M.step.table
      live := fun b ↦ ?_
      handed := fun b hb ↦ ?_
      tableHanded := fun b hb ↦ ?_
      empty := M.step.empty
      apart := fun b hb r hr ↦ ?_
      hole := M.step.hole.trans ((HoleKept.of_sameOutside hso1 fun p hp ↦ by
        rcases hX p hp with ⟨hf, -⟩ | ⟨b, hb, hpb⟩
        · exact mapped_byte M.frame.mapped hf
        · exact mapped_byte (M.mapped b (hTL hb)).1 hpb).trans hhk) }
    · -- the writes
      rcases hp with hp | (hp | hp) | ⟨-, hf⟩
      · exact .inl hp
      · rcases hX p hp with ⟨hf, -⟩ | hT
        · exact .inl (.inr (.inr (.inl (.inl (.inr hf)))))
        · rcases M.T_src hT with h | h | h | h
          · exact .inr (.inl h)
          · exact .inr (.inr h)
          · exact .inl (.inl (.inr (.inl h)))
          · exact .inl (.inr (.inr (.inr h)))
      · exact .inl (.inr (.inr (.inl (.inl (.inl
          ((scratchRet_congr hrsp0).1 (scratch_ret M hr1 hp)))))))
      · exact .inl (.inr (.inr (.inl (.inl (.inr hf)))))
    · -- the gifts
      rcases hp with hp | hp
      · exact .inl hp
      · rcases M.T_src (oldT p hp) with h | h | h | h
        · exact .inr (.inl h)
        · exact .inr (.inr h)
        · exact .inl (.inl h)
        · exact .inl (.inr h)
    · -- the live blocks
      rw [hls b, M.step.live b, memL0, memL]
      constructor
      · rintro (⟨(⟨hl, hnE⟩ | h | h | h | h | h), hno⟩ | hn)
        · exact .inl ⟨hl, hnE⟩
        · exact .inr (.inl h)
        · exact .inr (.inr (.inl h))
        · exact .inr (.inr (.inr (.inl h)))
        · exact .inr (.inr (.inr (.inr (.inl ⟨h, hno⟩))))
        · exact .inr (.inr (.inr (.inr (.inr (.inr h)))))
        · exact .inr (.inr (.inr (.inr (.inr (.inl hn)))))
      · rintro (⟨hl, hnE⟩ | h | h | h | ⟨h, hno⟩ | hn | h)
        · exact .inl ⟨.inl ⟨hl, hnE⟩, fun ho ↦ hnE (TentryLive b (hold b ho) hl)⟩
        · exact .inl ⟨.inr (.inl h), fun ho ↦ (TnotOther b (hold b ho)).1 h⟩
        · exact .inl ⟨.inr (.inr (.inl h)), fun ho ↦ (TnotOther b (hold b ho)).2.1 h⟩
        · exact .inl ⟨.inr (.inr (.inr (.inl h))), fun ho ↦ (TnotOther b (hold b ho)).2.2.1 h⟩
        · exact .inl ⟨.inr (.inr (.inr (.inr (.inl h)))), hno⟩
        · exact .inr hn
        · exact .inl ⟨.inr (.inr (.inr (.inr (.inr h)))), fun ho ↦ (TnotOther b (hold b ho)).2.2.2 h⟩
    · -- the blocks handed out
      rcases memR hb with hn | ⟨hb', hno⟩
      · refine .inr ⟨(hnew b hn).1.1, (hnew b hn).1.2.1, fun i hi ↦ ?_⟩
        obtain ⟨hsrc, hno2, hsr⟩ := (hnew b hn).1.2.2 i hi
        have hsrc' : σ1.own (b.1 + BitVec.ofNat 64 i) ∨
            (m1.dmem.get? (b.1 + BitVec.ofNat 64 i)).isNone := hsrc.imp_right fun h ↦ h.elim id False.elim
        refine ⟨?_, hno2, fun hs ↦ ?_⟩
        · rcases hsrc' with h | h
          · exact M.step.frame.2.2.2.2.1 _ h
          · exact (M.step.frame.none_at (isNone_of_kept hk1 h)).elim (·.imp_right .inr) (.inr ∘ .inl)
        · obtain ⟨hm, hno', -⟩ := FrameAddress.out_window M.hframe hr1
            ((scratchRet_congr hrsp0).2 hs) hsr
          rcases hsrc' with h | h
          · exact hno' h
          · exact not_isNone_of_isSome (hk1 _ hm) h
      · refine (M.step.handed b hb').imp_right fun hd ↦ handed_later hd (fun i hi ↦ hk02 _ (hd.1 i hi)) fun p hp ↦ ?_
        exact not_own_of_live hla2 (liveKeep b ((M.step.live b).2
          (.inr (List.mem_append_left _ hb'))) hno) hp
    · -- `TABLE`'s new blocks
      refine handed_later (M.step.tableHanded b hb) (fun i hi ↦ hk02 _ ((M.step.tableHanded b hb).1 i hi)) fun p hp ↦ ?_
      refine not_own_of_live hla2 (liveKeep b ((M.step.live b).2 (.inr (List.mem_append_right _ hb)))
        fun ho ↦ (TnotOther b (hold b ho)).2.2.2 hb) hp
    · -- the run's blocks apart from the machine's and `TABLE`'s new ones
      have hrnw : NoWrap r.1 r.2 ∧ 0 < r.2 ∧ ∀ p, InRange r.1 r.2 p →
          ¬ σ1.own p ∧ (m1.dmem.get? p).isSome := by
        rcases List.mem_append.1 hr with hr | hr
        · have hl := hH.live r hr
          exact ⟨hl.2.2, hH.pos r hr, fun p hp ↦
            ⟨not_own_of_live hla1 hl.1 hp, hk1 p (mapped_byte hl.2.1 hp)⟩⟩
        · obtain ⟨-, x, hx, hrx⟩ := mem_tableNew hr
          have hl := (hla1.2.2 r ((M.step.live r).2 (.inr (List.mem_append_right _ hr))))
          have ht := hH.table
          rw [hx] at ht
          exact ⟨hl.2.1, tableBlocks_pos ht.2.2.2.2.2.1 r hrx, fun p hp ↦
            ⟨not_own_of_live hla1 ((M.step.live r).2 (.inr (List.mem_append_right _ hr))) hp,
              hk1 p (mapped_byte hl.1 hp)⟩⟩
      have hmem : b ∈ new ∨ b ∈ rowBlocks c.rs ++ hk'.block lanesBytes ++ T := by
        simp only [List.mem_append, hTmem, or_assoc] at hb
        rcases hb with h | h | ⟨h, -⟩ | h
        · exact .inr (List.mem_append_left _ (List.mem_append_left _ h))
        · exact .inr (List.mem_append_left _ (List.mem_append_right _ h))
        · exact .inr (List.mem_append_right _ h)
        · exact .inl h
      rcases hmem with hn | hb'
      · exact apart_of_handed (hnew b hn).1 (hnew b hn).2 hrnw.1 hrnw.2.1 hrnw.2.2
      · exact M.step.apart b hb' r hr
  -- Bytes kept from `m` to `m2`, off the callee's stack.
  have keepS : ∀ p, ¬ OwnW c T p → ¬ σ1.own p → ¬ scratch m1 c.S p → ¬ G p →
      (m.dmem.get? p).isSome → m2.dmem.get? p = m.dmem.get? p := fun p h1 h2 h3 h4 h5 ↦
    (hrt.2.2.2.1 p (by
      rintro (h | h | h | h)
      · exact h2 h
      · exact h3 h
      · exact h4 h
      · exact not_isNone_of_isSome (hk1 p h5) h)).trans (hso1 p fun hx ↦ h1 (hX p hx))
  have frameNS : ∀ p, InRange (frameReg c.R).1 (frameReg c.R).2 p → ¬ scratch m1 c.S p :=
    fun p hf hs ↦ frame_scratch_false M hr1 hf hs
  -- A byte of a region of `PAt`'s list, not owned after the call, if none of `old`'s.
  have Lnot2 : ∀ b ∈ (la, 24) :: hk'.block lanesBytes ++ T, b ∉ old → ∀ p, InRange b.1 b.2 p →
      ¬ σ2.own p ∧ ¬ G p := fun b hb hno p hp ↦ by
    have hnw := (M.mapped b hb).2.1
    have notG : ¬ G p := fun hg ↦ by
      rcases hG p hg with ⟨hf, -⟩ | ⟨q, hq, hpq⟩
      · exact not_inRange_of_apart' hnw M.frame.noWrap (M.off.frame b hb) hp hf
      · have hqT := hold q hq
        have hqnw := (M.mapped q (hTL hqT)).2.1
        rcases List.mem_append.1 hb with hb' | hbT
        · exact not_inRange_of_apart' hqnw hnw (M.tempsApart q hqT b (List.mem_append_left _ hb'))
            hpq hp
        · have hne : b ≠ q := fun he ↦ hno (he ▸ hq)
          exact not_inRange_of_apart' hnw hqnw (pairwise_apart' M.tempsDisj.2 hbT hqT hne) hp hpq
    refine ⟨fun ho ↦ ?_, notG⟩
    rcases hrt.2.2.2.2.1 p ho with h | h | h
    · exact M.L_not_own hb hp h
    · exact not_isNone_of_isSome (hk1 p (mapped_byte (M.mapped b hb).1 hp)) h
    · exact notG h
  -- A byte of a region of `PAt`'s list kept, if none of `old`'s.
  have Lkeep : ∀ b ∈ (la, 24) :: hk'.block lanesBytes, ∀ p, InRange b.1 b.2 p →
      m2.dmem.get? p = m.dmem.get? p := fun b hb p hp ↦ by
    have hbL : b ∈ (la, 24) :: hk'.block lanesBytes ++ T := List.mem_append_left _ hb
    have hno : b ∉ old := fun ho ↦ by
      have hbT := hold b ho
      have := apart_self_pos (M.tempsApart b hbT b (List.mem_append_left _ hb))
      have := Tpos b hbT
      omega
    exact keepS p (M.lanes_not_ownW hb hp) (M.L_not_own hbL hp)
      (fun h ↦ Lstk b hbL p hp (scratch_ret M hr1 h)) (Lnot2 b hbL hno p hp).2
      (mapped_byte (M.mapped b hbL).1 hp)
  -- A new block's bytes.
  have newSrc : ∀ b ∈ new, ∀ p, InRange b.1 b.2 p → σ1.own p ∨ (m1.dmem.get? p).isNone :=
    fun b hb p hp ↦ ((handed_byte (hnew b hb).1 hp).1).imp_right fun h ↦ h.elim id False.elim
  have newApart : ∀ b ∈ new, ∀ x : Region, NoWrap x.1 x.2 → 0 < x.2 →
      (∀ p, InRange x.1 x.2 p → ¬ σ1.own p ∧ (m.dmem.get? p).isSome) → Apart b.1 b.2 x.1 x.2 :=
    fun b hb x hnw hpos hx ↦ apart_of_handed (hnew b hb).1 (hnew b hb).2 hnw hpos fun p hp ↦
      ⟨(hx p hp).1, hk1 p (hx p hp).2⟩
  have hlaO : ∀ p, InRange la 24 p → ¬ σ1.own p ∧ (m.dmem.get? p).isSome := fun p hp ↦
    ⟨M.L_not_own (List.mem_append_left _ List.mem_cons_self) hp, mapped_byte M.laMapped.1 hp⟩
  have liveO : ∀ b ∈ σ1.live, ∀ p, InRange b.1 b.2 p → ¬ σ1.own p ∧ (m.dmem.get? p).isSome :=
    fun b hb p hp ↦ ⟨not_own_of_live hla1 hb hp, mapped_byte (hla1.2.2 b hb).1 hp⟩
  have hrt2 : RtPre c.rt (c.S + 8) σ2 m2 :=
    ProverX64V3Clmul.KeccakGkr.RtPre.at_frame (j := 0) M.on.rt F02b
      (fun p ⟨b, hb, hpb⟩ ↦ Lstk b (hTL (hold b hb)) p hpb)
      (by rw [hrsp, M.rsp]; exact (BitVec.sub_zero _).symm)
  have hOn2 : SegOn c.rt (c.S + 8) σ2 c.sa h1 s c.pg c.pgt c.ga c.n c.gh tb1 m2 :=
    SegOn.of_rt M.on hrt2 (by rw [hrsp, M.rsp]) hdf hH2 fun p hp ↦ by
      obtain ⟨x, hx, hxm, hca, -⟩ := M.on.ro hp
      have hno : ¬ σ1.own p := fun ho ↦ hca.2.2 _ hx
        (by rwa [ProverX64V3Clmul.Execute.SegWalk.base_off])
      have hnsr : ¬ scratchRet m (c.S + 8) p := fun hs ↦ not_inRange_of_apart' hca.1
        (ProverX64V3Clmul.Execute.SegWalk.stack_noWrap M.on.rt.1) hca.2.1 hx hs
      have hnG : ¬ G p := fun hg ↦ by
        rcases hG p hg with ⟨hf, -⟩ | ho
        · exact W_ro HF (p := p) (.inr hf) hp
        · exact M.tempsRo p hp (oldT p ho)
      have hm : (m.dmem.get? p).isSome := mapped_byte hxm hx
      refine ⟨fun ho ↦ ?_, keepS p (fun h ↦ ?_) hno (fun h ↦ hnsr (scratch_ret M hr1 h)) hnG hm⟩
      · rcases hrt.2.2.2.2.1 p ho with h | h | h
        · exact hno h
        · exact not_isNone_of_isSome (hk1 p hm) h
        · exact hnG h
      · rcases h with ⟨hf, -⟩ | hT
        · exact W_ro HF (p := p) (.inr hf) hp
        · exact M.tempsRo p hp hT
  -- The rows' bytes kept.
  have rowsKeep : ∀ p, rowsArea c.R p ∨ InRegions (rowBlocks c.rs) p →
      m2.dmem.get? p = m.dmem.get? p := fun p hp ↦ by
    rcases hp with ha | ⟨b, hb, hpb⟩
    · have hf := Arith.rowsArea_frame ha
      refine keepS p (M.rows_not_ownW (.inl ha))
        (M.frame.notOwned p ⟨_, List.mem_singleton_self _, hf⟩) (frameNS p hf) (fun hg ↦ ?_)
        (mapped_byte M.frame.mapped hf)
      rcases hG p hg with ⟨-, -, hna⟩ | ho
      · exact hna ha
      · exact M.T_not_frame (oldT p ho) hf
    · have hl := M.rows.live b hb
      have hstk : NoWrap (rspOf m - BitVec.ofNat 64 (c.S + 8)) (c.S + 8 + 8) :=
        ProverX64V3Clmul.Execute.SegWalk.stack_noWrap M.on.rt.1
      refine keepS p (M.rows_not_ownW (.inr ⟨b, hb, hpb⟩)) (not_own_of_live hla1 hl.1 hpb)
        (fun hs ↦ not_inRange_of_apart' hl.2.2 hstk (by
          rw [hrsp0, stack_eq hR0]; exact M.rowsOff.stack b hb) hpb (scratch_ret M hr1 hs))
        (fun hg ↦ ?_) (mapped_byte hl.2.1 hpb)
      rcases hG p hg with ⟨hf, -⟩ | ⟨q, hq, hpq⟩
      · exact not_inRange_of_apart' hl.2.2 M.frame.noWrap (M.rows.frame b hb) hpb hf
      · have hqT := hold q hq
        exact not_inRange_of_apart' (M.mapped q (hTL hqT)).2.1 hl.2.2
          (M.tempsApart q hqT b (List.mem_append_right _ hb)) hpq hpb
  have rowsLive : ∀ b ∈ rowBlocks c.rs, b ∈ σ2.live := fun b hb ↦
    liveKeep b (M.rows.live b hb).1 fun ho ↦ (TnotOther b (hold b ho)).2.1 hb
  -- The new blocks off the handler's writes and the machine.
  have newOff : ∀ b ∈ new, BlocksOff c σ2 h1 s tb1 [b] := fun b hb ↦ by
    have hd := (hnew b hb).1
    have hpos := (hnew b hb).2
    have hstk : NoWrap (c.R - 8#64 - BitVec.ofNat 64 c.S) (c.S + 16) := by
      have := ProverX64V3Clmul.Execute.SegWalk.stack_noWrap M.on.rt.1
      rwa [hrsp0, stack_eq hR0] at this
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx r hr ↦ ?_, fun x hx e he ↦ ?_,
      fun x hx ↦ ⟨?_, fun y hy q hq ↦ ?_⟩, fun p ⟨x, hx, hp⟩ ho ↦ ?_⟩ <;>
      obtain rfl := List.mem_singleton.1 hx
    · exact newApart x hb _ M.frame.noWrap (by show 0 < frameRegBytes; decide) fun p hp ↦
        ⟨M.frame.notOwned p ⟨_, List.mem_singleton_self _, hp⟩, mapped_byte M.frame.mapped hp⟩
    · refine apart_of_bytes (x := x) (b := (c.R - 8#64 - BitVec.ofNat 64 c.S, c.S + 16)) hd.2.1
        hstk hpos (by show 0 < c.S + 16; omega) fun p hpb hps ↦ ?_
      have hs : scratchRet m (c.S + 8) p := by
        unfold scratchRet; rw [hrsp0, stack_eq hR0]; exact hps
      by_cases hs1 : scratchRet m1 c.S p
      · exact (handed_byte hd hpb).2.2 hs1
      · obtain ⟨hm, hno, -⟩ := FrameAddress.out_window M.hframe hr1
          ((scratchRet_congr hrsp0).2 ((scratchRet_congr hrsp0).1 hs)) hs1
        rcases newSrc x hb p hpb with h | h
        · exact hno h
        · exact not_isNone_of_isSome (hk1 p hm) h
    · refine newApart x hb r (hH.disj.1 r hr) (segRegions_pos hH r hr) fun p hp ↦
        ⟨hH.notOwned p ⟨r, hr, hp⟩, mapped_byte (segRegions_mapped hH r hr) hp⟩
    · obtain ⟨hnw, hm, hno, -⟩ := hH.empty e he
      exact newApart x hb (e, 16) hnw (show 0 < 16 by decide) fun p hp ↦
        ⟨hno p ⟨_, List.mem_singleton_self _, hp⟩, mapped_byte hm hp⟩
    · have ht := hH.table
      exact newApart x hb _ ht.2.1 (by show 0 < tableBytes; decide) fun p hp ↦
        ⟨ht.2.2.1 p ⟨_, List.mem_singleton_self _, hp⟩, mapped_byte ht.1 hp⟩
    · have ht := hH.table
      rw [hy] at ht
      have hl := ht.2.2.2.2.2.2.2.1 q hq
      exact newApart x hb q (ht.2.2.2.2.2.2.2.2.1.1 q (List.mem_cons_of_mem _ hq))
        (tableBlocks_pos ht.2.2.2.2.2.1 q hq) (liveO q hl.1)
    · exact not_own_of_live hla2 ((hls x).2 (.inr hb)) hp ho
  refine {
    rsp := hrsp
    df := hdf
    keep := fun p hp hfw ↦ (keepS p (fun h ↦ h.elim (fun h ↦ hfw h.2.1) fun hT ↦
        M.T_not_frame hT hp) (M.frame.notOwned p ⟨_, List.mem_singleton_self _, hp⟩)
        (frameNS p hp) (fun hg ↦ (hG p hg).elim (fun h ↦ hfw h.2.1)
          fun ho ↦ M.T_not_frame (oldT p ho) hp) (mapped_byte M.frame.mapped hp)).trans
      (M.keep p hp hfw)
    r15 := hr15.trans M.r15
    step := hstep
    rows := M.rows.agree rowsKeep rowsLive
    on := hOn2
    frame := { M.frame with
      mapped := ProverX64V3Clmul.Execute.SegWalk.Mapped.kept M.frame.mapped hk02
      notOwned := fun p hp ho ↦ by
        obtain ⟨r, hr, hin⟩ := hp
        rw [List.mem_singleton.1 hr] at hin
        rcases hrt.2.2.2.2.1 p ho with h | h | h
        · exact M.frame.notOwned p ⟨_, List.mem_singleton_self _, hin⟩ h
        · exact not_isNone_of_isSome (hk1 p (mapped_byte M.frame.mapped hin)) h
        · exact hGo p h hin ho }
    lookups := M.lookups
    rowsOff := M.rowsOff
    lanes := lanesStep_agree M.lanes fun p hp ↦ by
      rcases hp with hp | ⟨b, hb, hpb⟩
      · exact Lkeep _ List.mem_cons_self p hp
      · exact Lkeep b (List.mem_cons_of_mem _ hb) p hpb
    live := fun b hb ↦ ?_
    laMapped := ⟨ProverX64V3Clmul.Execute.SegWalk.Mapped.kept M.laMapped.1 hk02, M.laMapped.2⟩
    off := ?_
    lanesRows := M.lanesRows
    tempsApart := fun b hb r hr ↦ ?_
    tempsDisj := ?_
    tempsPos := fun b hb ↦ (hTmem.1 hb).elim (fun h ↦ Tpos b h.1) fun h ↦ (hnew b h).2
    tempsRo := fun p hp ⟨b, hb, hpb⟩ ↦ ?_
    rbLive := M.rbLive
    entry := M.entry
    own := M.own
    ranges := M.ranges
    ownPaged := M.ownPaged
    rowsEq := M.rowsEq
    align := M.align
    segW := hsegW
    rowsKept := fun p hp ↦ (rowsKeep p (.inr hp)).trans (M.rowsKept p hp) }
  · -- the live blocks
    rcases List.mem_append.1 hb with hb | hb
    · have hbL : b ∈ hk'.block lanesBytes ++ T := List.mem_append_left _ hb
      exact ⟨liveKeep b (M.live b hbL).1 fun ho ↦ (TnotOther b (hold b ho)).2.2.1 hb,
        ProverX64V3Clmul.Execute.SegWalk.Mapped.kept (M.live b hbL).2.1 hk02, (M.live b hbL).2.2⟩
    · rcases hTmem.1 hb with ⟨hbT, hno⟩ | hn
      · have hbL : b ∈ hk'.block lanesBytes ++ T := List.mem_append_right _ hbT
        exact ⟨liveKeep b (M.live b hbL).1 hno,
          ProverX64V3Clmul.Execute.SegWalk.Mapped.kept (M.live b hbL).2.1 hk02,
          (M.live b hbL).2.2⟩
      · exact ⟨(hls b).2 (.inr hn), (hnew b hn).1.1, (hnew b hn).1.2.1⟩
  · -- `keccak_steps`' 24 bytes, its block and the temporary blocks off the writes and the machine
    have hcase : ∀ b ∈ (la, 24) :: hk'.block lanesBytes ++ tempsAfter T old new,
        (b ∈ (la, 24) :: hk'.block lanesBytes ++ T ∧ b ∉ old) ∨ b ∈ new := fun b hb ↦ by
      rcases List.mem_append.1 hb with hb | hb
      · refine .inl ⟨List.mem_append_left _ hb, fun ho ↦ ?_⟩
        have hbT := hold b ho
        have := apart_self_pos (M.tempsApart b hbT b (List.mem_append_left _ hb))
        have := Tpos b hbT
        omega
      · rcases hTmem.1 hb with ⟨hbT, hno⟩ | hn
        · exact .inl ⟨hTL hbT, hno⟩
        · exact .inr hn
    refine ⟨fun b hb ↦ ?_, fun b hb ↦ ?_, fun b hb r hr ↦ ?_, fun b hb e he ↦ ?_,
      fun b hb ↦ ?_, fun p ⟨b, hb, hp⟩ ↦ ?_⟩ <;> rcases hcase b hb with ⟨hbL, hno⟩ | hn
    · exact M.off.frame b hbL
    · exact (newOff b hn).frame b List.mem_cons_self
    · exact M.off.stack b hbL
    · exact (newOff b hn).stack b List.mem_cons_self
    · exact M.off.seg b hbL r hr
    · exact (newOff b hn).seg b List.mem_cons_self r hr
    · exact M.off.empty b hbL e he
    · exact (newOff b hn).empty b List.mem_cons_self e he
    · exact M.off.table b hbL
    · exact (newOff b hn).table b List.mem_cons_self
    · exact (Lnot2 b hbL hno p hp).1
    · exact (newOff b hn).notOwned p ⟨b, List.mem_cons_self, hp⟩
  · -- the temporary blocks apart from `keccak_steps` and the rows' blocks
    have hrO : NoWrap r.1 r.2 ∧ 0 < r.2 ∧
        ∀ p, InRange r.1 r.2 p → ¬ σ1.own p ∧ (m.dmem.get? p).isSome := by
      rcases List.mem_append.1 hr with hr | hr
      · rcases List.mem_cons.1 hr with rfl | hr
        · exact ⟨M.laMapped.2, show 0 < 24 by decide, hlaO⟩
        · have hl := M.live r (List.mem_append_left _ hr)
          exact ⟨hl.2.2, lanes_pos hr, liveO r hl.1⟩
      · have hl := M.rows.live r hr
        exact ⟨hl.2.2, rowBlocks_pos hr, liveO r hl.1⟩
    rcases hTmem.1 hb with ⟨hbT, -⟩ | hn
    · exact M.tempsApart b hbT r hr
    · exact newApart b hn r hrO.1 hrO.2.1 hrO.2.2
  · -- the temporary blocks apart from each other
    refine ⟨fun b hb ↦ ?_, ?_⟩
    · rcases hTmem.1 hb with ⟨hbT, -⟩ | hn
      · exact M.tempsDisj.1 b hbT
      · exact (hnew b hn).1.2.1
    · refine List.pairwise_append.2 ⟨M.tempsDisj.2.sublist List.filter_sublist, hnd.2,
        fun a ha b hb ↦ ?_⟩
      have haT : a ∈ T := (List.mem_filter.1 ha).1
      have hl := M.live a (List.mem_append_right _ haT)
      exact (newApart b hb a hl.2.2 (Tpos a haT) (liveO a hl.1)).symm
  · -- no read-only byte in a temporary block
    obtain ⟨x, hx, hxm, hca, -⟩ := M.on.ro hp
    have hno : ¬ σ1.own p := fun ho ↦ hca.2.2 _ hx
      (by rwa [ProverX64V3Clmul.Execute.SegWalk.base_off])
    rcases hTmem.1 hb with ⟨hbT, -⟩ | hn
    · exact M.tempsRo p hp ⟨b, hbT, hpb⟩
    · rcases newSrc b hn p hpb with h | h
      · exact hno h
      · exact not_isNone_of_isSome (hk1 p (mapped_byte hxm hx)) h

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed
