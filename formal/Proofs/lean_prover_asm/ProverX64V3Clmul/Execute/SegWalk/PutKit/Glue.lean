module

public import ProverX64V3Clmul.Execute.SegWalk.PutKit.Setup
public import ProverX64V3Clmul.Execute.SegWalk.SpreadArgs
public import ProverX64V3Clmul.Execute.SegWalk.Ranges

/-!
# An inlined `Machine::put` of `walk::<Segment>` (x86-64): the steps' glue

What every copy's steps share, over `PutKit.PCtx` (as `Arith/Put/`'s over its own context):

- the frame and the segment's bytes: `frame_not_own`, `frame_not_foot`, `lim0_in`, `lim1_in`,
  `slot_frame`, `WP_ro`, `FrIn`;
- `Stepped` across the machine's own writes (`stepped_write`, `stepped_write'`, `stepped_keep`),
  a slot's cell rewritten in place (`stepped_setSlot`), a call on the segment (`stepped_callW`,
  `seg_callW`: the callee's own frame writes and memory results; `stepped_call`, `seg_call`: none);
- the cuts: `cut_word`, `cut_rsp`, `Gh.over`, `Gh.of_eq`, `lookup_none`, `regions_eq`, `base2`,
  `fresh3`, `at2_withP`, `at2_nextO`, `born_out`;
- the model: `s1_slot`, `s1_seg_own`, `s1_own`, `s2_seg_own`, `put_s3`, `own_lt`, `Flag.of_eq`;
  where things lie: `blocks_out`, `out_pgt`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.PutKit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH not_out below_of_window)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Put (setSlot_g mapped_sub noWrap_sub apart_sub
  inRange_add inRange_sub limCall climSeg)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (Cell)
open LeanVM.Parameters (E)

public section

variable [Host] {k : Nat} {X : PCtx}

/-! ## The model -/

omit [Host] in
theorem s1_slot : (s0 X).slot X.t = (cx X, s1 X) := rfl

omit [Host] in
theorem s1_seg_own : (s1 X).seg.own = X.d.s.seg.own :=
  (ProverAsm.Model.Segments.SegMem.keeps_slot (s0 X) X.t).1

omit [Host] in
/-- The slot's machine keeps the own ranges. -/
theorem s1_own : (s1 X).own = X.d.s.own := by
  funext c
  unfold SegMem.own
  rw [s1_seg_own]

omit [Host] in
theorem s1_ranges : SegMem.SameRanges X.d.s (s1 X) := (SegMem.ensure_ranges _ _).trans (SegMem.slot_ranges (s0 X) X.t)

omit [Host] in
theorem s2_ranges : SegMem.SameRanges X.d.s (s2 X) := s1_ranges.trans (SegMem.setSlot_ranges _ _ _)

omit [Host] in
theorem s3_ranges : SegMem.SameRanges X.d.s (s3 X) := by
  unfold s3
  split
  · exact s2_ranges
  · exact s2_ranges.trans (SegMem.event_ranges _ _)

omit [Host] in
theorem s2_seg_own : (s2 X).seg.own = X.d.s.seg.own :=
  ((ProverAsm.Model.Segments.SegMem.keeps_setSlot (s1 X) X.t (newCell X)).1).trans s1_seg_own

omit [Host] in
/-- **A cell not written**: `put` is `s3`, then `spread` if the cell was linked. -/
theorem put_s3 (h : (cx X).state ≠ .written) :
    X.d.s.put X.t X.v = if (cx X).state = .linked then (s3 X).spread X.t X.v else s3 X := by
  rw [ProverAsm.Model.Segments.SegMem.put_new X.d.s X.t X.v s1_slot h]
  rfl

omit [Host] in
/-- The not-own flag across ghosts that keep R14's. -/
theorem Flag.of_eq {g g' : Nat → BitVec 64} (h : Flag X g) (he : g' 34 = g 34) : Flag X g' := by
  unfold Flag at *; rw [he]; exact h

/-- The own ranges' bounds are `u32`s. -/
theorem own_lt (H : HFrame X.d) : X.d.s.seg.own.1.1 < 2 ^ 32 ∧ X.d.s.seg.own.1.2 < 2 ^ 32 ∧
    X.d.s.seg.own.2.1 < 2 ^ 32 ∧ X.d.s.seg.own.2.2 < 2 ^ 32 := by
  have hS := H.on.held.full.seg.own
  have e : (256 : Nat) ^ 4 = 2 ^ 32 := by norm_num
  exact ⟨e ▸ FrameAddress.wordAt_lt hS.1, e ▸ FrameAddress.wordAt_lt hS.2.1,
    e ▸ FrameAddress.wordAt_lt hS.2.2.1, e ▸ FrameAddress.wordAt_lt hS.2.2.2⟩

/-! ## The frame and the segment -/

/-- **A frame byte is not the runtime's** after a step from the piece's entry. -/
theorem frame_not_own (H : HFrame X.d) {σ2 : RtState} {h2 : SegHdrs} {s' : SegMem GPow}
    {tb2 : Option GPowHdr} {W : BitVec 64 → Prop} {d : MachineData}
    (hs : SegStep X.d.rt (X.d.S + 8) X.d.σ X.d.sa X.d.h X.d.s X.d.pg X.d.pgt X.d.ga X.d.n X.d.gh
      X.d.tb W σ2 h2 s' tb2 X.d.m0 d) {p : BitVec 64}
    (hp : InRange (frameReg X.d.R).1 (frameReg X.d.R).2 p) : ¬ σ2.own p := fun ho ↦ by
  have hF := H.frame
  rcases hs.own ho with h | h | ⟨b, hb, hpb⟩
  · exact hF.notOwned p ⟨_, List.mem_singleton_self _, hp⟩ h
  · exact ProverX64V3Clmul.KeccakGkr.not_isNone_of_isSome (mapped_byte hF.mapped hp) h
  · exact ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' hF.noWrap
      (H.on.held.disj.1 b (mem_segRegions hb)) (hF.seg b (mem_segRegions hb)) hp hpb

/-- **A frame byte is off the machine's footprint** after a step from the piece's entry. -/
theorem frame_not_foot (H : HFrame X.d) {σ2 : RtState} {h2 : SegHdrs} {s' : SegMem GPow}
    {tb2 : Option GPowHdr} {W : BitVec 64 → Prop} {d : MachineData}
    (hs : SegStep X.d.rt (X.d.S + 8) X.d.σ X.d.sa X.d.h X.d.s X.d.pg X.d.pgt X.d.ga X.d.n X.d.gh
      X.d.tb W σ2 h2 s' tb2 X.d.m0 d) {p : BitVec 64}
    (hp : InRange (frameReg X.d.R).1 (frameReg X.d.R).2 p) :
    ¬ Foot X.d.sa h2 s' X.d.pg X.d.pgt X.d.ga X.d.n X.d.gh tb2 p := by
  obtain ⟨hF, -⟩ := FrameOk.of_step H.on H.frame H.lookupsOff hs
  have hH := hs.held
  rintro (⟨r, hr, hpr⟩ | (h | ⟨x, hx, r, hr, hin⟩) | ⟨e, he, hpe⟩)
  · exact ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' hF.noWrap (hH.disj.1 r hr)
      (hF.seg r hr) hp hpr
  · exact ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' hF.noWrap hH.table.2.1
      (hF.table _ List.mem_cons_self).1 hp h
  · have ht := hH.table
    rw [hx] at ht
    exact ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' hF.noWrap
      (ht.2.2.2.2.2.2.2.2.1.1 r (List.mem_cons_of_mem _ hr))
      ((hF.table _ List.mem_cons_self).2 x hx r hr) hp hin
  · exact ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' hF.noWrap (hH.empty e he).1
      (hF.empty e he) hp hpe

/-- **A byte of the frame's region** (region 0, based at `R - 8`) at offsets `[lo, hi)`: the
range from `R + (lo - 8)`, a frame byte. -/
theorem lim0_in (H : HFrame X.d) {a : BitVec 64} {lo hi : Nat} (hlo : 8 ≤ lo) (hhi : hi ≤ 2808)
    (h1 : (X.d.R - 8#64).toNat + lo ≤ a.toNat) (h2 : a.toNat < (X.d.R - 8#64).toNat + hi) :
    InRange (X.d.R + BitVec.ofNat 64 (lo - 8)) (hi - lo) a ∧
      InRange (frameReg X.d.R).1 (frameReg X.d.R).2 a := by
  have hnwF : NoWrap (X.d.R - 8#64) 2808 := H.frame.noWrap
  unfold NoWrap at hnwF
  have e := ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (a := X.d.R - 8#64) (i := lo) (by omega)
  rw [FrameAddress.sub8_add _ _ hlo] at e
  refine ⟨?_, ?_⟩
  · rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e]; omega), e]
    omega
  · show InRange (X.d.R - 8#64) 2808 a
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)]
    omega

/-- **A byte of the segment's region** (region 1, based at `sa`) at offsets `[lo, hi)`: the range
from `sa + lo`, a byte of the segment. -/
theorem lim1_in (H : HFrame X.d) {a : BitVec 64} {lo hi : Nat} (hhi : hi ≤ 272)
    (h1 : X.d.sa.toNat + lo ≤ a.toNat) (h2 : a.toNat < X.d.sa.toNat + hi) :
    InRange (X.d.sa + BitVec.ofNat 64 lo) (hi - lo) a ∧ InRange X.d.sa segBytes a := by
  have hnwS : NoWrap X.d.sa segBytes := H.on.held.disj.1 _ List.mem_cons_self
  unfold NoWrap segBytes at hnwS
  have e := ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (a := X.d.sa) (i := lo) (by omega)
  refine ⟨?_, ?_⟩
  · rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e]; omega), e]
    omega
  · rw [ProverX64V3Clmul.Runtime.inRange_iff (by unfold segBytes; omega)]
    unfold segBytes
    omega

/-- **A piece's frame ranges** lie in the frame. -/
@[expose] def FrIn (X : PCtx) (fr : List (Nat × Nat)) : Prop :=
  ∀ q ∈ fr, ∀ p, InRange (X.d.R + BitVec.ofNat 64 q.1) q.2 p →
    InRange (frameReg X.d.R).1 (frameReg X.d.R).2 p

/-- **Frame ranges `(o, n)` with `o + n ≤ 2800`** lie in the frame. -/
theorem frIn_of (H : HFrame X.d) {fr : List (Nat × Nat)}
    (hfr : ∀ q ∈ fr, 0 < q.2 ∧ q.1 + q.2 ≤ 2800) : FrIn X fr := by
  intro q hq p hp
  obtain ⟨h0, hle⟩ := hfr q hq
  have := (FrameAddress.frame_sub H (j := q.1 + 8) (n := q.2) (by omega)
    (by simp only [frameRegBytes]; omega) h0).2.2 p
  rw [Nat.add_sub_cancel] at this
  exact this hp

/-- The return slot at `R - 8` is a frame byte. -/
theorem slot_frame (H : HFrame X.d) {p : BitVec 64} (hp : InRange (X.d.R - 8#64) 8 p) :
    InRange (frameReg X.d.R).1 (frameReg X.d.R).2 p :=
  inRange_of_off (o := 0) (k := 8) (a := X.d.R - 8#64) (n := 2808) H.frame.noWrap (by decide)
    (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hp)

/-- **A piece's writes are no read-only data.** -/
theorem WP_ro (H : HFrame X.d) {fr : List (Nat × Nat)} (hfr : FrIn X fr) {p : BitVec 64}
    (hW : WP X fr p) : ¬ RoByte p := by
  intro hro
  have hnwF : NoWrap (frameReg X.d.R).1 (frameReg X.d.R).2 := H.frame.noWrap
  have hf : scratchRet X.d.m0 (X.d.S + 8) p ∨ InRange (frameReg X.d.R).1 (frameReg X.d.R).2 p := by
    rcases hW with hs | hs | ⟨q, hq, hin⟩
    · exact .inl hs
    · exact .inr (slot_frame H hs)
    · exact .inr (hfr q hq p hin)
  have O := H.on
  rcases hf with hs | hf
  · obtain ⟨x, hx, -, hca, -⟩ := O.ro hro
    exact ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' hca.1 (stack_noWrap O.rt.1) hca.2.1 hx hs
  · have F := H.frame
    rcases hro with ((⟨l, hl, hin⟩ | hin) | hin | ⟨x, hx, hin⟩ | ⟨x, hx, hin⟩ | ⟨x, hx, hin⟩)
    · exact ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' (O.consts.1 l hl).2.2.1 hnwF
        (F.lookups l hl _ List.mem_cons_self) hin hf
    · rcases hin with hin | hin
      · exact ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' O.consts.2.2.1 hnwF F.frob hin hf
      · exact ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' O.consts.2.1.2.1.2.1 hnwF F.errno hin hf
    · exact ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' O.vtable.1.2 hnwF F.vtable hin hf
    · exact ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' (O.pool_solid (List.mem_append_left _
        (List.mem_append_left _ hx))).1 hnwF (F.pools x (List.mem_append_left _ hx)) hin hf
    · exact ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' (O.pool_solid (List.mem_append_left _
        (List.mem_append_right _ hx))).1 hnwF (F.pools x (List.mem_append_right _ hx)) hin hf
    · exact ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' (O.pool_solid (List.mem_append_right _ hx)).1
        hnwF (F.segConsts x hx) hin hf

/-! ## `Stepped` -/

/-- `Stepped` with other facts of the tables. -/
theorem stepped_withQ {fr : List (Nat × Nat)} {s' : SegMem GPow} {Q Q' : SegHdrs → Prop}
    {d : MachineData} (h : Stepped X fr s' Q d) (hq : ∀ h, Q h → Q' h) : Stepped X fr s' Q' d := by
  obtain ⟨σ2, h2, tb2, hs, q⟩ := h
  exact ⟨σ2, h2, tb2, hs, hq _ q⟩

/-- **`Stepped` over the machine's own writes**: memory changed only in `Y`, the segment's bytes
or the piece's frame bytes, to a machine `s''` held in the same tables with `Q'`. -/
theorem stepped_write (H : HFrame X.d) {fr : List (Nat × Nat)} {s' s'' : SegMem GPow}
    {Q Q' : SegHdrs → Prop} {d1 d2 : MachineData} (hst : Stepped X fr s' Q d1)
    (hr : rspOf d1 = X.d.R) (hk : Kept d1.dmem d2.dmem) {Y : BitVec 64 → Prop}
    (hw : SameOutside d1.dmem d2.dmem Y)
    (hY : ∀ p, Y p → (InRange X.d.sa segBytes p ∨ InRange (frameReg X.d.R).1 (frameReg X.d.R).2 p)
      ∧ (InRange (frameReg X.d.R).1 (frameReg X.d.R).2 p → WP X fr p))
    (hh : ∀ σ2 h2 tb2, SegStep X.d.rt (X.d.S + 8) X.d.σ X.d.sa X.d.h X.d.s X.d.pg X.d.pgt X.d.ga
      X.d.n X.d.gh X.d.tb (WP X fr) σ2 h2 s' tb2 X.d.m0 d1 → Q h2 →
      SegHeld σ2 d2.dmem X.d.sa h2 s'' X.d.pg X.d.pgt X.d.ga X.d.n X.d.gh tb2 ∧ Q' h2)
    (hg : s''.mem.g = s'.mem.g) (ho : s'.seg.own = X.d.s.seg.own) : Stepped X fr s'' Q' d2 := by
  obtain ⟨σ2, h2, tb2, hs, hq⟩ := hst
  obtain ⟨hh2, hq'⟩ := hh σ2 h2 tb2 hs hq
  refine ⟨σ2, h2, tb2, hs.then_writes H.on.rt.2.2.1 H.on.held.live (by rw [hr, H.rsp]) hk hw
    (fun p hp ↦ ?_) (fun p hp ↦ ?_) (fun l hl i hi hp ↦ ?_) hh2 hg ho (fun p hp ↦ ?_), hq'⟩
  · rcases (hY p hp).1 with h | h
    · exact .inl (.inl h)
    · exact .inr ((hY p hp).2 h)
  · rcases (hY p hp).1 with h | h
    · exact hs.held.notOwned p ⟨_, List.mem_cons_self, h⟩
    · exact frame_not_own H hs h
  · rcases (hY _ hp).1 with h | h
    · exact H.on.held.got _ List.mem_cons_self l hl i hi h
    · exact H.frame.got l hl i hi h
  · rcases (hY p hp).1 with h | h
    · exact mapped_byte (hs.held.mapped _ List.mem_cons_self) h
    · exact H.frame.mapped_step H.on.held.disj hs h

/-- **`Stepped` over the machine's own writes `Y`** to what a call on the segment writes or the
piece's own bytes, none the runtime's or a GOT slot, to a machine `s''` held in tables `h3` with
the same blocks. -/
theorem stepped_write' (H : HFrame X.d) {fr : List (Nat × Nat)} {s' s'' : SegMem GPow}
    {Q Q' : SegHdrs → Prop} {d1 d2 : MachineData} (hst : Stepped X fr s' Q d1)
    (hr : rspOf d1 = X.d.R) (hk : Kept d1.dmem d2.dmem) {Y : BitVec 64 → Prop}
    (hw : SameOutside d1.dmem d2.dmem Y)
    (hh : ∀ σ2 h2 tb2, SegStep X.d.rt (X.d.S + 8) X.d.σ X.d.sa X.d.h X.d.s X.d.pg X.d.pgt X.d.ga
      X.d.n X.d.gh X.d.tb (WP X fr) σ2 h2 s' tb2 X.d.m0 d1 → Q h2 →
      (∀ p, Y p → SegW X.d.sa h2 s'.seg X.d.pg X.d.n p ∨ WP X fr p) ∧ (∀ p, Y p → ¬ σ2.own p) ∧
      (∀ l ∈ runtimeSyms, ∀ i < 8, ¬ Y (gotAddr l + BitVec.ofNat 64 i)) ∧
      ∃ h3 : SegHdrs, h3.blocks = h2.blocks ∧ (∀ c ∈ emptyCtrls h3, c ∈ emptyCtrls h2) ∧
        SegHeld σ2 d2.dmem X.d.sa h3 s'' X.d.pg X.d.pgt X.d.ga X.d.n X.d.gh tb2 ∧ Q' h3)
    (hg : s''.mem.g = s'.mem.g) (ho : s'.seg.own = X.d.s.seg.own)
    (hYm : ∀ p, Y p → (d1.dmem.get? p).isSome) : Stepped X fr s'' Q' d2 := by
  obtain ⟨σ2, h2, tb2, hs, hq⟩ := hst
  obtain ⟨hY, hown, hgot, h3, hbl, hem, hh3, hq'⟩ := hh σ2 h2 tb2 hs hq
  have hs2 : SegStep X.d.rt (X.d.S + 8) σ2 X.d.sa h2 s' X.d.pg X.d.pgt X.d.ga X.d.n X.d.gh tb2
      (WP X fr) σ2 h3 s'' tb2 d1 d2 :=
    SegStep.of_writes_hdrs hs.frame.2.1 hs.frame.2.2.1 hs.frame.2.2.2.2.2.1 hs.held.live hk hw hY
      hown hgot hbl hem hh3 hg hYm
  refine ⟨σ2, h3, tb2, (SegStep.trans H.on.rt.2.2.1 H.on.held.live hs hs2 ho
    fun p h1 h2 ↦ absurd ?_ h2).mono fun p hp ↦ hp.elim id id, hq'⟩
  unfold scratchRet at h1 ⊢
  rwa [hr, ← H.rsp]

/-- **`Stepped` across a walk that wrote only the piece's frame bytes `Y`.** -/
theorem stepped_frame (H : HFrame X.d) {fr : List (Nat × Nat)} {s' : SegMem GPow}
    {Q : SegHdrs → Prop} {d1 d2 : MachineData} (hst : Stepped X fr s' Q d1)
    (hr : rspOf d1 = X.d.R) (hk : Kept d1.dmem d2.dmem) {Y : BitVec 64 → Prop}
    (hw : SameOutside d1.dmem d2.dmem Y)
    (hY : ∀ p, Y p → InRange (frameReg X.d.R).1 (frameReg X.d.R).2 p ∧ WP X fr p)
    (ho : s'.seg.own = X.d.s.seg.own) : Stepped X fr s' Q d2 :=
  stepped_write H hst hr hk hw (fun p hp ↦ ⟨.inr (hY p hp).1, fun _ ↦ (hY p hp).2⟩)
    (fun _ _ _ hs q ↦ ⟨hs.held.agree hk fun p hf ↦ hw p fun hy ↦ frame_not_foot H hs (hY p hy).1 hf,
      q⟩) rfl ho

/-- **`Stepped` across a walk that wrote nothing**, RSP `R` before. -/
theorem stepped_keep (H : HFrame X.d) {fr : List (Nat × Nat)} {s' : SegMem GPow}
    {Q Q' : SegHdrs → Prop} {d1 d2 : MachineData} (hst : Stepped X fr s' Q d1)
    (hr : rspOf d1 = X.d.R) (hk : Kept d1.dmem d2.dmem)
    (hw : ∀ p, d2.dmem.get? p = d1.dmem.get? p) (ho : s'.seg.own = X.d.s.seg.own)
    (hq : ∀ h, Q h → Q' h) : Stepped X fr s' Q' d2 :=
  stepped_write H hst hr hk (Y := fun _ ↦ False) (fun p _ ↦ hw p) (fun _ h ↦ h.elim)
    (fun _ _ _ hs hq' ↦ ⟨hs.held.agree hk fun p _ ↦ hw p, hq _ hq'⟩) rfl ho

/-- **A block of the tables after a step from the entry** is outer memory or was not data memory
at the entry. -/
theorem blocks_out {σ2 : RtState} {h2 : SegHdrs} {s' : SegMem GPow} {tb2 : Option GPowHdr}
    {W : BitVec 64 → Prop} {d : MachineData}
    (hs : SegStep X.d.rt (X.d.S + 8) X.d.σ X.d.sa X.d.h X.d.s X.d.pg X.d.pgt X.d.ga X.d.n X.d.gh
      X.d.tb W σ2 h2 s' tb2 X.d.m0 d) {p : BitVec 64} (hp : InRegions h2.blocks p) :
    Out X.d p ∨ Unm X.d.m0 p := by
  obtain ⟨b, hb, hpb⟩ := hp
  rcases hs.handed b hb with h | hd
  · exact .inl (.inr (.inr (.inl ⟨b, h, hpb⟩)))
  · rcases (handed_byte hd hpb).1 with h | h | h
    · exact .inl (.inl h)
    · exact .inr h
    · exact .inl (.inr (.inr (.inl h)))

/-- **The page table's bytes are no outer memory.** -/
theorem out_pgt (H : HFrame X.d) : ∀ i < 8 * X.d.n, ¬ Out X.d (X.d.pgt + BitVec.ofNat 64 i) := by
  have hm : (X.d.pgt, 8 * X.d.n) ∈ segRegions X.d.sa X.d.ga X.d.pgt X.d.n X.d.pg X.d.h X.d.gh
      X.d.s.mem.g := by simp [segRegions]
  exact not_out H (H.on.held.disj.1 _ hm)
    (fun i hi ho ↦ H.on.held.notOwned _ ⟨_, hm, ProverX64V3Clmul.Hints.inRange_off0 hi⟩ ho)
    (below_of_window H (H.on.stack _ hm))
    (fun r hr ↦ (List.pairwise_cons.1 (List.pairwise_cons.1 (List.pairwise_cons.1
      H.on.held.disj.2).2).2).1 r (by
        rcases List.mem_append.1 hr with h | h
        · exact List.mem_append_left _ (List.mem_append_left _ h)
        · exact List.mem_append_left _ (List.mem_append_right _ h)))
    (fun r hr ↦ H.on.held.offTable r (by rw [List.mem_singleton.1 hr]; exact hm))

/-- **The slot's cell rewritten in place**: the machine at `d1` stepped to `s'` in tables where
the slot's cell lies at `a`, memory changed only in its 32 bytes, which hold `x`: a step to
`s'.setSlot t x`. -/
theorem stepped_setSlot (H : HFrame X.d) {fr : List (Nat × Nat)} {s' : SegMem GPow}
    {Q : SegHdrs → Prop} {d1 d2 : MachineData} {a : BitVec 64} {x : Cell}
    (hst : Stepped X fr s' Q d1) (hr : rspOf d1 = X.d.R) (hk : Kept d1.dmem d2.dmem)
    (hw : SameOutside d1.dmem d2.dmem (InRange a 32)) (hx : CellAt d2.dmem a x)
    (hQ : ∀ h2, Q h2 → SlotPlace X h2 a) (ho : s'.seg.own = X.d.s.seg.own) :
    Stepped X fr (s'.setSlot X.t x) (fun _ ↦ True) d2 := by
  obtain ⟨σ2, h2, tb2, hs, hq⟩ := hst
  have hH := hs.held
  have hown' : ∀ b, X.d.s.own X.t = b → s'.own X.t = b := fun b h ↦ by
    rw [← h]; unfold SegMem.own; rw [ho]
  have hr' : rspOf d1 = rspOf X.d.m0 := by rw [hr, H.rsp]
  rcases hQ h2 hq with ⟨hown, rfl, hcn⟩ | ⟨hown, i, hi, hf, hkey, rfl⟩
  · -- an own cell, in its page
    obtain ⟨-, -, hj⟩ := cellAddr_toNat hH hcn
    have hpm : (X.d.pg (X.t / pageCells), cellBytes * pageCells) ∈
        segRegions X.d.sa X.d.ga X.d.pgt X.d.n X.d.pg h2 X.d.gh s'.mem.g := page_mem hj _
    have hin : ∀ p, InRange (cellAddr X.d.pg X.t) 32 p →
        InRegions (segRegions X.d.sa X.d.ga X.d.pgt X.d.n X.d.pg h2 X.d.gh s'.mem.g) p :=
      fun p hp ↦ ⟨_, hpm, inRange_of_off (hH.disj.1 _ hpm) (o := cellBytes * (X.t % pageCells))
        (k := cellBytes) (by
          have := Nat.mod_lt X.t (show 0 < pageCells by decide); unfold cellBytes; omega) hp⟩
    refine ⟨σ2, h2, tb2, hs.then_writes H.on.rt.2.2.1 H.on.held.live hr' hk hw
      (fun p hp ↦ .inl (.inr (.inr ⟨X.t, hcn, hown' _ hown, hp⟩)))
      (fun p hp ↦ hH.notOwned p (hin p hp))
      (fun l hl i hi hp ↦ by
        obtain ⟨r, hr, hpr⟩ := hin _ hp
        exact hH.got r hr l hl i hi hpr)
      (hH.setOwn hk (hown' _ hown) hcn (fun p _ hn ↦ hw p hn) hx) (setSlot_g _ _ _) ho
      (fun p hp ↦ hH.isSome_of_regions (hin p hp)), trivial⟩
  · -- any other, in its overlay bucket
    obtain ⟨blk, hblk, o, hoB, hb8⟩ := hH.overCell_at hi hf
    have hnwB : NoWrap blk.1 blk.2 := hH.disj.1 _ (mem_segRegions hblk)
    have hin : ∀ p, InRange (bucketAt h2.x.overCtrl i + 8#64) 32 p → InRegions h2.blocks p :=
      fun p hp ↦ ⟨blk, hblk, inRange_of_off hnwB hoB (hb8 ▸ hp)⟩
    refine ⟨σ2, h2.setOver i x, tb2, SegWalk.SegStep.then_writes_hdrs hs H.on.rt.2.2.1
      H.on.held.live hr' hk hw (fun p hp ↦ .inl (.inr (.inl (hin p hp))))
      (fun p hp ↦ hH.notOwned p (by
        obtain ⟨b, hb, hpb⟩ := hin p hp; exact ⟨b, mem_segRegions hb, hpb⟩))
      (fun l hl j hj hp ↦ by
        obtain ⟨b, hb, hpb⟩ := hin _ hp
        exact hH.got b (mem_segRegions hb) l hl j hj hpb)
      rfl (fun c hc ↦ hc) (hH.setOver hk (hown' _ hown) hi hf hkey (fun p _ hn ↦ hw p hn) hx)
      (setSlot_g _ _ _) ho (fun p hp ↦ by
        obtain ⟨b, hb, hpb⟩ := hin p hp
        exact mapped_byte (hH.live b hb).2.1 hpb), trivial⟩

/-! ## The cuts -/

/-- **A known word of a cut's region** at `off`, `n` bytes, its value `x`. -/
theorem cut_word {B : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} {m0 : MachineData} {O : BitVec 64 → Prop}
    {Hh : (Nat → BitVec 64) → BitVec 64 → Prop} (hA : At2 k m0 8 O Hh B P g st)
    {r off n : Nat} {v : Sym} (hw : ⟨r, off, n, v⟩ ∈ B.words) {x : Nat}
    (hx : (v.eval (B.envAt k g st.data)).toNat = x) (hxn : x < 256 ^ n) :
    WordAt st.data.dmem ((B.envAt k g st.data).base r + BitVec.ofNat 64 off) n x := by
  refine wordAt_of_digits hxn fun i hi ↦ ?_
  have := hA.m.known ⟨r, off, n, v⟩ hw i hi
  rw [BitVec.ofNat_add, ← BitVec.add_assoc] at this
  refine this.trans ?_
  rw [Sym.byteOf, hx, Nat.pow_mul]

/-- A cut's regions over the frame and the segment, then `rest`, as numbers. -/
theorem regions_eq {B : Cut2} {rest : List (Nat × Nat)} (hrs : B.rs = rs ++ rest)
    {g : Nat → BitVec 64} (hg : Gh X g) {d : MachineData} :
    (B.envAt k g d).regions =
      (X.d.R - 8#64, 2808) :: (X.d.sa, 272) :: rest.map fun p ↦ (g p.1, p.2) := by
  rw [regions_rs (k := k) hrs, hg.base, hg.sa]

/-- **A cut's third region's base**, its ghost `j`. -/
theorem base2 {B : Cut2} {j n : Nat} (hrs : B.rs = rs ++ [(j, n)]) {g : Nat → BitVec 64}
    {d : MachineData} : (B.envAt k g d).base 2 = g j :=
  Env.base_eq (n := n) (by rw [regions_rs (k := k) hrs]; rfl)

/-- **RSP at a cut over the frame**, RSP `ptr 0 8`: `R`. -/
theorem cut_rsp {B : Cut2} {rest : List (Nat × Nat)} (hrs : B.rs = rs ++ rest)
    (hrsp : B.S.reg .rsp = some (.ptr 0 8)) {P : (Nat → BitVec 64) → MachineData → Prop}
    {Hh : (Nat → BitVec 64) → BitVec 64 → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) Hh B P g st) (hg : Gh X g) : rspOf st.data = X.d.R := by
  show st.data.regs.get64 .rsp = _
  rw [hA.m.regs .rsp _ hrsp]
  show (B.envAt k g st.data).base 0 + BitVec.ofInt 64 8 = X.d.R
  rw [(base_rs (k := k) hrs).1, hg.base]
  exact BitVec.sub_add_cancel _ _

/-- A ghost every cut keeps: the kit's (`keptGh`) or the copy's own (from `50`). -/
@[expose] def KeptG (j : Nat) : Prop := j ∈ keptGh ∨ 50 ≤ j

omit [Host] in
/-- **The kept ghosts carried over**: ghosts equal to `g`'s at the kept ones. -/
theorem Gh.of_eq {g g' : Nat → BitVec 64} (hg : Gh X g) (he : ∀ j, KeptG j → g' j = g j)
    (hex : ExOk X) : Gh X g' :=
  ⟨(he 17 (.inl (by decide))).trans hg.base, (he 20 (.inl (by decide))).trans hg.sa,
    (he 30 (.inl (by decide))).trans hg.v0, (he 31 (.inl (by decide))).trans hg.v1,
    (he 32 (.inl (by decide))).trans hg.v2, (he 33 (.inl (by decide))).trans hg.t,
    (he 40 (.inl (by decide))).trans hg.own0, (he 41 (.inl (by decide))).trans hg.own1,
    (he 42 (.inl (by decide))).trans hg.own2, (he 43 (.inl (by decide))).trans hg.own3,
    (he 44 (.inl (by decide))).trans hg.used, (he 45 (.inl (by decide))).trans hg.pgt,
    (he 46 (.inl (by decide))).trans hg.n,
    fun p hp ↦ (he p.1 (.inr (hex p hp).1)).trans (hg.ex p hp)⟩

/-- **The kept ghosts across an edge** whose new ghosts `σ` are none of them. -/
theorem Gh.over {g : Nat → BitVec 64} (hg : Gh X g) (hex : ExOk X) {σ : List (Nat × Sym)}
    (hσ : ∀ j, KeptG j → σ.lookup j = none) {B : Cut2} {d : MachineData} :
    Gh X (gOf σ (B.envAt k g d)) :=
  hg.of_eq (fun j hj ↦ by simp only [gOf, sv, hσ j hj, Option.getD_none]; rfl) hex

/-- **The kept ghosts across a call** whose new ghosts `σ` and results `res` are none of them. -/
theorem Gh.overC {g : Nat → BitVec 64} (hg : Gh X g) (hex : ExOk X) {σ : List (Nat × Sym)}
    (hσ : ∀ j, KeptG j → σ.lookup j = none) {res : List (Reg64 × Nat)}
    (hres : ∀ q ∈ res, ¬ KeptG q.2) {B : Cut2} {d d2 : MachineData} :
    Gh X (gC σ res [] (B.envAt k g d) d2) := by
  refine hg.of_eq (fun j hj ↦ ?_) hex
  have hf : res.find? (fun q ↦ q.2 == j) = none :=
    List.find?_eq_none.2 fun q hq h ↦ hres q hq (by rw [beq_iff_eq] at h; rw [h]; exact hj)
  simp only [gC, hf, List.find?_nil, sv, hσ j hj, Option.getD_none]
  rfl

omit [Host] in
/-- New ghosts with keys `ks`, none kept (each below `50`, none of `keptGh`). -/
theorem lookup_none {σ : List (Nat × Sym)} {ks : List Nat} (hk : σ.map Prod.fst = ks)
    (hd : ∀ j ∈ ks, j ∉ keptGh ∧ j < 50) : ∀ j, KeptG j → σ.lookup j = none := by
  intro j hj
  induction σ generalizing ks with
  | nil => rfl
  | cons q σ ih =>
    subst hk
    have hne : ¬ (j == q.1) = true := fun h ↦ by
      rw [beq_iff_eq] at h
      subst h
      obtain ⟨h1, h2⟩ := hd _ List.mem_cons_self
      rcases hj with hj | hj
      · exact h1 hj
      · omega
    simp only [List.lookup, hne]
    exact ih rfl fun j' hj' ↦ hd j' (List.mem_cons_of_mem _ hj')

/-- **A cut's third region new**: the frame, the segment, then `(g j, n)`, data memory, not
wrapping, apart from both; outer memory or not data memory at the entry if born, not outer
memory else. -/
theorem fresh3 {B : Cut2} {j n : Nat} (hrs : B.rs = rs ++ [(j, n)]) {g' : Nat → BitVec 64}
    (hg : Gh X g') {d : MachineData} (hmap : Mapped d.dmem (g' j) n) (hnw : NoWrap (g' j) n)
    (hF : Apart (g' j) n (X.d.R - 8#64) 2808) (hS : Apart (g' j) n X.d.sa 272)
    (hnb : 2 ∉ B.born → ∀ i < n, ¬ Out X.d (g' j + BitVec.ofNat 64 i))
    (hb : 2 ∈ B.born → ∀ i < n, Out X.d (g' j + BitVec.ofNat 64 i) ∨
      X.d.m0.dmem.get? (g' j + BitVec.ofNat 64 i) = none) :
    Fresh2 X.d.m0 d (Out X.d) B g' 2 := by
  have hreg : B.regions g' = [(X.d.R - 8#64, 2808), (X.d.sa, 272), (g' j, n)] := by
    have := regions_eq (k := 0) (B := B) hrs hg (d := d)
    exact this
  intro r hr b' n' hb'
  rw [hreg] at hb'
  rcases r with _ | _ | _ | r
  · omega
  · omega
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    refine ⟨hmap, hnw, fun r2 b2 n2 hne h2 _ ↦ ?_, hnb, hb⟩
    rw [hreg] at h2
    rcases r2 with _ | _ | _ | r2
    · simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      exact hF
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      exact hS
    · exact absurd rfl hne
    · simp at h2
  · simp at hb'

/-- **A cut's facts swapped**: `At2` under `P` is `At2` under any `P'` that holds. -/
theorem at2_withP {B : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} {m0 : MachineData} {O : BitVec 64 → Prop}
    {Hh : (Nat → BitVec 64) → BitVec 64 → Prop} (hA : At2 k m0 8 O Hh B P g st)
    (hP : P' g st.data) : At2 k m0 8 O Hh B P' g st :=
  { hA with p := hP }

/-- **A born region's bytes**: the callees' outer memory, or not data memory at the entry. -/
theorem born_out {B : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k X.d.m0 8 (Out X.d) NoH B P g st) {r : Nat} (hr : r ∈ B.born)
    {b : BitVec 64} {n : Nat} (hb : (B.envAt k g st.data).regions[r]? = some (b, n))
    {a : BitVec 64} (h1 : b.toNat ≤ a.toNat) (h2 : a.toNat < b.toNat + n) :
    Out X.d a ∨ Unm X.d.m0 a := by
  obtain ⟨i, hi, rfl⟩ := addr_of_range h1 h2
  rcases hA.born r hr b n hb i hi with h | h
  · exact .inl h
  · exact .inr (by unfold Unm; rw [h]; rfl)

/-- **A leaf at a stop block** `i` (one that reaches a stop entry from any machine whose 8 bytes
below RSP are data memory, `hstop`), RSP `R`: a stop entry. -/
theorem stop_leaf {E : RunCfg} (hI : HIn E X.d) {i : Nat}
    (hstop : ∀ m : MachineData, Mapped m.dmem (rspOf m - 8#64) 8 → NoWrap (rspOf m - 8#64) 8 →
      (∀ q, InRange (rspOf m - 8#64) 8 q → E.Stk q) →
      Eventually E.tr E.Stp ⟨m, Host.addrOf (k + i)⟩)
    (H : HFrame X.d) {B : Cut2} {rest : List (Nat × Nat)}
    (hrs : B.rs = rs ++ rest) {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k X.d.m0 8 (Out X.d) NoH B P g st) (hg : Gh X g)
    {S : SState} (hrsp : S.reg .rsp = some (.ptr 0 8)) {st' : MachineState}
    (hm : Match (B.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + i))
    {R' : MachineState → Prop} (hR : ∀ st, E.Stp st → R' st) :
    Eventually E.tr R' st' := by
  have hr : rspOf st'.data = X.d.R := by
    show st'.data.regs.get64 .rsp = _
    rw [hm.regs .rsp _ hrsp]
    show (B.envAt k g st.data).base 0 + BitVec.ofInt 64 8 = X.d.R
    rw [(base_rs (k := k) hrs).1, hg.base]
    exact BitVec.sub_add_cancel _ _
  have hk : Kept X.d.m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hmF : Mapped X.d.m0.dmem (X.d.R - 8#64) 2808 := H.frame.mapped
  have hnwF : NoWrap (X.d.R - 8#64) 2808 := H.frame.noWrap
  cases st' with
  | mk d' pc' =>
    dsimp only at hpc hr hk
    subst hpc
    refine (hstop d' (by rw [hr]; exact fun i hi ↦ hk _ (hmF i (by omega)))
      (by rw [hr]; unfold NoWrap at hnwF ⊢; omega)
      fun q hq ↦ hI.frame q (Nat.lt_trans (by rwa [hr] at hq) (show 8 < 2808 by decide))).monoR fun _ h ↦ hR _ h

/-! ## A call on the segment -/

/-- **The machine at a cut is on its segment**, RSP `R`. -/
theorem Stepped.on (H : HFrame X.d) {fr : List (Nat × Nat)} (hfr : FrIn X fr) {σ2 : RtState}
    {h2 : SegHdrs} {s' : SegMem GPow} {tb2 : Option GPowHdr} {d : MachineData}
    (hs : SegStep X.d.rt (X.d.S + 8) X.d.σ X.d.sa X.d.h X.d.s X.d.pg X.d.pgt X.d.ga X.d.n X.d.gh
      X.d.tb (WP X fr) σ2 h2 s' tb2 X.d.m0 d) (hr : rspOf d = X.d.R) (hdf : d.df = false) :
    SegOn X.d.rt (X.d.S + 8) σ2 X.d.sa h2 s' X.d.pg X.d.pgt X.d.ga X.d.n X.d.gh tb2 d :=
  H.on.of_step hs (by rw [hr, H.rsp]) hdf fun _ h ↦ WP_ro H hfr h

/-- A callee's stack at `R - 8` is in the piece's callees' window. -/
theorem scratch_win (H : HFrame X.d) {d1 : MachineData} (hr1 : rspOf d1 = X.d.R - 8#64)
    {p : BitVec 64} (h : scratch d1 X.d.S p) : scratchRet X.d.m0 (X.d.S + 8) p := by
  have hT1 := H.on.rt.1.1
  have hT2 := H.on.rt.1.2.1
  rw [H.rsp] at hT1 hT2
  unfold scratch at h
  rw [hr1] at h
  obtain ⟨w1, w2, -⟩ := FrameAddress.window_iff (p := p) hT1 hT2
  rw [w2] at h
  unfold scratchRet
  rw [H.rsp, w1]
  omega

/-- **The step to a call leaf**: the machine at the cut `d` stepped to `s'` (RSP `R`), the walk to
the call leaf `d1` writing only frame bytes the piece writes: a step to `d1`. -/
theorem step_toCall (H : HFrame X.d) {fr : List (Nat × Nat)} {s' : SegMem GPow} {σ2 : RtState}
    {h2 : SegHdrs} {tb2 : Option GPowHdr} {d d1 : MachineData}
    (hs : SegStep X.d.rt (X.d.S + 8) X.d.σ X.d.sa X.d.h X.d.s X.d.pg X.d.pgt X.d.ga X.d.n X.d.gh
      X.d.tb (WP X fr) σ2 h2 s' tb2 X.d.m0 d)
    (hr : rspOf d = X.d.R) (ho : s'.seg.own = X.d.s.seg.own) (hk1 : Kept d.dmem d1.dmem)
    {Y : BitVec 64 → Prop} (hw1 : SameOutside d.dmem d1.dmem Y)
    (hY : ∀ p, Y p → InRange (frameReg X.d.R).1 (frameReg X.d.R).2 p ∧ WP X fr p) :
    SegStep X.d.rt (X.d.S + 8) X.d.σ X.d.sa X.d.h X.d.s X.d.pg X.d.pgt X.d.ga X.d.n
      X.d.gh X.d.tb (WP X fr) σ2 h2 s' tb2 X.d.m0 d1 :=
  hs.then_writes H.on.rt.2.2.1 H.on.held.live (by rw [hr, H.rsp]) hk1 hw1
    (fun p hp ↦ .inr (hY p hp).2) (fun p hp ↦ frame_not_own H hs (hY p hp).1)
    (fun l hl i hi hp ↦ H.frame.got l hl i hi (hY _ hp).1)
    (hs.held.agree hk1 fun p hf ↦ hw1 p fun h ↦ frame_not_foot H hs (hY p h).1 hf) rfl ho
    fun p hp ↦ H.frame.mapped_step H.on.held.disj hs (hY p hp).1

/-- **A call on the segment from a cut, writing `W'`**: the machine at the cut `d` stepped to
`s'` (RSP `R`) in `σ2`, `h2`, `tb2`, the walk to the call leaf `d1` writing only frame bytes the
piece writes, the callee's own writes `W'` frame bytes the piece writes: the callee's
`SegCallPre`, and its `SegCallPost` to `s''` is a step from the piece's entry. -/
theorem step_callW {E : RunCfg} (hF : E.Full) (hI : HIn E X.d) (H : HFrame X.d) {fr : List (Nat × Nat)} (hfr : FrIn X fr)
    {s' : SegMem GPow} {σ2 : RtState} {h2 : SegHdrs} {tb2 : Option GPowHdr} {d d1 : MachineData}
    (hs : SegStep X.d.rt (X.d.S + 8) X.d.σ X.d.sa X.d.h X.d.s X.d.pg X.d.pgt X.d.ga X.d.n X.d.gh
      X.d.tb (WP X fr) σ2 h2 s' tb2 X.d.m0 d)
    (hr : rspOf d = X.d.R) (hk0 : Kept X.d.m0.dmem d.dmem) (hdf : d.df = false) (ho : s'.seg.own = X.d.s.seg.own)
    (hr1 : rspOf d1 = X.d.R - 8#64) (hdf1 : d1.df = false) (hk1 : Kept d.dmem d1.dmem)
    {Y : BitVec 64 → Prop} (hw1 : SameOutside d.dmem d1.dmem Y)
    (hY : ∀ p, Y p → InRange (frameReg X.d.R).1 (frameReg X.d.R).2 p ∧ WP X fr p)
    {W' : BitVec 64 → Prop} (hW' : ∀ p, W' p → WP X fr p) :
    SegCallPre X.d.rt X.d.S σ2 X.d.sa h2 s' X.d.pg X.d.pgt X.d.ga X.d.n X.d.gh tb2 d1 ∧
      ∀ {s'' : SegMem GPow} {ret : SegHdrs → MachineData → Prop} {d2 : MachineData},
        SegCallPost X.d.rt X.d.S σ2 X.d.sa h2 s' X.d.pg X.d.pgt X.d.ga X.d.n X.d.gh tb2 s''
          W' ret d1 d2 →
        Saved d1 d2 ∧ d2.df = false ∧ (∃ σ3 h3 tb3, SegStep X.d.rt (X.d.S + 8) X.d.σ X.d.sa X.d.h
          X.d.s X.d.pg X.d.pgt X.d.ga X.d.n X.d.gh X.d.tb (WP X fr) σ3 h3 s'' tb3 X.d.m0 d2 ∧
          ret h3 d2) ∧
        ∀ p, d2.dmem.get? p ≠ d1.dmem.get? p →
          (InRange X.d.sa segBytes p ∨ Out X.d p ∨ Unm X.d.m0 p) ∨ W' p := by
  have O := Stepped.on H hfr hs hr hdf
  have F := (FrameOk.of_step H.on H.frame H.lookupsOff hs).1
  have hwF : SameOutside d.dmem d1.dmem (InRange (frameReg X.d.R).1 (frameReg X.d.R).2) :=
    fun p hp ↦ hw1 p fun h ↦ hp (hY p h).1
  refine ⟨SegOn.call O F hr H.align hr1 hdf1 hk1 hwF, ?_⟩
  intro s'' ret d2 hp
  have hs1 := step_toCall H hs hr ho hk1 hw1 hY
  obtain ⟨σ3, h3, tb3, hsv, hdf2, hs2, hret⟩ := SegStep.of_post hp
  have hkc : Kept d1.dmem d2.dmem := by
    obtain ⟨-, -, σ', h', tb', hrt, -⟩ := hp
    exact hF.kept (hI.rt ▸ hs1.frame.2.1) (hI.rt ▸ hrt.2.1) hrt.2.2.1 (G := InRegions h2.blocks)
      (fun _ ⟨b, hb, hin⟩ ↦ ⟨b, (hs1.held.live b hb).1, hin⟩) hrt.1.2
  refine ⟨⟨hsv, hkc⟩, hdf2, ⟨σ3, h3, tb3, ?_, hret⟩, fun p hne ↦ ?_⟩
  rotate_left
  · by_cases hw : W' p
    · exact .inr hw
    refine .inl ?_
    have hk01 : Kept X.d.m0.dmem d1.dmem := hk0.trans hk1
    have hunm : (d1.dmem.get? p).isNone → Unm X.d.m0 p := fun h ↦
      ProverX64V3Clmul.KeccakGkr.isNone_of_kept hk01 h
    have ownO : σ2.own p → Out X.d p ∨ Unm X.d.m0 p := fun h ↦ by
      rcases hs1.own h with h | h | h
      · exact .inl (.inl h)
      · exact .inr h
      · exact .inl (.inr (.inr (.inl h)))
    have blkO : InRegions h2.blocks p → Out X.d p ∨ Unm X.d.m0 p := fun ⟨b, hb, hpb⟩ ↦ by
      rcases hs1.handed b hb with h | hd
      · exact .inl (.inr (.inr (.inl ⟨b, h, hpb⟩)))
      · rcases (handed_byte hd hpb).1 with h | h | h
        · exact .inl (.inl h)
        · exact .inr h
        · exact .inl (.inr (.inr (.inl h)))
    obtain ⟨-, -, σ', h', tb', hrt, -, -, -, hts, -, -, hth, -, -⟩ := hp
    have hc : σ2.own p ∨ scratch d1 X.d.S p ∨
        (SegW X.d.sa h2 s'.seg X.d.pg X.d.n p ∨ W' p ∨ TableMem tb' p) ∨
        (d1.dmem.get? p).isNone := by
      by_contra hn
      exact hne (hrt.2.2.2.1 p hn)
    rcases hc with h | h | ((h | ⟨b, hb, hpb⟩ | ⟨kc, hkc, hko, hin⟩) | h | h | ⟨x, hx, hin⟩) | h
    · exact (ownO h).elim (.inr ∘ .inl) (.inr ∘ .inr)
    · unfold scratch at h
      rw [hr1] at h
      exact .inr (.inl (.inr (.inl h)))
    · exact .inl h
    · exact (blkO ⟨b, hb, hpb⟩).elim (.inr ∘ .inl) (.inr ∘ .inr)
    · have hown : segOwn s'.seg kc = segOwn X.d.s.seg kc := by unfold segOwn; rw [ho]
      exact .inr (.inl (.inr (.inr (.inr (.inl ⟨kc, hkc, hown ▸ hko, hin⟩)))))
    · exact absurd h hw
    · exact .inr (.inl (.inr (.inr (.inr (.inr (.inl h))))))
    · cases htb1 : X.d.tb with
      | some y =>
        have e2 : tb2 = X.d.tb := hs1.table (by rw [htb1]; rfl)
        have e3 : tb' = tb2 := hts (by rw [e2, htb1]; rfl)
        exact .inr (.inl (.inr (.inr (.inr (.inr (.inr ⟨x, by
          show X.d.tb = some x; rw [← e2, ← e3]; exact hx, hin⟩))))))
      | none =>
        obtain ⟨b, hb, hinb⟩ := hin
        cases htb2 : tb2 with
        | some y =>
          have e3 : tb' = tb2 := hts (by rw [htb2]; rfl)
          have hbn : b ∈ tableNew X.d.tb tb2 := by
            rw [htb1, htb2]; rw [e3, htb2] at hx; cases hx; exact hb
          rcases (handed_byte (hs1.tableHanded b hbn) hinb).1 with h | h | h
          · exact .inr (.inl (.inl h))
          · exact .inr (.inr h)
          · exact .inr (.inl (.inr (.inr (.inl h))))
        | none =>
          have hbn : b ∈ tableNew tb2 tb' := by rw [htb2, hx]; exact hb
          rcases (handed_byte (hth b hbn) hinb).1 with h | h | h
          · exact (ownO h).elim (.inr ∘ .inl) (.inr ∘ .inr)
          · exact .inr (.inr (hunm h))
          · exact (blkO h).elim (.inr ∘ .inl) (.inr ∘ .inr)
    · exact .inr (.inr (hunm h))
  refine (SegStep.trans H.on.rt.2.2.1 H.on.held.live hs1 hs2 ho
    fun p h1 h2 ↦ FrameAddress.out_window H hr1 h1 h2).mono fun p hp ↦ ?_
  rcases hp with hp | hp | hp
  · exact hp
  · exact .inl (scratch_win H hr1 hp)
  · exact hW' p hp

/-- **A call on the segment from a cut, writing `W'`** (`step_callW`), the machine at the cut
stepped to `s'` in tables `h2` with `Q h2`; also the step to the call leaf (`step_toCall`). -/
theorem stepped_callW {E : RunCfg} (hF : E.Full) (hI : HIn E X.d) (H : HFrame X.d) {fr : List (Nat × Nat)} (hfr : FrIn X fr)
    {s' : SegMem GPow} {Q : SegHdrs → Prop} {d d1 : MachineData} (hst : Stepped X fr s' Q d)
    (hr : rspOf d = X.d.R) (hk0 : Kept X.d.m0.dmem d.dmem) (hdf : d.df = false) (ho : s'.seg.own = X.d.s.seg.own)
    (hr1 : rspOf d1 = X.d.R - 8#64) (hdf1 : d1.df = false) (hk1 : Kept d.dmem d1.dmem)
    {Y : BitVec 64 → Prop} (hw1 : SameOutside d.dmem d1.dmem Y)
    (hY : ∀ p, Y p → InRange (frameReg X.d.R).1 (frameReg X.d.R).2 p ∧ WP X fr p)
    {W' : BitVec 64 → Prop} (hW' : ∀ p, W' p → WP X fr p) :
    ∃ σ2 h2 tb2, Q h2 ∧
      SegStep X.d.rt (X.d.S + 8) X.d.σ X.d.sa X.d.h X.d.s X.d.pg X.d.pgt X.d.ga X.d.n X.d.gh
        X.d.tb (WP X fr) σ2 h2 s' tb2 X.d.m0 d1 ∧
      SegCallPre X.d.rt X.d.S σ2 X.d.sa h2 s' X.d.pg X.d.pgt X.d.ga X.d.n X.d.gh tb2 d1 ∧
      ∀ {s'' : SegMem GPow} {ret : SegHdrs → MachineData → Prop} {d2 : MachineData},
        SegCallPost X.d.rt X.d.S σ2 X.d.sa h2 s' X.d.pg X.d.pgt X.d.ga X.d.n X.d.gh tb2 s''
          W' ret d1 d2 →
        Saved d1 d2 ∧ d2.df = false ∧ (∃ σ3 h3 tb3, SegStep X.d.rt (X.d.S + 8) X.d.σ X.d.sa X.d.h
          X.d.s X.d.pg X.d.pgt X.d.ga X.d.n X.d.gh X.d.tb (WP X fr) σ3 h3 s'' tb3 X.d.m0 d2 ∧
          ret h3 d2) ∧
        ∀ p, d2.dmem.get? p ≠ d1.dmem.get? p →
          (InRange X.d.sa segBytes p ∨ Out X.d p ∨ Unm X.d.m0 p) ∨ W' p := by
  obtain ⟨σ2, h2, tb2, hs, hq⟩ := hst
  exact ⟨σ2, h2, tb2, hq, step_toCall H hs hr ho hk1 hw1 hY,
    step_callW hF hI H hfr hs hr hk0 hdf ho hr1 hdf1 hk1 hw1 hY hW'⟩

/-- **A call on the segment from a cut** (`stepped_callW`), the callee writing nothing of its
own. -/
theorem stepped_call {E : RunCfg} (hF : E.Full) (hI : HIn E X.d) (H : HFrame X.d) {fr : List (Nat × Nat)} (hfr : FrIn X fr)
    {s' : SegMem GPow} {Q : SegHdrs → Prop} {d d1 : MachineData} (hst : Stepped X fr s' Q d)
    (hr : rspOf d = X.d.R) (hk0 : Kept X.d.m0.dmem d.dmem) (hdf : d.df = false) (ho : s'.seg.own = X.d.s.seg.own)
    (hr1 : rspOf d1 = X.d.R - 8#64) (hdf1 : d1.df = false) (hk1 : Kept d.dmem d1.dmem)
    {Y : BitVec 64 → Prop} (hw1 : SameOutside d.dmem d1.dmem Y)
    (hY : ∀ p, Y p → InRange (frameReg X.d.R).1 (frameReg X.d.R).2 p ∧ WP X fr p) :
    ∃ σ2 h2 tb2, Q h2 ∧
      SegCallPre X.d.rt X.d.S σ2 X.d.sa h2 s' X.d.pg X.d.pgt X.d.ga X.d.n X.d.gh tb2 d1 ∧
      ∀ {s'' : SegMem GPow} {ret : SegHdrs → MachineData → Prop} {d2 : MachineData},
        SegCallPost X.d.rt X.d.S σ2 X.d.sa h2 s' X.d.pg X.d.pgt X.d.ga X.d.n X.d.gh tb2 s''
          (fun _ ↦ False) ret d1 d2 →
        Saved d1 d2 ∧ d2.df = false ∧ (∃ σ3 h3 tb3, SegStep X.d.rt (X.d.S + 8) X.d.σ X.d.sa X.d.h
          X.d.s X.d.pg X.d.pgt X.d.ga X.d.n X.d.gh X.d.tb (WP X fr) σ3 h3 s'' tb3 X.d.m0 d2 ∧
          ret h3 d2) ∧
        ∀ p, d2.dmem.get? p ≠ d1.dmem.get? p →
          InRange X.d.sa segBytes p ∨ Out X.d p ∨ Unm X.d.m0 p := by
  obtain ⟨σ2, h2, tb2, hq, -, hpre, hpost⟩ :=
    stepped_callW (W' := fun _ ↦ False) hF hI H hfr hst hr hk0 hdf ho hr1 hdf1 hk1 hw1 hY fun _ h ↦ h.elim
  refine ⟨σ2, h2, tb2, hq, hpre, fun hp ↦ ?_⟩
  obtain ⟨a, b, c, d⟩ := hpost hp
  exact ⟨a, b, c, fun p hne ↦ (d p hne).elim id False.elim⟩

/-- **A call on the segment from a cut over the frame and the segment, writing `W'`**: the
callee's contract, its precondition from `step_callW` (and the step to the cut's machine), and
the cut after it from the callee's `SegCallPost`, or a stop entry. The walk to the call wrote
only the return slot; the callee's own writes `W'` are frame bytes the piece writes, in the call's ranges `clim`; the target `B` states
the aligned frame words `os`. -/
theorem seg_callWS {E : RunCfg} (hF : E.Full) (hI : HIn E X.d) (H : HFrame X.d) {fr : List (Nat × Nat)} (hfr : FrIn X fr) {A B : Cut2}
    {restA : List (Nat × Nat)} (hArs : A.rs = rs ++ restA) (hAb : A.born = [])
    {rest : List (Nat × Nat)} (hBrs : B.rs = rs ++ rest)
    {os : List Nat} (hos : ∀ o ∈ os, 8 ≤ o ∧ (o - 8) % 16 = 0)
    (hBb : B.bounds = aligned os)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH A P g st) (hg : Gh X g) (hdf : st.data.df = false)
    (hmapA : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.envAt k g st.data).regions[r]? = some (b, n) →
      2 ≤ r → ∀ i < n, (X.d.m0.dmem.get? (b + BitVec.ofNat 64 i)).isSome)
    {s' : SegMem GPow} {Q : SegHdrs → Prop} (hst : Stepped X fr s' Q st.data)
    (hr0 : rspOf st.data = X.d.R) (ho : s'.seg.own = X.d.s.seg.own)
    {S : SState} {st1 : MachineState} (hm : Match (A.envAt k g st.data) S st1.data)
    {l : Label} {i : Nat} (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l i)) (hi : B.i = i)
    {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM clim : List (Nat × Nat × Nat)}
    (hok : callOk2 σ res resM A B 2 S limCall clim [] = true)
    (hlim : writesWithin S limCall = true)
    (hcov : (A.dirty ++ limCall ++ clim).all (covered σ (exOf res resM) A B) = true)
    (hrsp : S.reg .rsp = some (.ptr 0 0))
    (hclS : ∀ a, InRange X.d.sa segBytes a → InLim (A.envAt k g st.data) clim a)
    {W' : BitVec 64 → Prop} (hW' : ∀ p, W' p → WP X fr p)
    (hWc : ∀ a, W' a → InLim (A.envAt k g st.data) clim a)
    (hBal : ∀ d2 : MachineData, ∀ q ∈ B.aliases,
      q.1.eval (B.envAt k (gC σ res resM (A.envAt k g st.data) d2) d2) =
        (B.envAt k (gC σ res resM (A.envAt k g st.data) d2) d2).base q.2.1 + BitVec.ofInt 64 q.2.2)
    {Pc : RtState → SegHdrs → Option GPowHdr → MachineData → Prop}
    {Qc : RtState → SegHdrs → Option GPowHdr → MachineData → MachineData → Prop}
    {P' : (Nat → BitVec 64) → MachineData → Prop}
    (hspec : ∀ σ2 h2 tb2 m, Pc σ2 h2 tb2 m → Eventually E.tr (fun st ↦
      (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Qc σ2 h2 tb2 m st.data) ∨ E.Stp st)
      ⟨m, Kraken.Labels.label! l⟩)
    (hPc : ∀ σ2 h2 tb2, Q h2 →
      SegStep X.d.rt (X.d.S + 8) X.d.σ X.d.sa X.d.h X.d.s X.d.pg X.d.pgt X.d.ga X.d.n X.d.gh
        X.d.tb (WP X fr) σ2 h2 s' tb2 X.d.m0 st.data →
      SegCallPre X.d.rt X.d.S σ2 X.d.sa h2 s' X.d.pg X.d.pgt X.d.ga X.d.n X.d.gh tb2 st1.data →
      rspOf st1.data = X.d.R - 8#64 → Pc σ2 h2 tb2 st1.data)
    (hB : ∀ σ2 h2 tb2 d2, Q h2 → Qc σ2 h2 tb2 st1.data d2 → ∃ (s'' : SegMem GPow)
      (ret : SegHdrs → MachineData → Prop),
      SegCallPost X.d.rt X.d.S σ2 X.d.sa h2 s' X.d.pg X.d.pgt X.d.ga X.d.n X.d.gh tb2 s''
        W' ret st1.data d2 ∧
      ∀ σ3 h3 tb3, SegStep X.d.rt (X.d.S + 8) X.d.σ X.d.sa X.d.h X.d.s X.d.pg X.d.pgt X.d.ga
        X.d.n X.d.gh X.d.tb (WP X fr) σ3 h3 s'' tb3 X.d.m0 d2 → ret h3 d2 → d2.df = false →
        Gh X (gC σ res resM (A.envAt k g st.data) d2) ∧
        Fresh2 X.d.m0 d2 (Out X.d) B (gC σ res resM (A.envAt k g st.data) d2) 2 ∧
        P' (gC σ res resM (A.envAt k g st.data) d2) d2) :
    Eventually E.tr (fun st2 ↦ At2 k X.d.m0 8 (Out X.d) NoH B P'
      (gC σ res resM (A.envAt k g st.data) st2.data) st2 ∨ E.Stp st2) st1 := by
  have hwf := hA.wf
  have hreg := regions_eq (k := k) (B := A) (rest := restA) hArs hg (d := st.data)
  have hb0 : (A.envAt k g st.data).base 0 = X.d.R - 8#64 := Env.base_eq (by rw [hreg]; rfl)
  have hr1 : rspOf st1.data = X.d.R - 8#64 := by
    show st1.data.regs.get64 .rsp = _
    rw [hm.regs .rsp _ hrsp]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [hb0]
    exact BitVec.add_zero _
  have hnwF : NoWrap (X.d.R - 8#64) 2808 := H.frame.noWrap
  have hk1 := hm.kept_ro hwf
  have hw1 : SameOutside st.data.dmem st1.data.dmem (InRange (X.d.R - 8#64) 8) := fun p hp ↦
    hm.sameOutside_within hwf hlim p fun ⟨q, hq, b, sz, hb, h1, h2⟩ ↦ hp (by
      simp only [limCall, List.mem_singleton] at hq
      subst hq
      rw [hreg] at hb
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      dsimp only at h1 h2
      unfold NoWrap at hnwF
      exact (ProverX64V3Clmul.Runtime.inRange_iff (by omega)).2 ⟨by omega, h2⟩)
  obtain ⟨σ2, h2, tb2, hs2, hq2⟩ := hst
  obtain ⟨hPc2, hpost⟩ :=
    step_callW hF hI H hfr hs2 hr0 hA.kept hdf ho hr1 (hm.df.trans hdf) hk1 hw1
      (fun p h ↦ ⟨slot_frame H h, .inr (.inl h)⟩) hW'
  have hmap0 : ∀ (r : Nat) (b : BitVec 64) (n : Nat),
      (A.envAt k g st.data).regions[r]? = some (b, n) → ∀ i < n,
        (X.d.m0.dmem.get? (b + BitVec.ofNat 64 i)).isSome := by
    intro r b n hb i hi
    have hb' := hb
    rw [hreg] at hb
    rcases r with _ | _ | r
    · simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact H.frame.mapped i hi
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact H.on.held.mapped _ List.mem_cons_self i hi
    · exact hmapA _ b n hb' (by omega) i hi
  refine At2.callSR hA (Stp := E.Stp) (B := B) (σ := σ) (res := res) (resM := resM) (p := 2)
    (cp := []) (H' := NoH) (P' := P') (lim := limCall) (clim := clim)
    (Rc := FrameAddress.RcIns (A.envAt k g st.data) X.d) hm hpc (hspec σ2 h2 tb2)
    (hPc σ2 h2 tb2 hq2 hs2 hPc2 hr1) hi hok ?_
  intro st2 hq
  obtain ⟨s'', ret, hcp, hB2⟩ := hB σ2 h2 tb2 st2.data hq2 hq
  obtain ⟨hsv, hdf2, ⟨σ3, h3, tb3, hs3, hret⟩, hchg⟩ := hpost hcp
  obtain ⟨hg2, hfr', hP'⟩ := hB2 σ3 h3 tb3 hs3 hret hdf2
  have chg : ∀ a, st2.data.dmem.get? a ≠ st1.data.dmem.get? a →
      InLim (A.envAt k g st.data) clim a ∨ Out X.d a ∨ Unm X.d.m0 a := fun a hne ↦ by
    rcases hchg a hne with (h | h | h) | h
    · exact .inl (hclS a h)
    · exact .inr (.inl h)
    · exact .inr (.inr h)
    · exact .inl (hWc a h)
  refine ⟨⟨FrameAddress.rc_frame (c := X.d) hA hAb hmap0 chg, fun a h ↦ h.out,
    fun r b n hb i hi ↦ FrameAddress.RcIns.apart hb hi, hsv.2, fun r hr ↦ hsv.1 r hr⟩,
    (fun _ h ↦ by cases h), hfr', (hBal st2.data),
    fun q hq ↦ bounds_ok H.align (by
      rw [(base_rs (k := k) (B := B) hBrs).1]; exact hg2.base) hos q (by rw [hBb] at hq; exact hq),
    fun a ha ↦ Or.inl (covered_all (gC_gok _ _ _ _ _) hcov (ha.elim id False.elim)), hP'⟩

/-- **A call on the segment from a cut over the frame and the segment, writing `W'`**
(`seg_callWS`), the callee's precondition from the frame (`FrameOk`) and `SegCallPre`. -/
theorem seg_callW {E : RunCfg} (hF : E.Full) (hI : HIn E X.d) (H : HFrame X.d) {fr : List (Nat × Nat)} (hfr : FrIn X fr) {A B : Cut2}
    {restA : List (Nat × Nat)} (hArs : A.rs = rs ++ restA) (hAb : A.born = [])
    {rest : List (Nat × Nat)} (hBrs : B.rs = rs ++ rest)
    {os : List Nat} (hos : ∀ o ∈ os, 8 ≤ o ∧ (o - 8) % 16 = 0)
    (hBb : B.bounds = aligned os)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH A P g st) (hg : Gh X g) (hdf : st.data.df = false)
    (hmapA : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.envAt k g st.data).regions[r]? = some (b, n) →
      2 ≤ r → ∀ i < n, (X.d.m0.dmem.get? (b + BitVec.ofNat 64 i)).isSome)
    {s' : SegMem GPow} {Q : SegHdrs → Prop} (hst : Stepped X fr s' Q st.data)
    (hr0 : rspOf st.data = X.d.R) (ho : s'.seg.own = X.d.s.seg.own)
    {S : SState} {st1 : MachineState} (hm : Match (A.envAt k g st.data) S st1.data)
    {l : Label} {i : Nat} (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l i)) (hi : B.i = i)
    {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM clim : List (Nat × Nat × Nat)}
    (hok : callOk2 σ res resM A B 2 S limCall clim [] = true)
    (hlim : writesWithin S limCall = true)
    (hcov : (A.dirty ++ limCall ++ clim).all (covered σ (exOf res resM) A B) = true)
    (hrsp : S.reg .rsp = some (.ptr 0 0))
    (hclS : ∀ a, InRange X.d.sa segBytes a → InLim (A.envAt k g st.data) clim a)
    {W' : BitVec 64 → Prop} (hW' : ∀ p, W' p → WP X fr p)
    (hWc : ∀ a, W' a → InLim (A.envAt k g st.data) clim a)
    (hBal : ∀ d2 : MachineData, ∀ q ∈ B.aliases,
      q.1.eval (B.envAt k (gC σ res resM (A.envAt k g st.data) d2) d2) =
        (B.envAt k (gC σ res resM (A.envAt k g st.data) d2) d2).base q.2.1 + BitVec.ofInt 64 q.2.2)
    {Pc : RtState → SegHdrs → Option GPowHdr → MachineData → Prop}
    {Qc : RtState → SegHdrs → Option GPowHdr → MachineData → MachineData → Prop}
    {P' : (Nat → BitVec 64) → MachineData → Prop}
    (hspec : ∀ σ2 h2 tb2 m, Pc σ2 h2 tb2 m → Eventually E.tr (fun st ↦
      (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Qc σ2 h2 tb2 m st.data) ∨ E.Stp st)
      ⟨m, Kraken.Labels.label! l⟩)
    (hPc : ∀ σ2 h2 tb2, Q h2 →
      FrameOk σ2 st.data.dmem X.d.R X.d.sa h2 s' X.d.pg X.d.pgt X.d.ga X.d.n X.d.gh tb2 →
      SegCallPre X.d.rt X.d.S σ2 X.d.sa h2 s' X.d.pg X.d.pgt X.d.ga X.d.n X.d.gh tb2 st1.data →
      rspOf st1.data = X.d.R - 8#64 → Pc σ2 h2 tb2 st1.data)
    (hB : ∀ σ2 h2 tb2 d2, Q h2 → Qc σ2 h2 tb2 st1.data d2 → ∃ (s'' : SegMem GPow)
      (ret : SegHdrs → MachineData → Prop),
      SegCallPost X.d.rt X.d.S σ2 X.d.sa h2 s' X.d.pg X.d.pgt X.d.ga X.d.n X.d.gh tb2 s''
        W' ret st1.data d2 ∧
      ∀ σ3 h3 tb3, SegStep X.d.rt (X.d.S + 8) X.d.σ X.d.sa X.d.h X.d.s X.d.pg X.d.pgt X.d.ga
        X.d.n X.d.gh X.d.tb (WP X fr) σ3 h3 s'' tb3 X.d.m0 d2 → ret h3 d2 → d2.df = false →
        Gh X (gC σ res resM (A.envAt k g st.data) d2) ∧
        Fresh2 X.d.m0 d2 (Out X.d) B (gC σ res resM (A.envAt k g st.data) d2) 2 ∧
        P' (gC σ res resM (A.envAt k g st.data) d2) d2) :
    Eventually E.tr (fun st2 ↦ At2 k X.d.m0 8 (Out X.d) NoH B P'
      (gC σ res resM (A.envAt k g st.data) st2.data) st2 ∨ E.Stp st2) st1 :=
  seg_callWS hF hI H hfr hArs hAb hBrs hos hBb hA hg hdf hmapA hst hr0 ho hm hpc hi hok hlim hcov hrsp
    hclS hW' hWc hBal hspec (fun σ2 h2 tb2 hq hs hpre hr ↦
      hPc σ2 h2 tb2 hq (FrameOk.of_step H.on H.frame H.lookupsOff hs).1 hpre hr) hB

/-- **A call on the segment from a cut over the frame and the segment** (`seg_callW`), the callee
writing the segment alone, no memory result. -/
theorem seg_call {E : RunCfg} (hF : E.Full) (hI : HIn E X.d) (H : HFrame X.d) {fr : List (Nat × Nat)} (hfr : FrIn X fr) {A B : Cut2}
    (hArs : A.rs = rs) (hAb : A.born = []) {rest : List (Nat × Nat)} (hBrs : B.rs = rs ++ rest)
    (hBa : B.aliases = []) {os : List Nat} (hos : ∀ o ∈ os, 8 ≤ o ∧ (o - 8) % 16 = 0)
    (hBb : B.bounds = aligned os)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH A P g st) (hg : Gh X g) (hdf : st.data.df = false)
    {s' : SegMem GPow} {Q : SegHdrs → Prop} (hst : Stepped X fr s' Q st.data)
    (hr0 : rspOf st.data = X.d.R) (ho : s'.seg.own = X.d.s.seg.own)
    {S : SState} {st1 : MachineState} (hm : Match (A.envAt k g st.data) S st1.data)
    {l : Label} {i : Nat} (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l i)) (hi : B.i = i)
    {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)}
    (hok : callOk2 σ res [] A B 2 S limCall climSeg [] = true)
    (hlim : writesWithin S limCall = true)
    (hcov : (A.dirty ++ limCall ++ climSeg).all (covered σ (exOf res []) A B) = true)
    (hrsp : S.reg .rsp = some (.ptr 0 0))
    {Pc : RtState → SegHdrs → Option GPowHdr → MachineData → Prop}
    {Qc : RtState → SegHdrs → Option GPowHdr → MachineData → MachineData → Prop}
    {P' : (Nat → BitVec 64) → MachineData → Prop}
    (hspec : ∀ σ2 h2 tb2 m, Pc σ2 h2 tb2 m → Eventually E.tr (fun st ↦
      (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Qc σ2 h2 tb2 m st.data) ∨ E.Stp st)
      ⟨m, Kraken.Labels.label! l⟩)
    (hPc : ∀ σ2 h2 tb2, Q h2 →
      FrameOk σ2 st.data.dmem X.d.R X.d.sa h2 s' X.d.pg X.d.pgt X.d.ga X.d.n X.d.gh tb2 →
      SegCallPre X.d.rt X.d.S σ2 X.d.sa h2 s' X.d.pg X.d.pgt X.d.ga X.d.n X.d.gh tb2 st1.data →
      rspOf st1.data = X.d.R - 8#64 → Pc σ2 h2 tb2 st1.data)
    (hB : ∀ σ2 h2 tb2 d2, Q h2 → Qc σ2 h2 tb2 st1.data d2 → ∃ (s'' : SegMem GPow)
      (ret : SegHdrs → MachineData → Prop),
      SegCallPost X.d.rt X.d.S σ2 X.d.sa h2 s' X.d.pg X.d.pgt X.d.ga X.d.n X.d.gh tb2 s''
        (fun _ ↦ False) ret st1.data d2 ∧
      ∀ σ3 h3 tb3, SegStep X.d.rt (X.d.S + 8) X.d.σ X.d.sa X.d.h X.d.s X.d.pg X.d.pgt X.d.ga
        X.d.n X.d.gh X.d.tb (WP X fr) σ3 h3 s'' tb3 X.d.m0 d2 → ret h3 d2 → d2.df = false →
        Gh X (gC σ res [] (A.envAt k g st.data) d2) ∧
        Fresh2 X.d.m0 d2 (Out X.d) B (gC σ res [] (A.envAt k g st.data) d2) 2 ∧
        P' (gC σ res [] (A.envAt k g st.data) d2) d2) :
    Eventually E.tr (fun st2 ↦ At2 k X.d.m0 8 (Out X.d) NoH B P'
      (gC σ res [] (A.envAt k g st.data) st2.data) st2 ∨ E.Stp st2) st1 := by
  have hreg := regions_eq (k := k) (B := A) (rest := []) (by rw [hArs, List.append_nil]) hg
    (d := st.data)
  refine seg_callW hF hI H hfr (restA := []) (by rw [hArs, List.append_nil]) hAb hBrs hos hBb hA hg
    hdf (fun r b n hb hr ↦ by
      rw [hreg, List.getElem?_eq_none (by simp; omega)] at hb; cases hb)
    hst hr0 ho hm hpc hi hok hlim hcov
    hrsp (fun a h ↦ ?_) (W' := fun _ ↦ False) (fun _ h ↦ h.elim) (fun _ h ↦ h.elim)
    (fun _ q hq ↦ by rw [hBa] at hq; cases hq) hspec hPc hB
  have hnwS : NoWrap X.d.sa segBytes := H.on.held.disj.1 _ List.mem_cons_self
  obtain ⟨h1, h2⟩ := (ProverX64V3Clmul.Runtime.inRange_iff hnwS).1 h
  exact FrameAddress.inLim_of (b := X.d.sa) (sz := 272) (by rw [hreg]; rfl) (by omega)
    (by unfold segBytes at h2; omega)

end

end ProverX64V3Clmul.Execute.SegWalk.PutKit
