module

public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.Body
public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.Env

/-!
# `Mem::spread` (x86-64): the run's invariant across the body's steps

What the pieces share to carry `SInv` from one cut to the next:

- `BStep.write`: a step extended by writes the run may make (the start's runtime's bytes, unmapped
  bytes, the start's blocks, `W`), none the runtime's now nor a GOT slot;
- `SInv.stack_off`: a byte of the call's stack is none of the runtime's, the blocks held, the
  `Mem`'s footprint, `TABLE`'s memory;
- `SCtx.Pre.base`, `SInv.base`: the frame, the `Mem` and `v` (the walks' first regions);
- `SInv.bheld`: the blocks held (`BHeld`), for `BStep.trans`;
- `SInv.rtPre`: the runtime's precondition at a call from the body.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.Spread

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (Frame apart_of_pairwise not_inRange_of_apart' isNone_of_kept
  not_isNone_of_isSome scratchRet_iff scratch_iff toNat_sub_of_le toNat_add_of_lt)
open ProverX64V3Clmul.Execute.SegWalk (base_off handed_byte not_own_of_live inRange_of_lt
  mem_tableNew)
open ProverAsm.Model.Hints (babyTable)

public section

variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σ1 : RtState} {B B1 : List Region}
  {tb tb1 : Option GPowHdr} {W : BitVec 64 → Prop} {m m1 m2 : MachineData}

omit [Kraken.Labels] in
/-- A handed block stays handed while memory stays mapped. -/
theorem handed_kept {G : BitVec 64 → Prop} {b : BitVec 64} {n : Nat}
    (h : Handed S σ σ1 G m m1 b n) (hk : Kept m1.dmem m2.dmem) : Handed S σ σ1 G m m2 b n :=
  ⟨fun i hi ↦ hk _ (h.1 i hi), h.2⟩

/-- **A step extended by writes**: memory then changed only in `W'`, bytes the run may write (the
start's runtime's, unmapped, the start's blocks', `W`'s), none the runtime's now nor a GOT slot. -/
theorem BStep.write {W' : BitVec 64 → Prop} (hs : BStep rt S σ B tb W σ1 B1 tb1 m m1)
    (hk : Kept m1.dmem m2.dmem) (hw : SameOutside m1.dmem m2.dmem W')
    (hW : ∀ p, W' p → σ.own p ∨ (m.dmem.get? p).isNone ∨ InRegions B p ∨ W p)
    (hown : ∀ p, W' p → ¬ σ1.own p)
    (hgot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ W' (gotAddr l + BitVec.ofNat 64 i)) :
    BStep rt S σ B tb W σ1 B1 tb1 m m2 := by
  obtain ⟨hk1, hinv, hla, hs1, ho, hgs⟩ := hs.frame
  refine ⟨⟨fun p hp hm ↦ hk p (hk1 p hp hm), rt.inv_frame σ1 _ _ hinv fun p hp ↦ hw p fun h ↦ hown p h hp,
    ProverX64V3Clmul.Runtime.LiveApart.of_kept hla hk, fun p hp ↦ (hw p fun h ↦ hp ?_).trans (hs1 p hp),
    ho, ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside hgs.1 hw hgot, hgs.2⟩, hs.table, hs.live,
    fun b hb ↦ (hs.handed b hb).imp_right fun h ↦ handed_kept h hk,
    fun b hb ↦ handed_kept (hs.tableHanded b hb) hk⟩
  rcases hW p h with h | h | h | h
  · exact .inl h
  · exact .inr (.inr (.inr h))
  · exact .inr (.inr (.inl h))
  · exact .inr (.inl (.inr (.inr h)))

/-- `TABLE`'s blocks, once built, are live. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.MemHeld.tableLive {d : DataMem} {ma : BitVec 64} {hm : MemHdrs}
    {x : ProverAsm.Model.Execute.Mem ProverAsm.Model.Hints.GPow} (H : MemHeld σ d ma hm x tb) :
    ∀ g, tb = some g → ∀ b ∈ g.blocks babyTable, b ∈ σ.live := by
  intro g hg b hb
  have ht := H.table
  rw [hg] at ht
  exact (ht.2.2.2.2.2.2.2.1 b hb).1

variable {c : SCtx} {s : St} {tmp : List Region}

/-- **A byte of the call's stack** is not the runtime's, of no block held, not the `Mem`'s, off the
`Mem`'s footprint and `TABLE`'s memory. -/
theorem SInv.stack_off (h : SInv c s tmp m) (hP : c.Pre) {p : BitVec 64}
    (hp : scratchRet c.m0 c.T p) :
    ¬ s.σ.own p ∧ ¬ InRegions (s.hm.blocks s.x ++ tmp) p ∧ ¬ InRange c.ma memBytes p ∧
      ¬ memFoot c.ma s.hm s.x p ∧ ¬ TableMem s.tb p := by
  obtain ⟨hmap, ho, hB⟩ := hP.stack0 hp
  have hno : ¬ s.σ.own p := h.notOwn ho hmap hB
  have hreg : ¬ InRegions (s.hm.blocks s.x ++ tmp) p := fun ⟨b, hb, hpb⟩ ↦
    src_not_stack hp (h.src hP hb hpb)
  have hsnw : NoWrap (rspOf c.m0 - BitVec.ofNat 64 c.T) (c.T + 8) := Calib.frame_noWrap hP.1.rt.1
  have hma : ¬ InRange c.ma memBytes p := fun hm ↦
    not_inRange_of_apart' (hP.1.held.disj.1 _ List.mem_cons_self) hsnw
      (hP.1.stack _ List.mem_cons_self) hm hp
  refine ⟨hno, hreg, hma, ?_, ?_⟩
  · rintro (⟨r, hr, hpr⟩ | ⟨h0, hpr⟩)
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact hma hpr
      · exact hreg ⟨r, List.mem_append_left _ hr, hpr⟩
    · obtain ⟨h00, hctrl⟩ := h.mask h0
      rw [hctrl] at hpr
      have H0 := hP.1.held
      obtain ⟨hw1, hw2⟩ := links_words H0.full
      obtain ⟨hnwc, -⟩ := H0.empty.1 c.hm0.ctrl hw1 (by rw [← h00]; exact hw2)
      exact not_inRange_of_apart' hnwc hsnw (hP.1.emptyStack h00) hpr hp
  · have ht := hP.1.held.table
    rintro (hpr | ⟨g, hg, b, hb, hpb⟩)
    · exact not_inRange_of_apart' ht.2.1 hsnw hP.1.tableOff.1 hpr hp
    · cases ht0 : c.tb0 with
      | some g0 =>
        have e : s.tb = c.tb0 := h.step.table (by rw [ht0]; rfl)
        rw [e, ht0, Option.some.injEq] at hg
        subst hg
        rw [ht0] at ht
        exact not_inRange_of_apart' (ht.2.2.2.2.2.2.2.1 b hb).2.2 hsnw
          (hP.1.tableOff.2 _ ht0 b hb) hpb hp
      | none =>
        have hnew : b ∈ tableNew c.tb0 s.tb := by rw [ht0, hg]; exact hb
        exact (handed_byte (h.step.tableHanded b hnew) hpb).2.2 hp

omit [Kraken.Labels] in
/-- The call's stack is among its writes. -/
theorem SCtx.scratch_W {p : BitVec 64} (hp : scratch c.m0 c.T p) : c.W p := .inl hp

omit [Kraken.Labels] in
/-- A byte of the stack below RSP is one of the stack with the return address. -/
theorem scratchRet_of_scratch {m : MachineData} {S : Nat} {p : BitVec 64} (hp : scratch m S p) :
    scratchRet m S p := by
  unfold scratch scratchRet InRange at *
  omega

/-- **The frame, the `Mem` and `v`** at the call. -/
theorem SCtx.Pre.base (hP : c.Pre) : Base c.F c.ma c.vp c.m0.dmem := by
  have hT := hP.1.rt.1.1
  have htop := hP.1.rt.1.2.1
  have hF := hP.F_toNat
  have hsnw : NoWrap (rspOf c.m0 - BitVec.ofNat 64 c.T) (c.T + 8) := Calib.frame_noWrap hP.1.rt.1
  have hsN : (rspOf c.m0 - BitVec.ofNat 64 c.T).toNat = (rspOf c.m0).toNat - c.T :=
    toNat_sub_of_le hT
  have hfr : ∀ a n, Apart a n (rspOf c.m0 - BitVec.ofNat 64 c.T) (c.T + 8) →
      Apart c.F frameBytes a n := fun a n h ↦ by
    unfold Apart at *
    rw [hsN] at h
    rw [hF]
    unfold SCtx.T frameBytes at *
    omega
  obtain ⟨hvm, hvnw, -, -, hvs⟩ := hP.2.2.1
  have hmaS := hP.1.stack _ (List.mem_cons_self (a := (c.ma, memBytes)))
  refine ⟨fun i hi ↦ ?_, ?_, hP.1.held.mapped, hP.1.held.disj.1 _ List.mem_cons_self, hvm, hvnw,
    hfr _ _ hmaS, hfr _ _ hvs, apart_symm' (hP.2.2.2.1 _ List.mem_cons_self).2⟩
  · have hFi : (c.F + BitVec.ofNat 64 i).toNat = c.F.toNat + i :=
      toNat_add_of_lt (by unfold frameBytes at hi; omega)
    refine (hP.stack0 ?_).1
    rw [scratchRet_iff hT htop, hFi, hF]
    unfold SCtx.T frameBytes at *
    omega
  · unfold NoWrap frameBytes
    rw [hF]
    omega

/-- No byte of the frame is one a run hands out: it is the call's stack. -/
theorem SCtx.Pre.F_ext (hP : c.Pre) : ∀ i < frameBytes, ¬ c.Src (c.F + BitVec.ofNat 64 i) := fun i hi ⟨_, hs⟩ ↦ hs (by
  have hT := hP.1.rt.1.1
  have htop := hP.1.rt.1.2.1
  have hF := hP.F_toNat
  have hFn := hP.base.frameNw
  unfold NoWrap at hFn
  unfold SCtx.T frameBytes at *
  rw [scratchRet_iff hT htop, toNat_add_of_lt (by omega), hF]
  omega)

/-- The frame, the `Mem` and `v` during the run. -/
theorem SInv.base (h : SInv c s tmp m) (hP : c.Pre) : Base c.F c.ma c.vp m.dmem :=
  { hP.base with
    frame := h.mapped_ext hP hP.base.frame hP.F_ext
    mem := fun i hi ↦ h.held.mapped i (lt_of_lt_of_le hi (by decide))
    v := h.mapped_ext hP hP.base.v hP.v_ext }

/-- The runtime owns no byte of a range of which a run hands out none. -/
theorem SInv.ext_notOwn (h : SInv c s tmp m) (hP : c.Pre) {a : BitVec 64} {n : Nat}
    (hx : ∀ i < n, ¬ c.Src (a + BitVec.ofNat 64 i)) : ∀ i < n, ¬ s.σ.own (a + BitVec.ofNat 64 i) := fun i hi ho ↦ by
  by_cases hs : scratchRet c.m0 c.T (a + BitVec.ofNat 64 i)
  · exact (h.stack_off hP hs).1 ho
  · exact hx i hi ⟨h.own ho, hs⟩

/-- **The frame, the `Mem` and `v` after a call** that released only the runtime's own memory. -/
theorem SInv.base_call (h : SInv c s tmp m) (hP : c.Pre) {m' : MachineData} (hk : KeptOff s.σ.own m.dmem m'.dmem) :
    Base c.F c.ma c.vp m'.dmem :=
  { h.base hP with
    frame := fun i hi ↦ hk _ (h.ext_notOwn hP hP.F_ext i hi) ((h.base hP).frame i hi)
    mem := fun i hi ↦ hk _ (h.held.notOwned _ ⟨_, List.mem_cons_self, inRange_of_lt _
      (lt_of_lt_of_le hi (by show 768 ≤ memBytes; decide))⟩) ((h.base hP).mem i hi)
    v := fun i hi ↦ hk _ (h.ext_notOwn hP hP.v_ext i hi) ((h.base hP).v i hi) }

/-- **The blocks held**: live, positive; `TABLE`'s none of them. -/
theorem SInv.bheld (h : SInv c s tmp m) : BHeld s.σ m.dmem (s.hm.blocks s.x ++ tmp) s.tb := by
  have H := h.held
  have hla := h.step.frame.2.2.1
  have hlive : ∀ b ∈ s.hm.blocks s.x ++ tmp, b ∈ s.σ.live := fun b hb ↦ by
    rcases List.mem_append.mp hb with hb | hb
    · exact (H.live b hb).1
    · exact (h.tmpLive b hb).1
  refine ⟨fun b hb ↦ ⟨hlive b hb, (hla.2.2 b (hlive b hb)).1, (hla.2.2 b (hlive b hb)).2.1⟩,
    fun b hb ↦ ?_, fun g hg b hb ↦ ?_⟩
  · rcases List.mem_append.mp hb with hb | hb
    · exact H.pos b hb
    · exact (h.tmpLive b hb).2.1
  · have ht := H.table
    rw [hg] at ht
    obtain ⟨hl, -, -⟩ := ht.2.2.2.2.2.2.2.1 b hb
    have hpos : 0 < b.2 := babyBlocksPos g ht.2.2.2.2.2.1.2.1 b hb
    refine ⟨hl, hpos, fun hbB ↦ ?_⟩
    have hap : Apart b.1 b.2 b.1 b.2 := by
      rcases List.mem_append.mp hbB with hbB | hbB
      · exact (H.offTable b (List.mem_cons_of_mem _ hbB)).2 g hg b hb
      · exact (h.tmpTable b hbB).2 g hg b hb
    unfold Apart at hap
    omega

/-- **The runtime's precondition at a call from the body**, the callee's stack inside the call's. -/
theorem SInv.rtPre (h : SInv c s tmp m) (hP : c.Pre)
    (h1 : (rspOf c.m0).toNat - 352 ≤ (rspOf m).toNat) (h2 : (rspOf m).toNat ≤ (rspOf c.m0).toNat)
    (hsubR : ∀ p, scratchRet m c.S p → scratchRet c.m0 c.T p) :
    RtPre c.rt c.S s.σ m := by
  have hT := hP.1.rt.1.1
  have htop := hP.1.rt.1.2.1
  have e : c.T = c.S + 352 := rfl
  have hfr := h.step.frame
  refine ⟨⟨by omega, by omega, fun i hi ↦ ?_⟩, hfr.2.1, hfr.2.2.1, fun p hp ↦ ?_, hfr.2.2.2.2.2.1,
    fun l hl i hi hp ↦ hP.1.rt.2.2.2.2.2 l hl i hi (hsubR _ hp)⟩
  · obtain ⟨hmap, ho, hB⟩ := hP.stack0 (hsubR _ (inRange_of_lt _ hi))
    exact hfr.kept_at hmap ho hB
  · obtain ⟨hmap, ho, hB⟩ := hP.stack0 (hsubR p hp)
    exact h.notOwn ho hmap hB

end

end ProverX64V3Clmul.Execute.WalkMem.Spread
