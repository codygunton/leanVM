module

public import ProverX64V3Clmul.Execute.WalkMem.Bridge
public import ProverX64V3Clmul.Execute.WalkMem.Acc
public import ProverX64V3Clmul.Execute.SegWalk.Swap

/-!
# `walk::<Mem>`'s handlers: the loop's state after a call on the `Mem` (x86-64)

A handler calls the `Mem`'s functions (`Mem::grow`, `Mem::spread`, `Mem::link`, `Mem::conflict`,
and the g-power table's `GPow::extend`, `GPow::log_miss`, `Index::insert`) by MemCallees' contracts
(`WalkMem/Callees.lean`): from `On.memCallPre`, a call returns in `MemCallPost`, the `Mem` in
memory as `MemHeld`. `Held.of_call` puts the loop's `Held` back together: the new `Mem` and its
blocks, the runtime's new state and `TABLE`, the rest of the loop's objects where memory agrees.

The argument is about the regions: the loop's regions are the others (`others`: the frame, the
result, the `Run`, the `Vec<Lanes>` and the other blocks) and the `Mem`'s (`memRegions`), up to
order (`regions_perm`). A new block of the `Mem`'s, or of `TABLE`'s, is fresh: each of its bytes
was the runtime's, unmapped or an old block's of the `Mem`'s (`apart_of_fresh`), so it is apart
from every region that had none of those (`Safe`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun (runBytes walkResBytes)
open ProverX64V3Clmul.Hints (GPowHdr tableNew TableStep OffTable TableMem tableLabel tableBytes lookupLabels
  vtableLabel)
open ProverAsm.Model.Hints (GPow babyTable)
open ProverX64V3Clmul.Hints (inRange_off0)

@[expose] public section

/-- What `Held` reads besides the `Mem` and `TABLE`: `HeldReadsX` but `TABLE`'s memory. -/
def HeldReadsY [Kraken.Labels] (c : Ctx) (s : LS) (p : BitVec 64) : Prop :=
  InRange (c.slot 92) 4 p ∨ InRange (c.slot 956) 4 p ∨ InRange c.rows 192 p ∨
    InRange c.ra runBytes p ∨ InRange c.la 24 p ∨ InRegions s.otherBlocks p ∨
    (s.hm.t.mask = 0 ∧ InRange s.hm.ctrl 16 p) ∨
    c.K.reads p ∨ (∃ q ∈ roData, InRange q.1 q.2 p) ∨ InRegions errConstRegions p

/-- **The baby table's blocks are not empty** (its strides', its two indices'), for a header of
strides' capacity not zero. -/
def BabyBlocksPos : Prop :=
  ∀ h : GPowHdr, h.cap ≠ 0 → ∀ b ∈ h.blocks babyTable, 0 < b.2

/-- The loop's regions besides the `Mem`'s: the frame, the result, the `Run`, the `Vec<Lanes>`'s
header, the blocks besides the `Mem`'s. -/
def others (c : Ctx) (s : LS) : List Region :=
  [c.frameReg, (c.res, walkResBytes), (c.ra, runBytes), (c.la, 24)] ++ s.otherBlocks

/-- **A safe region** in `d` for the runtime at `σ`: not wrapping, not empty, each byte data
memory, not the runtime's and not `G`'s. -/
def Safe (σ : RtState) (d : DataMem) (G : BitVec 64 → Prop) (r : Region) : Prop :=
  NoWrap r.1 r.2 ∧ 0 < r.2 ∧ ∀ q, InRange r.1 r.2 q → (d.get? q).isSome ∧ ¬ σ.own q ∧ ¬ G q

end

public section

variable {d d' : DataMem}

/-- A byte of a range is its base plus an offset below its size. -/
theorem inRange_byte {a p : BitVec 64} {n : Nat} (h : InRange a n p) :
    ∃ i < n, p = a + BitVec.ofNat 64 i :=
  ⟨(p - a).toNat, h, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; abel⟩

/-- What holds of each byte from `a` holds of a byte in the range. -/
theorem of_byte {a p : BitVec 64} {n : Nat} {P : BitVec 64 → Prop}
    (hf : ∀ i < n, P (a + BitVec.ofNat 64 i)) (h : InRange a n p) : P p := by
  obtain ⟨i, hi, rfl⟩ := inRange_byte h
  exact hf i hi

/-- **A fresh block is apart from a safe region**: each byte of the block was the runtime's,
unmapped or `G`'s; none of the region's is. -/
theorem apart_of_fresh {p : BitVec 64} {n : Nat} {G : BitVec 64 → Prop} {σ : RtState} {r : Region}
    (hf : ∀ i < n, σ.own (p + BitVec.ofNat 64 i) ∨ (d.get? (p + BitVec.ofNat 64 i)).isNone ∨
      G (p + BitVec.ofNat 64 i))
    (hn : 0 < n) (hr : Safe σ d G r) : Apart p n r.1 r.2 :=
  (ProverX64V3Clmul.Hints.apart_of_notIn hr.2.1 hn hr.1 fun j hj hin ↦ by
    obtain ⟨hm, ho, hg⟩ := hr.2.2 _ hin
    rcases hf j hj with h | h | h
    · exact ho h
    · exact KeccakGkr.not_isNone_of_isSome hm h
    · exact hg h).symm

/-- The walk's read-only data are not empty. -/
theorem roData_pos [Kraken.Labels] : ∀ q ∈ roData, 0 < q.2 := by
  intro q hq
  simp only [roData, keccakRoLabels_eq, jtSize, List.mem_append, List.mem_map, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with (⟨t, ht, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨l, rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl, rfl⟩
  · interval_cases t <;> simp
  all_goals simp

section
variable [Host] {c : Ctx} {s : LS}

omit [Host] in
/-- **The loop's regions, the others and the `Mem`'s**, up to order. -/
theorem regions_perm (c : Ctx) (s : LS) :
    (s.regions c).Perm (others c s ++ memRegions c.ma s.hm s.mem) := by
  simp only [LS.regions, Ctx.fixedRegs, LS.blocks_eq, others, memRegions]
  exact List.perm_iff_count.2 fun a ↦ by
    simp only [List.count_append, List.count_cons, List.count_nil]
    omega

/-- **`Held` after a call on the `Mem`**: the `Mem` now `x'` in the headers `hm'` (`MemHeld`), the
runtime at `σ'` owning only what it owned, what was unmapped and the `Mem`'s old blocks; the blocks
swapped (`LiveSwap`), each new one of the `Mem`'s or `TABLE`'s an old one or fresh (the runtime's,
unmapped or an old block's bytes), the `Mem`'s off the callees' stack; `TABLE` `tb'`, kept if
built; the links' static group kept; `Held` stays where memory agrees on what it reads besides the
`Mem` and `TABLE` (`HeldReadsY`). -/
theorem Held.of_call (H : Held c s d)
    (hk : KeptOff (fun p ↦ s.σ.own p ∨ InRegions (s.hm.blocks s.mem) p) d d') {σ' : RtState}
    {x' : ProverAsm.Model.Execute.Mem GPow} {hm' : MemHdrs} {tb' : Option GPowHdr} {eb : List Region}
    (hM : MemHeld σ' d' c.ma hm' x' tb')
    (hown : ∀ p, σ'.own p → s.σ.own p ∨ (d.get? p).isNone ∨ InRegions (s.hm.blocks s.mem) p)
    (hls : LiveSwap s.σ σ' (s.hm.blocks s.mem) (hm'.blocks x' ++ tableNew s.tb tb' ++ eb))
    (hnw : ∀ b ∈ hm'.blocks x' ++ tableNew s.tb tb', b ∈ s.hm.blocks s.mem ∨
      ∀ i < b.2, s.σ.own (b.1 + BitVec.ofNat 64 i) ∨ (d.get? (b.1 + BitVec.ofNat 64 i)).isNone ∨
        InRegions (s.hm.blocks s.mem) (b.1 + BitVec.ofNat 64 i))
    (hnewS : ∀ b ∈ hm'.blocks x', Apart b.1 b.2 (c.R - BitVec.ofNat 64 (c.S + 8)) (c.S + 8))
    (hts : TableStep s.tb tb') (hemp : hm'.t.mask = 0 → s.hm.t.mask = 0 ∧ hm'.ctrl = s.hm.ctrl)
    (hbaby : BabyBlocksPos)
    (hcs : ∀ q ∈ constRegs, Safe s.σ d (InRegions (s.hm.blocks s.mem)) q)
    (hprog : WordAt d' (c.ma + 728#64) 8 c.ph.program.toNat)
    (hpcAt : ∀ pc, c.pc = some pc → WordAt d' (c.ma + 764#64) 4 pc)
    (hag : ∀ p, HeldReadsY c s p → d'.get? p = d.get? p) :
    Held c { s with σ := σ', mem := x', hm := hm', tb := tb' } d' := by
  -- The regions: the others and the `Mem`'s, before and after.
  have hsym : ∀ {a b : Region}, Apart a.1 a.2 b.1 b.2 → Apart b.1 b.2 a.1 a.2 := fun h ↦ h.symm
  have hP := regions_perm c s
  have hP' := regions_perm c { s with σ := σ', mem := x', hm := hm', tb := tb' }
  obtain ⟨hpo, -, hcross⟩ := List.pairwise_append.1 ((hP.pairwise_iff hsym).1 H.disj.2)
  have hold : ∀ r, r ∈ others c s ∨ r ∈ memRegions c.ma s.hm s.mem → r ∈ s.regions c :=
    fun r hr ↦ hP.mem_iff.2 (List.mem_append.2 hr)
  have hnew : ∀ r, r ∈ ({ s with σ := σ', mem := x', hm := hm', tb := tb' } : LS).regions c ↔
      r ∈ others c s ∨ r ∈ memRegions c.ma hm' x' := fun r ↦ hP'.mem_iff.trans List.mem_append
  have hoB : ∀ {r : Region}, r ∈ s.otherBlocks → r ∈ s.blocks := fun hr ↦ by
    rw [LS.blocks_eq]; exact List.mem_append_right _ hr
  have hmB : ∀ {r : Region}, r ∈ s.hm.blocks s.mem → r ∈ memRegions c.ma s.hm s.mem :=
    fun hr ↦ List.mem_cons_of_mem _ hr
  have hnwOld : ∀ {r : Region}, r ∈ s.regions c → NoWrap r.1 r.2 := fun hr ↦ H.disj.1 _ hr
  -- The others are safe: no byte the runtime's, unmapped or an old block's of the `Mem`'s.
  have hsafe : ∀ r ∈ others c s, Safe s.σ d (InRegions (s.hm.blocks s.mem)) r := by
    intro r hr
    have hrr := hold r (.inl hr)
    have hpm : 0 < r.2 ∧ Mapped d r.1 r.2 := by
      simp only [others, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with (rfl | rfl | rfl | rfl) | hr
      · exact ⟨by simp [Ctx.frameReg], H.mapped _ (by simp [Ctx.fixedRegs])⟩
      · exact ⟨by dsimp only; decide, H.mapped _ (by simp [Ctx.fixedRegs])⟩
      · exact ⟨by dsimp only; decide, H.mapped _ (by simp [Ctx.fixedRegs])⟩
      · exact ⟨by dsimp only; decide, H.mapped _ (by simp [Ctx.fixedRegs])⟩
      · exact ⟨H.pos r (hoB hr), (H.live r (hoB hr)).2.1⟩
    refine ⟨hnwOld hrr, hpm.1, fun q hq ↦ ⟨of_byte (P := fun q ↦ (d.get? q).isSome) (fun i hi ↦ hpm.2 i hi) hq,
      H.notOwned q ⟨r, hrr, hq⟩, fun ⟨b, hb, hqb⟩ ↦ ?_⟩⟩
    exact not_inRange_of_apart (hcross r hr b (hmB hb)) (hnwOld hrr)
      (hnwOld (hold b (.inr (hmB hb)))) hq hqb
  -- So the call keeps them mapped.
  have hkS : ∀ r ∈ others c s, Mapped d' r.1 r.2 := fun r hr i hi ↦
    have h := (hsafe r hr).2.2 _ (inRange_off0 hi)
    hk _ (fun h' ↦ h'.elim h.2.1 h.2.2) h.1
  -- The `Mem`'s new blocks are apart from the others.
  have hBapart : ∀ b ∈ hm'.blocks x', ∀ r ∈ others c s, Apart b.1 b.2 r.1 r.2 := by
    intro b hb r hr
    rcases hnw b (List.mem_append_left _ hb) with ho | hf
    · exact (hcross r hr b (hmB ho)).symm
    · exact apart_of_fresh hf (hM.pos b hb) (hsafe r hr)
  -- `TABLE`'s blocks, if built, are apart from the others.
  have htab : ∀ h, tb' = some h → ∀ b ∈ h.blocks babyTable, ∀ r ∈ others c s,
      Apart r.1 r.2 b.1 b.2 := by
    intro h htb b hb r hr
    cases hs0 : s.tb with
    | some h0 =>
      have e : tb' = some h0 := hts (by rw [hs0]; rfl) ▸ hs0
      rw [htb, Option.some.injEq] at e
      subst e
      exact (H.offTable r (hold r (.inl hr))).2 h hs0 b hb
    | none =>
      have hbn : b ∈ tableNew s.tb tb' := by rw [hs0, htb]; exact hb
      rcases hnw b (List.mem_append_right _ hbn) with ho | hf
      · exact hcross r hr b (hmB ho)
      · have ht := hM.table
        rw [htb] at ht
        exact (apart_of_fresh hf (hbaby h ht.2.2.2.2.2.1.2.1 b hb) (hsafe r hr)).symm
  -- Memory agrees on what `Held` reads besides the `Mem` and `TABLE`.
  have hO : ∀ {l : List Region}, (∀ r ∈ l, r ∈ s.otherBlocks) → ∀ p, InRegions l p →
      d'.get? p = d.get? p := fun hl p hp ↦
    hag p (.inr (.inr (.inr (.inr (.inr (.inl (inRegions_mono hl hp)))))))
  have hro : ∀ p, (∃ q ∈ roData, InRange q.1 q.2 p) → d'.get? p = d.get? p := fun p hp ↦
    hag p (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hp)))))))))
  have herr : ∀ p, InRegions errConstRegions p → d'.get? p = d.get? p := fun p hp ↦
    hag p (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr hp)))))))))
  have hreads : ∀ p, c.K.reads p → d'.get? p = d.get? p := fun p hp ↦
    hag p (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hp))))))))
  have hrows : ∀ p, InRange c.rows 192 p → d'.get? p = d.get? p := fun p hp ↦
    hag p (.inr (.inr (.inl hp)))
  have hla : ∀ p, InRange c.la 24 p → d'.get? p = d.get? p := fun p hp ↦
    hag p (.inr (.inr (.inr (.inr (.inl hp)))))
  have ho : ∀ {r : Region}, (r ∈ s.hs.block 40 → r ∈ s.otherBlocks) ∧
      (r ∈ s.hc.block 4 → r ∈ s.otherBlocks) ∧ (r ∈ rowSetBlocks s.rh → r ∈ s.otherBlocks) ∧
      (r ∈ s.hk.block lanesBytes → r ∈ s.otherBlocks) := by
    intro r
    simp only [LS.otherBlocks, List.mem_append]
    exact ⟨fun h ↦ .inl (.inl (.inl h)), fun h ↦ .inl (.inl (.inr h)), fun h ↦ .inl (.inr h),
      fun h ↦ .inr h⟩
  -- A byte the runtime comes to own is not one of the others'.
  have hownO : ∀ r ∈ others c s, ∀ q, InRange r.1 r.2 q → ¬ σ'.own q := fun r hr q hq ho' ↦ by
    obtain ⟨hm, hno, hng⟩ := (hsafe r hr).2.2 q hq
    rcases hown q ho' with h | h | h
    · exact hno h
    · exact KeccakGkr.not_isNone_of_isSome hm h
    · exact hng h
  -- The read-only data are safe.
  have hroSafe : ∀ q ∈ roData, Safe s.σ d (InRegions (s.hm.blocks s.mem)) q := by
    intro q hq
    obtain ⟨hm, hnwq, hno⟩ := H.roOk q hq
    refine ⟨hnwq, roData_pos q hq, fun p hp ↦ ⟨of_byte (P := fun q ↦ (d.get? q).isSome) (fun i hi ↦ hm i hi) hp,
      of_byte (P := fun p ↦ ¬ s.σ.own p) hno hp, fun ⟨b, hb, hpb⟩ ↦ ?_⟩⟩
    have hbr := hold b (.inr (hmB hb))
    exact not_inRange_of_apart (H.ro b hbr q hq) (hnwOld hbr) hnwq hpb hp
  -- So are the strings `ExecError::new` reads.
  have herrSafe : ∀ q ∈ errConstRegions, Safe s.σ d (InRegions (s.hm.blocks s.mem)) q := by
    intro q hq
    obtain ⟨hnwq, hno, hap, -⟩ := H.errConsts.2 q hq
    refine ⟨hnwq, errConstRegions_pos q hq, fun p hp ↦ ⟨of_byte (P := fun q ↦ (d.get? q).isSome)
      (fun i hi ↦ errBytesAt_mapped H.errConsts.1 hq i hi) hp,
      of_byte (P := fun p ↦ ¬ s.σ.own p) hno hp, fun ⟨b, hb, hpb⟩ ↦ ?_⟩⟩
    have hbr := hold b (.inr (hmB hb))
    exact not_inRange_of_apart (hap b hbr) (hnwOld hbr) hnwq hpb hp
  -- The links' header in the new `Mem`: its static group, where empty, is the old one.
  have hctrl : ∀ ctrl : BitVec 64, WordAt d' (c.ma + 696#64) 8 ctrl.toNat →
      WordAt d' (c.ma + 704#64) 8 0 → ctrl = s.hm.ctrl ∧ s.hm.t.mask = 0 ∧ hm'.t.mask = 0 := by
    intro ctrl h1 h2
    have e : c.ma + 696#64 + 8#64 = c.ma + 704#64 := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hmask := hM.full.mem.links.hdr.mask
    rw [e] at hmask
    have hm0 : hm'.t.mask = 0 := (wordAt_unique h2 hmask).symm
    have hc : ctrl = hm'.ctrl :=
      BitVec.eq_of_toNat_eq (wordAt_unique h1 hM.full.mem.links.hdr.ptr)
    exact ⟨hc.trans (hemp hm0).2, (hemp hm0).1, hm0⟩
  have hmask0 : s.hm.t.mask = 0 → WordAt d (c.ma + 704#64) 8 0 := fun h0 ↦ by
    have e : c.ma + 696#64 + 8#64 = c.ma + 704#64 := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hmask := H.mem.mem.links.hdr.mask
    rwa [e, h0] at hmask
  -- `TABLE`'s blocks after: the old ones, or new ones apart from every safe region.
  have htabOff : ∀ (l : List Region), (∀ q ∈ l, Safe s.σ d (InRegions (s.hm.blocks s.mem)) q) →
      OffTable s.tb l → OffTable tb' l := by
    intro l hl hoff q hq
    refine ⟨(hoff q hq).1, fun h htb b hb ↦ ?_⟩
    cases hs0 : s.tb with
    | some h0 =>
      have e : tb' = some h0 := hts (by rw [hs0]; rfl) ▸ hs0
      rw [htb, Option.some.injEq] at e
      subst e
      exact (hoff q hq).2 h hs0 b hb
    | none =>
      have hbn : b ∈ tableNew s.tb tb' := by rw [hs0, htb]; exact hb
      rcases hnw b (List.mem_append_right _ hbn) with ho' | hf
      · -- An old block of the `Mem`'s is apart from a safe region: none of its bytes is.
        have hs := hl q hq
        refine (ProverX64V3Clmul.Hints.apart_of_notIn hs.2.1 (hbaby h (by
          have ht := hM.table; rw [htb] at ht; exact ht.2.2.2.2.2.1.2.1) b hb) hs.1
          fun j hj hin ↦ (hs.2.2 _ hin).2.2 ⟨b, ho', inRange_off0 hj⟩)
      · have ht := hM.table
        rw [htb] at ht
        exact (apart_of_fresh hf (hbaby h ht.2.2.2.2.2.1.2.1 b hb) (hl q hq)).symm
  -- A byte the plan reads is in none of `TABLE`'s blocks after.
  have hreadsT : ∀ p, c.K.reads p → ¬ TableMem tb' p := by
    rintro p hp (hT | ⟨h, htb, ⟨b, hb, hpb⟩⟩)
    · exact (H.readsOk p hp).2.2.1 (.inl hT)
    cases hs0 : s.tb with
    | some h0 =>
      have e : tb' = some h0 := hts (by rw [hs0]; rfl) ▸ hs0
      rw [htb, Option.some.injEq] at e
      subst e
      exact (H.readsOk p hp).2.2.1 (.inr ⟨h, hs0, b, hb, hpb⟩)
    | none =>
      have hbn : b ∈ tableNew s.tb tb' := by rw [hs0, htb]; exact hb
      obtain ⟨hno, hm, -⟩ := H.readsOk p hp
      rcases hnw b (List.mem_append_right _ hbn) with ho' | hf
      · exact H.reads p ⟨b, hold b (.inr (hmB ho')), hpb⟩ hp
      · rcases of_byte (P := fun p ↦ s.σ.own p ∨ (d.get? p).isNone ∨
            InRegions (s.hm.blocks s.mem) p) hf hpb with h' | h' | ⟨b', hb', hpb'⟩
        · exact hno h'
        · exact KeccakGkr.not_isNone_of_isSome hm h'
        · exact H.reads p ⟨b', hold b' (.inr (hmB hb')), hpb'⟩ hp
  refine
    { mem := hM.full
      fp := wordAt_of_agree0 H.fp (le_refl _) fun p hp ↦ hag p (.inl hp)
      nextFree := wordAt_of_agree0 H.nextFree (le_refl _) fun p hp ↦ hag p (.inr (.inl hp))
      taken := takenAt_of_agree H.taken fun p hp ↦ by
        rcases hp with hp | hp | hp
        · exact hO (fun r hr ↦ ho.1 hr) p hp
        · exact hO (fun r hr ↦ ho.2.1 hr) p hp
        · exact hreads p hp
      rows := rowSetAt_of_agree H.rows fun p hp ↦ hp.elim (hrows p)
        (hO (fun r hr ↦ ho.2.2.1 hr) p)
      rowsForm := H.rowsForm
      vecsForm := H.vecsForm
      lanes := ProverX64V3Clmul.Hints.VecHdrAt.of_agree H.lanes hla
      held := c.K.held_move _ _ _ _ _ _ _ _ H.held (fun i hi ↦ hrows _ (inRange_off0 hi))
        fun p hp ↦ hp.elim (hla p) fun ⟨r, hr, hp⟩ ↦ (List.mem_append.mp hr).elim
          (fun hr ↦ hO (fun r hr ↦ ho.2.2.1 hr) p ⟨r, hr, hp⟩)
          (fun hr ↦ hO (fun r hr ↦ ho.2.2.2 hr) p ⟨r, hr, hp⟩)
      places := runTaken_of_agree H.places fun p hp ↦ hag p (.inr (.inr (.inr (.inl hp))))
      shared := c.K.shared_frame _ _ _ _ _ _ H.shared hreads
      prog := hprog
      pcAt := hpcAt
      table := hM.table
      live := ?live
      mapped := fun r hr ↦ by
        simp only [Ctx.fixedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl
        case inr.inr.inl => exact hM.mapped
        all_goals exact hkS _ (by simp [others])
      disj := ?disj
      notOwned := ?notOwned
      got := fun r hr ↦ ((hnew r).1 hr).elim (fun hr ↦ H.got r (hold r (.inl hr))) (hM.got r)
      offTable := fun r hr ↦ ((hnew r).1 hr).elim
        (fun hr ↦ ⟨(H.offTable r (hold r (.inl hr))).1, fun h htb b hb ↦ htab h htb b hb r hr⟩)
        (hM.offTable r)
      consts := fun r hr ↦ ((hnew r).1 hr).elim (fun hr ↦ H.consts r (hold r (.inl hr)))
        (hM.consts r)
      vtable := fun r hr ↦ ((hnew r).1 hr).elim (fun hr ↦ H.vtable r (hold r (.inl hr)))
        (hM.vtable r)
      ro := ?ro
      reads := ?reads
      readsOk := fun p hp ↦ ⟨fun ho' ↦ ?_, by rw [hreads p hp]; exact (H.readsOk p hp).2.1, hreadsT p hp,
        (H.readsOk p hp).2.2.2⟩
      jt := fun k hp ↦ jtAt_of_agree (H.jt k hp) hro
      wconsts := walkConsts_of_agree H.wconsts hro
      roTable := htabOff roData hroSafe H.roTable
      constsTable := htabOff constRegs hcs H.constsTable
      memLiveOff := hM.liveOff
      roOk := fun q hq ↦ ⟨fun i hi ↦ by rw [hro _ ⟨q, hq, inRange_off0 hi⟩]; exact (H.roOk q hq).1 i hi,
        (H.roOk q hq).2.1, fun i hi ho' ↦
        ?_⟩
      pos := ?pos
      empty := ⟨fun ctrl h1 h2 ↦ ?_, hM.empty.2⟩
      stack := ?stack
      errConsts := ⟨errBytesAt_of_agree H.errConsts.1 herr, fun q hq ↦ ⟨(H.errConsts.2 q hq).1,
        ?errOwn, ?errRo, htabOff [q] (fun q' hq' ↦ List.mem_singleton.1 hq' ▸ herrSafe q hq)
          (H.errConsts.2 q hq).2.2.2.1, (H.errConsts.2 q hq).2.2.2.2⟩⟩ }
  case live =>
    intro b hb
    rw [LS.blocks_eq] at hb
    rcases List.mem_append.mp hb with hb | hb
    · exact hM.live b hb
    · have hbs := hoB hb
      refine ⟨(hls b).2 (.inl ⟨(H.live b hbs).1, fun hbm ↦ ?_⟩), hkS b (List.mem_append_right _ hb),
        (H.live b hbs).2.2⟩
      have hbo : b ∈ others c s := List.mem_append_right _ hb
      have := hcross b hbo b (hmB hbm)
      have := H.pos b hbs
      unfold Apart at *
      omega
  case disj =>
    refine ⟨fun r hr ↦ ((hnew r).1 hr).elim (fun hr ↦ hnwOld (hold r (.inl hr))) (hM.disj.1 r),
      (hP'.pairwise_iff hsym).2 (List.pairwise_append.2 ⟨hpo, hM.disj.2, fun a ha b hb ↦ ?_⟩)⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hcross a ha _ List.mem_cons_self
    · exact (hBapart b hb a ha).symm
  case notOwned =>
    rintro p ⟨r, hr, hp⟩ ho'
    rcases (hnew r).1 hr with hr | hr
    · exact hownO r hr p hp ho'
    · exact hM.notOwned p ⟨r, hr, hp⟩ ho'
  case ro =>
    intro r hr q hq
    rcases (hnew r).1 hr with hr | hr
    · exact H.ro r (hold r (.inl hr)) q hq
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact H.ro _ (hold _ (.inr List.mem_cons_self)) q hq
      · rcases hnw r (List.mem_append_left _ hr) with ho' | hf
        · exact H.ro r (hold r (.inr (hmB ho'))) q hq
        · exact apart_of_fresh hf (hM.pos r hr) (hroSafe q hq)
  case reads =>
    rintro p ⟨r, hr, hp⟩ hrd
    rcases (hnew r).1 hr with hr | hr
    · exact H.reads p ⟨r, hold r (.inl hr), hp⟩ hrd
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact H.reads p ⟨_, hold _ (.inr List.mem_cons_self), hp⟩ hrd
      · rcases hnw r (List.mem_append_left _ hr) with ho' | hf
        · exact H.reads p ⟨r, hold r (.inr (hmB ho')), hp⟩ hrd
        · obtain ⟨hno, hm, -⟩ := H.readsOk p hrd
          rcases of_byte (P := fun p ↦ s.σ.own p ∨ (d.get? p).isNone ∨
              InRegions (s.hm.blocks s.mem) p) hf hp with h | h | ⟨b, hb, hpb⟩
          · exact hno h
          · exact KeccakGkr.not_isNone_of_isSome hm h
          · exact H.reads p ⟨b, hold b (.inr (hmB hb)), hpb⟩ hrd
  case errOwn =>
    -- Nor a byte of the strings `ExecError::new` reads.
    intro i hi ho'
    obtain ⟨hm, hno, hng⟩ := (herrSafe q hq).2.2 _ (inRange_off0 hi)
    rcases hown _ ho' with h | h | h
    · exact hno h
    · exact KeccakGkr.not_isNone_of_isSome hm h
    · exact hng h
  case errRo =>
    intro r hr
    have hro' := (H.errConsts.2 q hq).2.2.1
    rcases (hnew r).1 hr with hr | hr
    · exact hro' r (hold r (.inl hr))
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact hro' _ (hold _ (.inr List.mem_cons_self))
      · rcases hnw r (List.mem_append_left _ hr) with ho' | hf
        · exact hro' r (hold r (.inr (hmB ho')))
        · exact apart_of_fresh hf (hM.pos r hr) (herrSafe q hq)
  case pos =>
    intro b hb
    rw [LS.blocks_eq] at hb
    rcases List.mem_append.mp hb with hb | hb
    · exact hM.pos b hb
    · exact H.pos b (hoB hb)
  case stack =>
    refine ⟨fun r hr ↦ ?_, fun h0 ↦ ?_, H.stack.2.2⟩
    · rcases List.mem_append.mp hr with hr | hr
      · rw [LS.blocks_eq] at hr
        rcases List.mem_append.mp hr with hr | hr
        · exact hnewS r hr
        · exact H.stack.1 r (List.mem_append_left _ (hoB hr))
      · exact H.stack.1 r (List.mem_append_right _ hr)
    · rw [(hemp h0).2]; exact H.stack.2.1 (hemp h0).1
  · -- `readsOk`: a byte the plan reads the runtime does not come to own.
    obtain ⟨hno, hm, -⟩ := H.readsOk p hp
    rcases hown p ho' with h | h | ⟨b, hb, hpb⟩
    · exact hno h
    · exact KeccakGkr.not_isNone_of_isSome hm h
    · exact H.reads p ⟨b, hold b (.inr (hmB hb)), hpb⟩ hp
  · -- `roOk`: nor a byte of the read-only data.
    obtain ⟨hm, hno, hng⟩ := (hroSafe q hq).2.2 _ (inRange_off0 hi)
    rcases hown _ ho' with h | h | h
    · exact hno h
    · exact KeccakGkr.not_isNone_of_isSome hm h
    · exact hng h
  · -- The static group: the old one, apart from the others as before.
    obtain ⟨hnwc, hb, hown', hgot, hap⟩ := hM.empty.1 ctrl h1 h2
    refine ⟨hnwc, hb, hown', hgot, fun r hr ↦ ((hnew r).1 hr).elim (fun hr ↦ ?_) (hap r)⟩
    obtain ⟨rfl, h0, -⟩ := hctrl ctrl h1 h2
    exact (H.empty.1 _ H.mem.mem.links.hdr.ptr (hmask0 h0)).2.2.2.2 r (hold r (.inl hr))

/-! ## The loop's state after a call on the `Mem` -/

open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt isNone_of_kept
  not_isNone_of_isSome)
open ProverX64V3Clmul.Execute.SegWalk (handed_byte mapped_byte frob_mapped)

/-- The loop's stack in numbers: the callees' `S + 8` bytes below `R`, the frame above it. -/
theorem On.stackN {L : Nat} {m : MachineData} (h : On c s L m) :
    c.S + 8 ≤ c.R.toNat ∧ c.R.toNat + 2688 ≤ 2 ^ 64 := by
  have hT := h.rt.1.1
  rw [h.rsp] at hT
  have hw := h.frame_noWrap
  unfold NoWrap at hw
  rw [toNat_sub_of_le (S := 8) (by omega)] at hw
  have hfb : frameBytes = 2696 := rfl
  omega

/-- **A byte of the loop's callees' stack and return slot** (`S + 8` below `R`, `8` at it) is below
`R` or in the frame. -/
theorem On.scratch_split {L : Nat} {m : MachineData} (h : On c s L m) {p : BitVec 64}
    (hp : scratchRet m (c.S + 8) p) :
    InRange (c.R - BitVec.ofNat 64 (c.S + 8)) (c.S + 8) p ∨ InRange (c.R - 8#64) frameBytes p := by
  obtain ⟨hS, hR⟩ := h.stackN
  have h1 : (c.R - BitVec.ofNat 64 (c.S + 8)).toNat = c.R.toNat - (c.S + 8) := toNat_sub_of_le hS
  have h2 : (c.R - 8#64).toNat = c.R.toNat - 8 := toNat_sub_of_le (S := 8) (by omega)
  have hfb : frameBytes = 2696 := rfl
  unfold scratchRet at hp
  rw [h.rsp, KeccakGkr.inRange_num (n := c.S + 8 + 8) h1 (by omega)] at hp
  rw [KeccakGkr.inRange_num (n := c.S + 8) h1 (by omega),
    KeccakGkr.inRange_num (n := frameBytes) h2 (by omega)]
  omega

/-- What `Held` reads besides the `Mem` and `TABLE` is among what it reads. -/
theorem heldReads_of_Y {p : BitVec 64} (hp : HeldReadsY c s p) : HeldReads c s p := by
  rcases hp with h | h | h | h | h | ⟨b, hb, hpb⟩ | ⟨hm0, h⟩ | h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inr (.inl h))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl h)))))
  · refine .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨b, ?_, hpb⟩))))))
    rw [LS.blocks_eq]; exact List.mem_append_right _ hb
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (by rw [hm0]; exact h))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr h)))))))))))

omit [Host] in
/-- **A swap of some of the loop's blocks**, the others kept live and none of the swapped. -/
theorem liveSwap_call {σ σ' : RtState} {A O N T E : List Region} (hls : LiveSwap σ σ' A (N ++ T ++ E))
    (hO : ∀ b ∈ O, b ∈ σ.live ∧ b ∉ A) : LiveSwap σ σ' (A ++ O) (N ++ O ++ T ++ E) := by
  intro b
  rw [hls b]
  simp only [List.mem_append]
  have := hO b
  tauto

/-- **The loop after a call on the `Mem`**: from the loop's state `s` at `m0`, the handler spills
frame bytes and the hint name (`W0`, off what `Held` reads and the fixed locals) and calls the
`Mem`'s callee (RSP `R - 8`); the callee returns in `MemCallPost`, its own writes `Wc` frame bytes
off what `Held` reads and the fixed locals, RSP back at `R`. Then the loop holds the state with the
callee's runtime, `Mem`, headers and `TABLE`, a `Step` from `m0` handing out the call's `eb`, and the
call's result; the frame above `R` as at the call but for the callee's own writes `Wc`. -/
theorem On.of_memCall {L : Nat} {m0 m m' : MachineData} (h : On c s L m0)
    (hrsp : rspOf m = c.R - 8#64) (hk0 : Kept m0.dmem m.dmem) {W0 : BitVec 64 → Prop}
    (hs0 : SameOutside m0.dmem m.dmem W0)
    (hW0 : ∀ p, W0 p → (InRange (c.R - 8#64) frameBytes p ∨ c.memScratch p) ∧
      ¬ HeldReads c s p ∧ ¬ slotBytes c p)
    {x' : ProverAsm.Model.Execute.Mem GPow} {Wc : BitVec 64 → Prop} {eb : List Region}
    {ret : MemHdrs → MachineData → Prop}
    (hpost : MemCallPost c.rt c.S s.σ c.ma s.hm s.mem s.tb x' Wc eb ret m m')
    (hWc : ∀ p, Wc p → InRange (c.R - 8#64) frameBytes p ∧ ¬ HeldReads c s p ∧ ¬ slotBytes c p)
    (hrsp' : rspOf m' = c.R) (hbaby : BabyBlocksPos) :
    ∃ (σ' : RtState) (hm' : MemHdrs) (tb' : Option GPowHdr),
      On c { s with σ := σ', mem := x', hm := hm', tb := tb' } L m' ∧
      Step c s { s with σ := σ', mem := x', hm := hm', tb := tb' } eb m0 m' ∧ ret hm' m' ∧
      ∀ p, InRange c.R walkFrame p → ¬ Wc p → m'.dmem.get? p = m.dmem.get? p := by
  obtain ⟨hdf', σ', hm', tb', ⟨hsv, hinv, hla, hso, -, hgs⟩, hkept, hown, hM, hts, hemp, hls, hhd,
    hth0, hret⟩ := hpost
  have hth := fun b hb ↦ (hth0 b hb).1
  have H := h.held
  have H1 : Held c s m.dmem := H.of_agree hk0 fun p hp ↦ hs0 p fun hw ↦ (hW0 p hw).2.1 hp
  have hk1 : KeptOff (fun p ↦ s.σ.own p ∨ InRegions (s.hm.blocks s.mem) p) m.dmem m'.dmem := hsv.2
  have hr : rspOf m' = rspOf m0 := hrsp'.trans h.rsp.symm
  obtain ⟨hS, hRtop⟩ := h.stackN
  have hN1 : (c.R - BitVec.ofNat 64 (c.S + 8)).toNat = c.R.toNat - (c.S + 8) := toNat_sub_of_le hS
  have hnwS : NoWrap (c.R - BitVec.ofNat 64 (c.S + 8)) (c.S + 8) := by
    unfold NoWrap; rw [hN1]; omega
  have e8 : c.R - 8#64 - BitVec.ofNat 64 c.S = c.R - BitVec.ofNat 64 (c.S + 8) := by
    rw [BitVec.ofNat_add]; abel
  -- The callee's stack is the loop's callees' stack below `R`.
  have hscr : ∀ p, scratchRet m c.S p ↔ InRange (c.R - BitVec.ofNat 64 (c.S + 8)) (c.S + 8) p :=
    fun p ↦ by unfold scratchRet; rw [hrsp, e8]
  have hscr0 : ∀ p, scratch m c.S p → InRange (c.R - BitVec.ofNat 64 (c.S + 8)) (c.S + 8) p :=
    fun p hp ↦ by unfold scratch at hp; rw [hrsp, e8] at hp; exact inRange_mono (by omega) hp
  -- The regions.
  have hnwR : ∀ {r : Region}, r ∈ s.regions c → NoWrap r.1 r.2 := fun hr ↦ H.disj.1 _ hr
  have hMemF : (c.ma, memBytes) ∈ c.fixedRegs := by simp [Ctx.fixedRegs]
  have hMemR : (c.ma, memBytes) ∈ s.regions c := List.mem_append_left _ hMemF
  have hnwM : NoWrap c.ma memBytes := hnwR hMemR
  have hbR : ∀ {r : Region}, r ∈ s.hm.blocks s.mem → r ∈ s.regions c := fun hr ↦
    List.mem_append_right _ (LS.mem_blocks.1 hr)
  have hbS : ∀ p, InRegions (s.hm.blocks s.mem) p → InRegions s.blocks p := fun p hp ↦
    inRegions_mono (fun r hr ↦ LS.mem_blocks.1 hr) hp
  have hsym : ∀ {a b : Region}, Apart a.1 a.2 b.1 b.2 → Apart b.1 b.2 a.1 a.2 := fun h ↦ h.symm
  obtain ⟨-, -, hcross⟩ := List.pairwise_append.1 (((regions_perm c s).pairwise_iff hsym).1 H.disj.2)
  -- `TABLE`'s built blocks do not wrap; a region off `TABLE` has no byte of its memory.
  have tbNoWrap : ∀ x, s.tb = some x → ∀ b ∈ x.blocks babyTable, NoWrap b.1 b.2 := by
    intro x hx b hb
    have ht := H.table
    unfold Hints.DlogTableAt at ht
    rw [hx] at ht
    exact ht.2.2.2.2.2.2.2.2.1.1 b (List.mem_cons_of_mem _ hb)
  have offTab : ∀ {a : BitVec 64} {n : Nat}, NoWrap a n →
      (Apart a n (addrOf tableLabel) tableBytes ∧
        ∀ hb, s.tb = some hb → ∀ b ∈ hb.blocks babyTable, Apart a n b.1 b.2) →
      ∀ p, InRange a n p → ¬ TableMem s.tb p := by
    rintro a n hnw hoff p hp (hT | ⟨x, hx, b, hb, hpb⟩)
    · exact not_inRange_of_apart hoff.1 hnw H.table.2.1 hp hT
    · exact not_inRange_of_apart (hoff.2 x hx b hb) hnw (tbNoWrap x hx b hb) hp hpb
  -- **The call keeps a byte** of none of what it may write, and the runtime does not take it.
  have keep : ∀ p, (m0.dmem.get? p).isSome → ¬ s.σ.own p → ¬ InRegions (s.hm.blocks s.mem) p →
      ¬ InRange c.ma memBytes p → ¬ InRange (c.R - BitVec.ofNat 64 (c.S + 8)) (c.S + 8) p →
      ¬ TableMem s.tb p → ¬ Wc p → m'.dmem.get? p = m.dmem.get? p ∧ ¬ σ'.own p := by
    intro p hmap hno hnb hnM hnS hnT hnc
    have hmap1 : (m.dmem.get? p).isSome := hk0 p hmap
    have hT' : ¬ TableMem tb' p := by
      rintro (hT | ⟨x, hx, b, hb, hpb⟩)
      · exact hnT (.inl hT)
      · cases hs0' : s.tb with
        | some x0 =>
          have e : tb' = some x0 := hts (by rw [hs0']; rfl) ▸ hs0'
          rw [e, Option.some.injEq] at hx
          exact hnT (.inr ⟨x0, hs0', b, by rw [hx]; exact hb, hpb⟩)
        | none =>
          have hbn : b ∈ tableNew s.tb tb' := by rw [hs0', hx]; exact hb
          rcases (handed_byte (hth b hbn) hpb).1 with h' | h' | h'
          · exact hno h'
          · exact not_isNone_of_isSome hmap1 h'
          · exact hnb h'
    refine ⟨hso p fun h' ↦ ?_, fun ho ↦ ?_⟩
    · rcases h' with h' | h' | (⟨r, hr, hpr⟩ | h' | h') | h'
      · exact hno h'
      · exact hnS (hscr0 p h')
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact hnM hpr
        · exact hnb ⟨r, hr, hpr⟩
      · exact hnc h'
      · exact hT' h'
      · exact not_isNone_of_isSome hmap1 h'
    · rcases hown p ho with h' | h' | h'
      · exact hno h'
      · exact not_isNone_of_isSome hmap1 h'
      · exact hnb h'
  -- The same from `m0`, off the spills.
  have keep0 : ∀ p, (m0.dmem.get? p).isSome → ¬ s.σ.own p → ¬ InRegions (s.hm.blocks s.mem) p →
      ¬ InRange c.ma memBytes p → ¬ InRange (c.R - BitVec.ofNat 64 (c.S + 8)) (c.S + 8) p →
      ¬ TableMem s.tb p → ¬ Wc p → ¬ W0 p → m'.dmem.get? p = m0.dmem.get? p ∧ ¬ σ'.own p :=
    fun p h1 h2 h3 h4 h5 h6 h7 h8 ↦ let k := keep p h1 h2 h3 h4 h5 h6 h7
      ⟨k.1.trans (hs0 p h8), k.2⟩
  -- A region apart from the loop's regions and its callees' stack, off `TABLE`, holding mapped
  -- bytes the runtime does not own, is kept.
  have keepR : ∀ {a : BitVec 64} {n : Nat}, NoWrap a n →
      (∀ p, InRange a n p → (m0.dmem.get? p).isSome ∧ ¬ s.σ.own p) →
      (∀ r ∈ s.regions c, Apart a n r.1 r.2) →
      Apart a n (c.R - BitVec.ofNat 64 (c.S + 8)) (c.S + 8) → OffTable s.tb [(a, n)] →
      ∀ p, InRange a n p → m'.dmem.get? p = m0.dmem.get? p ∧ ¬ σ'.own p := by
    intro a n hnw hb hap hst hoff p hp
    have hfix : ¬ InRegions c.fixedRegs p := fun ⟨r, hr, hpr⟩ ↦
      not_inRange_of_apart (hap r (List.mem_append_left _ hr)) hnw (hnwR (List.mem_append_left _ hr))
        hp hpr
    exact keep0 p (hb p hp).1 (hb p hp).2
      (fun ⟨r, hr, hpr⟩ ↦ not_inRange_of_apart (hap r (hbR hr)) hnw (hnwR (hbR hr)) hp hpr)
      (not_inRange_of_apart (hap _ hMemR) hnw hnwM hp)
      (not_inRange_of_apart hst hnw hnwS hp)
      (offTab hnw (hoff _ List.mem_cons_self) p hp)
      (fun hw ↦ hfix (c.frame_or_name (.inl (hWc p hw).1)))
      (fun hw ↦ hfix (c.frame_or_name (hW0 p hw).1))
  -- The frame: its bytes data memory, not the runtime's, in no block, off the `Mem` and `TABLE`.
  have hFrF : c.frameReg ∈ c.fixedRegs := List.mem_cons_self
  have hnwF : NoWrap (c.R - 8#64) frameBytes := h.frame_noWrap
  have frameOk : ∀ p, InRange (c.R - 8#64) frameBytes p → (m0.dmem.get? p).isSome ∧
      ¬ s.σ.own p ∧ ¬ InRegions (s.hm.blocks s.mem) p ∧ ¬ InRange c.ma memBytes p ∧
      ¬ TableMem s.tb p := fun p hp ↦
    ⟨(H.frame_mapped hp).1, (H.frame_mapped hp).2, fun hb ↦ H.frame_not_block hp (hbS p hb),
      not_inRange_of_apart (h.fixed_apart (i := 0) (j := 2) (by decide) rfl rfl) hnwF hnwM hp,
      offTab hnwF (H.offTable _ (List.mem_append_left _ hFrF)) p hp⟩
  -- A frame slot at `o ≥ 8` is in the frame, above the callees' stack.
  have hN2 : (c.R - 8#64).toNat = c.R.toNat - 8 := toNat_sub_of_le (S := 8) (by omega)
  have hfb : frameBytes = 2696 := rfl
  have slotIn : ∀ {o n : Nat} {p : BitVec 64}, 8 ≤ o → o + n ≤ 2688 → InRange (c.slot o) n p →
      InRange (c.R - 8#64) frameBytes p ∧
        ¬ InRange (c.R - BitVec.ofNat 64 (c.S + 8)) (c.S + 8) p := by
    intro o n p ho hn hp
    have hn0 : 0 < n := by unfold InRange at hp; omega
    have e1 : (c.slot o).toNat = c.R.toNat + o := by
      unfold Ctx.slot; exact toNat_add_of_lt (a := c.R) (i := o) (by omega)
    rw [KeccakGkr.inRange_num (n := n) e1 (by omega)] at hp
    rw [KeccakGkr.inRange_num (n := frameBytes) hN2 (by omega),
      KeccakGkr.inRange_num (n := c.S + 8) hN1 (by omega)]
    omega
  -- The constants.
  obtain ⟨hcs0, hvt0, hvo0, hcot⟩ := h.consts
  have hRegC : ∀ q ∈ constRegs, q ∈ constRegs := fun q hq ↦ hq
  have constFacts : ∀ q ∈ constRegs, NoWrap q.1 q.2 ∧ 0 < q.2 ∧
      (∀ p, InRange q.1 q.2 p → (m0.dmem.get? p).isSome ∧ ¬ s.σ.own p) ∧
      (∀ r ∈ s.regions c, Apart q.1 q.2 r.1 r.2) ∧
      Apart q.1 q.2 (c.R - BitVec.ofNat 64 (c.S + 8)) (c.S + 8) := by
    intro q hq
    have hst : ∀ {a : BitVec 64} {n : Nat},
        Apart a n (rspOf m0 - BitVec.ofNat 64 (c.S + 8)) (c.S + 8 + 8) →
        Apart a n (c.R - BitVec.ofNat 64 (c.S + 8)) (c.S + 8) := fun hap ↦ by
      rw [h.rsp] at hap; unfold Apart at hap ⊢; omega
    simp only [constRegs, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
      or_false] at hq
    rcases hq with ⟨l, hl, rfl⟩ | rfl | rfl | rfl
    · obtain ⟨hb, -, hnw, hap, hown⟩ := hcs0.1 l hl
      exact ⟨hnw, Nat.succ_pos _, fun p hp ↦ ⟨mapped_byte (fun i hi ↦ by
          rw [hb i (by simpa [Field.Inv.spillBytes] using hi)]; rfl) hp,
        of_byte (P := fun p ↦ ¬ s.σ.own p) hown hp⟩, fun r hr ↦ (H.consts r hr).1 l hl, hst hap⟩
    · obtain ⟨hnw, hap, hown⟩ := hcs0.2.2
      exact ⟨hnw, Nat.succ_pos _, fun p hp ↦ ⟨mapped_byte (frob_mapped hcs0.2.1.1) hp,
        of_byte (P := fun p ↦ ¬ s.σ.own p) hown hp⟩, fun r hr ↦ (H.consts r hr).2.1, hst hap⟩
    · obtain ⟨hnw, hap, hown⟩ := hvo0
      exact ⟨hnw, Nat.succ_pos _, fun p hp ↦ ⟨mapped_byte hvt0.1.1 hp,
        of_byte (P := fun p ↦ ¬ s.σ.own p) hown hp⟩, fun r hr ↦ H.vtable r hr, hst hap⟩
    · obtain ⟨hm, hnw, hap, hown⟩ := hcs0.2.1.2.1
      exact ⟨hnw, Nat.succ_pos _, fun p hp ↦ ⟨mapped_byte hm hp,
        of_byte (P := fun p ↦ ¬ s.σ.own p) hown hp⟩, fun r hr ↦ (H.consts r hr).2.2, hst hap⟩
  have keepC : ∀ q ∈ constRegs, ∀ p, InRange q.1 q.2 p →
      m'.dmem.get? p = m0.dmem.get? p ∧ ¬ σ'.own p := fun q hq ↦
    let f := constFacts q hq
    keepR f.1 f.2.2.1 f.2.2.2.1 f.2.2.2.2 fun r hr ↦ by
      rw [List.mem_singleton.mp hr]; exact H.constsTable q hq
  have hLk : ∀ l ∈ lookupLabels, ((addrOf l, 16) : Region) ∈ constRegs := fun l hl ↦ by
    simp only [constRegs, List.mem_append, List.mem_map]; exact .inl ⟨l, hl, rfl⟩
  have hFr : ((addrOf Field.Inv.frobLabel, 6144) : Region) ∈ constRegs := by simp [constRegs]
  have hVt : ((addrOf vtableLabel + 32#64, 8) : Region) ∈ constRegs := by simp [constRegs]
  have hEr : ((Hints.errnoSlot, 8) : Region) ∈ constRegs := by simp [constRegs]
  -- The blocks the callee hands out are off the loop's callees' stack and its frame.
  have handedOff : ∀ b : Region, Handed c.S s.σ σ' (InRegions (s.hm.blocks s.mem)) m m' b.1 b.2 →
      ∀ i < b.2, ¬ scratchRet m0 (c.S + 8) (b.1 + BitVec.ofNat 64 i) := by
    intro b hd i hi hin
    obtain ⟨hsrc, -, hsr⟩ := hd.2.2 i hi
    rcases h.scratch_split hin with h1 | h1
    · exact hsr ((hscr _).2 h1)
    · obtain ⟨hm1, ho1, hb1, -, -⟩ := frameOk _ h1
      rcases hsrc with h' | h' | h'
      · exact ho1 h'
      · exact not_isNone_of_isSome hm1 (isNone_of_kept hk0 h')
      · exact hb1 h'
  -- **The run's effect** from `m0`.
  have hF : ProverX64V3Clmul.KeccakGkr.Frame c.rt s.σ σ' (fun p ↦ InRegions c.fixedRegs p ∨
      TableMem tb' p ∨ InRange (c.R - BitVec.ofNat 64 (c.S + 8)) (c.S + 8) p)
      (InRegions s.blocks) m0 m' := by
    refine ⟨fun p hn hp ↦ hk1 p (fun h ↦ hn (h.imp_right (hbS p))) (hk0 p hp), hinv, hla, fun p hp ↦ ?_,
      fun p ho ↦ ?_, hgs⟩
    · have hn0 : ¬ W0 p := fun hw ↦ hp (.inr (.inl (.inl (c.frame_or_name (hW0 p hw).1))))
      refine (hso p fun h' ↦ hp ?_).trans (hs0 p hn0)
      rcases h' with h' | h' | (⟨r, hr, hpr⟩ | h' | h') | h'
      · exact .inl h'
      · exact .inr (.inl (.inr (.inr (hscr0 p h'))))
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact .inr (.inl (.inl ⟨_, hMemF, hpr⟩))
        · exact .inr (.inr (.inl ⟨r, LS.mem_blocks.1 hr, hpr⟩))
      · exact .inr (.inl (.inl (c.frame_or_name (.inl (hWc p h').1))))
      · exact .inr (.inl (.inr (.inl h')))
      · exact .inr (.inr (.inr (isNone_of_kept hk0 h')))
    · rcases hown p ho with h' | h' | h'
      · exact .inl h'
      · exact .inr (.inl (isNone_of_kept hk0 h'))
      · exact .inr (.inr (hbS p h'))
  -- A block the callee hands out, handed out by the run from `m0`.
  have lift : ∀ b : Region, Handed c.S s.σ σ' (InRegions (s.hm.blocks s.mem)) m m' b.1 b.2 →
      Handed (c.S + 8) s.σ σ' (InRegions s.blocks) m0 m' b.1 b.2 := by
    intro b hd
    refine ⟨hd.1, hd.2.1, fun i hi ↦ ?_⟩
    obtain ⟨hsrc, hno', -⟩ := hd.2.2 i hi
    refine ⟨?_, hno', handedOff b hd i hi⟩
    rcases hsrc with h' | h' | h'
    · exact .inl h'
    · exact .inr (.inl (isNone_of_kept hk0 h'))
    · exact .inr (.inr (hbS _ h'))
  have hob : ({ s with σ := σ', mem := x', hm := hm', tb := tb' } : LS).otherBlocks =
      s.otherBlocks := rfl
  have hOther : ∀ {b : Region}, b ∈ s.otherBlocks → b ∈ s.σ.live ∧ b ∉ s.hm.blocks s.mem := by
    intro b hb
    have hbs : b ∈ s.blocks := by rw [LS.blocks_eq]; exact List.mem_append_right _ hb
    refine ⟨(H.live b hbs).1, fun hbm ↦ ?_⟩
    have h1 := hcross b (List.mem_append_right _ hb) b (List.mem_cons_of_mem _ hbm)
    have h2 := H.pos b hbs
    unfold Apart at h1
    omega
  -- **The step.**
  have hstep : Step c s { s with σ := σ', mem := x', hm := hm', tb := tb' } eb m0 m' := by
    refine ⟨hF, ?_, fun b hb ↦ ?_, hts, ⟨rfl, rfl, rfl, rfl⟩, hemp, fun b hb hn ↦ (hth0 b hn).2 hb⟩
    · have e2 : ({ s with σ := σ', mem := x', hm := hm', tb := tb' } : LS).blocks =
          hm'.blocks x' ++ s.otherBlocks := LS.blocks_eq _
      rw [LS.blocks_eq s, e2]
      exact liveSwap_call hls fun b hb ↦ hOther hb
    · simp only [LS.blocks_eq, hob, List.mem_append] at hb
      rcases hb with ((hb | hb) | hb) | hb
      · rcases hhd b (List.mem_append_left _ hb) with h' | hd
        · exact .inl (LS.mem_blocks.1 h')
        · exact .inr (lift b hd)
      · exact .inl (by rw [LS.blocks_eq]; exact List.mem_append_right _ hb)
      · exact .inr (lift b (hth b hb))
      · rcases hhd b (List.mem_append_right _ hb) with h' | hd
        · exact .inl (LS.mem_blocks.1 h')
        · exact .inr (lift b hd)
  -- **`Held` after the call.**
  have hnwOld : ∀ b ∈ hm'.blocks x' ++ tableNew s.tb tb', b ∈ s.hm.blocks s.mem ∨
      ∀ i < b.2, s.σ.own (b.1 + BitVec.ofNat 64 i) ∨
        (m.dmem.get? (b.1 + BitVec.ofNat 64 i)).isNone ∨
        InRegions (s.hm.blocks s.mem) (b.1 + BitVec.ofNat 64 i) := by
    intro b hb
    rcases List.mem_append.mp hb with hb | hb
    · rcases hhd b (List.mem_append_left _ hb) with h' | hd
      · exact .inl h'
      · exact .inr fun i hi ↦ (hd.2.2 i hi).1
    · exact .inr fun i hi ↦ ((hth b hb).2.2 i hi).1
  have hnewS : ∀ b ∈ hm'.blocks x', Apart b.1 b.2 (c.R - BitVec.ofNat 64 (c.S + 8)) (c.S + 8) := by
    intro b hb
    rcases hhd b (List.mem_append_left _ hb) with h' | hd
    · exact H.stack.1 b (List.mem_append_left _ (LS.mem_blocks.1 h'))
    · exact (ProverX64V3Clmul.Hints.apart_of_notIn (by omega) (hM.pos b hb) hnwS
        fun i hi hin ↦ (hd.2.2 i hi).2.2 ((hscr _).2 hin)).symm
  have hcs : ∀ q ∈ constRegs, Safe s.σ m.dmem (InRegions (s.hm.blocks s.mem)) q := by
    intro q hq
    obtain ⟨hnw, hpos, hb, hap, -⟩ := constFacts q hq
    exact ⟨hnw, hpos, fun p hp ↦ ⟨hk0 p (hb p hp).1, (hb p hp).2, fun ⟨r, hr, hpr⟩ ↦
      not_inRange_of_apart (hap r (hbR hr)) hnw (hnwR (hbR hr)) hp hpr⟩⟩
  have hag : ∀ p, HeldReadsY c s p → m'.dmem.get? p = m.dmem.get? p := by
    intro p hp
    have hnc : ¬ Wc p := fun hw ↦ (hWc p hw).2.1 (heldReads_of_Y hp)
    -- A fixed region besides the frame and the `Mem`.
    have fixedK : ∀ {r : Region}, r ∈ c.fixedRegs → r ∈ others c s → r ∈ c.fixedRegs.tail →
        InRange r.1 r.2 p → m'.dmem.get? p = m.dmem.get? p := by
      intro r hrF hrO hrT h1
      have hrR : r ∈ s.regions c := List.mem_append_left _ hrF
      exact (keep p (mapped_byte (H.mapped r hrF) h1) (H.notOwned p ⟨r, hrR, h1⟩)
        (fun hb ↦ H.fixed_not_block hrF h1 (hbS p hb))
        (not_inRange_of_apart (hcross r hrO _ List.mem_cons_self) (hnwR hrR) hnwM h1)
        (not_inRange_of_apart (H.stack.1 r (List.mem_append_right _ hrT)) (hnwR hrR) hnwS h1)
        (offTab (hnwR hrR) (H.offTable r hrR) p h1) hnc).1
    -- A frame slot.
    have slotK : ∀ {o n : Nat}, 8 ≤ o → o + n ≤ 2688 → InRange (c.slot o) n p →
        m'.dmem.get? p = m.dmem.get? p := by
      intro o n ho hn h1
      obtain ⟨hf, hnS⟩ := slotIn ho hn h1
      obtain ⟨a1, a2, a3, a4, a5⟩ := frameOk p hf
      exact (keep p a1 a2 a3 a4 hnS a5 hnc).1
    rcases hp with h1 | h1 | h1 | h1 | h1 | ⟨b, hb, hpb⟩ | ⟨hm0, h1⟩ | h1 | ⟨q, hq, hpq⟩ |
      ⟨q, hq, hpq⟩
    · exact slotK (by decide) (by decide) h1
    · exact slotK (by decide) (by decide) h1
    · exact slotK (o := 1488) (by decide) (by decide) h1
    · exact fixedK (r := (c.ra, runBytes))
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
        (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) h1
    · exact fixedK (r := (c.la, 24))
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self))))
        (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self))))
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
        h1
    · -- A block besides the `Mem`'s.
      have hbs : b ∈ s.blocks := by rw [LS.blocks_eq]; exact List.mem_append_right _ hb
      have hbr : b ∈ s.regions c := List.mem_append_right _ hbs
      have hbo : b ∈ others c s := List.mem_append_right _ hb
      exact (keep p (mapped_byte (H.live b hbs).2.1 hpb) (H.notOwned p ⟨b, hbr, hpb⟩)
        (fun ⟨r, hr, hpr⟩ ↦ not_inRange_of_apart (hcross b hbo r (List.mem_cons_of_mem _ hr))
          (hnwR hbr) (hnwR (hbR hr)) hpb hpr)
        (not_inRange_of_apart (hcross b hbo _ List.mem_cons_self) (hnwR hbr) hnwM hpb)
        (not_inRange_of_apart (H.stack.1 b (List.mem_append_left _ hbs)) (hnwR hbr) hnwS hpb)
        (offTab (hnwR hbr) (H.offTable b hbr) p hpb) hnc).1
    · -- The links' static empty group.
      have e : c.ma + 696#64 + 8#64 = c.ma + 704#64 := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      have hmask := H.mem.mem.links.hdr.mask
      rw [e, hm0] at hmask
      obtain ⟨hnwE, hbt, hoE, -, hapE⟩ := H.empty.1 s.hm.ctrl H.mem.mem.links.hdr.ptr hmask
      exact (keep p (mapped_byte (fun i hi ↦ by rw [hbt i (by simpa using hi)]; rfl) h1)
        (hoE p ⟨_, List.mem_cons_self, h1⟩)
        (fun ⟨r, hr, hpr⟩ ↦ not_inRange_of_apart (hapE r (hbR hr)) hnwE (hnwR (hbR hr)) h1 hpr)
        (not_inRange_of_apart (hapE _ hMemR) hnwE hnwM h1)
        (not_inRange_of_apart (H.stack.2.1 hm0) hnwE hnwS h1)
        (offTab hnwE (H.empty.2 hm0 _ List.mem_cons_self) p h1) hnc).1
    · -- A byte the plan reads.
      obtain ⟨hno, hmap, hnT, hnS⟩ := H.readsOk p h1
      exact (keep p hmap hno (fun ⟨r, hr, hpr⟩ ↦ H.reads p ⟨r, hbR hr, hpr⟩ h1)
        (fun hpm ↦ H.reads p ⟨_, hMemR, hpm⟩ h1)
        (fun hs ↦ hnS (inRange_mono (by omega) hs)) hnT hnc).1
    · -- The read-only data.
      obtain ⟨hmq, hnwq, hoq⟩ := H.roOk q hq
      exact (keep p (mapped_byte hmq hpq) (of_byte (P := fun p ↦ ¬ s.σ.own p) hoq hpq)
        (fun ⟨r, hr, hpr⟩ ↦ not_inRange_of_apart (H.ro r (hbR hr) q hq) (hnwR (hbR hr)) hnwq hpr
          hpq)
        (fun hpm ↦ not_inRange_of_apart (H.ro _ hMemR q hq) hnwM hnwq hpm hpq)
        (not_inRange_of_apart (H.stack.2.2 q hq) hnwq hnwS hpq)
        (offTab hnwq (H.roTable q hq) p hpq) hnc).1
    · -- The strings `ExecError::new` reads.
      obtain ⟨hnwq, hoq, hapq, hTq, hstq⟩ := H.errConsts.2 q hq
      exact (keep p (mapped_byte (errBytesAt_mapped H.errConsts.1 hq) hpq)
        (of_byte (P := fun p ↦ ¬ s.σ.own p) hoq hpq)
        (fun ⟨r, hr, hpr⟩ ↦ not_inRange_of_apart (hapq r (hbR hr)) (hnwR (hbR hr)) hnwq hpr hpq)
        (fun hpm ↦ not_inRange_of_apart (hapq _ hMemR) hnwM hnwq hpm hpq)
        (not_inRange_of_apart hstq hnwq hnwS hpq) (offTab hnwq (hTq q List.mem_cons_self) p hpq) hnc).1
  have hprog : WordAt m'.dmem (c.ma + 728#64) 8 c.ph.program.toNat :=
    H1.prog.of_agree fun i hi ↦ by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hkept (728 + i) (.inl ⟨by omega, by omega⟩)
  have hpcAt : ∀ pc, c.pc = some pc → WordAt m'.dmem (c.ma + 764#64) 4 pc := fun pc hpc ↦
    (H1.pcAt pc hpc).of_agree fun i hi ↦ by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hkept (764 + i) (.inr (.inr ⟨by omega, by omega⟩))
  have hheld := H1.of_call hk1 hM hown hls hnwOld hnewS hts hemp hbaby hcs hprog hpcAt hag
  -- The fixed locals.
  have hso8 : ∀ w ∈ slotOffs ++ pcOffs, 8 ≤ w.1 ∧ w.1 + w.2 ≤ 2688 := by decide
  have hslots : ∀ p, slotBytes c p → m'.dmem.get? p = m0.dmem.get? p := by
    intro p hp
    have hn0 : ¬ W0 p := fun hw ↦ (hW0 p hw).2.2 hp
    have hnc : ¬ Wc p := fun hw ↦ (hWc p hw).2.2 hp
    have slotK : ∀ {o n : Nat}, 8 ≤ o → o + n ≤ 2688 → InRange (c.slot o) n p →
        m'.dmem.get? p = m0.dmem.get? p := by
      intro o n ho hn h1
      obtain ⟨hf, hnS⟩ := slotIn ho hn h1
      obtain ⟨a1, a2, a3, a4, a5⟩ := frameOk p hf
      exact (keep0 p a1 a2 a3 a4 hnS a5 hnc hn0).1
    rcases hp with ⟨w, hw, h1⟩ | h1 | h1 | h1 | h1 | h1 | h1
    · have hw := c.slotOffs_sub hw
      exact slotK (hso8 w hw).1 (hso8 w hw).2 h1
    all_goals exact slotK (by decide) (by decide) h1
  -- The frame above `R` is kept but for the callee's own writes.
  have hframe : ∀ p, InRange c.R walkFrame p → ¬ Wc p → m'.dmem.get? p = m.dmem.get? p := by
    intro p hp hnc
    have hR : c.R.toNat = c.R.toNat := rfl
    rw [KeccakGkr.inRange_num (n := walkFrame) hR (by simp only [walkFrame]; omega)] at hp
    have hf : InRange (c.R - 8#64) frameBytes p := by
      rw [KeccakGkr.inRange_num (n := frameBytes) hN2 (by omega)]; simp only [walkFrame] at hp; omega
    have hnS : ¬ InRange (c.R - BitVec.ofNat 64 (c.S + 8)) (c.S + 8) p := by
      rw [KeccakGkr.inRange_num (n := c.S + 8) hN1 (by omega)]; omega
    obtain ⟨a1, a2, a3, a4, a5⟩ := frameOk p hf
    exact (keep p a1 a2 a3 a4 hnS a5 hnc).1
  refine ⟨σ', hm', tb', ⟨hrsp', h.align, hdf', ?_, ⟨?_, ?_, ?_, hcot⟩, ⟨?_, ?_⟩, hheld,
    h.slots.of_agree hslots⟩, hstep, hret, hframe⟩
  · -- The runtime's precondition.
    refine ProverX64V3Clmul.KeccakGkr.RtPre.of_frame h.rt hF hr (le_refl _) fun p hp hsc ↦ ?_
    rcases h.scratch_split hsc with h1 | h1
    · obtain ⟨b, hb, hpb⟩ := hp
      exact not_inRange_of_apart (H.stack.1 b (List.mem_append_left _ hb)) (H.live b hb).2.2 hnwS
        hpb h1
    · exact H.frame_not_block h1 hp
  · -- The hints' constants.
    obtain ⟨hl, hf, hfa⟩ := Hints.HintsConsts.of_agree (m' := m') (n' := c.S + 8) hcs0
      (fun p hp ↦ by
        rcases hp with ⟨l, hl, hp⟩ | hp | hp
        · exact (keepC _ (hLk l hl) p hp).1
        · exact (keepC _ hFr p hp).1
        · exact (keepC _ hEr p hp).1)
      (by rw [h.rsp]; omega) (by rw [hr, h.rsp]; omega) (by rw [hr]) (by rw [hr])
    refine ⟨fun l hlm ↦ ⟨(hl l hlm).1, (hl l hlm).2.1, (hl l hlm).2.2.1, (hl l hlm).2.2.2.1,
      fun i hi ↦ (keepC _ (hLk l hlm) _ (inRange_off0 hi)).2⟩, ⟨hf.1, ⟨hf.2.1.1, hf.2.1.2.1, hf.2.1.2.2.1,
      fun i hi ↦ (keepC _ hEr _ (inRange_off0 hi)).2⟩, hf.2.2⟩,
      ⟨hfa.1, hfa.2.1, fun i hi ↦ (keepC _ hFr _ (inRange_off0 hi)).2⟩⟩
  · exact ⟨hvt0.1.of_agree fun i hi ↦ (keepC _ hVt _ (inRange_off0 hi)).1, hvt0.2⟩
  · refine ⟨hvo0.1, by rw [hr]; exact hvo0.2.1, fun i hi ↦ (keepC _ hVt _ (inRange_off0 hi)).2⟩
  · unfold Hints.TableOffStack; rw [hr]; exact h.tableOff.1
  · intro x hx b hb
    change tb' = some x at hx
    rw [hr]
    cases hs0' : s.tb with
    | some x0 =>
      have e : tb' = some x0 := hts (by rw [hs0']; rfl) ▸ hs0'
      rw [e, Option.some.injEq] at hx
      subst hx
      exact h.tableOff.2 _ hs0' b hb
    | none =>
      have hbn : b ∈ tableNew s.tb tb' := by rw [hs0', hx]; exact hb
      have ht := hM.table
      rw [hx] at ht
      have hnw0 : NoWrap (rspOf m0 - BitVec.ofNat 64 (c.S + 8)) (c.S + 8 + 8) := by
        unfold NoWrap; rw [h.rsp, hN1]; omega
      exact (ProverX64V3Clmul.Hints.apart_of_notIn (by omega) (hbaby x ht.2.2.2.2.2.1.2.1 b hb)
        hnw0 fun i hi hin ↦ handedOff b (hth b hbn) i hi hin).symm

end

end

end ProverX64V3Clmul.Execute.WalkMem
