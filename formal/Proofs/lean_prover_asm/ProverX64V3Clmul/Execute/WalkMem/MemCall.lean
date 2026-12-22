module

public import ProverX64V3Clmul.Execute.WalkMem.Bridge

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
open ProverX64V3Clmul.Hints (GPowHdr tableNew TableStep OffTable)
open ProverAsm.Model.Hints (GPow babyTable)
open ProverX64V3Clmul.Hints (inRange_off0)

@[expose] public section

/-- What `Held` reads besides the `Mem` and `TABLE`: `HeldReadsX` but `TABLE`'s memory. -/
def HeldReadsY [Kraken.Labels] (c : Ctx) (s : LS) (p : BitVec 64) : Prop :=
  InRange (c.slot 92) 4 p ∨ InRange (c.slot 956) 4 p ∨ InRange c.rows 192 p ∨
    InRange c.ra runBytes p ∨ InRange c.la 24 p ∨ InRegions s.otherBlocks p ∨
    (s.hm.t.mask = 0 ∧ InRange s.hm.ctrl 16 p) ∨
    c.K.reads p ∨ (∃ q ∈ roData, InRange q.1 q.2 p)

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
  simp only [roData, keccakRoLabels, jtSize, List.mem_append, List.mem_map, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with (⟨t, ht, rfl⟩ | rfl | rfl | rfl | rfl) | ⟨l, rfl | rfl | rfl, rfl⟩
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
theorem Held.of_call (H : Held c s d) (hk : Kept d d') {σ' : RtState}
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
    hag p (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr hp))))))))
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
      lanes := ProverX64V3Clmul.Hints.VecHdrAt.of_agree H.lanes hla
      held := c.K.held_move _ _ _ _ _ _ _ _ H.held (fun i hi ↦ hrows _ (inRange_off0 hi))
        fun p hp ↦ hp.elim (hla p) fun ⟨r, hr, hp⟩ ↦ (List.mem_append.mp hr).elim
          (fun hr ↦ hO (fun r hr ↦ ho.2.2.1 hr) p ⟨r, hr, hp⟩)
          (fun hr ↦ hO (fun r hr ↦ ho.2.2.2 hr) p ⟨r, hr, hp⟩)
      places := runTaken_of_agree H.places fun p hp ↦ hag p (.inr (.inr (.inr (.inl hp))))
      shared := c.K.shared_frame _ _ _ _ _ _ H.shared hreads
      table := hM.table
      live := ?live
      mapped := fun r hr i hi ↦ hk _ (H.mapped r hr i hi)
      disj := ?disj
      notOwned := ?notOwned
      got := fun r hr ↦ ((hnew r).1 hr).elim (fun hr ↦ H.got r (hold r (.inl hr))) (hM.got r)
      offTable := fun r hr ↦ ((hnew r).1 hr).elim
        (fun hr ↦ ⟨(H.offTable r (hold r (.inl hr))).1, fun h htb b hb ↦ htab h htb b hb r hr⟩)
        (hM.offTable r)
      lookups := fun l hl r hr ↦ ((hnew r).1 hr).elim (fun hr ↦ H.lookups l hl r (hold r (.inl hr)))
        (hM.lookups l hl r)
      consts := fun r hr ↦ ((hnew r).1 hr).elim (fun hr ↦ H.consts r (hold r (.inl hr)))
        (hM.consts r)
      ro := ?ro
      reads := ?reads
      readsOk := fun p hp ↦ ⟨fun ho' ↦ ?_, hk _ (H.readsOk p hp).2.1, hreadsT p hp,
        (H.readsOk p hp).2.2.2⟩
      jt := fun k hp ↦ jtAt_of_agree (H.jt k hp) hk hro
      wconsts := walkConsts_of_agree H.wconsts hro
      roTable := htabOff roData hroSafe H.roTable
      constsTable := htabOff constRegs hcs H.constsTable
      roOk := fun q hq ↦ ⟨fun i hi ↦ hk _ ((H.roOk q hq).1 i hi), (H.roOk q hq).2.1, fun i hi ho' ↦
        ?_⟩
      pos := ?pos
      empty := ⟨fun ctrl h1 h2 ↦ ?_, hM.empty.2⟩
      stack := ?stack }
  case live =>
    intro b hb
    rw [LS.blocks_eq] at hb
    rcases List.mem_append.mp hb with hb | hb
    · exact hM.live b hb
    · have hbs := hoB hb
      refine ⟨(hls b).2 (.inl ⟨(H.live b hbs).1, fun hbm ↦ ?_⟩), fun i hi ↦ hk _ ((H.live b hbs).2.1 i hi),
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

end

end

end ProverX64V3Clmul.Execute.WalkMem
