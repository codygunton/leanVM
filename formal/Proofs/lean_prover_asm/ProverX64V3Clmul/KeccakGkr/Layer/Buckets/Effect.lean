module

public import ProverX64V3Clmul.KeccakGkr.Layer.Buckets.EffectOut
public import ProverX64V3Clmul.KeccakGkr.Layer.Buckets.Facts

/-!
# The closure's effect (x86-64)

From the closure's run on a claim (`PartRun`), its contract (`PartContract`): the memory at the
return is the effect `partEff` up to `PartSame`, the runtime steps (`RtStep`), and the job's heap is
in place (`JobHeap`). The argument is `Skip.Effect`'s, on this closure's slot.

The witness of `ClaimPost` is the return's memory itself. It is `PartSame` to the effect: on the
job's bytes the run writes only the slot's words, where it puts what `writeSlot` puts but for the
pointers (`PartP`); the effect places an empty slot's blocks at `goodPlace`'s placement, which
exists because the run's own placement is one (`GoodPlace`); and every slot reads the same sums in
both, the worker's the claim's model (`claimSums`).

- `claim_effect`: one claim, from `JobSpec`'s precondition and `ClaimOut`.
- `part_effect`: `PartRun` gives `PartContract`.
- `part_contract_of_run`: `PartStatement` from the run's statement (`PartRunStatement`).
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.Buckets

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverAsm.FieldE
open ProverX64V3Clmul.KeccakGkr (Frame not_isNone_of_isSome eq_add_of_inRange scratchRet_of_scratch)
open ProverX64V3Clmul.KeccakGkr.Skip (wordAt inRange_iff' toNat_add_nat inRange_off wordAt_eq
  wordAt_of_mapped)

public section

/-! ## Helpers -/

theorem mem_partHeap {E : PartEnv} {M : PartModel} {d : DataMem} {b : BitVec 64 × Nat} :
    b ∈ partHeap E M d ↔ ∃ i < M.T, SlotFull d E i ∧ b ∈ (slotPlace d E i).blocks := by
  unfold partHeap
  simp only [List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨i, hi, hb⟩
    by_cases hf : SlotFull d E i
    · rw [ite_eq_left hf] at hb
      exact ⟨i, hi, hf, hb⟩
    · rw [ite_eq_right hf] at hb
      exact absurd hb List.not_mem_nil
  · rintro ⟨i, hi, hf, hb⟩
    exact ⟨i, hi, by rw [ite_eq_left hf]; exact hb⟩

/-- A block's sizes are at most the payloads'. -/
theorem blocks_le {pl : Place} : ∀ b ∈ pl.blocks, b.2 ≤ plBytes := by
  simp only [Place.blocks, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    plBytes, rowsBytes, sumsBytes]
  decide

/-- A block's sizes are positive. -/
theorem blocks_pos {pl : Place} : ∀ b ∈ pl.blocks, 0 < b.2 := by
  simp only [Place.blocks, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    plBytes, rowsBytes, sumsBytes]
  decide

/-- A placement read from memory is its three words. -/
theorem place_ext {pl pl' : Place} (h1 : pl.pl = pl'.pl) (h2 : pl.rows = pl'.rows)
    (h3 : pl.sums = pl'.sums) : pl = pl' := by
  cases pl; cases pl'; simp_all

/-! ## The slots' words -/

theorem slotAddr_toNat {E : PartEnv} {T i : Nat} (hN : NoWrap E.slots (128 * T)) (hi : i < T) :
    (slotAddr E i).toNat = E.slots.toNat + 128 * i := by
  unfold NoWrap at hN
  unfold slotAddr
  have : 128 * i + 128 ≤ 128 * T := by omega
  exact toNat_add_nat (by omega)

theorem slotAddr_noWrap {E : PartEnv} {T i : Nat} (hN : NoWrap E.slots (128 * T)) (hi : i < T) :
    NoWrap (slotAddr E i) slotBytes := by
  unfold NoWrap slotBytes at *
  rw [slotAddr_toNat hN hi]
  omega

/-- A slot's words are in the slots' bytes. -/
theorem slots_of_slot {E : PartEnv} {T i : Nat} (hN : NoWrap E.slots (128 * T)) (hi : i < T)
    {p : BitVec 64} (h : InRange (slotAddr E i) slotBytes p) : InRange E.slots (128 * T) p := by
  rw [inRange_iff' (slotAddr_noWrap hN hi), slotAddr_toNat hN hi] at h
  rw [inRange_iff' hN]
  unfold slotBytes at h
  omega

/-- Two slots' words are apart. -/
theorem slot_apart {E : PartEnv} {T i i' : Nat} (hN : NoWrap E.slots (128 * T)) (hi : i < T)
    (hi' : i' < T) (hne : i ≠ i') {p : BitVec 64} (h : InRange (slotAddr E i) slotBytes p) :
    ¬ InRange (slotAddr E i') slotBytes p := by
  rw [inRange_iff' (slotAddr_noWrap hN hi), slotAddr_toNat hN hi] at h
  rw [inRange_iff' (slotAddr_noWrap hN hi'), slotAddr_toNat hN hi']
  unfold slotBytes at *
  omega

/-- The capacities' and lengths' words: `1` for the payloads and rows, `1536` for the sums. -/
def capWord (t : Nat) : BitVec 64 := if t < 6 then 1#64 else 1536#64

/-- The slot's words off its pointers are the capacities and lengths. -/
theorem slotWords_cap (pl : Place) {t : Nat} (ht : t < 9) (h1 : t % 3 ≠ 1) :
    slotWords pl t = capWord t := by
  rcases (show t = 0 ∨ t = 2 ∨ t = 3 ∨ t = 5 ∨ t = 6 ∨ t = 8 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- A byte of a slot's words off its pointer words (`PartP`) is in a capacity or a length. -/
theorem slot_off_ptr {E : PartEnv} {M : PartModel} {i : Nat} (hN : NoWrap E.slots (128 * M.T))
    (hi : i < M.T) {p : BitVec 64} (h : InRange (slotAddr E i) slotBytes p) (hP : ¬ PartP E M p) :
    ∃ t < 9, t % 3 ≠ 1 ∧ ∃ x < 8,
      p = slotAddr E i + BitVec.ofNat 64 (8 * t) + BitVec.ofNat 64 x := by
  have hsN := slotAddr_noWrap hN hi
  obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange h
  unfold NoWrap slotBytes at hsN
  unfold slotBytes at hj
  have hj' : (slotAddr E i + BitVec.ofNat 64 j).toNat = (slotAddr E i).toNat + j :=
    toNat_add_nat (by omega)
  have hptr : ∀ o ∈ [8, 32, 56], ¬ (o ≤ j ∧ j < o + 8) := fun o ho hin ↦ hP ⟨i, hi, o, ho, by
    have ho' : o + 8 ≤ 72 := by simp at ho; omega
    have hoN : (slotAddr E i + BitVec.ofNat 64 o).toNat = (slotAddr E i).toNat + o :=
      toNat_add_nat (by omega)
    rw [inRange_iff' (by unfold NoWrap; omega), hoN, hj']
    omega⟩
  have h8 := hptr 8 (by simp)
  have h32 := hptr 32 (by simp)
  have h56 := hptr 56 (by simp)
  refine ⟨j / 8, by omega, by omega, j % 8, Nat.mod_lt _ (by decide), ?_⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 2
  omega

/-! ## The claim's context -/

/-- A mapped byte, not the runtime's, is in none of an empty slot's new blocks. -/
theorem not_new {σ σ' : RtState} {E : PartEnv} {w : Nat} {pl : Place} {m m' : MachineData}
    {p : BitVec 64} (hm : (m.dmem.get? p).isSome) (ho : ¬ σ.own p) (hn : NewOut σ σ' E w pl m m')
    {b : BitVec 64 × Nat} (hb : b ∈ pl.blocks) : ¬ InRange b.1 b.2 p := fun hp ↦ by
  obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hp
  rcases hn.fresh b hb j hj with h1 | h1
  exacts [ho h1, not_isNone_of_isSome hm h1]

/-- **A claim's start and return**: at the start `m` the job's invariant, its bytes off the stack,
the job's heap (`HeapPre`), the runtime's state `σ`, the job's bytes and the stack off the runtime;
the claim's worker one of the slots; the return `m'` as `ClaimOut` has it. -/
structure EffCtx [Kraken.Labels] (rt : Runtime) (S : Nat) (tbs : Nat → BitVec 64) (off : Nat)
    (E : PartEnv) (M : PartModel) (WitInv : DataMem → Prop) (WitFp Keep : BitVec 64 → Prop)
    (σ σ' : RtState) (lines : Nat → BitVec 64 × Nat) (pl : Place) (c : Claim)
    (m m' : MachineData) : Prop where
  inv : PartInv E M WitInv WitFp Keep m.dmem
  sJ : ∀ p, scratchRet m S p → ¬ PartJ E M WitFp Keep p
  heap : HeapPre S σ M.T tbs off lines (partHeap E M) m
  rtAt : RtAt rt σ m.dmem
  offRt : ∀ p, PartJ E M WitFp Keep p ∨ scratchRet m S p → OffRt σ M.T tbs off lines p
  tls : TlsScratch σ M.T tbs off lines m.dmem
  wT : c.worker < M.T
  out : ClaimOut rt S E M σ σ' pl c m m'

namespace EffCtx

variable [Kraken.Labels] {rt : Runtime} {S : Nat} {tbs : Nat → BitVec 64} {off : Nat}
  {E : PartEnv} {M : PartModel} {WitInv : DataMem → Prop} {WitFp Keep : BitVec 64 → Prop}
  {σ σ' : RtState} {lines : Nat → BitVec 64 × Nat} {pl : Place} {c : Claim} {m m' : MachineData}
  (h : EffCtx rt S tbs off E M WitInv WitFp Keep σ σ' lines pl c m m')
include h

theorem slotsN : NoWrap E.slots (128 * M.T) := h.inv.noWrap.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- A job's byte is mapped. -/
theorem J_mapped {p : BitVec 64} (hp : PartJ E M WitFp Keep p) : (m.dmem.get? p).isSome :=
  hp.elim (h.inv.mapped p) (mapped_of_inRange h.inv.slotsMapped)

theorem slot_J {i : Nat} (hi : i < M.T) {p : BitVec 64} (hp : InRange (slotAddr E i) slotBytes p) :
    PartJ E M WitFp Keep p := .inr (slots_of_slot h.slotsN hi hp)

/-- A byte of the job's heap at the start: mapped, not the runtime's, off the stack, its block
live. -/
theorem heap_byte {b : BitVec 64 × Nat} (hb : b ∈ partHeap E M m.dmem) {p : BitVec 64}
    (hp : InRange b.1 b.2 p) : (m.dmem.get? p).isSome ∧ ¬ σ.own p ∧ ¬ scratchRet m S p ∧
      b ∈ σ.live := by
  have hl := (h.heap.1 b hb).1
  exact ⟨mapped_of_inRange (h.rtAt.2.1.2.2 b hl).1 hp, ((h.heap.1 b hb).2 p hp).1,
    h.heap.2 b hb p hp, hl⟩

/-- A full slot is well formed. -/
theorem full_wf {i : Nat} (hi : i < M.T) (hf : SlotFull m.dmem E i) :
    SlotWf m.dmem E (PartJ E M WitFp Keep) i := h.inv.slotsWf i hi hf

/-- A run keeps a full slot's place at the worker. -/
theorem full_place (hf : SlotFull m.dmem E c.worker) : pl = slotPlace m.dmem E c.worker := by
  obtain hfp | ⟨hnf, -⟩ := h.out.slot
  · exact hfp.2
  · exact absurd hf hnf

/-- A full worker slot's blocks are the job's heap. -/
theorem full_heap (hf : SlotFull m.dmem E c.worker) {b : BitVec 64 × Nat} (hb : b ∈ pl.blocks) :
    b ∈ partHeap E M m.dmem :=
  mem_partHeap.mpr ⟨c.worker, h.wT, hf, h.full_place hf ▸ hb⟩

/-- **What the run keeps**: a mapped byte, not the runtime's, off the stack, in none of a full
slot's blocks, and on an empty slot off its words. -/
theorem get_eq {p : BitVec 64} (hm : (m.dmem.get? p).isSome) (ho : ¬ σ.own p)
    (hs : ¬ scratchRet m S p)
    (hfull : SlotFull m.dmem E c.worker → ∀ b ∈ pl.blocks, ¬ InRange b.1 b.2 p)
    (hempty : ¬ SlotFull m.dmem E c.worker → ¬ InRange (slotAddr E c.worker) slotBytes p) :
    m'.dmem.get? p = m.dmem.get? p := by
  refine h.out.frame.get_eq ho ?_ id hm
  rintro (h1 | ⟨b, hb, h1⟩ | ⟨hnf, h1⟩)
  · exact hs (scratchRet_of_scratch h1)
  · by_cases hf : SlotFull m.dmem E c.worker
    · exact hfull hf b hb h1
    · obtain hfp | ⟨-, hn⟩ := h.out.slot
      · exact hf hfp.1
      · exact not_new hm ho hn hb h1
  · exact hempty hnf h1

/-- A job's byte off the worker's slot words is kept. -/
theorem get_eq_J {p : BitVec 64} (hp : PartJ E M WitFp Keep p)
    (hl : ¬ InRange (slotAddr E c.worker) slotBytes p) : m'.dmem.get? p = m.dmem.get? p := by
  refine h.get_eq (h.J_mapped hp) (h.offRt p (.inl hp)).1 (fun hs ↦ h.sJ p hs hp)
    (fun hf b hb hbp ↦ ?_) (fun _ ↦ hl)
  have hwf := (h.full_wf h.wT hf).2.2
  rw [← h.full_place hf] at hwf
  exact not_of_block (hwf b hb).2.2.2 hbp hp

/-- **The run's placement is a good one** on an empty slot. -/
theorem good_of_new (hn : NewOut σ σ' E c.worker pl m m') :
    GoodPlace m.dmem E M (PartJ E M WitFp Keep) c.worker pl := by
  refine ⟨hn.apart, fun b hb ↦ ⟨hn.ne b hb, hn.noWrap b hb, fun j hj hJ ↦ ?_⟩,
    fun i' hi' hne hf' b hb b' hb' ↦ ?_⟩
  · exact not_new (h.J_mapped hJ) (h.offRt _ (.inl hJ)).1 hn hb
      (inRange_add (by have := blocks_le b hb; unfold plBytes at this; omega) hj)
  · have hb'N := ((h.full_wf hi' hf').2.2 b' hb').2.2.1
    refine apart_of_disjoint (hn.noWrap b hb) hb'N (blocks_pos b hb) (blocks_pos b' hb')
      fun p hp hp' ↦ ?_
    obtain ⟨hm, ho, -, -⟩ := h.heap_byte (mem_partHeap.mpr ⟨i', hi', hf', hb'⟩) hp'
    exact not_new hm ho hn hb hp

/-- **The effect's placement is a good one.** -/
theorem good : GoodPlace m.dmem E M (PartJ E M WitFp Keep) c.worker
    (goodPlace m.dmem E M (PartJ E M WitFp Keep) c.worker) := by
  by_cases hf : SlotFull m.dmem E c.worker
  · unfold goodPlace
    rw [ite_eq_left hf]
    obtain ⟨-, hap, hb⟩ := h.full_wf h.wT hf
    exact ⟨hap, fun b hb' ↦ ⟨(hb b hb').1, (hb b hb').2.2.1, (hb b hb').2.2.2⟩,
      fun i' hi' hne hf' b hb1 b' hb2 ↦
        h.inv.slotsApartEach _ h.wT _ hi' (Ne.symm hne) hf hf' b hb1 b' hb2⟩
  · obtain hfp | ⟨-, hn⟩ := h.out.slot
    · exact absurd hfp.1 hf
    unfold goodPlace
    rw [ite_eq_right hf]
    exact Classical.epsilon_spec ⟨pl, h.good_of_new hn⟩

omit h in
/-- A good placement's blocks are off the job's bytes. -/
theorem good_not_J {pl' : Place} (hg : GoodPlace m.dmem E M (PartJ E M WitFp Keep) c.worker pl')
    {b : BitVec 64 × Nat} (hb : b ∈ pl'.blocks) {p : BitVec 64} (hp : InRange b.1 b.2 p) :
    ¬ PartJ E M WitFp Keep p :=
  not_of_block (hg.2.1 b hb).2.2 hp

/-- A good placement fits the worker's writes. -/
theorem placeOk {pl' : Place} (hg : GoodPlace m.dmem E M (PartJ E M WitFp Keep) c.worker pl') :
    PlaceOk E c.worker pl' where
  sN := slotAddr_noWrap h.slotsN h.wT
  bN b hb := (hg.2.1 b hb).2.1
  apart := hg.1
  sApart b hb := apart_of_disjoint (slotAddr_noWrap h.slotsN h.wT) (hg.2.1 b hb).2.1 (by decide)
    (blocks_pos b hb) fun p hp hp' ↦ good_not_J hg hb hp' (h.slot_J h.wT hp)

/-- A byte the runtime could hand out is in no worker's scratch. -/
theorem fresh_not_scratch {p : BitVec 64}
    (hp : σ.own p ∨ (m.dmem.get? p).isNone ∨ scratchRet m S p) {i : Nat} (hi : i < M.T) :
    ¬ InScratch (scratchCell (tbs i) off) (lines i) p := by
  intro hin
  have hs : ¬ scratchRet m S p := fun hs ↦ (h.offRt p (.inr hs)).2.2 i hi hin
  have key : (m.dmem.get? p).isSome ∧ ¬ σ.own p := by
    rcases hin with hc | hl
    · exact ⟨mapped_of_inRange (h.tls i hi).1.2.2.2.2.2.2.2.2 hc, (h.tls i hi).2.2.2 p hc⟩
    · by_cases hz : (lines i).2 = 0
      · unfold lineBlock InRange at hl
        rw [hz] at hl
        exact absurd hl (by omega)
      · have hlive := (h.tls i hi).2.1 (by omega)
        obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hl
        exact ⟨(h.rtAt.2.1.2.2 _ hlive).1 j hj, h.rtAt.2.1.1 _ hlive j hj⟩
  rcases hp with hp | hp | hp
  exacts [key.2 hp, not_isNone_of_isSome key.1 hp, hs hp]

/-- A byte of a full worker slot's words is kept. -/
theorem get_eq_slot (hf : SlotFull m.dmem E c.worker) {p : BitVec 64}
    (hp : InRange (slotAddr E c.worker) slotBytes p) : m'.dmem.get? p = m.dmem.get? p := by
  have hJ := h.slot_J h.wT hp
  refine h.get_eq (h.J_mapped hJ) (h.offRt p (.inl hJ)).1 (fun hs ↦ h.sJ p hs hJ)
    (fun _ b hb hbp ↦ ?_) (fun hnf ↦ absurd hf hnf)
  have hwf := (h.full_wf h.wT hf).2.2
  rw [← h.full_place hf] at hwf
  exact not_of_block (hwf b hb).2.2.2 hbp hJ

/-- **The worker's slot at the return**: full, at the run's placement. -/
theorem worker_place : SlotFull m'.dmem E c.worker ∧ slotPlace m'.dmem E c.worker = pl := by
  by_cases hf : SlotFull m.dmem E c.worker
  · obtain ⟨hfe, hpe⟩ := slotWords_congr (d := m.dmem) (d' := m'.dmem) fun p hp ↦ h.get_eq_slot hf hp
    exact ⟨hfe.mpr hf, hpe.trans (h.full_place hf).symm⟩
  · obtain hfp | ⟨-, hn⟩ := h.out.slot
    · exact absurd hfp.1 hf
    have hs : ∀ t < 9, wordAt m'.dmem (slotAddr E c.worker + BitVec.ofNat 64 (8 * t)) =
        slotWords pl t := fun t ht ↦ wordAt_eq (hn.slotW t ht)
    refine ⟨?_, place_ext (hs 1 (by decide)) (hs 4 (by decide)) (hs 7 (by decide))⟩
    unfold SlotFull
    have h0 := hs 0 (by decide)
    rw [show slotAddr E c.worker + BitVec.ofNat 64 (8 * 0) = slotAddr E c.worker by simp] at h0
    rw [h0]
    show (1 : BitVec 64) ≠ Skip.noneCap
    decide

/-- **The worker's state at the return**: the claim's model. -/
theorem worker_state :
    slotAbs m'.dmem E c.worker = some (claimSums M (slotAbs m.dmem E c.worker) c) := by
  obtain ⟨hf1, hpl1⟩ := h.worker_place
  have hs := h.out.sums
  have hz : ∀ n, 1536 ≤ n → claimSums M (slotAbs m.dmem E c.worker) c n = ⟨0, 0, 0⟩ :=
    fun n hn ↦ claimSums_zero M slotAbs_high c hn
  generalize claimSums M (slotAbs m.dmem E c.worker) c = f at hs hz ⊢
  unfold slotAbs
  rw [ite_eq_left hf1, hpl1]
  congr 1
  funext n
  split_ifs with hn
  · exact unredOf_eq (hs n hn)
  · exact (hz n (by omega)).symm

/-- **Another slot at the return**: as at the start. -/
theorem other_slot {i : Nat} (hi : i < M.T) (hne : i ≠ c.worker) :
    (SlotFull m'.dmem E i ↔ SlotFull m.dmem E i) ∧ slotPlace m'.dmem E i = slotPlace m.dmem E i ∧
      slotAbs m'.dmem E i = slotAbs m.dmem E i := by
  refine slot_congr (fun p hp ↦ h.get_eq_J (h.slot_J hi hp) (slot_apart h.slotsN hi h.wT hne hp))
    fun hf p hp ↦ ?_
  have hb := sums_mem (slotPlace m.dmem E i)
  obtain ⟨-, -, hblk⟩ := h.full_wf hi hf
  obtain ⟨hm, ho, hs, -⟩ := h.heap_byte (mem_partHeap.mpr ⟨i, hi, hf, hb⟩) hp
  have hnJ := not_of_block (hblk _ hb).2.2.2 hp
  refine h.get_eq hm ho hs (fun hfw b' hb' hp' ↦ ?_) (fun _ hl ↦ hnJ (h.slot_J h.wT hl))
  have hpl := h.full_place hfw
  obtain ⟨-, -, hblkw⟩ := h.full_wf h.wT hfw
  rw [← hpl] at hblkw
  have hap := h.inv.slotsApartEach i hi _ h.wT hne hf hfw _ hb
  rw [← hpl] at hap
  exact not_inRange_of_apart' (hblk _ hb).2.2.1 (hblkw _ hb').2.2.1 (hap _ hb') hp hp'

/-- **Another slot in the effect**: as at the start. -/
theorem effect_other {i : Nat} (hi : i < M.T) (hne : i ≠ c.worker) (s : ℕ → F192Unreduced) :
    slotAbs (writeSlot m.dmem E c.worker (goodPlace m.dmem E M (PartJ E M WitFp Keep) c.worker) s)
      E i = slotAbs m.dmem E i := by
  have hg := h.good
  have hok := h.placeOk hg
  have hgs := sums_mem (goodPlace m.dmem E M (PartJ E M WitFp Keep) c.worker)
  refine (slot_congr (fun p hp ↦ writeSlot_get_of hok (slot_apart h.slotsN hi h.wT hne hp)
    fun hp' ↦ good_not_J hg hgs hp' (h.slot_J hi hp)) fun hf p hp ↦ ?_).2.2
  have hb := sums_mem (slotPlace m.dmem E i)
  obtain ⟨-, -, hblk⟩ := h.full_wf hi hf
  have hnJ := not_of_block (hblk _ hb).2.2.2 hp
  exact writeSlot_get_of hok (fun hl ↦ hnJ (h.slot_J h.wT hl)) fun hp' ↦
    not_inRange_of_apart' (hblk _ hb).2.2.1 (hg.2.1 _ hgs).2.1
      (apart_symm (hg.2.2 i hi hne hf _ hgs _ hb)) hp hp'

/-- **The effect's worker slot**: the claim's model. -/
theorem effect_worker :
    slotAbs (partEff E M (PartJ E M WitFp Keep) c m.dmem) E c.worker =
      some (claimSums M (slotAbs m.dmem E c.worker) c) :=
  slotAbs_writeSlot (h.placeOk h.good) fun _ hn ↦ claimSums_zero M slotAbs_high c hn

/-- **The return is the effect up to the slots' blocks.** -/
theorem same : PartSame E M (PartJ E M WitFp Keep) m'.dmem
    (partEff E M (PartJ E M WitFp Keep) c m.dmem) := by
  have hok := h.placeOk h.good
  refine ⟨fun p hJ hP ↦ ?_, fun i hi ↦ ?_⟩
  · by_cases hl : InRange (slotAddr E c.worker) slotBytes p
    · obtain ⟨t, ht, ht1, x, hx, rfl⟩ := slot_off_ptr h.slotsN h.wT hl hP
      have he := wordAt_writeSlot_slot (d := m.dmem)
        (s := claimSums M (slotAbs m.dmem E c.worker) c) hok ht
      rw [slotWords_cap _ ht ht1] at he
      have h1 : WordAt m'.dmem (slotAddr E c.worker + BitVec.ofNat 64 (8 * t)) 8 (capWord t).toNat := by
        by_cases hf : SlotFull m.dmem E c.worker
        · have hb : ∀ y < 8, InRange (slotAddr E c.worker) slotBytes
              (slotAddr E c.worker + BitVec.ofNat 64 (8 * t) + BitVec.ofNat 64 y) := fun y hy ↦
            inRange_off (by unfold slotBytes; omega) (by decide)
          have hm : Mapped m.dmem (slotAddr E c.worker + BitVec.ofNat 64 (8 * t)) 8 := fun y hy ↦
            h.J_mapped (h.slot_J h.wT (hb y hy))
          have h0 : WordAt m.dmem (slotAddr E c.worker + BitVec.ofNat 64 (8 * t)) 8 (capWord t).toNat := by
            have := wordAt_of_mapped hm
            rwa [(h.full_wf h.wT hf).1 t ht ht1] at this
          exact h0.of_agree fun y hy ↦ h.get_eq_slot hf (hb y hy)
        · obtain hfp | ⟨-, hn⟩ := h.out.slot
          · exact absurd hfp.1 hf
          have := hn.slotW t ht
          rwa [slotWords_cap _ ht ht1] at this
      exact bytes_of_word he h1 hx
    · unfold partEff
      rw [h.get_eq_J hJ hl, writeSlot_get_of hok hl fun hp ↦ good_not_J h.good (sums_mem _) hp hJ]
  · by_cases hiw : i = c.worker
    · subst hiw
      rw [h.worker_state, h.effect_worker]
    · rw [(h.other_slot hi hiw).2.2]
      exact (h.effect_other hi hiw _).symm

/-- The runtime at the return owns only what it owned or what was unmapped. -/
theorem own' {p : BitVec 64} (hp : σ'.own p) : σ.own p ∨ (m.dmem.get? p).isNone :=
  (h.out.frame.2.2.2.2.1 p hp).elim .inl fun h1 ↦ h1.elim .inr False.elim

/-- A block of the job's heap at the start is in place at the return. -/
theorem heap_old {b : BitVec 64 × Nat} (hb : b ∈ partHeap E M m.dmem) :
    b ∈ σ'.live ∧ ∀ p, InRange b.1 b.2 p → OffRt σ' M.T tbs off lines p :=
  ⟨h.out.live b (h.heap.1 b hb).1, fun p hp ↦
    Buckets.OffRt.of_own ((h.heap.1 b hb).2 p hp) (h.heap_byte hb hp).1 fun _ hq ↦ h.own' hq⟩

/-- **The job's heap at the return.** -/
theorem jobHeap : JobHeap σ' M.T tbs off lines (partHeap E M) m'.dmem := by
  intro b hb
  obtain ⟨i, hi, hf1, hb1⟩ := mem_partHeap.mp hb
  by_cases hiw : i = c.worker
  · subst hiw
    rw [h.worker_place.2] at hb1
    by_cases hf : SlotFull m.dmem E c.worker
    · exact h.heap_old (h.full_heap hf hb1)
    · obtain hfp | ⟨-, hn⟩ := h.out.slot
      · exact absurd hfp.1 hf
      refine ⟨hn.live b hb1, fun p hp ↦ ?_⟩
      obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hp
      exact ⟨hn.notOwn b hb1 j hj,
        gotApart_of_mem (h.out.frame.2.2.2.2.2.2.1 b (hn.live b hb1)) hp,
        fun i hi ↦ h.fresh_not_scratch ((hn.fresh b hb1 j hj).imp_right .inl) hi⟩
  · obtain ⟨hfe, hpe, -⟩ := h.other_slot hi hiw
    have hf := hfe.mp hf1
    rw [hpe] at hb1
    exact h.heap_old (mem_partHeap.mpr ⟨i, hi, hf, hb1⟩)

/-- **The runtime's step**: the scratches stay as they were; the new live blocks are the empty
slot's. -/
theorem rtStep : RtStep rt M.T tbs off σ lines σ' lines m m' := by
  obtain ⟨hk, hinv, hla, -, -, hgs⟩ := h.out.frame
  refine ⟨⟨hinv, hla, hgs⟩, fun i hi ↦ ?_, fun i hi p hp ↦ .inr (.inr ⟨i, hi, hp⟩),
    fun b hb _ ↦ h.out.live b hb, fun p hp ↦ (h.own' hp).elim .inl fun h1 ↦ .inr (.inl h1),
    fun b hb hnb p hp ↦ ?_⟩
  swap
  · -- A new live block is one of the empty slot's, from the runtime's memory or the unmapped.
    obtain ⟨hnf, hbm⟩ := h.out.newLive b hb hnb
    obtain hfp | ⟨-, hn⟩ := h.out.slot
    · exact absurd hfp.1 hnf
    obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hp
    exact (hn.fresh b hbm j hj).elim .inl fun h1 ↦ .inr (.inl h1)
  obtain ⟨hsa, hlive, hdisj, hcell⟩ := h.tls i hi
  have hcM : ∀ p, InRange (scratchCell (tbs i) off) scratchCellBytes p → (m.dmem.get? p).isSome :=
    fun p hp ↦ mapped_of_inRange hsa.2.2.2.2.2.2.2.2 hp
  refine ⟨Buckets.ScratchAt.congr hsa hk fun p hp ↦ ?_, fun hpos ↦ h.out.live _ (hlive hpos), hdisj,
    fun p hp ho ↦ (h.own' ho).elim (hcell p hp) (not_isNone_of_isSome (hcM p hp))⟩
  have hns : ∀ q, OffRt σ M.T tbs off lines q → q ≠ p := fun q hq he ↦
    hq.2.2 i hi (he ▸ .inl hp)
  refine h.get_eq (hcM p hp) (hcell p hp) (fun hs ↦ hns p (h.offRt p (.inr hs)) rfl)
    (fun hf b hb hx ↦ hns p ((h.heap.1 _ (h.full_heap hf hb)).2 p hx) rfl)
    (fun _ hl ↦ hns p (h.offRt p (.inl (h.slot_J h.wT hl))) rfl)

end EffCtx

/-! ## The contract -/

/-- **A claim's contract** from the closure's return on it: the effect up to `PartSame` outside the
run's frame (the witness is the return's memory), the runtime's step with the scratches as they
were, the job's heap in place. -/
theorem claim_effect [Kraken.Labels] {rt : Runtime} {S : Nat} {tbs : Nat → BitVec 64} {off : Nat}
    {E : PartEnv} {M : PartModel} {vt : BitVec 64} {WitInv : DataMem → Prop}
    {WitFp Keep : BitVec 64 → Prop} {Ready : Claim → DataMem → Prop} {c : Claim}
    (hcl : ClaimOf M.T M.tasks c) {σ σ' : RtState} {lines : Nat → BitVec 64 × Nat} {pl : Place}
    {m m' : MachineData}
    (hpre : ClaimPre S (partJob E M vt) E.cell (PartInv E M WitInv WitFp Keep)
      (PartJ E M WitFp Keep) Ready c m)
    (hheap : HeapPre S σ M.T tbs off lines (partHeap E M) m) (hrt : RtAt rt σ m.dmem)
    (htls : TlsScratch σ M.T tbs off lines m.dmem)
    (hoff : ∀ p, PartJ E M WitFp Keep p ∨ scratchRet m S p → OffRt σ M.T tbs off lines p)
    (ho : ClaimOut rt S E M σ σ' pl c m m') :
    ClaimPost S (partEff E M (PartJ E M WitFp Keep)) (PartSame E M (PartJ E M WitFp Keep)) σ σ'
        M.T lines lines c m m' ∧ RtStep rt M.T tbs off σ lines σ' lines m m' ∧
      JobHeap σ' M.T tbs off lines (partHeap E M) m'.dmem := by
  obtain ⟨-, -, -, -, -, hsJ, -, hinv, -, -⟩ := hpre
  have h : EffCtx rt S tbs off E M WitInv WitFp Keep σ σ' lines pl c m m' :=
    ⟨hinv, hsJ, hheap, hrt, hoff, htls, hcl.2.2, ho⟩
  exact ⟨⟨⟨m'.dmem, h.same, fun _ _ ↦ rfl⟩, ho.saved, ho.df⟩, h.rtStep, h.jobHeap⟩

/-- **The closure's contract from its run**: on every claim the run's return (`PartRun`) is the
contract's (`claim_effect`). -/
theorem part_effect [Host] {rt : Runtime} {S : Nat} {tbs : Nat → BitVec 64} {off : Nat}
    {E : PartEnv} {M : PartModel} {vt : BitVec 64} {WitInv : DataMem → Prop}
    {WitFp Keep : BitVec 64 → Prop} {Ready : Claim → DataMem → Prop}
    (hrun : PartRun rt S tbs off E M vt WitInv WitFp Keep Ready) :
    PartContract rt S tbs off E M vt WitInv WitFp Keep Ready := by
  intro c hcl σ lines m hpre
  refine (hrun c hcl σ lines m hpre).mono fun st hst ↦ ?_
  rcases hst with ⟨hpc, hrsp, σ', pl, ho⟩ | hstop
  · obtain ⟨hcp, hheap, hrt, htls, hoff⟩ := hpre
    exact .inl ⟨hpc, hrsp, σ', lines, claim_effect hcl hcp hheap hrt htls hoff ho⟩
  · exact .inr hstop

/-- **What the run's proof proves**: under `PartStatement`'s hypotheses, the closure's run on every
claim (`PartRun`). -/
@[expose] def PartRunStatement [Host] (k : Nat) (rt : Runtime) (S S' : Nat) (tbs : Nat → BitVec 64)
    (off : Nat) (E : PartEnv) (M : PartModel) (vt : BitVec 64) (WitInv : DataMem → Prop)
    (WitFp Keep : BitVec 64 → Prop) : Prop :=
  Placed ProverPartClosure1.code k → DfKept → partFrame + S' ≤ S →
    CallocSpec rt S' → MemsetSpec S' → MemcpySpec S' → TlsGetAddrSpec rt S' (tbs 0) →
    PltJmp "__tls_get_addr" →
    E.cell = tbs 0 + (Kraken.label! (Skip.workerId ++ "@DTPOFF")).toBitVec →
    E.tlsIndex = (Kraken.label! (Skip.workerId ++ "@TLSLD")).toBitVec →
    Skip.LayerSpec S' E.wit WitInv WitFp M.written M.blocks → Skip.WitFrame WitInv WitFp →
    ∀ Ready, PartRun rt S tbs off E M vt WitInv WitFp Keep Ready

/-- **The closure meets its contract**, from its run (`PartRunStatement`): `part_effect` on every
readiness. -/
theorem part_contract_of_run [Host] {k : Nat} {rt : Runtime} {S S' : Nat}
    {tbs : Nat → BitVec 64} {off : Nat} {E : PartEnv} {M : PartModel} {vt : BitVec 64}
    {WitInv : DataMem → Prop} {WitFp Keep : BitVec 64 → Prop}
    (hrun : PartRunStatement k rt S S' tbs off E M vt WitInv WitFp Keep) :
    PartStatement k rt S S' tbs off E M vt WitInv WitFp Keep :=
  fun hp hdk hS hca hms hmc htls hplt hcell htlsL hlay hwfr Ready ↦
    part_effect (hrun hp hdk hS hca hms hmc htls hplt hcell htlsL hlay hwfr Ready)

end

end ProverX64V3Clmul.KeccakGkr.Layer.Buckets
