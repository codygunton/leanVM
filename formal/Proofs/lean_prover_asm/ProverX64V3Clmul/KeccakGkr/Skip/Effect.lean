module

public import ProverX64V3Clmul.KeccakGkr.Skip.EffectOut
public import ProverX64V3Clmul.KeccakGkr.Skip.EffectWrite
public import ProverX64V3Clmul.KeccakGkr.Skip.Loop

/-!
# Closure1's effect (x86-64)

From Closure1's run on a claim (`Closure1Run`, what `closure1_run` proves), its contract
(`Closure1To`): the memory at the return is the effect `skipEff` up to `SkipSame`, the
runtime steps (`RtStep`), and the job's heap is in place (`JobHeap`).

The witness of `ClaimPost` is the return's memory itself. It is `SkipSame` to the effect: on the
job's bytes the run writes only the slot's words, where it puts what `writeSlot` puts but for the
pointers (`SkipP`); the effect places an empty slot's blocks at `goodPlace`'s placement, which
exists because the run's own placement is one (`GoodPlace`); and every slot reads the same state
in both, the worker's the claim's model (`claimVal`).

- `claim_effect`: one claim, from `JobSpec`'s precondition and `ClaimOut`.
- `closure1_effect`: `Closure1Run` gives `Closure1To`, with the same stops.
- `closure1_contract_of_run`: `Closure1Statement` from the run's statement (`Closure1RunStatement`,
  what `closure1_run` proves) and `SkipBlock::run`'s contract (`StageSpec`).
-/

namespace ProverX64V3Clmul.KeccakGkr.Skip

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Model.KeccakGkr ProverAsm.Model.KeccakGkr.Clmul

public section

/-! ## Helpers -/

theorem not_inRange_of_apart' {a b p : BitVec 64} {n n' : Nat} (ha : NoWrap a n) (hb : NoWrap b n')
    (h : Apart a n b n') (hp : InRange a n p) : ¬ InRange b n' p := by
  rw [inRange_iff' ha] at hp
  rw [inRange_iff' hb]
  unfold Apart at h
  omega

theorem mapped_of_inRange {d : DataMem} {a p : BitVec 64} {n : Nat} (h : Mapped d a n)
    (hp : InRange a n p) : (d.get? p).isSome := by
  obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hp
  exact h j hj

theorem apart_symm {a b : BitVec 64} {n n' : Nat} (h : Apart a n b n') : Apart b n' a n := by
  unfold Apart at *
  omega

/-- Two ranges with no byte in common, both not wrapping around, are apart. -/
theorem apart_of_disjoint {a b : BitVec 64} {n n' : Nat} (ha : NoWrap a n) (hb : NoWrap b n')
    (hn : 0 < n) (hn' : 0 < n') (h : ∀ p, InRange a n p → ¬ InRange b n' p) : Apart a n b n' := by
  unfold Apart
  unfold NoWrap at ha hb
  by_contra hc
  by_cases hab : a.toNat ≤ b.toNat
  · have h1 := h b (by rw [inRange_iff' ha]; omega)
    rw [inRange_iff' hb] at h1
    omega
  · have h1 := h a (by rw [inRange_iff' ha]; omega)
    rw [inRange_iff' hb] at h1
    omega

theorem mem_skipHeap {E : SkipEnv} {M : SkipModel} {d : DataMem} {b : BitVec 64 × Nat} :
    b ∈ skipHeap E M d ↔ ∃ i < M.T, SlotFull d E i ∧ b ∈ (slotPlace d E i).blocks := by
  unfold skipHeap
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

theorem gotApart_of_mem [Kraken.Labels] {a p : BitVec 64} {n : Nat} (h : GotApart a n)
    (hp : InRange a n p) : GotApart p 1 := fun l hl i hi h1 ↦ by
  have he : gotAddr l + BitVec.ofNat 64 i = p := by
    unfold InRange at h1
    bv_omega
  exact h l hl i hi (he ▸ hp)

/-- A block's sizes are at most the box's. -/
theorem blocks_le {pl : Place} : ∀ b ∈ pl.blocks, b.2 ≤ 30112 := by
  simp only [Place.blocks, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    boxBytes, wBytes, totBytes]
  decide

/-- A block's sizes are positive. -/
theorem blocks_pos {pl : Place} : ∀ b ∈ pl.blocks, 0 < b.2 := by
  simp only [Place.blocks, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    boxBytes, wBytes, totBytes]
  decide

/-- **A thread's scratch in a memory that agrees on its cell** and keeps its cell and its lines mapped. -/
theorem ScratchAt.congr {d d' : DataMem} {cell : BitVec 64} {line : BitVec 64 × Nat}
    (h : ScratchAt d cell line)
    (hk : ∀ i < lineBytes * line.2, (d'.get? (line.1 + BitVec.ofNat 64 i)).isSome)
    (he : ∀ p, InRange cell scratchCellBytes p → d'.get? p = d.get? p) : ScratchAt d' cell line := by
  obtain ⟨h0, h8, h16, ⟨len, hl, hle⟩, ⟨s, hs, hs01⟩, hal, hN, hM, hcM, hcN⟩ := h
  have hw : ∀ (o : Nat) {n v}, o + n ≤ 40 → WordAt d (cell + BitVec.ofNat 64 o) n v →
      WordAt d' (cell + BitVec.ofNat 64 o) n v := fun o _ _ hon hw ↦
    hw.of_agree fun x hx ↦ he _ (inRange_off (by unfold scratchCellBytes; omega) (by decide))
  refine ⟨?_, hw 8 (by decide) h8, hw 16 (by decide) h16, ⟨len, hw 24 (by decide) hl, hle⟩,
    ⟨s, hw 32 (by decide) hs, hs01⟩, hal, hN, hk, fun i hi ↦ ?_, hcN⟩
  swap
  · rw [he _ (inRange_add (by decide) hi)]
    exact hcM i hi
  have := hw 0 (n := 8) (v := 0) (by decide) (by simpa using h0)
  simpa using this

/-- `skipTask` keeps the weights. -/
theorem foldl_skipTask_weights (Wt : Layer.LayerWitness) (step : ℕ)
    (blocks : ℕ → ℕ → ℕ → BitVec 64) (gs : ℕ → ℕ → BitVec 64) :
    ∀ (l : List ℕ) (mst : SkipBlock × (ℕ → ℕ → BitVec 64)),
      (l.foldl (skipTask Wt step blocks gs) mst).1.weights = mst.1.weights
  | [], _ => rfl
  | t :: l, mst => by
    rw [List.foldl_cons, foldl_skipTask_weights Wt step blocks gs l,
      (skipTask_eq Wt step blocks gs mst t).1, run_weights]


/-- An entry of `Array.ofFn`. -/
theorem getD_ofFn {α : Type} {n : Nat} {f : Fin n → α} {j : Nat} (hj : j < n) (z : α) :
    (Array.ofFn f).getD j z = f ⟨j, hj⟩ := by
  simp [Array.getD_eq_getD_getElem?, hj]

/-- An entry of a prefix, mapped. -/
theorem getD_map_extract {α β : Type} {ws : Array α} {g : α → β} {n j : Nat} (hj : j < n)
    (hws : n ≤ ws.size) (z : β) (z' : α) :
    ((ws.extract 0 n).map g).getD j z = g (ws.getD j z') := by
  simp [Array.getD_eq_getD_getElem?, hj, show j < ws.size by omega]

/-- An entry of `SkipBlock.new`'s weights. -/
theorem getD_new_weights {ws : Array (ℕ → BitVec 64)} {k j : Nat} (hj : j < 1600)
    (hws : 1600 ≤ ws.size) :
    ((SkipBlock.new ws).weights k).getD j 0 = (ws.getD j fun _ ↦ 0) k :=
  getD_map_extract hj hws _ _

/-- A runtime state that owns no new mapped byte keeps a mapped byte off it. -/
theorem OffRt.of_own [Kraken.Labels] {σ σ' : RtState} {T : Nat} {tbs : Nat → BitVec 64} {off : Nat}
    {lines : Nat → BitVec 64 × Nat} {d : DataMem} {p : BitVec 64} (h : OffRt σ T tbs off lines p)
    (hm : (d.get? p).isSome) (ho : ∀ q, σ'.own q → σ.own q ∨ (d.get? q).isNone) :
    OffRt σ' T tbs off lines p :=
  ⟨fun hq ↦ (ho p hq).elim h.1 (not_isNone_of_isSome hm), h.2.1, h.2.2⟩

/-! ## The slots' lines -/

theorem slotAddr_toNat {E : SkipEnv} {T i : Nat} (hN : NoWrap E.slots (128 * T)) (hi : i < T) :
    (slotAddr E i).toNat = E.slots.toNat + 128 * i := by
  unfold NoWrap at hN
  exact toNat_add_nat (by omega)

theorem slotAddr_noWrap {E : SkipEnv} {T i : Nat} (hN : NoWrap E.slots (128 * T)) (hi : i < T) :
    NoWrap (slotAddr E i) 32 := by
  unfold NoWrap at *
  rw [slotAddr_toNat hN hi]
  omega

/-- A slot's line is in the slots' bytes. -/
theorem slots_of_slot {E : SkipEnv} {T i : Nat} (hN : NoWrap E.slots (128 * T)) (hi : i < T)
    {p : BitVec 64} (h : InRange (slotAddr E i) 32 p) : InRange E.slots (128 * T) p := by
  rw [inRange_iff' (slotAddr_noWrap hN hi), slotAddr_toNat hN hi] at h
  rw [inRange_iff' hN]
  omega

/-- Two slots' lines are apart. -/
theorem slot_apart {E : SkipEnv} {T i i' : Nat} (hN : NoWrap E.slots (128 * T)) (hi : i < T)
    (hi' : i' < T) (hne : i ≠ i') {p : BitVec 64} (h : InRange (slotAddr E i) 32 p) :
    ¬ InRange (slotAddr E i') 32 p := by
  rw [inRange_iff' (slotAddr_noWrap hN hi), slotAddr_toNat hN hi] at h
  rw [inRange_iff' (slotAddr_noWrap hN hi'), slotAddr_toNat hN hi']
  omega

/-- A byte of a slot's line off its pointer words (`SkipP`) is in its capacity or its length. -/
theorem slot_off_ptr {E : SkipEnv} {M : SkipModel} {i : Nat} (hN : NoWrap E.slots (128 * M.T))
    (hi : i < M.T) {p : BitVec 64} (h : InRange (slotAddr E i) 32 p) (hP : ¬ SkipP E M p) :
    ∃ t ∈ [1, 3], ∃ x < 8, p = slotAddr E i + BitVec.ofNat 64 (8 * t) + BitVec.ofNat 64 x := by
  have hsN := slotAddr_noWrap hN hi
  obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange h
  have h0 : ¬ InRange (slotAddr E i) 8 (slotAddr E i + BitVec.ofNat 64 j) := fun h' ↦
    hP ⟨i, hi, .inl h'⟩
  have h2 : ¬ InRange (slotAddr E i + 16#64) 8 (slotAddr E i + BitVec.ofNat 64 j) := fun h' ↦
    hP ⟨i, hi, .inr h'⟩
  unfold NoWrap at hsN
  have hj' : (slotAddr E i + BitVec.ofNat 64 j).toNat = (slotAddr E i).toNat + j :=
    toNat_add_nat (by omega)
  have h16 : (slotAddr E i + 16#64).toNat = (slotAddr E i).toNat + 16 := toNat_add_nat (by omega)
  rw [inRange_iff' (by unfold NoWrap; omega), hj'] at h0
  rw [inRange_iff' (by unfold NoWrap; omega), hj', h16] at h2
  have hadd : ∀ o x, j = o + x → slotAddr E i + BitVec.ofNat 64 j =
      slotAddr E i + BitVec.ofNat 64 o + BitVec.ofNat 64 x := fun o x h ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, h]
  by_cases hj8 : j < 16
  · exact ⟨1, by simp, j - 8, by omega, hadd _ _ (by omega)⟩
  · exact ⟨3, by simp, j - 24, by omega, hadd _ _ (by omega)⟩

/-- Two memories holding one word agree on its bytes. -/
theorem bytes_of_word {d d' : DataMem} {a : BitVec 64} {v : Nat} (h : WordAt d a 8 v)
    (h' : WordAt d' a 8 v) {x : Nat} (hx : x < 8) :
    d'.get? (a + BitVec.ofNat 64 x) = d.get? (a + BitVec.ofNat 64 x) := by
  rw [h.byte hx, h'.byte hx]

/-- The bytes of a block a predicate keeps off its bytes `j < n`. -/
theorem not_of_block {J : BitVec 64 → Prop} {a p : BitVec 64} {n : Nat}
    (h : ∀ j < n, ¬ J (a + BitVec.ofNat 64 j)) (hp : InRange a n p) : ¬ J p := by
  obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hp
  exact h j hj

/-! ## The claim's context -/

/-- A mapped byte, not the runtime's, off the stack, is in none of an empty slot's new blocks. -/
theorem not_new {σ σ' : RtState} {S : Nat} {E : SkipEnv} {M : SkipModel} {c : Claim}
    {pl : Place} {m m' : MachineData} {p : BitVec 64} (hm : (m.dmem.get? p).isSome) (ho : ¬ σ.own p)
    (hs : ¬ scratchRet m S p) (hn : NewOut σ σ' S E M c.worker pl m m') {b : BitVec 64 × Nat}
    (hb : b ∈ pl.blocks) : ¬ InRange b.1 b.2 p := fun hp ↦ by
  obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hp
  rcases hn.fresh b hb j hj with h1 | h1
  exacts [ho h1, not_isNone_of_isSome hm h1]

theorem inBox {pl : Place} {p : BitVec 64} (hp : InRange pl.box hdrOff p) : InRange pl.box boxBytes p := by
  unfold InRange at *
  unfold hdrOff at hp
  unfold boxBytes
  omega



/-- **A claim's start and return**: at the start `m` the job's invariant, its bytes off the stack,
the job's heap (`HeapPre`), the runtime's state `σ`, the job's bytes and the stack off the runtime;
the claim's worker one of the slots; the return `m'` as `ClaimOut` has it. -/
structure EffCtx [Kraken.Labels] (rt : Runtime) (S : Nat) (tbs : Nat → BitVec 64) (off : Nat)
    (E : SkipEnv) (M : SkipModel) (WitInv : DataMem → Prop) (WitFp Keep : BitVec 64 → Prop)
    (σ σ' : RtState) (lines : Nat → BitVec 64 × Nat) (pl : Place) (c : Claim)
    (m m' : MachineData) : Prop where
  inv : SkipInv E M WitInv WitFp Keep m.dmem
  sJ : ∀ p, scratchRet m S p → ¬ SkipJ E M WitFp Keep p
  heap : HeapPre S σ M.T tbs off lines (skipHeap E M) m
  rtAt : RtAt rt σ m.dmem
  offRt : ∀ p, SkipJ E M WitFp Keep p ∨ scratchRet m S p → OffRt σ M.T tbs off lines p
  tls : TlsScratch σ M.T tbs off lines m.dmem
  wT : c.worker < M.T
  out : ClaimOut rt S E M σ σ' pl c m m'

namespace EffCtx

variable [Kraken.Labels] {rt : Runtime} {S : Nat} {tbs : Nat → BitVec 64} {off : Nat}
  {E : SkipEnv} {M : SkipModel} {WitInv : DataMem → Prop} {WitFp Keep : BitVec 64 → Prop}
  {σ σ' : RtState} {lines : Nat → BitVec 64 × Nat} {pl : Place} {c : Claim} {m m' : MachineData}
  (h : EffCtx rt S tbs off E M WitInv WitFp Keep σ σ' lines pl c m m')
include h

theorem slotsN : NoWrap E.slots (128 * M.T) := h.inv.noWrap.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- A job's byte is mapped. -/
theorem J_mapped {p : BitVec 64} (hp : SkipJ E M WitFp Keep p) : (m.dmem.get? p).isSome :=
  hp.elim (h.inv.mapped p) (mapped_of_inRange h.inv.slotsMapped)

theorem slot_J {i : Nat} (hi : i < M.T) {p : BitVec 64} (hp : InRange (slotAddr E i) 32 p) :
    SkipJ E M WitFp Keep p := .inr (slots_of_slot h.slotsN hi hp)

/-- A byte of the job's heap at the start: mapped, not the runtime's, off the stack, its block
live. -/
theorem heap_byte {b : BitVec 64 × Nat} (hb : b ∈ skipHeap E M m.dmem) {p : BitVec 64}
    (hp : InRange b.1 b.2 p) : (m.dmem.get? p).isSome ∧ ¬ σ.own p ∧ ¬ scratchRet m S p ∧
      b ∈ σ.live := by
  have hl := (h.heap.1 b hb).1
  exact ⟨mapped_of_inRange (h.rtAt.2.1.2.2 b hl).1 hp, ((h.heap.1 b hb).2 p hp).1,
    h.heap.2 b hb p hp, hl⟩

/-- **What the run keeps**: a mapped byte, not the runtime's, off the stack, in neither the full
slot's sums and totals nor the empty slot's line. -/
theorem get_eq {p : BitVec 64} (hm : (m.dmem.get? p).isSome) (ho : ¬ σ.own p)
    (hs : ¬ scratchRet m S p)
    (hfull : SlotFull m.dmem E c.worker → ¬ InRange pl.box hdrOff p ∧ ¬ InRange pl.buf totBytes p)
    (hempty : ¬ SlotFull m.dmem E c.worker → ¬ InRange (slotAddr E c.worker) 32 p) :
    m'.dmem.get? p = m.dmem.get? p := by
  refine h.out.frame.get_eq ho ?_ id hm
  rintro (h1 | h1 | h1 | ⟨hnf, h1 | ⟨b, hb, h1⟩⟩)
  · exact hs (scratchRet_of_scratch h1)
  · by_cases hf : SlotFull m.dmem E c.worker
    · exact (hfull hf).1 h1
    · obtain hfp | ⟨-, hn⟩ := h.out.slot
      · exact hf hfp.1
      · exact not_new hm ho hs hn (b := (pl.box, boxBytes)) (by simp [Place.blocks]) (inBox h1)
  · by_cases hf : SlotFull m.dmem E c.worker
    · exact (hfull hf).2 h1
    · obtain hfp | ⟨-, hn⟩ := h.out.slot
      · exact hf hfp.1
      · exact not_new hm ho hs hn (b := (pl.buf, totBytes)) (by simp [Place.blocks]) h1
  · exact hempty hnf h1
  · obtain hfp | ⟨-, hn⟩ := h.out.slot
    · exact hnf hfp.1
    · exact not_new hm ho hs hn hb h1

/-- A job's byte off the worker's line is kept. -/
theorem get_eq_J {p : BitVec 64} (hp : SkipJ E M WitFp Keep p)
    (hl : ¬ InRange (slotAddr E c.worker) 32 p) : m'.dmem.get? p = m.dmem.get? p := by
  refine h.get_eq (h.J_mapped hp) (h.offRt p (.inl hp)).1 (fun hs ↦ h.sJ p hs hp) (fun hf ↦ ?_)
    (fun _ ↦ hl)
  obtain hfp | ⟨hnf, -⟩ := h.out.slot
  · have hwf := (h.inv.slotsWf _ h.wT hf).2.2.2.2.1
    rw [← hfp.2] at hwf
    exact ⟨fun hb ↦ not_of_block (hwf (pl.box, boxBytes) (by simp [Place.blocks])).2.2.2 (inBox hb) hp,
      fun hb ↦ not_of_block (hwf (pl.buf, totBytes) (by simp [Place.blocks])).2.2.2 hb hp⟩
  · exact absurd hf hnf

/-- A full worker slot's blocks are the job's heap. -/
theorem full_heap' (hf : SlotFull m.dmem E c.worker) {b : BitVec 64 × Nat}
    (hb : b ∈ (slotPlace m.dmem E c.worker).blocks) : b ∈ skipHeap E M m.dmem :=
  mem_skipHeap.mpr ⟨c.worker, h.wT, hf, hb⟩

/-- A full slot's place is its `SlotWf` blocks: in the job's heap. -/
theorem full_wf {i : Nat} (hi : i < M.T) (hf : SlotFull m.dmem E i) :
    SlotWf m.dmem E (SkipJ E M WitFp Keep) i := h.inv.slotsWf i hi hf

/-- A run keeps a full slot's place at the worker. -/
theorem full_place (hf : SlotFull m.dmem E c.worker) : pl = slotPlace m.dmem E c.worker := by
  obtain hfp | ⟨hnf, -⟩ := h.out.slot
  · exact hfp.2
  · exact absurd hf hnf

/-- **The run's placement is a good one** on an empty slot. -/
theorem good_of_new (hn : NewOut σ σ' S E M c.worker pl m m') :
    GoodPlace m.dmem E M (SkipJ E M WitFp Keep) c.worker pl := by
  refine ⟨hn.apart, fun b hb ↦ ⟨hn.ne b hb, hn.noWrap b hb, fun j hj hJ ↦ ?_⟩, hn.boxAl,
    fun i' hi' hne hf' b hb b' hb' ↦ ?_⟩
  · exact not_new (h.J_mapped hJ) (h.offRt _ (.inl hJ)).1 (fun hs ↦ h.sJ _ hs hJ) hn hb
      (inRange_add (by have := blocks_le b hb; omega) hj)
  · have hb'N := ((h.full_wf hi' hf').2.2.2.2.1 b' hb').2.2.1
    refine apart_of_disjoint (hn.noWrap b hb) hb'N (blocks_pos b hb) (blocks_pos b' hb')
      fun p hp hp' ↦ ?_
    obtain ⟨hm, ho, hs, -⟩ := h.heap_byte (mem_skipHeap.mpr ⟨i', hi', hf', hb'⟩) hp'
    exact not_new hm ho hs hn hb hp

/-- **The effect's placement is a good one.** -/
theorem good : GoodPlace m.dmem E M (SkipJ E M WitFp Keep) c.worker
    (goodPlace m.dmem E M (SkipJ E M WitFp Keep) c.worker) := by
  by_cases hf : SlotFull m.dmem E c.worker
  · unfold goodPlace
    rw [ite_eq_left hf]
    obtain ⟨-, -, -, hap, hb, hal⟩ := h.full_wf h.wT hf
    exact ⟨hap, fun b hb' ↦ ⟨(hb b hb').1, (hb b hb').2.2.1, (hb b hb').2.2.2⟩, hal,
      fun i' hi' hne hf' b hb1 b' hb2 ↦
        h.inv.slotsApartEach _ h.wT _ hi' (Ne.symm hne) hf hf' b hb1 b' hb2⟩
  · obtain hfp | ⟨-, hn⟩ := h.out.slot
    · exact absurd hfp.1 hf
    unfold goodPlace
    rw [ite_eq_right hf]
    exact Classical.epsilon_spec ⟨pl, h.good_of_new hn⟩

omit h in
/-- A good placement's blocks are off the job's bytes. -/
theorem good_not_J {pl' : Place} (hg : GoodPlace m.dmem E M (SkipJ E M WitFp Keep) c.worker pl')
    {b : BitVec 64 × Nat} (hb : b ∈ pl'.blocks) {p : BitVec 64} (hp : InRange b.1 b.2 p) :
    ¬ SkipJ E M WitFp Keep p :=
  not_of_block (hg.2.1 b hb).2.2 hp

/-- A good placement fits the worker's writes. -/
theorem placeOk {pl' : Place} (hg : GoodPlace m.dmem E M (SkipJ E M WitFp Keep) c.worker pl') :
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
    · exact ⟨mapped_of_inRange (h.tls i hi).1.2.2.2.2.2.2.2.2.1 hc, ((h.tls i hi).2.2.2.1 p hc).1⟩
    · by_cases hz : (lines i).2 = 0
      · unfold lineBlock InRange at hl
        rw [hz] at hl
        exact absurd hl (by omega)
      · have hlive := (h.tls i hi).2.1 (by omega)
        obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hl
        exact ⟨(h.rtAt.2.1.2.2 _ hlive).1 j hj, h.rtAt.2.1.1 _ hlive j hj⟩
  rcases hp with hp | hp | hp
  exacts [key.2 hp, not_isNone_of_isSome key.1 hp, hs hp]

/-- The run keeps a byte of the start's memory on a full worker slot, off the sums and totals. -/
theorem get_eq_full (hf : SlotFull m.dmem E c.worker) {p : BitVec 64} (hm : (m.dmem.get? p).isSome)
    (ho : ¬ σ.own p) (hs : ¬ scratchRet m S p)
    (hb : ¬ InRange pl.box hdrOff p ∧ ¬ InRange pl.buf totBytes p) :
    m'.dmem.get? p = m.dmem.get? p :=
  h.get_eq hm ho hs (fun _ ↦ hb) (fun hnf ↦ absurd hf hnf)

omit [Kraken.Labels] h in
/-- A byte of a header word: in the box, past its sums. -/
theorem hdr_byte {b : BitVec 64} (hb : NoWrap b boxBytes) {k x : Nat} (hk : k < 3) (hx : x < 8) :
    InRange b boxBytes (hdrAddr b k 1 + BitVec.ofNat 64 x) ∧
      ¬ InRange b hdrOff (hdrAddr b k 1 + BitVec.ofNat 64 x) := by
  unfold NoWrap boxBytes at hb
  have he : (hdrAddr b k 1 + BitVec.ofNat 64 x).toNat = b.toNat + (30016 + 24 * k + 8 + x) := by
    rw [toNat_add_nat (by rw [hdrAddr_toNat hb hk (by decide)]; omega), hdrAddr_toNat hb hk (by decide)]
    omega
  rw [inRange_iff' (by unfold NoWrap boxBytes; omega), inRange_iff' (by unfold NoWrap hdrOff; omega), he]
  unfold boxBytes hdrOff
  omega

/-- **The worker's slot at the return**: full, at the run's placement. -/
theorem worker_place : SlotFull m'.dmem E c.worker ∧ (slotPlace m'.dmem E c.worker).box = pl.box ∧
    (slotPlace m'.dmem E c.worker).buf = pl.buf ∧
    ∀ k < 3, (slotPlace m'.dmem E c.worker).wb k = pl.wb k := by
  have hsN := slotAddr_noWrap h.slotsN h.wT
  have hw : ∀ (d : DataMem) (o : Nat), o + 8 ≤ 32 → (∀ x < 8, d.get? (slotAddr E c.worker +
      BitVec.ofNat 64 o + BitVec.ofNat 64 x) = m.dmem.get? (slotAddr E c.worker + BitVec.ofNat 64 o +
      BitVec.ofNat 64 x)) → wordAt d (slotAddr E c.worker + BitVec.ofNat 64 o) =
      wordAt m.dmem (slotAddr E c.worker + BitVec.ofNat 64 o) := fun d o _ he ↦
    wordAt_eq_of_agree he
  by_cases hf : SlotFull m.dmem E c.worker
  · have hpl := h.full_place hf
    obtain ⟨-, -, -, hap, hblk, -⟩ := h.full_wf h.wT hf
    rw [← hpl] at hap hblk
    -- The slot's line is kept.
    have hsl : ∀ o, o + 8 ≤ 32 → wordAt m'.dmem (slotAddr E c.worker + BitVec.ofNat 64 o) =
        wordAt m.dmem (slotAddr E c.worker + BitVec.ofNat 64 o) := fun o ho ↦ hw _ o ho fun x hx ↦ by
      have hp := inRange_off (a := slotAddr E c.worker) (o := o) (x := x) (n := 32) (by omega) (by decide)
      have hJ := h.slot_J h.wT hp
      exact h.get_eq_full hf (h.J_mapped hJ) (h.offRt _ (.inl hJ)).1 (fun hs ↦ h.sJ _ hs hJ)
        ⟨fun hb ↦ not_of_block (hblk (pl.box, boxBytes) (by simp [Place.blocks])).2.2.2 (inBox hb) hJ,
          fun hb ↦ not_of_block (hblk (pl.buf, totBytes) (by simp [Place.blocks])).2.2.2 hb hJ⟩
    have hbox : wordAt m'.dmem (slotAddr E c.worker) = pl.box := by
      have := hsl 0 (by decide)
      simp only [BitVec.add_zero] at this
      rw [this, hpl]; rfl
    have hfull : SlotFull m'.dmem E c.worker := by
      unfold SlotFull
      rw [show slotAddr E c.worker + 8#64 = slotAddr E c.worker + BitVec.ofNat 64 8 from rfl,
        hsl 8 (by decide)]
      exact hf
    -- The headers are kept.
    have hboxN : NoWrap pl.box boxBytes := (hblk (pl.box, boxBytes) (by simp [Place.blocks])).2.2.1
    have hbufN : NoWrap pl.buf totBytes := (hblk (pl.buf, totBytes) (by simp [Place.blocks])).2.2.1
    have hbb : Apart pl.box boxBytes pl.buf totBytes := by
      simp only [Place.blocks, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq] at hap
      exact hap.1.2.2.2
    have hwb : ∀ k < 3, wordAt m'.dmem (hdrAddr pl.box k 1) = pl.wb k := fun k hk ↦ by
      rw [wordAt_eq_of_agree fun x hx ↦ ?_]
      · rw [hpl]; rfl
      obtain ⟨hin, hout⟩ := hdr_byte hboxN hk hx
      obtain ⟨hm, ho, hs, -⟩ := h.heap_byte (h.full_heap' hf (b := (pl.box, boxBytes))
        (by rw [← hpl]; simp [Place.blocks])) hin
      exact h.get_eq_full hf hm ho hs ⟨hout, not_inRange_of_apart' hboxN hbufN hbb hin⟩
    have hbuf : wordAt m'.dmem (slotAddr E c.worker + 16#64) = pl.buf := by
      rw [show slotAddr E c.worker + 16#64 = slotAddr E c.worker + BitVec.ofNat 64 16 from rfl,
        hsl 16 (by decide), hpl]; rfl
    exact ⟨hfull, hbox, hbuf, fun k hk ↦ by
      show wordAt m'.dmem (hdrAddr (wordAt m'.dmem (slotAddr E c.worker)) k 1) = _
      rw [hbox]; exact hwb k hk⟩
  · obtain hfp | ⟨-, hn⟩ := h.out.slot
    · exact absurd hfp.1 hf
    have hs : ∀ t < 4, wordAt m'.dmem (slotAddr E c.worker + BitVec.ofNat 64 (8 * t)) =
        [pl.box, 65#64, pl.buf, 65#64].getD t 0 := fun t ht ↦ wordAt_eq (hn.slotW t ht)
    have hbox : wordAt m'.dmem (slotAddr E c.worker) = pl.box := by
      have := hs 0 (by decide)
      simp only [Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero] at this
      exact this
    refine ⟨?_, hbox, hs 2 (by decide), fun k hk ↦ ?_⟩
    · unfold SlotFull
      rw [show slotAddr E c.worker + 8#64 = slotAddr E c.worker + BitVec.ofNat 64 (8 * 1) from rfl,
        hs 1 (by decide)]
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      decide
    · show wordAt m'.dmem (hdrAddr (wordAt m'.dmem (slotAddr E c.worker)) k 1) = _
      rw [hbox]
      have hh := hn.hdr (3 * k + 1) (by omega)
      have ha : hdrAddr pl.box k 1 = pl.box + 30016#64 + BitVec.ofNat 64 (8 * (3 * k + 1)) := by
        unfold hdrAddr
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        congr 2
        unfold hdrOff
        omega
      rw [ha, wordAt_eq hh]
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;> rfl

/-- **The worker's state at the return**: the claim's model. -/
theorem worker_state :
    slotAbs m'.dmem E c.worker = some (claimVal M (slotAbs m.dmem E c.worker) c) := by
  obtain ⟨hf1, hbox1, hbuf1, hwb1⟩ := h.worker_place
  have hbuf1' : wordAt m'.dmem (slotAddr E c.worker + 16#64) = pl.buf := hbuf1
  unfold slotAbs
  rw [ite_eq_left hf1, claimVal_eq]
  simp only [SlotVal.ofModel, Option.some.injEq, SlotVal.mk.injEq]
  constructor
  · funext k j
    by_cases hkj : k < 3 ∧ j < 1600
    · rw [ite_eq_left hkj, ite_eq_left hkj, hwb1 k hkj.1, claimModel.eq_def, foldl_skipTask_weights]
      by_cases hf : SlotFull m.dmem E c.worker
      · have hpl := h.full_place hf
        obtain ⟨-, -, -, hap, hblk, -⟩ := h.full_wf h.wT hf
        rw [← hpl] at hap hblk
        rw [ite_eq_left hf]
        simp only [SlotVal.model]
        rw [getD_ofFn hkj.2]
        simp only [ite_eq_left hkj, ← hpl]
        have hwbm : (pl.wb k, wBytes) ∈ pl.blocks := by
          rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;> simp [Place.blocks]
        have hwN : NoWrap (pl.wb k) wBytes := (hblk _ hwbm).2.2.1
        simp only [Place.blocks, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq] at hap
        have hapB : Apart (pl.wb k) wBytes pl.box boxBytes := by
          rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
          exacts [apart_symm hap.1.1, apart_symm hap.1.2.1, apart_symm hap.1.2.2.1]
        have hapT : Apart (pl.wb k) wBytes pl.buf totBytes := by
          rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
          exacts [hap.2.1.2.2, hap.2.2.1.2, hap.2.2.2.1]
        refine wordAt_eq_of_agree fun x hx ↦ ?_
        have hin : InRange (pl.wb k) wBytes (pl.wb k + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 x) :=
          inRange_off (by unfold wBytes; omega) (by decide)
        obtain ⟨hm, ho, hs, -⟩ := h.heap_byte (h.full_heap' hf (by rw [← hpl]; exact hwbm)) hin
        have hB : (pl.box, boxBytes) ∈ pl.blocks := by simp [Place.blocks]
        have hT : (pl.buf, totBytes) ∈ pl.blocks := by simp [Place.blocks]
        exact h.get_eq_full hf hm ho hs ⟨fun hb ↦ not_inRange_of_apart' hwN (hblk _ hB).2.2.1
          hapB hin (inBox hb), not_inRange_of_apart' hwN (hblk _ hT).2.2.1 hapT hin⟩
      · obtain hfp | ⟨-, hn⟩ := h.out.slot
        · exact absurd hfp.1 hf
        rw [ite_eq_right hf]
        simp only
        rw [getD_new_weights hkj.2 hn.ws]
        unfold wordAt
        rw [(hn.weights k hkj.1 j hkj.2).2,
          show E.weights + BitVec.ofNat 64 (8 * k + 24 * j) =
            E.weights + BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 (8 * k) by
            rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm],
          (h.inv.weights j (by have := hn.ws; omega) k hkj.1).2, BitVec.ofNat_toNat,
          BitVec.setWidth_eq]
    · rw [ite_eq_right hkj, ite_eq_right hkj]
  · funext r t
    by_cases hrt : r < 65 ∧ t < 7
    · rw [ite_eq_left hrt, ite_eq_left hrt]
      show wordAt m'.dmem ((slotPlace m'.dmem E c.worker).buf + _) = _
      rw [hbuf1]
      exact wordAt_eq (h.out.tot r hrt.1 t hrt.2)
    · rw [ite_eq_right hrt, ite_eq_right hrt]

/-- **Another slot at the return**: as at the start. -/
theorem other_slot {i : Nat} (hi : i < M.T) (hne : i ≠ c.worker) :
    (SlotFull m'.dmem E i ↔ SlotFull m.dmem E i) ∧
      (SlotFull m.dmem E i → (slotPlace m'.dmem E i).blocks = (slotPlace m.dmem E i).blocks) ∧
      slotAbs m'.dmem E i = slotAbs m.dmem E i := by
  refine slot_congr (fun p hp ↦ h.get_eq_J (h.slot_J hi hp) (slot_apart h.slotsN hi h.wT hne hp))
    fun hf b hb p hp ↦ ?_
  obtain ⟨-, -, -, -, hblk, -⟩ := h.full_wf hi hf
  obtain ⟨hm, ho, hs, -⟩ := h.heap_byte (mem_skipHeap.mpr ⟨i, hi, hf, hb⟩) hp
  have hnJ := not_of_block (hblk b hb).2.2.2 hp
  refine h.get_eq hm ho hs (fun hfw ↦ ?_) (fun _ hl ↦ hnJ (h.slot_J h.wT hl))
  have hpl := h.full_place hfw
  obtain ⟨-, -, -, -, hblkw, -⟩ := h.full_wf h.wT hfw
  rw [← hpl] at hblkw
  have hap := h.inv.slotsApartEach i hi _ h.wT hne hf hfw b hb
  rw [← hpl] at hap
  have hB : (pl.box, boxBytes) ∈ pl.blocks := by simp [Place.blocks]
  have hT : (pl.buf, totBytes) ∈ pl.blocks := by simp [Place.blocks]
  exact ⟨fun hx ↦ not_inRange_of_apart' (hblk b hb).2.2.1 (hblkw _ hB).2.2.1 (hap _ hB) hp (inBox hx),
    not_inRange_of_apart' (hblk b hb).2.2.1 (hblkw _ hT).2.2.1 (hap _ hT) hp⟩

/-- **Another slot in the effect**: as at the start. -/
theorem effect_other {i : Nat} (hi : i < M.T) (hne : i ≠ c.worker) (v : SlotVal) :
    slotAbs (writeSlot m.dmem E c.worker (goodPlace m.dmem E M (SkipJ E M WitFp Keep) c.worker) v) E i =
      slotAbs m.dmem E i := by
  have hg := h.good
  have hok := h.placeOk hg
  refine (slot_congr (fun p hp ↦ writeSlot_get_of hok (slot_apart h.slotsN hi h.wT hne hp)
    fun b' hb' hp' ↦ good_not_J hg hb' hp' (h.slot_J hi hp)) fun hf b hb p hp ↦ ?_).2.2
  obtain ⟨-, -, -, -, hblk, -⟩ := h.full_wf hi hf
  have hnJ := not_of_block (hblk b hb).2.2.2 hp
  exact writeSlot_get_of hok (fun hl ↦ hnJ (h.slot_J h.wT hl)) fun b' hb' hp' ↦
    not_inRange_of_apart' (hblk b hb).2.2.1 (hg.2.1 b' hb').2.1
      (apart_symm (hg.2.2.2 i hi hne hf b' hb' b hb)) hp hp'

/-- **The effect's worker slot**: the claim's model. -/
theorem effect_worker :
    slotAbs (skipEff E M (SkipJ E M WitFp Keep) c m.dmem) E c.worker =
      some (claimVal M (slotAbs m.dmem E c.worker) c) :=
  slotAbs_writeSlot (h.placeOk h.good) (fun k j hkj ↦ by
      show (if k < 3 ∧ j < 1600 then _ else 0) = 0; rw [ite_eq_right hkj])
    (fun r t hrt ↦ by show (if r < 65 ∧ t < 7 then _ else 0) = 0; rw [ite_eq_right hrt])

/-- **The return is the effect up to the slots' blocks.** -/
theorem same : SkipSame E M (SkipJ E M WitFp Keep) m'.dmem
    (skipEff E M (SkipJ E M WitFp Keep) c m.dmem) := by
  have hok := h.placeOk h.good
  refine ⟨fun p hJ hP ↦ ?_, fun i hi ↦ ?_⟩
  · by_cases hl : InRange (slotAddr E c.worker) 32 p
    · obtain ⟨t, ht, x, hx, rfl⟩ := slot_off_ptr h.slotsN h.wT hl hP
      have ht' : t = 1 ∨ t = 3 := by simpa using ht
      have he := wordAt_writeSlot_slot (d := m.dmem)
        (v := claimVal M (slotAbs m.dmem E c.worker) c) hok (t := t) (by omega)
      have h65 : (slotWords (goodPlace m.dmem E M (SkipJ E M WitFp Keep) c.worker) t).toNat = 65 := by
        rcases ht' with rfl | rfl
        · rw [(slotWords_cap _).1]; rfl
        · rw [(slotWords_cap _).2]; rfl
      rw [h65] at he
      have h1 : WordAt m'.dmem (slotAddr E c.worker + BitVec.ofNat 64 (8 * t)) 8 65 := by
        by_cases hf : SlotFull m.dmem E c.worker
        · obtain ⟨h8, h24, -⟩ := h.full_wf h.wT hf
          have hb : ∀ y < 8, InRange (slotAddr E c.worker) 32
              (slotAddr E c.worker + BitVec.ofNat 64 (8 * t) + BitVec.ofNat 64 y) := fun y hy ↦
            inRange_off (by omega) (by decide)
          have hm : Mapped m.dmem (slotAddr E c.worker + BitVec.ofNat 64 (8 * t)) 8 := fun y hy ↦
            h.J_mapped (h.slot_J h.wT (hb y hy))
          have h0 : WordAt m.dmem (slotAddr E c.worker + BitVec.ofNat 64 (8 * t)) 8 65 := by
            have := wordAt_of_mapped hm
            rcases ht' with rfl | rfl
            · rw [show slotAddr E c.worker + BitVec.ofNat 64 (8 * 1) = slotAddr E c.worker + 8#64
                from rfl, h8] at this
              exact this
            · rw [show slotAddr E c.worker + BitVec.ofNat 64 (8 * 3) = slotAddr E c.worker + 24#64
                from rfl, h24] at this
              exact this
          have hpl := h.full_place hf
          obtain ⟨-, -, -, -, hblk, -⟩ := h.full_wf h.wT hf
          rw [← hpl] at hblk
          refine h0.of_agree fun y hy ↦ ?_
          have hJ := h.slot_J h.wT (hb y hy)
          exact h.get_eq_full hf (h.J_mapped hJ) (h.offRt _ (.inl hJ)).1 (fun hs ↦ h.sJ _ hs hJ)
            ⟨fun hx ↦ not_of_block (hblk (pl.box, boxBytes) (by simp [Place.blocks])).2.2.2 (inBox hx) hJ,
              fun hx ↦ not_of_block (hblk (pl.buf, totBytes) (by simp [Place.blocks])).2.2.2 hx hJ⟩
        · obtain hfp | ⟨-, hn⟩ := h.out.slot
          · exact absurd hfp.1 hf
          have := hn.slotW t (by omega)
          rcases ht' with rfl | rfl <;> exact this
      exact bytes_of_word he h1 hx
    · unfold skipEff
      rw [h.get_eq_J hJ hl, writeSlot_get_of hok hl fun b hb hp ↦ good_not_J h.good hb hp hJ]
  · by_cases hiw : i = c.worker
    · subst hiw
      rw [h.worker_state, h.effect_worker]
    · rw [(h.other_slot hi hiw).2.2]
      exact (h.effect_other hi hiw _).symm

/-- The runtime at the return owns only what it owned or what was unmapped. -/
theorem own' {p : BitVec 64} (hp : σ'.own p) : σ.own p ∨ (m.dmem.get? p).isNone :=
  (h.out.frame.2.2.2.2.1 p hp).elim .inl fun h1 ↦ h1.elim .inr False.elim

/-- A block of the job's heap at the start is in place at the return. -/
theorem heap_old {b : BitVec 64 × Nat} (hb : b ∈ skipHeap E M m.dmem) :
    b ∈ σ'.live ∧ ∀ p, InRange b.1 b.2 p → OffRt σ' M.T tbs off lines p :=
  ⟨h.out.live b (h.heap.1 b hb).1, fun p hp ↦
    OffRt.of_own ((h.heap.1 b hb).2 p hp) (h.heap_byte hb hp).1 fun _ hq ↦ h.own' hq⟩

/-- **The job's heap at the return.** -/
theorem jobHeap : JobHeap σ' M.T tbs off lines (skipHeap E M) m'.dmem := by
  intro b hb
  obtain ⟨i, hi, hf1, hb1⟩ := mem_skipHeap.mp hb
  by_cases hiw : i = c.worker
  · subst hiw
    obtain ⟨-, hbox1, hbuf1, hwb1⟩ := h.worker_place
    have hbl : (slotPlace m'.dmem E c.worker).blocks = pl.blocks := by
      simp only [Place.blocks, hbox1, hbuf1, hwb1 0 (by decide), hwb1 1 (by decide),
        hwb1 2 (by decide)]
    rw [hbl] at hb1
    by_cases hf : SlotFull m.dmem E c.worker
    · exact h.heap_old (h.full_heap' hf (by rw [← h.full_place hf]; exact hb1))
    · obtain hfp | ⟨-, hn⟩ := h.out.slot
      · exact absurd hfp.1 hf
      refine ⟨hn.live b hb1, fun p hp ↦ ?_⟩
      obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hp
      exact ⟨hn.notOwn b hb1 j hj,
        gotApart_of_mem (h.out.frame.2.2.2.2.2.1.2.1 b (hn.live b hb1)) hp,
        fun i hi ↦ h.fresh_not_scratch ((hn.fresh b hb1 j hj).imp_right .inl) hi⟩
  · obtain ⟨hfe, hbe, -⟩ := h.other_slot hi hiw
    have hf := hfe.mp hf1
    rw [hbe hf] at hb1
    exact h.heap_old (mem_skipHeap.mpr ⟨i, hi, hf, hb1⟩)

/-- **The runtime's step**: the scratches stay as they were; the new live blocks are the empty
slot's. -/
theorem rtStep : RtStep rt M.T tbs off σ lines σ' lines m m' := by
  obtain ⟨-, hinv, hla, -, -, hgs, hth, -⟩ := h.out.frame
  refine ⟨⟨hinv, hla, hgs⟩, fun i hi ↦ ?_, fun i hi p hp ↦ .inr (.inr ⟨i, hi, hp⟩),
    fun b hb _ ↦ h.out.live b hb, fun p hp ↦ (h.own' hp).elim .inl fun h1 ↦ .inr (.inl h1),
    fun b hb hnb p hp ↦ ?_, hth⟩
  swap
  · -- A new live block is one of the empty slot's, from the runtime's memory or the unmapped.
    obtain ⟨hnf, hbm⟩ := h.out.newLive b hb hnb
    obtain hfp | ⟨-, hn⟩ := h.out.slot
    · exact absurd hfp.1 hnf
    obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hp
    exact (hn.fresh b hbm j hj).elim .inl fun h1 ↦ .inr (.inl h1)
  obtain ⟨hsa, hlive, hdisj, hcell, htb, hwd, hoffL⟩ := h.tls i hi
  -- A mapped byte that is not the runtime's is in no new live block.
  have hnew : ∀ p, (m.dmem.get? p).isSome → ¬ σ.own p → (∀ b ∈ σ.live, ¬ InRange b.1 b.2 p) →
      ∀ b ∈ σ'.live, ¬ InRange b.1 b.2 p := fun p hm ho hl b hb hp ↦ by
    by_cases hbσ : b ∈ σ.live
    · exact hl b hbσ hp
    obtain ⟨hnf, hbm⟩ := h.out.newLive b hb hbσ
    obtain hfp | ⟨-, hn⟩ := h.out.slot
    · exact hnf hfp.1
    obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hp
    exact (hn.fresh b hbm j hj).elim ho (not_isNone_of_isSome hm)
  have hcM : ∀ p, InRange (scratchCell (tbs i) off) scratchCellBytes p → (m.dmem.get? p).isSome :=
    fun p hp ↦ mapped_of_inRange hsa.2.2.2.2.2.2.2.2.1 hp
  refine ⟨ScratchAt.congr hsa (fun j hj ↦ ?_) fun p hp ↦ ?_, fun hpos ↦ h.out.live _ (hlive hpos),
    hdisj, fun p hp ↦ ⟨fun ho ↦ (h.own' ho).elim (hcell p hp).1 (not_isNone_of_isSome (hcM p hp)),
      (hcell p hp).2⟩, by rw [hth.1]; exact htb, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · have hl := hlive (by rcases Nat.eq_zero_or_pos (lines i).2 with h0 | h0 <;> simp_all)
    exact h.out.frame.kept_at ((h.rtAt.2.1.2.2 _ hl).1 j hj) (h.rtAt.2.1.1 _ hl j hj) id
  rotate_left
  · obtain ⟨h1, h2, h3⟩ := hwd p hp
    exact ⟨h.out.frame.kept_at h1 h2 id, fun ho ↦ (h.own' ho).elim h2 (not_isNone_of_isSome h1), h3⟩
  · refine hnew p ?_ ?_ (hoffL p hp)
    · exact hp.elim (hcM p) fun h ↦ (hwd p h).1
    · exact hp.elim (fun h ↦ (hcell p h).1) fun h ↦ (hwd p h).2.1
  have hns : ∀ q, OffRt σ M.T tbs off lines q → q ≠ p := fun q hq he ↦
    hq.2.2 i hi (he ▸ .inl hp)
  refine h.get_eq (hcM p hp) (hcell p hp).1 (fun hs ↦ hns p (h.offRt p (.inr hs)) rfl)
    (fun hf ↦ ?_) (fun _ hl ↦ hns p (h.offRt p (.inl (h.slot_J h.wT hl))) rfl)
  have hpl := h.full_place hf
  have hB : (pl.box, boxBytes) ∈ skipHeap E M m.dmem := h.full_heap' hf (by rw [← hpl]; simp [Place.blocks])
  have hT : (pl.buf, totBytes) ∈ skipHeap E M m.dmem := h.full_heap' hf (by rw [← hpl]; simp [Place.blocks])
  exact ⟨fun hx ↦ hns p ((h.heap.1 _ hB).2 p (inBox hx)) rfl,
    fun hx ↦ hns p ((h.heap.1 _ hT).2 p hx) rfl⟩

end EffCtx

/-! ## The contract -/

/-- **A claim's contract** from Closure1's return on it: the effect up to `SkipSame` outside the
run's frame (the witness is the return's memory), the runtime's step with the scratches as they
were, the job's heap in place. -/
theorem claim_effect [Kraken.Labels] {rt : Runtime} {S : Nat} {tbs : Nat → BitVec 64} {off : Nat}
    {E : SkipEnv} {M : SkipModel} {vt : BitVec 64} {WitInv : DataMem → Prop}
    {WitFp Keep : BitVec 64 → Prop} {Ready : Claim → DataMem → Prop} {c : Claim}
    (hcl : ClaimOf M.T M.tasks c) {σ σ' : RtState} {lines : Nat → BitVec 64 × Nat} {pl : Place}
    {m m' : MachineData}
    (hpre : ClaimPre S (skipJob E M vt) E.cell (SkipInv E M WitInv WitFp Keep)
      (SkipJ E M WitFp Keep) Ready c m)
    (hheap : HeapPre S σ M.T tbs off lines (skipHeap E M) m) (hrt : RtAt rt σ m.dmem)
    (htls : TlsScratch σ M.T tbs off lines m.dmem)
    (hoff : ∀ p, SkipJ E M WitFp Keep p ∨ scratchRet m S p → OffRt σ M.T tbs off lines p)
    (ho : ClaimOut rt S E M σ σ' pl c m m') :
    ClaimPost S (skipEff E M (SkipJ E M WitFp Keep)) (SkipSame E M (SkipJ E M WitFp Keep)) σ σ'
        M.T lines lines c m m' ∧ RtStep rt M.T tbs off σ lines σ' lines m m' ∧
      JobHeap σ' M.T tbs off lines (skipHeap E M) m'.dmem := by
  obtain ⟨-, -, -, -, -, hsJ, -, hinv, -, -⟩ := hpre
  have h : EffCtx rt S tbs off E M WitInv WitFp Keep σ σ' lines pl c m m' :=
    ⟨hinv, hsJ, hheap, hrt, hoff, htls, hcl.2.2, ho⟩
  exact ⟨⟨⟨m'.dmem, h.same, fun _ _ ↦ rfl⟩,
    ⟨ho.saved, KeptOff.mono ho.frame.1 fun _ h ↦ h.elim .inl False.elim⟩, ho.df, ho.frame.hole⟩, h.rtStep, h.jobHeap⟩

/-- **Closure1's contract from its run**: on every claim the run's return (`Closure1Run`) is the
contract's (`claim_effect`), with the run's stops. -/
theorem closure1_effect [Host] {rt : Runtime} {S : Nat} {tbs : Nat → BitVec 64} {off : Nat}
    {E : SkipEnv} {M : SkipModel} {vt : BitVec 64} {WitInv : DataMem → Prop}
    {WitFp Keep : BitVec 64 → Prop} {Ready : Claim → DataMem → Prop}
    {Stp : MachineState → Prop} (hrun : Closure1Run Stp rt S tbs off E M vt WitInv WitFp Keep Ready) :
    Closure1To Stp rt S tbs off E M vt WitInv WitFp Keep Ready := by
  intro _ c hcl σ lines m hpre
  refine (hrun c hcl σ lines m hpre).mono fun st hst ↦ ?_
  rcases hst with ⟨hpc, hrsp, σ', pl, ho⟩ | hstop
  · obtain ⟨hcp, hheap, hrt, htls, hoff⟩ := hpre
    exact .inl ⟨hpc, hrsp, σ', lines, claim_effect hcl hcp hheap hrt htls hoff ho⟩
  · exact .inr hstop

/-- **What is to be proved of Closure1**: placed at `k`, with `S` bytes of stack for its frame and its callees' `S'`, the C library's contracts, the
loader's `__tls_get_addr` on the dispatcher's block `tbs 0` with `WORKER_ID` at
`E.cell = tbs 0 + WORKER_ID@DTPOFF`, called through its procedure linkage table entry (`PltJmp`),
and `Witness::layer`'s contract on the witness `E.wit`, which has the tasks' blocks (`Has`) and whose invariant reads only `WitFp`, Closure1
meets its contract, and it stops only where one of its allocations failed (`SkipStop`). It calls `malloc`, `calloc`,
`posix_memalign`, `memset` and `memcpy`; `free` only from its unwinding paths, which a panic's stop
never reaches. -/
@[expose] def Closure1Statement [Host] (k : Nat) (rt : Runtime) (S S' : Nat) (tbs : Nat → BitVec 64)
    (off : Nat) (E : SkipEnv) (M : SkipModel) (vt : BitVec 64) (WitInv : DataMem → Prop)
    (WitFp Keep : BitVec 64 → Prop) (Has : ℕ → ℕ → Prop) : Prop :=
  Placed SkipClmulSkipBlockClosure1.code k → closure1Frame + S' ≤ S →
    MallocSpec rt S' → CallocSpec rt S' → PosixMemalignSpec rt S' →
    MemsetSpec rt S' → MemcpySpec rt S' → TlsGetAddrSpec rt S' (tbs 0) →
    PltJmp "__tls_get_addr" →
    E.cell = tbs 0 + (Kraken.label! (workerId ++ "@DTPOFF")).toBitVec →
    E.tlsIndex = (Kraken.label! (workerId ++ "@TLSLD")).toBitVec →
    LayerHas S' E.wit WitInv WitFp Has M.blocks → (∀ s < (M.W.rounds M.step).length, ∀ g < M.W.written, Has ((M.W.rounds M.step).getD s 0) g) →
    WitFrame WitInv WitFp → ∀ Ready, Closure1To (SkipStop k) rt S tbs off E M vt WitInv WitFp Keep Ready

/-- **What `closure1_run` proves**: under `Closure1Statement`'s hypotheses, with `SkipBlock::run`'s
contract (`StageSpec`), Closure1's run on every claim (`Closure1Run`). -/
@[expose] def Closure1RunStatement [Host] (k : Nat) (rt : Runtime) (S S' : Nat) (tbs : Nat → BitVec 64)
    (off : Nat) (E : SkipEnv) (M : SkipModel) (vt : BitVec 64) (WitInv : DataMem → Prop)
    (WitFp Keep : BitVec 64 → Prop) (Has : ℕ → ℕ → Prop) : Prop :=
  Placed SkipClmulSkipBlockClosure1.code k → closure1Frame + S' ≤ S →
    MallocSpec rt S' → CallocSpec rt S' → PosixMemalignSpec rt S' →
    MemsetSpec rt S' → MemcpySpec rt S' → TlsGetAddrSpec rt S' (tbs 0) →
    PltJmp "__tls_get_addr" →
    E.cell = tbs 0 + (Kraken.label! (workerId ++ "@DTPOFF")).toBitVec →
    E.tlsIndex = (Kraken.label! (workerId ++ "@TLSLD")).toBitVec →
    LayerHas S' E.wit WitInv WitFp Has M.blocks → (∀ s < (M.W.rounds M.step).length, ∀ g < M.W.written, Has ((M.W.rounds M.step).getD s 0) g) →
    WitFrame WitInv WitFp → StageSpec k → ∀ Ready, Closure1Run (SkipStop k) rt S tbs off E M vt WitInv WitFp Keep Ready

/-- **Closure1 meets its contract**, from its run (`Closure1RunStatement`) and `SkipBlock::run`'s
contract: `closure1_effect` on every readiness. -/
theorem closure1_contract_of_run [Host] {k : Nat} {rt : Runtime} {S S' : Nat}
    {tbs : Nat → BitVec 64} {off : Nat} {E : SkipEnv} {M : SkipModel} {vt : BitVec 64}
    {WitInv : DataMem → Prop} {WitFp Keep : BitVec 64 → Prop} {Has : ℕ → ℕ → Prop}
    (hrun : Closure1RunStatement k rt S S' tbs off E M vt WitInv WitFp Keep Has) (hstg : StageSpec k) :
    Closure1Statement k rt S S' tbs off E M vt WitInv WitFp Keep Has :=
  fun hp hS hmal hca hpm hms hmc htls hplt hcell htlsL hlay hhas hwfr Ready ↦
    closure1_effect (hrun hp hS hmal hca hpm hms hmc htls hplt hcell htlsL hlay hhas hwfr hstg Ready)

end

end ProverX64V3Clmul.KeccakGkr.Skip
