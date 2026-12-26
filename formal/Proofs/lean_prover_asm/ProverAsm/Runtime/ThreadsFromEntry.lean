module

public import Bridge.ProverAsm.StatementX64.Image

/-!
# The memory of the pool's threads, from the end statements' premises

A dispatch with two threads or more asks where the threads' own memory lies (`SharedApart`: `WorkerMem`, `StartReady`).
At a call that finds the pool set up, the end statements' premises give it:

- `workerMem_cases`: a byte of `WorkerMem` is the dispatcher's `WORKER_ID`, a started or waiting worker's (its words or
  its record), or the image's;
- `threadImage_of_image`: the words that only the threads' code reads hold their values (`ThreadImage`);
- `startReady_of_entry`: `StartReady`;
- `late_of_entry`: what a thread writes at a late start is off the pool, the statics that a dispatch reads and `IN_TASK`
  (`PoolReady`'s last parts but the records');
- `lateApart_of_entry`: a late start is off the read-only data of a call (`LateApart`);
- `threadRo_off_writes`: what a thread's start reads of the image, its GOT slots, vtables and `tls_index`es
  (`ThreadRo`), is off what a dispatch writes of the statics' memory and off a late start;
- `workerMem_apart`: none of these bytes is the runtime's, a GOT slot's, a scratch's or one of the call's objects';
- `workersMem_of_setup`: the premise for the next call (`WorkersMem`), after a call that set the pool up;
- `WorkersMem.keep`: after a call that found it set up.
-/

namespace ProverAsm.Statement.X64

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.Commit.X64 (InRegions Scratches)

public section

/-! ## Ranges -/

theorem range_nat {a q : BitVec 64} {n : Nat} (hw : NoWrap a n) (h : InRange a n q) :
    a.toNat ≤ q.toNat ∧ q.toNat < a.toNat + n := by
  unfold NoWrap at hw
  unfold InRange at h
  rw [BitVec.toNat_sub] at h
  have h1 := a.isLt
  have h2 := q.isLt
  omega

/-- A byte of a range is its base plus an offset. -/
theorem range_offset {a q : BitVec 64} {n : Nat} (h : InRange a n q) :
    ∃ i < n, a + BitVec.ofNat 64 i = q :=
  ⟨(q - a).toNat, h, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]⟩

/-- Two members of a list whose members are pairwise in a symmetric relation are the same or in it. -/
theorem pairwise_mem {α : Type} {R : α → α → Prop} (hs : ∀ a b, R a b → R b a) :
    ∀ {l : List α}, l.Pairwise R → ∀ {a b : α}, a ∈ l → b ∈ l → a = b ∨ R a b
  | [], _, _, _, ha, _ => absurd ha List.not_mem_nil
  | _ :: _, hp, _, _, ha, hb => by
    obtain ⟨hx, hp⟩ := List.pairwise_cons.mp hp
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact (List.mem_cons.mp hb).imp Eq.symm (hx _)
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact .inr (hs _ _ (hx _ ha'))
      · exact pairwise_mem hs hp ha' hb'

/-- Two live blocks that share a byte are the same. -/
theorem live_eq {σ : RtState} {d : DataMem} (h : LiveApart σ d) {b b' : BitVec 64 × Nat} (hb : b ∈ σ.live)
    (hb' : b' ∈ σ.live) {q : BitVec 64} (hq : InRange b.1 b.2 q) (hq' : InRange b'.1 b'.2 q) : b = b' := by
  refine (pairwise_mem (fun _ _ ↦ Or.symm) h.2.1 hb hb').resolve_right fun ha ↦ ?_
  have h1 := range_nat (h.2.2 b hb).2.1 hq
  have h2 := range_nat (h.2.2 b' hb').2.1 hq'
  unfold Apart at ha
  omega

/-! ## The image's part -/

section
variable [Kraken.Labels]

/-- The statics that a worker's start writes are the image's. -/
theorem startStatics_image {l : Label × Nat} (hl : l ∈ startStatics) : (addrOf l.1, l.2) ∈ imageRegions := by
  have key : ∀ l ∈ startStatics, ∃ t ∈ proverData, t.1 = l.1 ∧ (t.2.map BinaryBridge.RelroItem.size).sum = l.2 := by
    decide +kernel
  obtain ⟨t, ht, h1, h2⟩ := key l hl
  refine List.mem_append_right _ (List.mem_map.mpr ⟨t, ht, ?_⟩)
  rw [h1, h2]
  rfl

/-- The first `n` bytes of a relocated table are the image's. -/
theorem relro_image {l : Label} {n : Nat}
    (h : ∃ t ∈ proverRelro, t.1 = l ∧ n ≤ (t.2.map BinaryBridge.RelroItem.size).sum) {q : BitVec 64}
    (hq : InRange (addrOf l) n q) : InRegions imageRegions q := by
  obtain ⟨t, ht, rfl, hn⟩ := h
  exact ⟨_, List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨t, ht, rfl⟩)), Nat.lt_of_lt_of_le hq hn⟩

/-- The first `n` bytes of a static are the image's. -/
theorem data_image {l : Label} {n : Nat}
    (h : ∃ t ∈ proverData, t.1 = l ∧ n ≤ (t.2.map BinaryBridge.RelroItem.size).sum) {q : BitVec 64}
    (hq : InRange (addrOf l) n q) : InRegions imageRegions q := by
  obtain ⟨t, ht, rfl, hn⟩ := h
  exact ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨t, ht, rfl⟩), Nat.lt_of_lt_of_le hq hn⟩

/-- Two statics of `proverData`, their labels distinct, are apart. -/
theorem statics_apart (h : ImageSectionsApart) {l l' : Label} {n n' : Nat}
    (hl : ∃ t ∈ proverData, t.1 = l ∧ (t.2.map BinaryBridge.RelroItem.size).sum = n)
    (hl' : ∃ t ∈ proverData, t.1 = l' ∧ (t.2.map BinaryBridge.RelroItem.size).sum = n') (hne : l ≠ l') :
    Apart (addrOf l) n (addrOf l') n' := by
  obtain ⟨t, ht, rfl, rfl⟩ := hl
  obtain ⟨t', ht', rfl, rfl⟩ := hl'
  have hp := h.2.2.1.2
  unfold relroRegions at hp
  rw [List.pairwise_map] at hp
  exact (pairwise_mem (fun _ _ ↦ Or.symm) hp ht ht').resolve_left fun e ↦ hne (congrArg Prod.fst e)

/-- The `tls_index` of a thread-local that the pinned code names is the image's. -/
theorem tlsIndex_image {l : Label} (hl : l ∈ tlsIndexSyms) : (addrOf l, 16) ∈ imageRegions :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_map.mpr ⟨addrOf l, List.mem_map.mpr ⟨l, hl, rfl⟩, rfl⟩))))

/-- What only the threads' code reads of the loaded image is the image's: the GOT slots (`setupSlotRegions`) and the two
vtables. -/
theorem threadGot_image {q : BitVec 64} (h : ThreadGot q) : InRegions imageRegions q := by
  rcases h with ⟨l, hl, hq⟩ | hq | hq
  · have key : ∀ l ∈ threadSyms, l ∈ setupSlotSyms ++ setupWeakSyms := by decide
    have hs := key l hl
    exact ⟨(gotAddr l, 8), List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_map.mpr ⟨l, hs, rfl⟩)))), hq⟩
  · exact relro_image (by decide +kernel) hq
  · exact relro_image (by decide +kernel) hq

/-- And so are the `tls_index`es that a worker's start reads. -/
theorem threadRo_image {q : BitVec 64} (h : ThreadRo q) : InRegions imageRegions q :=
  h.elim threadGot_image fun ⟨l, hl, hq⟩ ↦
    ⟨_, tlsIndex_image ((by decide : ∀ l ∈ threadTlsIndexes, l ∈ tlsIndexSyms) l hl), hq⟩

/-- The label whose address an item of a relocated table holds. -/
@[expose] def symOf : Option BinaryBridge.RelroItem → Option Label
  | some (.sym l) => some l
  | _ => none

/-- A word of a relocated table that holds a label's address, `o` bytes into it. -/
theorem relro_word {d : DataMem} (h : ∀ t ∈ proverRelro, RelroAt d t) {tl l : Label} {o : Nat}
    (ht : ∃ t ∈ proverRelro, t.1 = tl ∧ ∃ k ∈ List.range t.2.length, symOf t.2[k]? = some l ∧
      ((t.2.take k).map BinaryBridge.RelroItem.size).sum = o) :
    ProverAsm.Runtime.WordAt d (addrOf tl + BitVec.ofNat 64 o) 8 (addrOf l).toNat := by
  obtain ⟨t, ht, rfl, k, hk, hs, rfl⟩ := ht
  have hk := List.mem_range.mp hk
  have hw : RelroItemAt d (addrOf t.1)
      (addrOf t.1 + BitVec.ofNat 64 ((t.2.take k).map BinaryBridge.RelroItem.size).sum) t.2[k] := h t ht k hk
  rw [List.getElem?_eq_getElem hk] at hs
  generalize t.2[k] = it at hw hs
  cases it with
  | sym l' =>
    obtain rfl : l' = l := Option.some.inj hs
    exact hw
  | bytes _ => exact absurd (show (none : Option Label) = some l from hs) nofun
  | rel32 _ => exact absurd (show (none : Option Label) = some l from hs) nofun

/-- **The words that only the threads' code reads hold their values**, from the premises on the loaded binary
(`ImageData`), on the setups' GOT slots (`SetupSlots`) and on the loader's thread-local words (`LoaderTls`). -/
theorem threadImage_of_image {m : MachineData} (hI : ImageData m) (hS : SetupSlots m) (hL : LoaderTls m) :
    ThreadImage m.dmem :=
  ⟨fun l hl ↦ hS.1 l ((by decide : ∀ l ∈ threadSyms, l ∈ setupSlotSyms) l hl),
    relro_word (o := 24) hI.2 (by decide +kernel), relro_word (o := 32) hI.2 (by decide +kernel), fun l hl ↦
      hL.1 l ((by decide : ∀ l ∈ threadTlsIndexes, l ∈ tlsIndexSyms) l hl)⟩

/-- The image's bytes are data memory, none of the runtime's, none of its GOT slots', in no live block. -/
theorem image_byte {σ : RtState} {d : DataMem} (hI : ImageSafe σ d) {q : BitVec 64} (hq : InRegions imageRegions q) :
    (d.get? q).isSome ∧ ¬ σ.own q ∧ GotApart q 1 ∧ ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q := by
  obtain ⟨r, hr, hq⟩ := hq
  obtain ⟨h1, -, h3, h4⟩ := hI.1 r hr
  obtain ⟨i, hi, rfl⟩ := range_offset hq
  refine ⟨h1 i hi, (h4 i hi).1, fun l hl j hj hg ↦ ?_, (h4 i hi).2⟩
  obtain ⟨k, hk, he⟩ := range_offset hg
  obtain rfl : k = 0 := by omega
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at he
  exact h3 l hl j hj (he ▸ hq)

/-! ## The threads' part -/

variable {σ : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {off : Nat} {sc : Scratches} {M : BitVec 64 → Prop}
  {d : DataMem}

/-- **What a dispatch calls the threads' memory**: the dispatcher's `WORKER_ID`, another worker's record or words, or
the image's. -/
theorem workerMem_cases (h0 : cell = sc.tbs 0 + addrOf workerIdDtpoffLabel) (hP : 2 ≤ T → PoolLive σ pool wp T d)
    {q : BitVec 64} (h : WorkerMem σ wp T sc.tbs d q) :
    InRange cell 8 q ∨ (∃ i, 0 < i ∧ i < T ∧ (InRange (σ.thr i) threadBytes q ∨ ThreadWord sc.tbs i q)) ∨
      InRegions imageRegions q := by
  rcases h with ⟨i, hi, ⟨h2, h0i, ho, hq⟩ | hq⟩ | ⟨-, (⟨i, h0i, hi, hq | hq⟩ | ⟨l, hl, hq⟩) | hq⟩
  · rw [((hP h2).2.2.2 i h0i hi).2.2 ho] at hq
    exact .inr (.inl ⟨i, h0i, hi, .inl hq⟩)
  · rcases Nat.eq_zero_or_pos i with rfl | h0i
    · exact .inl (h0 ▸ hq)
    · exact .inr (.inl ⟨i, h0i, hi, .inr (.inl hq)⟩)
  · exact .inr (.inl ⟨i, h0i, hi, .inl hq⟩)
  · exact .inr (.inl ⟨i, h0i, hi, .inr (.inr ⟨h0i, hq⟩)⟩)
  · exact .inr (.inr ⟨_, startStatics_image hl, hq⟩)
  · exact .inr (.inr (threadGot_image hq))

/-- **`StartReady` at a call that finds the pool set up.** -/
theorem startReady_of_entry (hI : ImageSafe σ d) (hla : LiveApart σ d) (hMS : StaticsMemSafe σ M)
    (hT : ∀ p, TlsCells tb cell off p → M p) (hR : Commit.X64.PoolReadyCore σ T pool wp cell sc d)
    (hW : WorkersMem σ T sc.tbs tb cell off M) (hTI : ThreadImage d) : StartReady σ T sc.tbs d := by
  intro h2
  obtain ⟨-, -, -, hS, hcell, -, hP, -⟩ := hR
  have hrec : ∀ i, 0 < i → i < T → (σ.thr i, threadBytes) ∈ σ.live := fun i h0 hi ↦ ((hP h2).2.2.2 i h0 hi).1
  have hid : ∀ w < T, ∀ q, InRange (sc.tbs w + addrOf workerIdDtpoffLabel) 8 q → M q := fun w hw q hq ↦ by
    rcases Nat.eq_zero_or_pos w with rfl | h0
    · exact hT q (.inr (.inl (by rw [hcell]; exact hq)))
    · exact (hW w h0 hw).1 q (.inr (.inl hq))
  refine ⟨?_, ⟨?_, fun w h0 hw ↦ (hW w h0 hw).2.2.1⟩, hTI⟩
  · rintro q ((⟨i, h0, hi, hq | hq⟩ | ⟨l, hl, hq⟩) | hq)
    · obtain ⟨j, hj, rfl⟩ := range_offset hq
      exact (hla.2.2 _ (hrec i h0 hi)).1 j hj
    · exact ((hS i hi).2.2.2.2.2.1 q (.inr ⟨h0, hq⟩)).1
    · exact (image_byte hI ⟨_, startStatics_image hl, hq⟩).1
    · exact (image_byte hI (threadRo_image hq)).1
  · rintro q (⟨i, h0, hi, hq | ⟨l, hl, hq⟩⟩ | ⟨l, hl, hq⟩) w hw hw'
    · exact (hS w hw).2.2.2.2.2.2 q (.inr (.inl hw')) _ (hrec i h0 hi) hq
    · rcases Nat.eq_zero_or_pos w with rfl | h0w
      · exact (hW i h0 hi).2.1 q (.inr ⟨h0, l, hl, hq⟩) (.inr (.inl (by rw [hcell]; exact hw')))
      · exact (hW i h0 hi).2.2.2 l hl q hq w h0w hw hw'
    · exact (hMS q (hid w hw q hw')).2.2 ⟨_, startStatics_image hl, hq⟩

/-- A worker's record is in no scratch: a live block, so no thread's cell; and by its size no line. -/
theorem record_off_regions (hla : LiveApart σ d) (hS : TlsScratch σ T sc.tbs sc.off sc.lines d) {i : Nat}
    (hrec : (σ.thr i, threadBytes) ∈ σ.live) {q : BitVec 64} (hq : InRange (σ.thr i) threadBytes q) :
    ¬ InRegions (sc.regions T) q := by
  rintro ⟨r, hr, hqr⟩
  obtain ⟨j, hj, hr⟩ := List.mem_flatMap.mp hr
  rw [List.mem_range] at hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact (hS j hj).2.2.2.2.2.2 q (.inl hqr) _ hrec hq
  · have hpos : 0 < (sc.lines j).2 := Nat.pos_of_ne_zero fun h0 ↦ by
      have hz : (lineBlock (sc.lines j)).2 = 0 := by unfold lineBlock; rw [h0]; rfl
      unfold InRange at hqr
      rw [hz] at hqr
      exact Nat.not_lt_zero _ hqr
    have he := congrArg Prod.snd (live_eq hla hrec ((hS j hj).2.1 hpos) hq hqr)
    have h48 : threadBytes = 48 := rfl
    have h64 : (lineBlock (sc.lines j)).2 = 64 * (sc.lines j).2 := rfl
    simp only at he
    omega

/-- **The threads' memory is off all that the call may write**, at a call that finds the pool set up: the runtime's, the
GOT slots, the workers' scratches, the call's objects with its stack; and a worker's part is off the dispatcher's
thread-local cells (`IN_TASK` among them). -/
theorem workerMem_apart {m : MachineData} {stackSize unit cap : Nat} {R Lv : BitVec 64 → Prop} {buf : BitVec 64}
    {L : ScratchList} (hE : EntryImg tb cell off L M Lv stackSize unit R buf cap σ m) (hla : LiveApart σ m.dmem)
    (hR : Commit.X64.PoolReadyCore σ T pool wp cell sc m.dmem)
    (hreg : ∀ p, InRegions (sc.regions T) p → M p) (hW : WorkersMem σ T sc.tbs tb cell off M)
    (hT : ∀ p, TlsCells tb cell off p → M p) {q : BitVec 64} (h : WorkerMem σ wp T sc.tbs m.dmem q) :
    ¬ σ.own q ∧ GotApart q 1 ∧ ¬ InRegions (sc.regions T) q ∧ ¬ CallObjects m stackSize unit R buf cap q ∧
      (InRange cell 8 q ∨ ¬ TlsCells tb cell off q) := by
  obtain ⟨⟨hI, hIo, -⟩, -, hMo, hMS, hLv, -, hTl⟩ := hE
  obtain ⟨-, -, -, hS, hcell, -, hP, -⟩ := hR
  -- a worker's word is in no scratch
  have hword : ∀ i < T, ThreadWord sc.tbs i q → ¬ InRegions (sc.regions T) q := by
    rintro i hi hq ⟨r, hr, hqr⟩
    obtain ⟨j, hj, hr⟩ := List.mem_flatMap.mp hr
    rw [List.mem_range] at hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ((hS i hi).2.2.2.2.2.1 q hq).2.2 j hj hqr
    · have hpos : 0 < (sc.lines j).2 := Nat.pos_of_ne_zero fun h0 ↦ by
        have hz : (lineBlock (sc.lines j)).2 = 0 := by unfold lineBlock; rw [h0]; rfl
        unfold InRange at hqr
        rw [hz] at hqr
        exact Nat.not_lt_zero _ hqr
      exact (hS i hi).2.2.2.2.2.2 q (.inr hq) _ ((hS j hj).2.1 hpos) hqr
  rcases workerMem_cases hcell hP h with hq | ⟨i, h0, hi, hq⟩ | hq
  · have hM := hT q (.inr (.inl hq))
    have h0T : 0 < T := by
      rcases h with ⟨i, hi, -⟩ | ⟨h2, -⟩ <;> omega
    exact ⟨(hMS q hM).1, (hMS q hM).2.1, hword 0 h0T (.inl (by rw [← hcell]; exact hq)), fun hc ↦ hMo q hc hM, .inl hq⟩
  · have hM := (hW i h0 hi).1 q hq
    refine ⟨(hMS q hM).1, (hMS q hM).2.1, ?_, fun hc ↦ hMo q hc hM, .inr ?_⟩
    · rcases hq with hq | hq
      · exact record_off_regions hla hS ((hP (by omega)).2.2.2 i h0 hi).1 hq
      · exact hword i hi hq
    · rcases hq with hq | hq
      · exact fun ht ↦ hTl q ht (hLv _ ((hP (by omega)).2.2.2 i h0 hi).1 q hq)
      · exact (hW i h0 hi).2.1 q hq
  · obtain ⟨-, h2, h3, -⟩ := image_byte hI hq
    exact ⟨h2, h3, fun hr ↦ (hMS q (hreg q hr)).2.2 hq, hIo q hq, .inr fun ht ↦ (hMS q (hT q ht)).2.2 hq⟩

/-- **What a pool's thread may write at a late start** is off the pool and the statics that a dispatch reads
(`LateOff`), and off the dispatcher's `IN_TASK`: `PoolReady`'s last parts but the records', once the pool is set
up. `hTl`
is `EntryImg`'s: the live blocks are off the dispatcher's thread-local cells. -/
theorem late_of_entry (hI : ImageSafe σ d) (hla : LiveApart σ d) (hMS : StaticsMemSafe σ M)
    (hT : ∀ p, TlsCells tb cell off p → M p)
    (hTl : ∀ b ∈ σ.live, ∀ p, InRange b.1 b.2 p → ¬ TlsCells tb cell off p) (htb : sc.tbs 0 = tb)
    (hR : Commit.X64.PoolReadyCore σ T pool wp cell sc d) (hW : WorkersMem σ T sc.tbs tb cell off M) :
    LateOff σ pool wp T sc.tbs cell ∧ (2 ≤ T → ¬ LateMem σ T sc.tbs (sc.tbs 0 + addrOf inTaskDtpoffLabel)) := by
  obtain ⟨-, -, -, hS, -, -, hP, -⟩ := hR
  -- a thread's record, its words, or a static that the threads write
  have hcase : ∀ {q}, LateMem σ T sc.tbs q → (∃ i, 0 < i ∧ i < T ∧ InRange (σ.thr i) threadBytes q) ∨
      (∃ i, 0 < i ∧ i < T ∧ ThreadWord sc.tbs i q) ∨ ∃ l ∈ startStatics, InRange (addrOf l.1) l.2 q := by
    rintro q ((⟨i, h0, hi, hq | hq⟩ | hq) | ⟨i, h0, hi, hq⟩)
    · exact .inl ⟨i, h0, hi, hq⟩
    · exact .inr (.inl ⟨i, h0, hi, .inr ⟨h0, hq⟩⟩)
    · exact .inr (.inr hq)
    · exact .inr (.inl ⟨i, h0, hi, .inl hq⟩)
  -- the statics that a dispatch reads are the image's
  have htopo : ∀ {q}, InRange (addrOf topologyLabel) topoBytes q → InRegions imageRegions q := fun hq ↦
    data_image (by decide +kernel) hq
  have hpool : ∀ {q}, InRange (addrOf poolLabel) poolStaticBytes q → InRegions imageRegions q := fun hq ↦
    data_image (by decide +kernel) hq
  have hpanic : ∀ {q}, InRange (addrOf globalPanicCountLabel) 8 q → InRegions imageRegions q := fun hq ↦
    data_image (by decide +kernel) hq
  have hcellM : ∀ {q}, InRange cell 8 q → M q := fun hq ↦ hT _ (.inr (.inl hq))
  constructor
  · intro h2 q hq
    obtain ⟨hp, hw, -, hthr⟩ := hP h2
    rcases hcase hq with ⟨i, h0, hi, hq⟩ | ⟨i, h0, hi, hq⟩ | ⟨l, hl, hq⟩
    · obtain ⟨hb, hne, -⟩ := hthr i h0 hi
      have hni : ¬ InRegions imageRegions q := fun h ↦ (image_byte hI h).2.2.2 _ hb hq
      refine ⟨fun h ↦ ?_, fun h ↦ hne (live_eq hla hb hw hq h), ?_, fun h ↦ hni (hpanic h)⟩
      · exact absurd (congrArg Prod.snd (live_eq hla hb hp hq h)) (show ¬ threadBytes = poolBytes by decide)
      · rintro (h | h | h)
        · exact hni (htopo h)
        · exact hni (hpool h)
        · exact hTl _ hb q hq (.inr (.inl h))
    · have hlive := (hS i hi).2.2.2.2.2.2 q (.inr hq)
      have hni : ¬ InRegions imageRegions q := (hMS q ((hW i h0 hi).1 q (.inr hq))).2.2
      refine ⟨hlive _ hp, hlive _ hw, ?_, fun h ↦ hni (hpanic h)⟩
      rintro (h | h | h)
      · exact hni (htopo h)
      · exact hni (hpool h)
      · exact (hW i h0 hi).2.1 q hq (.inr (.inl h))
    · have him : InRegions imageRegions q := ⟨_, startStatics_image hl, hq⟩
      have hlive := (image_byte hI him).2.2.2
      have key : ∀ l ∈ startStatics,
          (∃ t ∈ proverData, t.1 = l.1 ∧ (t.2.map BinaryBridge.RelroItem.size).sum = l.2) ∧
          l.1 ≠ topologyLabel ∧ l.1 ≠ poolLabel ∧ l.1 ≠ globalPanicCountLabel := by decide +kernel
      obtain ⟨hld, h1, h3, h4⟩ := key l hl
      -- two statics share no byte
      have hap : ∀ {l' : Label} {n n' : Nat}, l.1 ≠ l' →
          (∃ t ∈ proverData, t.1 = l' ∧ (t.2.map BinaryBridge.RelroItem.size).sum = n') → n ≤ n' →
          ¬ InRange (addrOf l') n q := fun {l' n n'} hne hl' hn h ↦ by
        have ha := statics_apart hI.2 hld hl' hne
        obtain ⟨t, ht, e1, e2⟩ := hl'
        have hw' : NoWrap (addrOf l') n' := by
          rw [← e1, ← e2]
          exact (hI.1 _ (List.mem_append_right _ (List.mem_map.mpr ⟨t, ht, rfl⟩))).2.1
        have r1 := range_nat (hI.1 _ (startStatics_image hl)).2.1 hq
        have r2 := range_nat hw' (Nat.lt_of_lt_of_le h hn)
        unfold Apart at ha
        dsimp only at r1
        omega
      refine ⟨hlive _ hp, hlive _ hw, ?_, hap (n' := 8) h4 (by decide +kernel) (Nat.le_refl _)⟩
      rintro (h | h | h)
      · exact hap (n' := 24) h1 (by decide +kernel) (by decide) h
      · exact hap (n' := 16) h3 (by decide +kernel) (by decide) h
      · exact (hMS q (hcellM h)).2.2 him
  · intro h2 hq
    have hin : TlsCells tb cell off (sc.tbs 0 + addrOf inTaskDtpoffLabel) := by
      refine .inr (.inr (.inl ?_))
      rw [htb]
      unfold InRange
      rw [BitVec.sub_self]
      decide
    rcases hcase hq with ⟨i, h0, hi, hq⟩ | ⟨i, h0, hi, hq⟩ | ⟨l, hl, hq⟩
    · exact hTl _ ((hP h2).2.2.2 i h0 hi).1 _ hq hin
    · exact (hW i h0 hi).2.1 _ hq hin
    · exact (hMS _ (hT _ hin)).2.2 ⟨_, startStatics_image hl, hq⟩

/-- **A byte that a late start may write** is one of `startStatics` or in the statics' memory `M`: the end premise
`WorkersMem` puts each worker's record and words there, started or not. -/
theorem lateMem_cases (hW : WorkersMem σ T sc.tbs tb cell off M) {q : BitVec 64} (h : LateMem σ T sc.tbs q) :
    M q ∨ ∃ l ∈ startStatics, InRange (addrOf l.1) l.2 q := by
  rcases h with (⟨i, h0, hi, hq | hq⟩ | hq) | ⟨i, h0, hi, hq⟩
  · exact .inl ((hW i h0 hi).1 q (.inl hq))
  · exact .inl ((hW i h0 hi).1 q (.inr (.inr ⟨h0, hq⟩)))
  · exact .inr hq
  · exact .inl ((hW i h0 hi).1 q (.inr (.inl hq)))

/-- The statics that a thread's start writes are statics of the image. -/
theorem startStatics_data {l : Label × Nat} (hl : l ∈ startStatics) {q : BitVec 64}
    (hq : InRange (addrOf l.1) l.2 q) : InRegions (relroRegions proverData) q := by
  have key : ∀ l ∈ startStatics, ∃ t ∈ proverData, t.1 = l.1 ∧ (t.2.map BinaryBridge.RelroItem.size).sum = l.2 := by
    decide +kernel
  obtain ⟨t, ht, h1, h2⟩ := key l hl
  refine ⟨_, List.mem_map.mpr ⟨t, ht, rfl⟩, ?_⟩
  show InRange (addrOf t.1) (t.2.map BinaryBridge.RelroItem.size).sum q
  rw [h1, h2]
  exact hq

/-- **A late start is off the read-only and the relocated tables and the setups' GOT slots.** -/
theorem late_off_tables (hI : ImageSafe σ d) (hMS : StaticsMemSafe σ M) (hW : WorkersMem σ T sc.tbs tb cell off M)
    {q : BitVec 64} (h : LateMem σ T sc.tbs q) :
    ¬ InRegions (setupSlotRegions ++ tableRegions proverRodata ++ relroRegions proverRelro) q := by
  rintro ⟨r, hr, hqr⟩
  rcases lateMem_cases hW h with hM | ⟨l, hl, hq⟩
  · refine (hMS q hM).2.2 ⟨r, ?_, hqr⟩
    rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hr)))
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hr))
    · exact List.mem_append_left _ (List.mem_append_right _ hr)
  · have hdata := startStatics_data hl hq
    rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · exact hI.2.2.1 q ⟨r, List.mem_append_left _ hr, hqr⟩ hdata
      · obtain ⟨r', hr', hq'⟩ := hdata
        exact hI.2.1 q ⟨r, hr, hqr⟩ ⟨r', List.mem_append_right _ hr', hq'⟩
    · exact hI.2.2.1 q ⟨r, List.mem_append_right _ hr, hqr⟩ hdata

/-- **The data that a call only reads is off what the pool's threads write** (`LateApart`): for regions `rs` within the
image's GOT slots, `tls_index`es, read-only and relocated tables and the panic counter, as `ProductsPre`, `TablePre` and
`OpenPre` ask it. `hTI` is `LoaderTls`'s second part, `hO` is `late_of_entry`'s. -/
theorem lateApart_of_entry (hI : ImageSafe σ d) (hMS : StaticsMemSafe σ M) (hW : WorkersMem σ T sc.tbs tb cell off M)
    (hTI : ∀ p, InRegions (tlsIndexRegions (tlsIndexSyms.map addrOf)) p →
      ¬ InRegions (relroRegions proverData) p)
    (hO : LateOff σ pool wp T sc.tbs cell) {rs : List (BitVec 64 × Nat)} (hrs : ∀ p, InRegions rs p →
      InRegions (setupSlotRegions ++ tableRegions proverRodata ++ relroRegions proverRelro) p ∨
        InRegions (tlsIndexRegions (tlsIndexSyms.map addrOf)) p ∨ InRange (addrOf globalPanicCountLabel) 8 p) :
    ProverAsm.Statement.Commit.X64.LateApart σ T sc.tbs rs := by
  intro h2 p hl hp
  rcases hrs p hp with h | ⟨r, hr, hpr⟩ | h
  · exact late_off_tables hI hMS hW hl h
  · rcases lateMem_cases hW hl with hm | ⟨l, hs, hq⟩
    · exact (hMS p hm).2.2 ⟨r, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ hr))), hpr⟩
    · obtain ⟨r', hr', hq'⟩ := startStatics_data hs hq
      exact hTI p ⟨r, hr, hpr⟩ ⟨r', hr', hq'⟩
  · exact (hO h2 p hl).2.2.2 h

/-- **What a thread's start reads of the image is off what the program writes of the statics' memory** (`W`, within `M`:
the pool's memory, the scratches, the dispatcher's cells) **and off a late start.** `hTI` is `LoaderTls`'s
second part. -/
theorem threadRo_off_writes (hI : ImageSafe σ d) (hMS : StaticsMemSafe σ M) (hW : WorkersMem σ T sc.tbs tb cell off M)
    (hTI : ∀ p, InRegions (tlsIndexRegions (tlsIndexSyms.map addrOf)) p →
      ¬ InRegions (relroRegions proverData) p)
    {W : BitVec 64 → Prop} (hWM : ∀ p, W p → M p) {q : BitVec 64} (h : ThreadRo q) :
    ¬ W q ∧ ¬ LateMem σ T sc.tbs q := by
  refine ⟨fun hw ↦ (hMS q (hWM q hw)).2.2 (threadRo_image h), fun hl ↦ ?_⟩
  rcases lateMem_cases hW hl with hm | ⟨l, hl, hq⟩
  · exact (hMS q hm).2.2 (threadRo_image h)
  · have hd := startStatics_data hl hq
    have hv : ∀ {l : Label} {n : Nat}, (∃ t ∈ proverRelro, t.1 = l ∧ n ≤ (t.2.map BinaryBridge.RelroItem.size).sum) →
        ¬ InRange (addrOf l) n q := fun {l n} ⟨t, ht, e, hn⟩ hq' ↦ by
      subst e
      exact hI.2.2.1 q ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨t, ht, rfl⟩), Nat.lt_of_lt_of_le hq' hn⟩ hd
    rcases h with (⟨l', hl', hq'⟩ | hq' | hq') | ⟨l', hl', hq'⟩
    · have hs := (by decide : ∀ l ∈ threadSyms, l ∈ setupSlotSyms ++ setupWeakSyms) l' hl'
      exact hI.2.2.1 q ⟨(gotAddr l', 8), List.mem_append_left _ (List.mem_map.mpr ⟨l', hs, rfl⟩), hq'⟩ hd
    · exact hv (by decide +kernel) hq'
    · exact hv (by decide +kernel) hq'
    · have hs := (by decide : ∀ l ∈ threadTlsIndexes, l ∈ tlsIndexSyms) l' hl'
      exact hTI q ⟨(addrOf l', 16), List.mem_map.mpr ⟨addrOf l', List.mem_map.mpr ⟨l', hs, rfl⟩, rfl⟩, hq'⟩
        hd

/-- **A late start is off the call's objects**: the input, the output struct, the buffer and the stack. -/
theorem late_off_objects {m : MachineData} {stackSize unit cap : Nat} {R Lv : BitVec 64 → Prop} {buf : BitVec 64}
    {L : ScratchList} (hE : EntryImg tb cell off L M Lv stackSize unit R buf cap σ m)
    (hW : WorkersMem σ T sc.tbs tb cell off M) {q : BitVec 64} (h : LateMem σ T sc.tbs q) :
    ¬ CallObjects m stackSize unit R buf cap q := fun hc ↦
  (lateMem_cases hW h).elim (hE.2.2.1 q hc) fun ⟨_, hl, hq⟩ ↦ hE.1.2.1 q ⟨_, startStatics_image hl, hq⟩ hc

/-! ## The next call -/

/-- **After a call that found the pool set up**: the threads are the same, and the statics' memory has grown or not. -/
theorem WorkersMem.keep {σ' : RtState} {M' : BitVec 64 → Prop} {tbs : Nat → BitVec 64}
    (h : WorkersMem σ T tbs tb cell off M) (hs : SameThreads σ σ')
    (hM : ∀ i, 0 < i → i < T → ∀ p, InRange (σ.thr i) threadBytes p ∨ ThreadWord tbs i p → M' p) :
    WorkersMem σ' T tbs tb cell off M' := fun i h0 hi ↦ by
  refine ⟨fun p hp ↦ hM i h0 hi p ?_, (h i h0 hi).2⟩
  rwa [hs.2] at hp

/-- **After a call that set the pool up**, from its setup's postcondition (`PoolInitSpec`): the new threads' memory was
the runtime's or unmapped at the setup's entry `m`, so it is off the dispatcher's cells, which were the program's. -/
theorem workersMem_of_setup {σ' : RtState} {S : Nat} {p : BitVec 64} {m m' : MachineData} {M' : BitVec 64 → Prop}
    (hF : WorkersFresh S σ σ' p wp T σ'.tls off m m') (hA : StartApart σ' T σ'.tls)
    (hT : ∀ q, TlsCells tb cell off q → (m.dmem.get? q).isSome ∧ ¬ σ.own q)
    (hM : ∀ i, 0 < i → i < T → ∀ q, InRange (σ'.thr i) threadBytes q ∨ ThreadWord σ'.tls i q → M' q) :
    WorkersMem σ' T σ'.tls tb cell off M' := fun i h0 hi ↦
  ⟨hM i h0 hi, fun q hq ht ↦ ((hF i h0 hi).2.2.1 q hq).1.elim (hT q ht).2 fun h ↦
      Bool.false_ne_true ((congrArg Option.isSome (Option.isNone_iff_eq_none.mp h)).symm.trans (hT q ht).1),
    hA.2 i h0 hi, fun l hl q hq w _ hw ↦ hA.1 q (.inl ⟨i, h0, hi, .inr ⟨l, hl, hq⟩⟩) w hw⟩

/-! ## A form that no state meets -/

/-- **`startStatics` cannot be in the statics' memory `M`**: `COUNTER` is the image's, and `StaticsMemSafe` keeps `M`
off the image. So the end statements must not ask it: they would hold of no call. -/
theorem startStatics_not_mem (hMS : StaticsMemSafe σ M) :
    ¬ ∀ l ∈ startStatics, ∀ q, InRange (addrOf l.1) l.2 q → M q := fun h ↦ by
  have hl := List.mem_cons_self (a := (startStatics.head (by decide))) (l := startStatics.tail)
  rw [List.cons_head_tail] at hl
  have hq : InRange (addrOf (startStatics.head (by decide)).1) (startStatics.head (by decide)).2
      (addrOf (startStatics.head (by decide)).1) := by
    unfold InRange
    rw [BitVec.sub_self]
    decide
  exact (hMS _ (h _ hl _ hq)).2.2 ⟨_, startStatics_image hl, hq⟩

end

end

end ProverAsm.Statement.X64
