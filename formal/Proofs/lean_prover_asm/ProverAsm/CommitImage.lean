module

public import Bridge.Elf.ElfWitness
public import Bridge.ProverAsm.StatementX64.Image
public import ProverAsm.Runtime.Bytes
public import ProverAsm.Runtime.Fragment
public import ProverAsm.Runtime.Ranges

/-!
# `CommitPre`'s image data at an entry

`CommitPre` asks three things of the loaded image that no premise of the end statements names in its form:

- the read-only regions the fragment and its dispatches use (`commitImageRegions`: the vtables, the round
  constants, the `call_mut` slot, `IN_TASK`'s byte and the two `tls_index`es) are pairwise apart, and each is
  apart from each of its tables (`commitImage_of_entryImg`);
- the `tls_index`es are in place (`TlsIndexAt`), offset word `0`;
- `__cxa_thread_atexit_impl` is not at the address `0` (`CxaThreadAtexitLinked`): exactly that its GOT slot, which
  `register` tests, does not hold `0` (`cxaLinked_iff_slot`).

The entries' premise `EntryImg` gives the pairs of a read-only and a relocated table (`ImageSectionsApart`), those of
`IN_TASK`'s byte (the statics' memory holds no byte of the image, `StaticsMemSafe`), and where a `tls_index` lies
(`ImageSafe`). It does not give the rest, `CommitRoOpen`, a hypothesis here:

- `word`: the offset words are the loader's, from the end statements' `LoaderTls`
  (`LoaderTls.index_at`, `ProverAsm/LoaderTlsWord.lean`);
- `relro`, `rc`: `ImageSectionsApart` says nothing of two relocated tables or of two read-only ones. `relro` holds
  on the host of an accepted ELF (`relro_apart`, `LinkedRelro.lean`). Nothing gives `rc`: the checker accepts two
  read-only tables that share bytes. It is needed only while `CommitPre` lists the round constants among the regions
  that its read-only tables are apart from;
- `tlsTables`, `tlsTls`: nor of a `tls_index`. A linked ELF has none (the linker relaxes the accesses), so its place
  is the model's, chosen by whoever builds the host.

All but the word are facts about addresses alone, so what holds at the entry holds at the fragment's start. The word
is carried by `TlsIndexAt.of_agree`.
-/

namespace ProverAsm.Statement.X64

open NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Runtime ProverAsm.Statement

@[expose] public section

/-! ## The open facts -/

/-- A relocated table's byte count. -/
abbrev relroBytes (t : Label × List RelroItem) : Nat := (t.2.map RelroItem.size).sum

/-- The `tls_index`es that `CommitPre` names: `IN_TASK`'s and `SCRATCH`'s. -/
def commitTls : List Label := [inTaskTlsIndexLabel, scratchTlsIndexLabel]

/-- `CommitPre`'s vtables, each with its byte count. -/
abbrev commitVts : List (Label × Nat) :=
  dispatchVtables (Commit.X64.commitVtables ++ Commit.X64.transformVtables)

section Defs

variable [Kraken.Labels]

/-- **Two relocated tables of different labels are apart.** -/
def RelroApart : Prop :=
  ∀ t ∈ proverRelro, ∀ t' ∈ proverRelro, t.1 ≠ t'.1 →
    Apart (addrOf t.1) (relroBytes t) (addrOf t'.1) (relroBytes t')

/-- **`CommitPre`'s `tls_index`es are apart from the read-only and the relocated tables.** -/
def TlsOffTables : Prop :=
  ∀ l ∈ commitTls, ∀ r ∈ tableRegions proverRodata ++ relroRegions proverRelro, Apart (addrOf l) 16 r.1 r.2

/-- **The round constants are apart from `CommitPre`'s tables.** Their bytes do not give it: `.LCPI203_3`'s eight
bytes are the round constants' word `22`. -/
def RcOffTables : Prop :=
  ∀ t ∈ Commit.X64.commitTables,
    Apart (addrOf t.1) t.2.length TranscriptTier.rcAddr TranscriptTier.rcSize

/-- **What `CommitPre` asks of the image and the end statements' premises do not give** (the module's docstring says
what gives each). -/
structure CommitRoOpen (d : DataMem) : Prop where
  word : ∀ l ∈ commitTls, ProverAsm.Runtime.WordAt d (addrOf l + 8#64) 8 0
  relro : RelroApart
  rc : RcOffTables
  tlsTables : TlsOffTables
  tlsTls : Apart (addrOf inTaskTlsIndexLabel) 16 (addrOf scratchTlsIndexLabel) 16

/-- **`CommitPre`'s regions that no call object holds**, with the dispatcher's block at `tb`, in its order: the
vtables, the round constants, the `call_mut` slot, `IN_TASK`'s byte, the `tls_index`es. -/
def commitImageRegions (tb : BitVec 64) : List (BitVec 64 × Nat) :=
  vtableRegions commitVts ++ [(TranscriptTier.rcAddr, TranscriptTier.rcSize), Commit.X64.claimOnceSlot] ++
    [(tb + addrOf inTaskDtpoffLabel, 1)] ++
    tlsIndexRegions [addrOf inTaskTlsIndexLabel, addrOf scratchTlsIndexLabel]

end Defs

end

public section

/-! ## The image's tables -/

/-- Whether a table of `ts` has the label of number `l` and `n` bytes. -/
def relroHas (l n : Nat) : List (Label × List RelroItem) → Bool
  | [] => false
  | t :: ts => (labelKey t.1 == l && relroBytes t == n) || relroHas l n ts

theorem relro_of_has {l : Label} {n : Nat} : ∀ {ts : List (Label × List RelroItem)},
    relroHas (labelKey l) n ts = true → ∃ t ∈ ts, t.1 = l ∧ relroBytes t = n
  | [], h => absurd h Bool.false_ne_true
  | t :: ts, h => by
    simp only [relroHas, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨h1, h2⟩ | h
    · exact ⟨t, List.mem_cons_self, labelKey_inj h1, h2⟩
    · obtain ⟨u, hu, hl, hn⟩ := relro_of_has h
      exact ⟨u, List.mem_cons_of_mem _ hu, hl, hn⟩

theorem vts_check : commitVts.all (fun v ↦ relroHas (labelKey v.1) v.2 proverRelro) = true := by
  decide +kernel

private theorem vts_facts : ∀ v ∈ commitVts,
    v.2 = 48 ∧ labelKey v.1 ≠ labelKey Commit.X64.claimOnceVtableLabel := by
  decide +kernel

private theorem vts_distinct : commitVts.Pairwise fun v v' ↦ labelKey v.1 ≠ labelKey v'.1 := by
  decide +kernel

theorem claim_check :
    relroHas (labelKey Commit.X64.claimOnceVtableLabel) 40 proverRelro = true := by
  decide +kernel

private theorem tables_pos : ∀ t ∈ Commit.X64.commitTables, 0 < t.2.length := by
  decide +kernel

theorem rc_length : Keccak.rcBytes.length = 192 := by
  decide +kernel

theorem commitTls_mem : ∀ l ∈ commitTls, l ∈ tlsIndexSyms := by
  decide +kernel

theorem commitTables_mem {t : Label × List UInt8} (h : t ∈ Commit.X64.commitTables) : t ∈ proverRodata := by
  rw [proverRodata, List.mem_eraseDups, List.mem_flatten]
  exact ⟨Commit.X64.commitTables, List.mem_of_getElem? (i := 5) rfl, h⟩

theorem rcTable_mem : (Keccak.rcLabel, Keccak.rcBytes) ∈ proverRodata := by
  rw [proverRodata, List.mem_eraseDups, List.mem_flatten]
  refine ⟨Keccak.keccakFTables, List.mem_of_getElem? (i := 11) rfl, ?_⟩
  unfold Keccak.keccakFTables
  exact List.mem_cons_self

private theorem apart_swap {a b : BitVec 64} {n k : Nat} (h : Apart a n b k) : Apart b k a n := Or.symm h

/-- A range that does not wrap and does not hold the byte `p` is apart from it. -/
private theorem apart_byte {a p : BitVec 64} {n : Nat} (hnw : NoWrap a n) (h : ¬ InRange a n p) :
    Apart a n p 1 := by
  rw [NativeRustcX64.Sym.inRange_iff hnw] at h
  unfold Apart
  omega

section

variable [Kraken.Labels] {σ : RtState} {d : DataMem}

/-! ## Regions of the image -/

private theorem rodata_image {t : Label × List UInt8} (h : t ∈ proverRodata) :
    (addrOf t.1, t.2.length) ∈ imageRegions := by
  unfold imageRegions
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_map_of_mem (f := fun t : Label × List UInt8 ↦ ((Kraken.label! t.1).toBitVec, t.2.length)) h)))

private theorem relro_region {t : Label × List RelroItem} (h : t ∈ proverRelro) :
    (addrOf t.1, relroBytes t) ∈ relroRegions proverRelro :=
  List.mem_map_of_mem (f := fun t : Label × List RelroItem ↦
    ((Kraken.label! t.1).toBitVec, (t.2.map RelroItem.size).sum)) h

private theorem relro_image {t : Label × List RelroItem} (h : t ∈ proverRelro) :
    (addrOf t.1, relroBytes t) ∈ imageRegions := by
  unfold imageRegions
  exact List.mem_append_left _ (List.mem_append_right _ (relro_region h))

private theorem tls_image {l : Label} (h : l ∈ tlsIndexSyms) : (addrOf l, 16) ∈ imageRegions := by
  unfold imageRegions tlsIndexRegions
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_map_of_mem (f := fun t : BitVec 64 ↦ (t, 16)) (List.mem_map_of_mem (f := addrOf) h))))

/-- A read-only table and a relocated one, neither empty, are apart. -/
theorem table_relro_apart (hS : ImageSafe σ d) {t : Label × List UInt8} (ht : t ∈ proverRodata)
    (h0 : 0 < t.2.length) {u : Label × List RelroItem} (hu : u ∈ proverRelro) (hu0 : 0 < relroBytes u) :
    Apart (addrOf t.1) t.2.length (addrOf u.1) (relroBytes u) :=
  Fragment.apart_of_disjoint h0 hu0 (hS.1 _ (rodata_image ht)).2.1 (hS.1 _ (relro_image hu)).2.1
    fun p hp hp' ↦ hS.2.1 p
      ⟨_, List.mem_map_of_mem (f := fun t : Label × List UInt8 ↦
        ((Kraken.label! t.1).toBitVec, t.2.length)) ht, hp⟩
      ⟨_, List.mem_append_left _ (relro_region hu), hp'⟩

/-- What is apart from `claimOnceVtableLabel`'s vtable is apart from its `call_mut` slot. -/
private theorem slot_apart {x : BitVec 64} {n : Nat}
    (hnw : NoWrap (addrOf Commit.X64.claimOnceVtableLabel) 40)
    (h : Apart x n (addrOf Commit.X64.claimOnceVtableLabel) 40) :
    Apart x n Commit.X64.claimOnceSlot.1 Commit.X64.claimOnceSlot.2 := by
  unfold NoWrap at hnw
  have e : Commit.X64.claimOnceSlot.1.toNat = (addrOf Commit.X64.claimOnceVtableLabel).toNat + 32 :=
    NativeRustcX64.Sym.toNat_add_ofNat (addrOf Commit.X64.claimOnceVtableLabel) 32 (by omega)
  have e' : Commit.X64.claimOnceSlot.2 = 8 := rfl
  unfold Apart at h ⊢
  rw [e, e']
  omega

/-- **`IN_TASK`'s byte is none of the image's**: it is the statics' memory's. -/
theorem inTask_not_image {tb cell : BitVec 64} {off : Nat} {L : ScratchList} {M : BitVec 64 → Prop}
    (hSt : StaticsOk σ tb cell off L M d) (hM : StaticsMemSafe σ M) :
    ¬ TranscriptTier.InRegions imageRegions (tb + addrOf inTaskDtpoffLabel) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, htls⟩ := hSt
  refine (hM _ (htls _ (.inr (.inr (.inl ?_))))).2.2
  unfold InRange
  rw [BitVec.sub_self]
  exact Nat.one_pos

/-! ## `CommitPre`'s -/

/-- **`CommitPre`'s image regions are pairwise apart, and each apart from each of its tables.** -/
theorem commitImage_apart (hS : ImageSafe σ d) {tb : BitVec 64}
    (hin : ¬ TranscriptTier.InRegions imageRegions (tb + addrOf inTaskDtpoffLabel)) (hO : CommitRoOpen d) :
    ((commitImageRegions tb).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) ∧
      ∀ t ∈ tableRegions Commit.X64.commitTables, ∀ r ∈ commitImageRegions tb, Apart t.1 t.2 r.1 r.2 := by
  -- the vtables, whole relocated tables
  have hV : ∀ r ∈ vtableRegions commitVts, ∃ u ∈ proverRelro, r = (addrOf u.1, relroBytes u) ∧
      relroBytes u = 48 ∧ u.1 ≠ Commit.X64.claimOnceVtableLabel := by
    intro r hr
    unfold vtableRegions at hr
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hr
    obtain ⟨u, hu, hl, hn⟩ := relro_of_has (List.all_eq_true.mp vts_check v hv)
    obtain ⟨h48, hne⟩ := vts_facts v hv
    refine ⟨u, hu, ?_, hn.trans h48, fun e ↦ hne ?_⟩
    · rw [hl, hn]
    · rw [← hl, e]
  -- the table of the `call_mut` slot
  obtain ⟨c, hc, hcl, hcn⟩ := relro_of_has claim_check
  have hcw := (hS.1 _ (relro_image hc)).2.1
  rw [hcl, hcn] at hcw
  have hslotT : ∀ {t : Label × List UInt8}, t ∈ proverRodata → 0 < t.2.length →
      Apart (addrOf t.1) t.2.length Commit.X64.claimOnceSlot.1 Commit.X64.claimOnceSlot.2 := by
    intro t ht h0
    have h := table_relro_apart hS ht h0 hc (by rw [hcn]; decide)
    rw [hcl, hcn] at h
    exact slot_apart hcw h
  have hslotV : ∀ r ∈ vtableRegions commitVts,
      Apart r.1 r.2 Commit.X64.claimOnceSlot.1 Commit.X64.claimOnceSlot.2 := by
    intro r hr
    obtain ⟨u, hu, rfl, -, hne⟩ := hV r hr
    have h := hO.relro u hu c hc (fun e ↦ hne (e.trans hcl))
    rw [hcl, hcn] at h
    exact slot_apart hcw h
  -- the round constants
  have hrc0 : 0 < Keccak.rcBytes.length := by rw [rc_length]; decide
  have hrcI := rodata_image rcTable_mem
  simp only [rc_length] at hrcI
  have hrcSlot := hslotT rcTable_mem hrc0
  simp only [rc_length] at hrcSlot
  have hrcV : ∀ r ∈ vtableRegions commitVts,
      Apart r.1 r.2 TranscriptTier.rcAddr TranscriptTier.rcSize := by
    intro r hr
    obtain ⟨u, hu, rfl, h48, -⟩ := hV r hr
    have h := table_relro_apart hS rcTable_mem hrc0 hu (by rw [h48]; decide)
    simp only [rc_length] at h
    exact apart_swap h
  -- `IN_TASK`'s byte
  have hbyte : ∀ r ∈ imageRegions, Apart r.1 r.2 (tb + addrOf inTaskDtpoffLabel) 1 :=
    fun r hr ↦ apart_byte (hS.1 r hr).2.1 fun h ↦ hin ⟨r, hr, h⟩
  have hbyteSlot : Apart (tb + addrOf inTaskDtpoffLabel) 1 Commit.X64.claimOnceSlot.1
      Commit.X64.claimOnceSlot.2 := by
    have h := hbyte _ (relro_image hc)
    dsimp only at h
    rw [hcl, hcn] at h
    exact slot_apart hcw (apart_swap h)
  -- the `tls_index`es
  have htlsT : ∀ l ∈ commitTls, ∀ {t : Label × List UInt8}, t ∈ proverRodata →
      Apart (addrOf l) 16 (addrOf t.1) t.2.length := fun l hl t ht ↦
    hO.tlsTables l hl (addrOf t.1, t.2.length) (List.mem_append_left _
      (List.mem_map_of_mem (f := fun t : Label × List UInt8 ↦
        ((Kraken.label! t.1).toBitVec, t.2.length)) ht))
  have htlsRc : ∀ l ∈ commitTls, Apart (addrOf l) 16 TranscriptTier.rcAddr TranscriptTier.rcSize := by
    intro l hl
    have h := htlsT l hl rcTable_mem
    simp only [rc_length] at h
    exact h
  have htlsV : ∀ l ∈ commitTls, ∀ r ∈ vtableRegions commitVts, Apart (addrOf l) 16 r.1 r.2 := by
    intro l hl r hr
    obtain ⟨u, hu, rfl, -, -⟩ := hV r hr
    exact hO.tlsTables l hl _ (List.mem_append_right _ (relro_region hu))
  have htlsSlot : ∀ l ∈ commitTls,
      Apart (addrOf l) 16 Commit.X64.claimOnceSlot.1 Commit.X64.claimOnceSlot.2 := by
    intro l hl
    have h := hO.tlsTables l hl _ (List.mem_append_right _ (relro_region hc))
    dsimp only at h
    rw [hcl, hcn] at h
    exact slot_apart hcw h
  have hD : ∀ r ∈ tlsIndexRegions [addrOf inTaskTlsIndexLabel, addrOf scratchTlsIndexLabel],
      ∃ l ∈ commitTls, r = (addrOf l, 16) := by
    intro r hr
    simp only [tlsIndexRegions, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨_, List.mem_cons_self, rfl⟩
    · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩
  constructor
  · unfold commitImageRegions
    rw [List.pairwise_append, List.pairwise_append, List.pairwise_append]
    refine ⟨⟨⟨?_, ?_, ?_⟩, List.pairwise_singleton _ _, ?_⟩, ?_, ?_⟩
    · unfold vtableRegions
      rw [List.pairwise_map]
      refine vts_distinct.imp_of_mem fun {v v'} hv hv' hne ↦ ?_
      obtain ⟨u, hu, hl, hn⟩ := relro_of_has (List.all_eq_true.mp vts_check v hv)
      obtain ⟨u', hu', hl', hn'⟩ := relro_of_has (List.all_eq_true.mp vts_check v' hv')
      have h := hO.relro u hu u' hu' fun e ↦ hne (by rw [← hl, ← hl', e])
      rw [hl, hl', hn, hn'] at h
      exact h
    · exact List.pairwise_cons.mpr ⟨fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact hrcSlot,
        List.pairwise_singleton _ _⟩
    · intro r hr r' hr'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl
      · exact hrcV r hr
      · exact hslotV r hr
    · intro r hr r' hr'
      rw [List.mem_singleton.mp hr']
      rcases List.mem_append.mp hr with hr | hr
      · obtain ⟨u, hu, rfl, -, -⟩ := hV r hr
        exact hbyte _ (relro_image hu)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact hbyte _ hrcI
        · exact apart_swap hbyteSlot
    · simp only [tlsIndexRegions, List.map_cons, List.map_nil]
      exact List.pairwise_cons.mpr ⟨fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact hO.tlsTls,
        List.pairwise_singleton _ _⟩
    · intro r hr r' hr'
      obtain ⟨l, hl, rfl⟩ := hD r' hr'
      rcases List.mem_append.mp hr with hr | hr
      · rcases List.mem_append.mp hr with hr | hr
        · exact apart_swap (htlsV l hl r hr)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl
          · exact apart_swap (htlsRc l hl)
          · exact apart_swap (htlsSlot l hl)
      · rw [List.mem_singleton.mp hr]
        exact apart_swap (hbyte _ (tls_image (commitTls_mem l hl)))
  · intro a ha r hr
    unfold tableRegions at ha
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
    have htR := commitTables_mem ht
    have h0 := tables_pos t ht
    unfold commitImageRegions at hr
    rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · rcases List.mem_append.mp hr with hr | hr
        · obtain ⟨u, hu, rfl, h48, -⟩ := hV r hr
          exact table_relro_apart hS htR h0 hu (by rw [h48]; decide)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl
          · exact hO.rc t ht
          · exact hslotT htR h0
      · rw [List.mem_singleton.mp hr]
        exact hbyte _ (rodata_image htR)
    · obtain ⟨l, hl, rfl⟩ := hD r hr
      exact apart_swap (htlsT l hl htR)

/-! ## The `tls_index`es -/

/-- **A `tls_index` of the image is in place** once its offset word is `0`: the image gives where it lies. -/
theorem tlsIndexAt_of_word (hS : ImageSafe σ d) {l : Label} (hl : l ∈ tlsIndexSyms)
    (hw : ProverAsm.Runtime.WordAt d (addrOf l + 8#64) 8 0) : TlsIndexAt d (addrOf l) :=
  ⟨(hS.1 _ (tls_image hl)).1, (hS.1 _ (tls_image hl)).2.1, hw⟩

omit [Kraken.Labels] in
/-- **A `tls_index` stays in place** across a change of memory that keeps its bytes: `Kept`, and its 16 bytes, which
are the image's, so none that a call's objects, the runtime or the statics' memory hold. -/
theorem _root_.ProverAsm.Statement.TlsIndexAt.of_agree {d' : DataMem} {t : BitVec 64} (h : TlsIndexAt d t)
    (hag : ∀ i < 16, d'.get? (t + BitVec.ofNat 64 i) = d.get? (t + BitVec.ofNat 64 i)) : TlsIndexAt d' t :=
  ⟨fun i hi ↦ by rw [hag i hi]; exact h.1 i hi, h.2.1, h.2.2.of_agree fun i hi ↦ by
    have := hag (8 + i) (by omega)
    rwa [← ProverAsm.Runtime.add_ofNat_add] at this⟩

/-- **`CommitPre`'s image data at an entry**, from the entries' premise and `CommitRoOpen`: its image regions pairwise
apart and apart from its tables, and its `tls_index`es in place (`CommitPre`'s `TlsIndexAt` of `SCRATCH`'s, and
`InlineDispatchPre`'s clauses on `IN_TASK`'s). -/
theorem commitImage_of_entryImg {tb cell : BitVec 64} {off : Nat} {L : ScratchList}
    {M Lv R : BitVec 64 → Prop} {stackSize unit cap : Nat} {buf : BitVec 64} {m : MachineData}
    (hE : EntryImg tb cell off L M Lv stackSize unit R buf cap σ m) (hO : CommitRoOpen m.dmem) :
    ((commitImageRegions tb).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) ∧
      (∀ t ∈ tableRegions Commit.X64.commitTables, ∀ r ∈ commitImageRegions tb, Apart t.1 t.2 r.1 r.2) ∧
      ∀ l ∈ commitTls, TlsIndexAt m.dmem (addrOf l) := by
  obtain ⟨⟨hS, -⟩, hSt, -, hM, -⟩ := hE
  obtain ⟨h1, h2⟩ := commitImage_apart hS (inTask_not_image hSt hM) hO
  exact ⟨h1, h2, fun l hl ↦ tlsIndexAt_of_word hS (commitTls_mem l hl) (hO.word l hl)⟩

/-! ## `__cxa_thread_atexit_impl` -/

/-- **`__cxa_thread_atexit_impl` is linked exactly when its GOT slot does not hold `0`**, the test that `register`
makes (`cmpq $0, __cxa_thread_atexit_impl@GOTPCREL(%rip)`). -/
theorem cxaLinked_iff_slot (hG : GotSlots σ d) :
    CxaThreadAtexitLinked ↔ ¬ ProverAsm.Runtime.WordAt d (gotAddr "__cxa_thread_atexit_impl") 8 0 := by
  have hw := (hG.1 "__cxa_thread_atexit_impl" (by simp [runtimeSyms])).1
  unfold CxaThreadAtexitLinked
  constructor
  · intro h h0
    exact h (BitVec.eq_of_toNat_eq (hw.2.symm.trans h0.2))
  · intro h e
    rw [e] at hw
    exact h hw

end

end

end ProverAsm.Statement.X64
