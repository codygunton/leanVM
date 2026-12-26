module

public import Bridge.Elf.ElfWitness
public import Bridge.ProverAsm.StatementX64.Image
public import ProverAsm.Runtime.Bytes
public import ProverAsm.Runtime.Fragment
public import ProverAsm.Runtime.Ranges

/-!
# `CommitPre`'s image data at an entry

`CommitPre` asks things of the loaded image that no premise of the end statements names in its form. The read-only
regions (tables, vtables, round constants, the `call_mut` slot, the `tls_index`es) may share bytes there
(`RegionsRo`), so their place against the call's regions is all it asks, and `ProveStatics.ro` gives it. The rest:

- the `tls_index`es are in place (`TlsIndexAt`), offset word `0` (`tlsIndexAt_of_word`);
- `__cxa_thread_atexit_impl` is not at the address `0` (`CxaThreadAtexitLinked`): exactly that its GOT slot, which
  `register` tests, does not hold `0` (`cxaLinked_iff_slot`).

`CommitRoOpen` is what the end statements' premises do not give, a hypothesis here:

- `word`: the offset words are the loader's, `LoaderTls`'s first clause once the end statements take it
  (`ProverAsm/LoaderTlsWord.lean` on the line that has it);
- `relro`: two relocated tables are apart, for the Merkle sink's hand-over (`sinkSlot_apart`, `CommitSinkSlot.lean`).
  `ImageSectionsApart` says nothing of two relocated tables; every layout that passes `structuralOk` gives it
  (`relroApart_of_layout`, `CommitLink.lean`).

The word is carried by `TlsIndexAt.of_agree`.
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

/-- **What `CommitPre` asks of the image and the end statements' premises do not give** (the module's docstring says
what gives each). -/
structure CommitRoOpen (d : DataMem) : Prop where
  word : ∀ l ∈ commitTls, ProverAsm.Runtime.WordAt d (addrOf l + 8#64) 8 0
  relro : RelroApart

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

theorem claim_check :
    relroHas (labelKey Commit.X64.claimOnceVtableLabel) 40 proverRelro = true := by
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
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_map_of_mem (f := fun t : BitVec 64 ↦ (t, 16)) (List.mem_map_of_mem (f := addrOf) h)))))

/-- A read-only table and a relocated one, neither empty, are apart. -/
theorem table_relro_apart (hS : ImageSafe σ d) {t : Label × List UInt8} (ht : t ∈ proverRodata)
    (h0 : 0 < t.2.length) {u : Label × List RelroItem} (hu : u ∈ proverRelro) (hu0 : 0 < relroBytes u) :
    Apart (addrOf t.1) t.2.length (addrOf u.1) (relroBytes u) :=
  Fragment.apart_of_disjoint h0 hu0 (hS.1 _ (rodata_image ht)).2.1 (hS.1 _ (relro_image hu)).2.1
    fun p hp hp' ↦ hS.2.1 p
      ⟨_, List.mem_map_of_mem (f := fun t : Label × List UInt8 ↦
        ((Kraken.label! t.1).toBitVec, t.2.length)) ht, hp⟩
      ⟨_, List.mem_append_left _ (relro_region hu), hp'⟩

/-- **`IN_TASK`'s byte is none of the image's**: it is the statics' memory's. -/
theorem inTask_not_image {tb cell : BitVec 64} {off : Nat} {L : ScratchList} {M : BitVec 64 → Prop}
    (hSt : StaticsOk σ tb cell off L M d) (hM : StaticsMemSafe σ M) :
    ¬ TranscriptTier.InRegions imageRegions (tb + addrOf inTaskDtpoffLabel) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, htls⟩ := hSt
  refine (hM _ (htls _ (.inr (.inr (.inl ?_))))).2.2
  unfold InRange
  rw [BitVec.sub_self]
  exact Nat.one_pos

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
