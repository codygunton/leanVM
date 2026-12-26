module

public import ProverAsm.CommitImage
public import ProverAsm.Runtime.Mono

/-!
# `CommitPre`'s read-only regions: no code writes them, and their bytes agree where they meet

`CommitPre` and `TransformPre` may let two regions share bytes when no code writes either. The linker merges equal
constants, so the pinned binary has such pairs. The change needs two facts:

- **`commitRo_not_written`**: the tables, the vtables, the round constants, the `call_mut` slot (`claimOnceSlot`) and
  the `tls_index`es hold no byte that the call may write (`CallWrites`), a nested worker's writes among them, and the
  runtime never takes one of them. So the regions do not change across the whole call.
- **`BytesAt.agree`, `WordAt.agree`**: two regions with contents in the same memory have the same byte wherever they
  meet. The contents are stated at one memory, so the change adds no consistency premise.

`claimOnceSlot` is a pointer in the vtable of the closure that `OnceLock::initialize` hands to `Once::call`: the loader
writes it before the program runs (`.data.rel.ro`, under `PT_GNU_RELRO`), and it holds the closure's address
(`claimOnceSlot_word`). It is not the `Once` word. That word is in `Progress::claim`'s `OnceLock`, which `Once::call`
gets in RDI, while the vtable is in RDX (`Commit/X64/Absorb/OnceInit.lean`, `AtCall`). `IN_TASK`'s byte is written, and
is not in the list.
-/

namespace ProverAsm.Runtime

open NativeRustcX64

public section

/-- **Two byte strings in one memory agree where they meet.** -/
theorem BytesAt.agree {d : DataMem} {a a' : BitVec 64} {bs bs' : List UInt8} (h : BytesAt d a bs)
    (h' : BytesAt d a' bs') {i j : Nat} (hi : i < bs.length) (hj : j < bs'.length)
    (e : a + BitVec.ofNat 64 i = a' + BitVec.ofNat 64 j) : bs[i] = bs'[j] :=
  Option.some.inj ((h i hi).symm.trans ((congrArg d.get? e).trans (h' j hj)))

/-- **Two little-endian numbers in one memory agree where they meet.** -/
theorem WordAt.agree {d : DataMem} {a a' : BitVec 64} {n n' v v' : Nat} (h : WordAt d a n v)
    (h' : WordAt d a' n' v') {i j : Nat} (hi : i < n) (hj : j < n')
    (e : a + BitVec.ofNat 64 i = a' + BitVec.ofNat 64 j) :
    UInt8.ofNat (v / 256 ^ i) = UInt8.ofNat (v' / 256 ^ j) :=
  Option.some.inj ((h.byte hi).symm.trans ((congrArg d.get? e).trans (h'.byte hj)))

/-- **A byte string and a number in one memory agree where they meet.** -/
theorem BytesAt.agree_word {d : DataMem} {a a' : BitVec 64} {bs : List UInt8} {n v : Nat} (h : BytesAt d a bs)
    (h' : WordAt d a' n v) {i j : Nat} (hi : i < bs.length) (hj : j < n)
    (e : a + BitVec.ofNat 64 i = a' + BitVec.ofNat 64 j) : bs[i] = UInt8.ofNat (v / 256 ^ j) :=
  Option.some.inj ((h i hi).symm.trans ((congrArg d.get? e).trans (h'.byte hj)))

end

end ProverAsm.Runtime

namespace ProverAsm.Statement.X64

open NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Runtime ProverAsm.Statement

@[expose] public section

variable [Kraken.Labels]

/-- **The regions that `CommitPre` names and no code writes**: its tables, the vtables, the round constants, the
`call_mut` slot, `IN_TASK`'s and `SCRATCH`'s `tls_index`es. -/
def commitRo : List (BitVec 64 × Nat) :=
  tableRegions Commit.X64.commitTables ++ vtableRegions commitVts ++
    [(TranscriptTier.rcAddr, TranscriptTier.rcSize), Commit.X64.claimOnceSlot] ++
    tlsIndexRegions [addrOf inTaskTlsIndexLabel, addrOf scratchTlsIndexLabel]

/-- **What a call may write**, from its entry `m` with the runtime at `σ` and the statics' memory `M`: the call's
objects (the stack among them), the runtime's memory and what was unmapped (the workers' stacks and every block handed
out later), the live heap blocks, the statics and the statics' memory. The entries' contracts let memory change nowhere
else (`Returns`, `StaticsMem`), whichever thread writes. -/
def CallWrites (σ : RtState) (m : MachineData) (stackSize unit : Nat) (R : BitVec 64 → Prop) (buf : BitVec 64)
    (cap : Nat) (M : BitVec 64 → Prop) (p : BitVec 64) : Prop :=
  CallObjects m stackSize unit R buf cap p ∨ σ.own p ∨ (m.dmem.get? p).isNone ∨ (∃ b ∈ σ.live, InRange b.1 b.2 p) ∨
    M p ∨ TranscriptTier.InRegions (relroRegions proverData) p

end

public section

variable [Kraken.Labels] {σ : RtState} {m : MachineData} {tb cell : BitVec 64} {off : Nat} {L : ScratchList}
  {M Lv R : BitVec 64 → Prop} {stackSize unit cap : Nat} {buf : BitVec 64}

/-- **The `call_mut` slot is 8 bytes of a relocated table.** -/
theorem claimOnceSlot_relro {p : BitVec 64} (h : InRange Commit.X64.claimOnceSlot.1 Commit.X64.claimOnceSlot.2 p) :
    TranscriptTier.InRegions (relroRegions proverRelro) p := by
  obtain ⟨u, hu, hl, hn⟩ := relro_of_has claim_check
  obtain ⟨i, hi, rfl⟩ := ProverAsm.Runtime.InRange.offset h
  have hi' : i < 8 := hi
  refine ⟨(addrOf u.1, relroBytes u), List.mem_map_of_mem (f := fun t : Label × List RelroItem ↦
    ((Kraken.label! t.1).toBitVec, (t.2.map RelroItem.size).sum)) hu, ?_⟩
  show InRange (addrOf u.1) (relroBytes u) (addrOf Commit.X64.claimOnceVtableLabel + BitVec.ofNat 64 32 +
    BitVec.ofNat 64 i)
  rw [hl, hn, ProverAsm.Runtime.add_ofNat_add]
  exact ProverAsm.Runtime.inRange_add (by omega)

/-- **The `call_mut` slot holds the closure's address**, in the loaded image. -/
theorem claimOnceSlot_word {d : DataMem} (h : Commit.X64.ClaimOnceVtableAt d) :
    ProverAsm.Runtime.WordAt d Commit.X64.claimOnceSlot.1 Commit.X64.claimOnceSlot.2
      (addrOf Commit.X64.claimOnceClosureLabel).toNat := h.1

/-- **Each region is the image's**: read-only, relocated, or a `tls_index`. -/
theorem commitRo_image {r : BitVec 64 × Nat} (hr : r ∈ commitRo) {p : BitVec 64} (hp : InRange r.1 r.2 p) :
    (TranscriptTier.InRegions (tableRegions proverRodata) p ∨ TranscriptTier.InRegions (relroRegions proverRelro) p) ∨
      ∃ l ∈ commitTls, InRange (addrOf l) 16 p := by
  unfold commitRo at hr
  rcases List.mem_append.mp hr with hr | hr
  · refine .inl ?_
    rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · unfold tableRegions at hr
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
        exact .inl ⟨_, List.mem_map_of_mem (f := fun t : Label × List UInt8 ↦
          ((Kraken.label! t.1).toBitVec, t.2.length)) (commitTables_mem ht), hp⟩
      · unfold vtableRegions at hr
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hr
        obtain ⟨u, hu, hl, hn⟩ := relro_of_has (List.all_eq_true.mp vts_check v hv)
        refine .inr ⟨(addrOf u.1, relroBytes u), List.mem_map_of_mem (f := fun t : Label × List RelroItem ↦
          ((Kraken.label! t.1).toBitVec, (t.2.map RelroItem.size).sum)) hu, ?_⟩
        show InRange (addrOf u.1) (relroBytes u) p
        rw [hl, hn]
        exact hp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · refine .inl ⟨(addrOf Keccak.rcLabel, Keccak.rcBytes.length), List.mem_map_of_mem
          (f := fun t : Label × List UInt8 ↦ ((Kraken.label! t.1).toBitVec, t.2.length)) rcTable_mem, ?_⟩
        show InRange (addrOf Keccak.rcLabel) Keccak.rcBytes.length p
        rw [rc_length]
        exact hp
      · exact .inr (claimOnceSlot_relro hp)
  · refine .inr ?_
    simp only [tlsIndexRegions, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨_, List.mem_cons_self, hp⟩
    · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, hp⟩

/-- **No code writes `CommitPre`'s read-only regions**, across the whole call: none of their bytes is one that the call
may write (`CallWrites`). `hT`: the two `tls_index`es are apart from the statics (`TlsOffStatics`, open, lane A). -/
theorem commitRo_not_written (hE : EntryImg tb cell off L M Lv stackSize unit R buf cap σ m)
    (hT : ∀ l ∈ commitTls, ∀ r ∈ relroRegions proverData, Apart (addrOf l) 16 r.1 r.2)
    {r : BitVec 64 × Nat} (hr : r ∈ commitRo) {p : BitVec 64} (hp : InRange r.1 r.2 p) :
    ¬ CallWrites σ m stackSize unit R buf cap M p := by
  obtain ⟨⟨hS, hC, -⟩, -, -, hM, -⟩ := hE
  have h1 := commitRo_image hr hp
  have hI : TranscriptTier.InRegions imageRegions p := by
    unfold imageRegions
    rcases h1 with (⟨q, hq, hqp⟩ | ⟨q, hq, hqp⟩) | ⟨l, hl, hlp⟩
    · exact ⟨q, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hq)), hqp⟩
    · exact ⟨q, List.mem_append_left _ (List.mem_append_right _ hq), hqp⟩
    · refine ⟨(addrOf l, 16), ?_, hlp⟩
      unfold tlsIndexRegions
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_map_of_mem (f := fun t : BitVec 64 ↦ (t, 16)) (List.mem_map_of_mem (f := addrOf)
          (commitTls_mem l hl))))))
  obtain ⟨q, hq, hqp⟩ := hI
  obtain ⟨hmap, -, -, hoff⟩ := hS.1 q hq
  obtain ⟨i, hi, rfl⟩ := ProverAsm.Runtime.InRange.offset hqp
  rintro (h | h | h | ⟨b, hb, h⟩ | h | ⟨s, hs, h⟩)
  · exact hC _ ⟨q, hq, hqp⟩ h
  · exact (hoff i hi).1 h
  · have hm := hmap i hi
    rw [Option.isNone_iff_eq_none.mp h] at hm
    exact Bool.false_ne_true hm
  · exact (hoff i hi).2 b hb h
  · exact (hM _ h).2.2 ⟨q, hq, hqp⟩
  · rcases h1 with (h1 | h1) | ⟨l, hl, hlp⟩
    · obtain ⟨s', hs', h'⟩ : TranscriptTier.InRegions (relroRegions proverData) _ := ⟨s, hs, h⟩
      exact hS.2.1 _ h1 ⟨s', List.mem_append_right _ hs', h'⟩
    · obtain ⟨q, hq, hqp⟩ := h1
      exact hS.2.2.1 _ ⟨q, List.mem_append_right _ hq, hqp⟩ ⟨s, hs, h⟩
    · have ha := hT l hl s hs
      have hlI : (addrOf l, 16) ∈ imageRegions := by
        unfold imageRegions tlsIndexRegions
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_map_of_mem (f := fun t : BitVec 64 ↦ (t, 16))
            (List.mem_map_of_mem (f := addrOf) (commitTls_mem l hl))))))
      have a1 := (NativeRustcX64.Sym.inRange_iff (hS.1 _ hlI).2.1).mp hlp
      have a2 := (NativeRustcX64.Sym.inRange_iff (hS.1 s (List.mem_append_right _ hs)).2.1).mp h
      unfold Apart at ha
      dsimp only at a1
      omega

/-- **The runtime never takes one of these bytes**: at a later state of the call its memory is what it was, memory that
was unmapped at the entry, or a block live at the entry that the call freed (a scratch line). -/
theorem commitRo_not_own (hE : EntryImg tb cell off L M Lv stackSize unit R buf cap σ m)
    (hT : ∀ l ∈ commitTls, ∀ r ∈ relroRegions proverData, Apart (addrOf l) 16 r.1 r.2) {σ' : RtState}
    (hO : ∀ p, σ'.own p → σ.own p ∨ (m.dmem.get? p).isNone ∨ ∃ b ∈ σ.live, InRange b.1 b.2 p)
    {r : BitVec 64 × Nat} (hr : r ∈ commitRo)
    {p : BitVec 64} (hp : InRange r.1 r.2 p) : ¬ σ'.own p := fun h ↦
  commitRo_not_written hE hT hr hp (by
    rcases hO p h with h | h | h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl h))))

end

end ProverAsm.Statement.X64
