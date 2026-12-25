module

public import ProverAsm.EntryChain
public import ProverAsm.Heavy
public import ProverAsm.Runtime.Fragment
public import ProverAsm.Runtime.Mono

/-!
# std's private statics at an entry

The pool's two setups ask for std's private statics apart from the rest (`StdReady`) and, before the first spawn, with
the values the image gives them (`StdIdle`). Both come from the end statements' premises:

- `stdIdle_of_image`: the statics as the image holds them (`Fresh`) and `SPAWN_HOOKS` as `.tdata` holds it give
  `StdIdle`: what a fresh process meets of `StaticsOk`'s clause for a pool that is not set up. A call that sets no
  pool up keeps it (`StdIdle.of_agree`, `StaticsOk.of_agree`).
- `stdReady_of_entry`: `EntryImg` gives `StdReady` at every stack budget within the entry's. Five of the statics are
  the image's (`proverData`), `SPAWN_HOOKS` is one of the dispatcher's thread-local cells.
- `stdStatic_not_data`, `stdStatic_not_ro`, `stdStatic_not_keys`: they are off the program's other statics, the
  read-only and relocated tables, and `KEYS`, the regions a setup names.
-/

namespace ProverAsm.Statement.X64

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.TranscriptTier

public section

variable [Kraken.Labels] {σ : RtState} {m : MachineData} {d : DataMem} {tb cell : BitVec 64} {off : Nat}
  {M Lv R R' : BitVec 64 → Prop} {stackSize unit S : Nat} {buf : BitVec 64} {cap : Nat}

/-! ## The values of a fresh process -/

/-- The bytes of a static that is one run of bytes. -/
theorem Fresh.bytes {l : Label} {bs : List UInt8} (h : Fresh d l) (hm : (l, [.bytes bs]) ∈ proverData) :
    BytesAt d (addrOf l) bs := by
  have h0 : BytesAt d (addrOf l + 0#64) bs := h _ hm rfl 0 Nat.one_pos
  rwa [BitVec.add_zero] at h0

/-- **What the image gives**: `ENV_LOCK` and `DLSYM` as the image holds them, and `SPAWN_HOOKS` as `.tdata` holds it (no
hook, its state byte `1`), are idle. -/
theorem stdIdle_of_image (hE : Fresh d envLockLabel) (hD : Fresh d minStackDlsymLabel)
    (hS : BytesAt d (spawnHooksCell tb) [0, 0, 0, 0, 0, 0, 0, 0, 1]) : StdIdle tb d := by
  have h1 := hE.bytes (bs := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (by decide +kernel)
  have h2 := hD.bytes (bs := [1, 0, 0, 0, 0, 0, 0, 0]) (by decide +kernel)
  refine ⟨wordAt_of_digits (by decide) fun i hi ↦ ?_, wordAt_of_digits (by decide) fun i hi ↦ ?_,
    wordAt_of_digits (by decide) fun i hi ↦ ?_, 1, le_refl _, wordAt_of_digits (by decide) fun i hi ↦ ?_⟩
  · exact (h1 i (Nat.lt_of_lt_of_le hi (by decide))).trans (congrArg some
      ((by decide +kernel : ∀ i (h : i < 4), ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List UInt8)[i]'(
        Nat.lt_of_lt_of_le h (by decide)) = UInt8.ofNat (0 / 256 ^ i)) i hi))
  · exact (h2 i hi).trans (congrArg some
      ((by decide +kernel : ∀ i (h : i < 8), ([1, 0, 0, 0, 0, 0, 0, 0] : List UInt8)[i]'h =
        UInt8.ofNat (1 / 256 ^ i)) i hi))
  · exact (hS i (Nat.lt_of_lt_of_le hi (by decide))).trans (congrArg some
      ((by decide +kernel : ∀ i (h : i < 8), ([0, 0, 0, 0, 0, 0, 0, 0, 1] : List UInt8)[i]'(Nat.lt_of_lt_of_le h
        (by decide)) = UInt8.ofNat (0 / 256 ^ i)) i hi))
  · obtain rfl : i = 0 := by omega
    have h8 := hS 8 (by decide)
    rw [BitVec.add_zero]
    exact h8

/-! ## Their places -/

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
  exact @List.Pairwise.forall _ _ _ ⟨fun _ _ h ↦ Or.symm h⟩ hp _ ht _ ht' fun e ↦ hne (congrArg Prod.fst e)

/-- `SPAWN_HOOKS` is apart from every region of the image. -/
theorem spawnHooks_apart (hsafe : ImageSafe σ d) (hMS : StaticsMemSafe σ M) (hM : ∀ p, TlsCells tb cell off p → M p)
    (hn : NoWrap (spawnHooksCell tb) 16) {r : BitVec 64 × Nat} (hr : r ∈ imageRegions) (h0 : 0 < r.2) :
    Apart r.1 r.2 (spawnHooksCell tb) 16 :=
  ProverAsm.Runtime.apart_of_disjoint h0 (by decide) (hsafe.1 r hr).2.1 hn fun p hp hs ↦
    (hMS p (hM p (.inr (.inr (.inr (.inr hs)))))).2.2 ⟨r, hr, hp⟩

/-- **std's private statics are ready for a setup** (`StdReady`), at the entry, off any bytes `R'` they do not meet. -/
theorem stdReady_of_entry (hE : EntryImg tb cell off M Lv stackSize unit R buf cap σ m) (hst : StackOk m stackSize)
    (hS : S ≤ stackSize) (hm : Mapped m.dmem (spawnHooksCell tb) 16) (hn : NoWrap (spawnHooksCell tb) 16)
    (hR : ∀ p, StdStatic tb p → ¬ R' p) : StdReady S σ tb R' m := by
  obtain ⟨⟨hsafe, hcall⟩, hstat, hobj, hMS, -⟩ := hE
  have hM : ∀ p, TlsCells tb cell off p → M p := hstat.2.2.2.2.2.2.2.2.2
  have hA := hsafe.2
  have hs : ∀ {r : BitVec 64 × Nat}, r ∈ imageRegions → 0 < r.2 → Apart r.1 r.2 (spawnHooksCell tb) 16 :=
    fun hr h0 ↦ spawnHooks_apart hsafe hMS hM hn hr h0
  refine ⟨fun r hr ↦ ?_, ?_, fun p hp ↦ ⟨fun h ↦ ?_, fun h ↦ ?_, hR p hp⟩⟩
  · rcases stdStatics_cases hr with h | rfl
    · obtain ⟨h1, h2, h3, -⟩ := hsafe.1 r h
      exact ⟨h1, h2, h3⟩
    · exact ⟨hm, hn, hMS.gotApart fun p hp ↦ hM p (.inr (.inr (.inr (.inr hp))))⟩
  · have a01 : Apart (addrOf spawnMinLabel) 8 (addrOf threadIdCounterLabel) 8 :=
      statics_apart hA (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have a02 : Apart (addrOf spawnMinLabel) 8 (addrOf minStackDlsymLabel) 8 :=
      statics_apart hA (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have a03 : Apart (addrOf spawnMinLabel) 8 (addrOf envLockLabel) 12 :=
      statics_apart hA (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have a04 : Apart (addrOf spawnMinLabel) 8 (addrOf statxStateLabel) 1 :=
      statics_apart hA (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have a12 : Apart (addrOf threadIdCounterLabel) 8 (addrOf minStackDlsymLabel) 8 :=
      statics_apart hA (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have a13 : Apart (addrOf threadIdCounterLabel) 8 (addrOf envLockLabel) 12 :=
      statics_apart hA (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have a14 : Apart (addrOf threadIdCounterLabel) 8 (addrOf statxStateLabel) 1 :=
      statics_apart hA (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have a23 : Apart (addrOf minStackDlsymLabel) 8 (addrOf envLockLabel) 12 :=
      statics_apart hA (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have a24 : Apart (addrOf minStackDlsymLabel) 8 (addrOf statxStateLabel) 1 :=
      statics_apart hA (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have a34 : Apart (addrOf envLockLabel) 12 (addrOf statxStateLabel) 1 :=
      statics_apart hA (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp only [stdStatics, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      false_implies, implies_true, List.Pairwise.nil, and_true]
    exact ⟨⟨a01, a02, a03, a04, hs spawnMin_mem (by decide)⟩, ⟨a12, a13, a14, hs threadIdCounter_mem (by decide)⟩,
      ⟨a23, a24, hs minStackDlsym_mem (by decide)⟩, ⟨a34, hs envLock_mem (by decide)⟩, hs statxState_mem (by decide)⟩
  · have hc : CallObjects m stackSize unit R buf cap p := .inr (.inr (.inr (scratchRet_widen hst hS h)))
    rcases stdStatic_held hM hp with h' | h'
    · exact hobj p hc h'
    · exact hcall p h' hc
  · rcases stdStatic_held hM hp with h' | ⟨r, hr, hin⟩
    · exact (hMS p h').1 h
    · obtain ⟨i, hi, rfl⟩ := ProverAsm.Runtime.InRange.offset hin
      exact ((hsafe.1 r hr).2.2.2 i hi).1 h

/-! ## Off the regions a setup names -/

/-- Off another static of the program (`POOL`, `TOPOLOGY`, `GLOBAL_PANIC_COUNT`, …), of `n` bytes. -/
theorem stdStatic_not_data (hsafe : ImageSafe σ d) (hMS : StaticsMemSafe σ M) (hM : ∀ p, TlsCells tb cell off p → M p)
    {l : Label} {n : Nat} (hl : ∃ t ∈ proverData, t.1 = l ∧ (t.2.map BinaryBridge.RelroItem.size).sum = n)
    (hne : l ∉ [spawnMinLabel, threadIdCounterLabel, minStackDlsymLabel, envLockLabel, statxStateLabel])
    {p : BitVec 64} (hp : StdStatic tb p) : ¬ InRange (addrOf l) n p := by
  have key : ∀ {l' : Label} {n' : Nat},
      (∃ t ∈ proverData, t.1 = l' ∧ (t.2.map BinaryBridge.RelroItem.size).sum = n') → l ≠ l' →
      InRange (addrOf l') n' p → ¬ InRange (addrOf l) n p := fun {l' n'} hl' h h1 h2 ↦ by
    have ha := statics_apart hsafe.2 hl hl' h
    have w : NoWrap (addrOf l) n := (hsafe.1 _ (static_mem_image hl)).2.1
    have w' : NoWrap (addrOf l') n' := (hsafe.1 _ (static_mem_image hl')).2.1
    have h1 := (NativeRustcX64.Sym.inRange_iff w').mp h1
    have h2 := (NativeRustcX64.Sym.inRange_iff w).mp h2
    unfold Apart at ha
    omega
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hne
  obtain ⟨n0, n1, n2, n3, n4⟩ := hne
  obtain ⟨r, hr, hin⟩ := hp
  simp only [stdStatics, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact key (by decide +kernel) n0 hin
  · exact key (by decide +kernel) n1 hin
  · exact key (by decide +kernel) n2 hin
  · exact key (by decide +kernel) n3 hin
  · exact key (by decide +kernel) n4 hin
  · exact fun h ↦ (hMS p (hM p (.inr (.inr (.inr (.inr hin)))))).2.2 ⟨_, static_mem_image hl, h⟩

/-- Off the read-only and the relocated tables (the setups' `Once` vtables among them). -/
theorem stdStatic_not_ro (hsafe : ImageSafe σ d) (hMS : StaticsMemSafe σ M) (hM : ∀ p, TlsCells tb cell off p → M p)
    {p : BitVec 64} (hp : StdStatic tb p) : ¬ InRegions (tableRegions proverRodata ++ relroRegions proverRelro) p := by
  have hdat : InRegions (relroRegions proverData) p →
      ¬ InRegions (tableRegions proverRodata ++ relroRegions proverRelro) p := by
    rintro ⟨b, hb, hbp⟩ ⟨a, ha, hap⟩
    rcases List.mem_append.mp ha with ha | ha
    · exact hsafe.2.1 p ⟨a, ha, hap⟩ ⟨b, List.mem_append_right _ hb, hbp⟩
    · exact hsafe.2.2.1 p ⟨a, ha, hap⟩ ⟨b, hb, hbp⟩
  have key : ∀ {l : Label} {n : Nat}, (∃ t ∈ proverData, t.1 = l ∧ (t.2.map BinaryBridge.RelroItem.size).sum = n) →
      InRange (addrOf l) n p → ¬ InRegions (tableRegions proverRodata ++ relroRegions proverRelro) p := by
    rintro l n ⟨t, ht, rfl, rfl⟩ h
    exact hdat ⟨_, List.mem_map_of_mem (f := fun t : Label × List BinaryBridge.RelroItem ↦
      ((Kraken.label! t.1).toBitVec, (t.2.map BinaryBridge.RelroItem.size).sum)) ht, h⟩
  obtain ⟨r, hr, hin⟩ := hp
  simp only [stdStatics, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact key (by decide +kernel) hin
  · exact key (by decide +kernel) hin
  · exact key (by decide +kernel) hin
  · exact key (by decide +kernel) hin
  · exact key (by decide +kernel) hin
  · rintro ⟨a, ha, hap⟩
    refine (hMS p (hM p (.inr (.inr (.inr (.inr hin)))))).2.2 ⟨a, ?_, hap⟩
    rcases List.mem_append.mp ha with ha | ha
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ha))
    · exact List.mem_append_left _ (List.mem_append_right _ ha)

/-- A byte of a thread-local at `tb + o` is a byte of its offset's range in the block. -/
theorem inRange_sub_base {o p : BitVec 64} {n : Nat} (h : InRange (tb + o) n p) : InRange o n (p - tb) := by
  unfold InRange at h ⊢
  rwa [BitVec.sub_sub]

/-- Off `KEYS`, which `TOPOLOGY`'s setup writes: by the link's places of the two in the block. -/
theorem stdStatic_not_keys (hsafe : ImageSafe σ d) (hMS : StaticsMemSafe σ M)
    (hM : ∀ p, TlsCells tb cell off p → M p) {p : BitVec 64} (hp : StdStatic tb p) :
    ¬ InRange (keysCell tb) keysBytes p := by
  intro hk
  obtain ⟨r, hr, hin⟩ := hp
  rcases stdStatics_cases hr with h | rfl
  · exact (hMS p (hM p (.inr (.inr (.inr (.inl hk)))))).2.2 ⟨r, h, hin⟩
  · have h34 := List.pairwise_iff_getElem.mp hsafe.2.2.2.2 3 4 (by show 3 < 5; decide) (by show 4 < 5; decide)
      (by decide)
    exact h34 (p - tb) (inRange_sub_base hk) (inRange_sub_base hin)

end

end ProverAsm.Statement.X64

#guard_axioms ProverAsm.Statement.X64.stdIdle_of_image
#guard_axioms ProverAsm.Statement.X64.stdReady_of_entry
#guard_axioms ProverAsm.Statement.X64.stdStatic_not_data
#guard_axioms ProverAsm.Statement.X64.stdStatic_not_ro
#guard_axioms ProverAsm.Statement.X64.stdStatic_not_keys
