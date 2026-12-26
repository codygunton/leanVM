module

public import ProverAsm.EntryChain
public import ProverAsm.Heavy
public import ProverAsm.Runtime.Fragment
public import ProverAsm.Runtime.Mono

/-!
# std's private statics at an entry

The pool's two setups ask for std's private statics apart from the rest (`StdReady`) and, with values they accept
(`StdUsable`). Both come from the end statements' premises:

- `stdIdle_of_image`: the statics as the image holds them (`Fresh`) and `SPAWN_HOOKS` as `.tdata` holds it give
  `StdIdle`, so `StdUsable`: how a fresh process meets `StaticsOk`'s clause for a pool that is not set up. A call that
  sets no pool up keeps it (`StdUsable.of_agree`, `StaticsOk.of_agree`, `StdUsable.of_rtpost` across a call into the
  runtime).
- `envLock_of_entry`: `ENV_LOCK` is free and off the call's objects, the pool set up or not: what a lookup of the
  environment asks (`EnvVarPre`). `envLockAt_of_entry` carries it to a lookup in the call, and `EnvLockAt.kept`
  gives the free lock after a call into the runtime, a lookup too.
- `stdReady_of_entry`: `EntryImg` gives `StdReady` at every stack budget within the entry's. Six of the statics are
  the image's (`proverData`; of `DTORS` its first 8 bytes), `SPAWN_HOOKS` is one of the dispatcher's thread-local cells.
- `stdStatic_not_data`, `stdStatic_not_ro`, `stdStatic_not_keys`: they are off the program's other statics, the
  read-only and relocated tables, and `KEYS`, the regions a setup names.
-/

namespace ProverAsm.Statement.X64

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.TranscriptTier

public section

variable [Kraken.Labels] {σ : RtState} {m : MachineData} {d : DataMem} {tb cell : BitVec 64} {off : Nat}
  {L : ScratchList} {M Lv R R' : BitVec 64 → Prop} {stackSize unit S : Nat} {buf : BitVec 64} {cap : Nat}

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
  have h1 := hE.bytes (bs := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
    (List.mem_of_getElem? (i := 3) (by decide +kernel))
  have h2 := hD.bytes (bs := [1, 0, 0, 0, 0, 0, 0, 0]) (List.mem_of_getElem? (i := 14) (by decide +kernel))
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

omit [Kraken.Labels] in
/-- Apart from a region is apart from its first bytes. -/
theorem apart_take {a b : BitVec 64} {n n' k k' : Nat} (h : Apart a n b n') (hk : k ≤ n) (hk' : k' ≤ n') :
    Apart a k b k' :=
  h.imp (Nat.le_trans (Nat.add_le_add_left hk _)) (Nat.le_trans (Nat.add_le_add_left hk' _))

/-- `SPAWN_HOOKS` is apart from every region of the image. -/
theorem spawnHooks_apart (hsafe : ImageSafe σ d) (hMS : StaticsMemSafe σ M) (hM : ∀ p, TlsCells tb cell off p → M p)
    (hn : NoWrap (spawnHooksCell tb) 16) {r : BitVec 64 × Nat} (hr : r ∈ imageRegions) (h0 : 0 < r.2) :
    Apart r.1 r.2 (spawnHooksCell tb) 16 := by
  have w := (hsafe.1 r hr).2.1
  have key : ∀ p, InRange r.1 r.2 p → ¬ InRange (spawnHooksCell tb) 16 p := fun p hp hs ↦
    (hMS p (hM p (.inr (.inr (.inr (.inr hs)))))).2.2 ⟨r, hr, hp⟩
  unfold Apart
  refine Classical.byContradiction fun hna ↦ ?_
  rcases Nat.le_total r.1.toNat (spawnHooksCell tb).toNat with h | h
  · exact key _ ((NativeRustcX64.Sym.inRange_iff w).mpr ⟨h, by omega⟩)
      ((NativeRustcX64.Sym.inRange_iff hn).mpr ⟨Nat.le_refl _, by omega⟩)
  · exact key _ ((NativeRustcX64.Sym.inRange_iff w).mpr ⟨Nat.le_refl _, by omega⟩)
      ((NativeRustcX64.Sym.inRange_iff hn).mpr ⟨h, by omega⟩)

/-- **std's private statics are ready for a setup** (`StdReady`), at the entry, off any bytes `R'` they do not meet. -/
theorem stdReady_of_entry (hE : EntryImg tb cell off L M Lv stackSize unit R buf cap σ m) (hst : StackOk m stackSize)
    (hS : S ≤ stackSize) (hm : Mapped m.dmem (spawnHooksCell tb) 16) (hn : NoWrap (spawnHooksCell tb) 16)
    (hR : ∀ p, StdStatic tb p → ¬ R' p) : StdReady S σ tb R' m := by
  obtain ⟨⟨hsafe, hcall, -⟩, hstat, hobj, hMS, -⟩ := hE
  have hM : ∀ p, TlsCells tb cell off p → M p := hstat.2.2.2.2.2.2.2.2.2.2.2
  have hA := hsafe.2
  have hs : ∀ {r : BitVec 64 × Nat}, r ∈ imageRegions → 0 < r.2 → Apart r.1 r.2 (spawnHooksCell tb) 16 :=
    fun hr h0 ↦ spawnHooks_apart hsafe hMS hM hn hr h0
  refine ⟨fun r hr ↦ ?_, ?_, fun p hp ↦ ⟨fun h ↦ ?_, fun h ↦ ?_, hR p hp⟩⟩
  · rcases stdStatics_cases hr with ⟨n, hn, h⟩ | rfl
    · obtain ⟨h1, h2, h3, -⟩ := hsafe.1 _ h
      exact ⟨fun i hi ↦ h1 i (Nat.lt_of_lt_of_le hi hn), Nat.le_trans (Nat.add_le_add_left hn _) h2,
        fun l hl i hi h ↦ h3 l hl i hi (Nat.lt_of_lt_of_le h hn)⟩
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
    have key : ∀ {l : Label} {n : Nat}, (∃ t ∈ proverData, t.1 = l ∧ (t.2.map BinaryBridge.RelroItem.size).sum = n) →
        l ≠ dtorsKeyLabel → Apart (addrOf l) n (addrOf dtorsKeyLabel) 8 := fun hl h ↦
      apart_take (statics_apart hA hl (by decide +kernel) h) (Nat.le_refl _) (Nat.le_add_right 8 8)
    have a05 := key (l := spawnMinLabel) (n := 8) (by decide +kernel) (by decide +kernel)
    have a15 := key (l := threadIdCounterLabel) (n := 8) (by decide +kernel) (by decide +kernel)
    have a25 := key (l := minStackDlsymLabel) (n := 8) (by decide +kernel) (by decide +kernel)
    have a35 := key (l := envLockLabel) (n := 12) (by decide +kernel) (by decide +kernel)
    have a45 := key (l := statxStateLabel) (n := 1) (by decide +kernel) (by decide +kernel)
    have a5 := apart_take (hs dtorsKey_mem (Nat.succ_pos _)) (Nat.le_add_right 8 8) (Nat.le_refl 16)
    simp only [stdStatics, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      false_implies, implies_true, List.Pairwise.nil, and_true]
    exact ⟨⟨a01, a02, a03, a04, a05, hs spawnMin_mem (Nat.succ_pos _)⟩,
      ⟨a12, a13, a14, a15, hs threadIdCounter_mem (Nat.succ_pos _)⟩,
      ⟨a23, a24, a25, hs minStackDlsym_mem (Nat.succ_pos _)⟩, ⟨a34, a35, hs envLock_mem (Nat.succ_pos _)⟩,
      ⟨a45, hs statxState_mem (Nat.succ_pos _)⟩, a5⟩
  · have hc : CallObjects m stackSize unit R buf cap p := .inr (.inr (.inr (scratchRet_widen hst hS h)))
    rcases stdStatic_held hM hp with h' | h'
    · exact hobj p hc h'
    · exact hcall p h' hc
  · rcases stdStatic_held hM hp with h' | ⟨r, hr, hin⟩
    · exact (hMS p h').1 h
    · obtain ⟨i, hi, rfl⟩ := ProverAsm.Runtime.InRange.offset hin
      exact ((hsafe.1 r hr).2.2.2 i hi).1 h

/-- **`std`'s private statics keep their values across a call into the runtime** that may write `G`, a region off them:
none of their bytes is the runtime's, on the stack, or unmapped. A lookup of the environment is such a call: it takes
and releases `ENV_LOCK`, and its contract says that the word is as before. -/
theorem StdUsable.of_rtpost {rt : Runtime} {σ' : RtState} {G : BitVec 64 → Prop} {m' : MachineData}
    (h : StdUsable tb m.dmem) (hr : StdReady S σ tb G m) (hp : RtPost rt S σ σ' G m m') : StdUsable tb m'.dmem :=
  h.of_agree fun p hs ↦ hp.2.2.2.1 p (by
    obtain ⟨h1, h2, h3⟩ := hr.2.2 p hs
    rintro (h | h | h | h)
    · exact h2 h
    · exact h1 (Nat.lt_of_lt_of_le h (Nat.le_add_right _ _))
    · exact h3 h
    · obtain ⟨r, hr', hin⟩ := hs
      obtain ⟨i, hi, rfl⟩ := ProverAsm.Runtime.InRange.offset hin
      have hm := (hr.1 r hr').1 i hi
      rw [Option.isNone_iff_eq_none] at h
      rw [h] at hm
      exact Bool.false_ne_true hm)

/-- **`ENV_LOCK` at the entry**: free, and its 12 bytes off the call's objects (its stack among them), none of the
runtime's and in no live block. -/
theorem envLock_of_entry (hE : EntryImg tb cell off L M Lv stackSize unit R buf cap σ m) :
    ProverAsm.Runtime.WordAt m.dmem (addrOf envLockLabel) 4 0 ∧
      (Mapped m.dmem (addrOf envLockLabel) 12 ∧ NoWrap (addrOf envLockLabel) 12 ∧
        GotApart (addrOf envLockLabel) 12) ∧
      ∀ i < 12, ¬ CallObjects m stackSize unit R buf cap (addrOf envLockLabel + BitVec.ofNat 64 i) ∧
        ¬ σ.own (addrOf envLockLabel + BitVec.ofNat 64 i) ∧
        ∀ b ∈ σ.live, ¬ InRange b.1 b.2 (addrOf envLockLabel + BitVec.ofNat 64 i) := by
  obtain ⟨⟨hsafe, hcall, -⟩, hstat, -⟩ := hE
  obtain ⟨h1, h2, h3, h4⟩ := hsafe.1 _ envLock_mem
  exact ⟨hstat.2.2.2.2.2.2.1, ⟨h1, h2, h3⟩, fun i hi ↦
    ⟨hcall _ ⟨_, envLock_mem, ProverAsm.Runtime.inRange_add hi⟩, h4 i hi⟩⟩

/-- **`ENV_LOCK` at a lookup inside the call**, at `m'` with the runtime at `σ'`: the lock's bytes are as at the entry
`m`, the lookup's stack is within the call's, and the runtime took only its own memory, unmapped memory or a block live
at the entry that the call freed (a scratch line). -/
theorem envLockAt_of_entry {S' : Nat} {σ' : RtState} {m' : MachineData}
    (hE : EntryImg tb cell off L M Lv stackSize unit R buf cap σ m)
    (hd : ∀ i < 12, m'.dmem.get? (addrOf envLockLabel + BitVec.ofNat 64 i) =
      m.dmem.get? (addrOf envLockLabel + BitVec.ofNat 64 i))
    (hs : ∀ p, scratchRet m' S' p → CallObjects m stackSize unit R buf cap p)
    (ho : ∀ p, σ'.own p → σ.own p ∨ (m.dmem.get? p).isNone ∨ ∃ b ∈ σ.live, InRange b.1 b.2 p)
    (hR : ∀ i < 12, ¬ R' (addrOf envLockLabel + BitVec.ofNat 64 i)) : EnvLockAt S' σ' R' m' := by
  obtain ⟨hw, ⟨hm, hn, hg⟩, hoff⟩ := envLock_of_entry hE
  refine ⟨hw.of_agree fun i hi ↦ hd i (Nat.lt_of_lt_of_le hi (Nat.le_add_right 4 8)),
    fun i hi ↦ by rw [hd i hi]; exact hm i hi, hn, hg,
    fun i hi ↦ ⟨fun h ↦ (hoff i hi).1 (hs _ h), fun h ↦ ?_, hR i hi⟩⟩
  rcases ho _ h with h | h | ⟨b, hb, h⟩
  · exact (hoff i hi).2.1 h
  · have h1 := hm i hi
    rw [Option.isNone_iff_eq_none] at h
    rw [h] at h1
    exact Bool.false_ne_true h1
  · exact (hoff i hi).2.2 b hb h

/-- **`ENV_LOCK` is free after a call into the runtime** from a state where it is free and off what the call may write:
a lookup gives the lock back. -/
theorem EnvLockAt.kept {rt : Runtime} {σ' : RtState} {G : BitVec 64 → Prop} {m' : MachineData}
    (h : EnvLockAt S σ R' m) (hp : RtPost rt S σ σ' G m m') (hG : ∀ p, G p → R' p) :
    ProverAsm.Runtime.WordAt m'.dmem (addrOf envLockLabel) 4 0 :=
  h.1.of_agree fun i hi ↦ hp.2.2.2.1 _ (by
    have hi' : i < 12 := Nat.lt_of_lt_of_le hi (Nat.le_add_right 4 8)
    obtain ⟨h1, h2, h3⟩ := h.2.2.2.2 i hi'
    have hm := h.2.1 i hi'
    rintro (h' | h' | h' | h')
    · exact h2 h'
    · exact h1 (Nat.lt_of_lt_of_le h' (Nat.le_add_right _ _))
    · exact h3 (hG _ h')
    · rw [Option.isNone_iff_eq_none] at h'
      rw [h'] at hm
      exact Bool.false_ne_true hm)

/-! ## Off the regions a setup names -/

/-- Off another static of the program (`POOL`, `TOPOLOGY`, `GLOBAL_PANIC_COUNT`, …), of `n` bytes. -/
theorem stdStatic_not_data (hsafe : ImageSafe σ d) (hMS : StaticsMemSafe σ M) (hM : ∀ p, TlsCells tb cell off p → M p)
    {l : Label} {n : Nat} (hl : ∃ t ∈ proverData, t.1 = l ∧ (t.2.map BinaryBridge.RelroItem.size).sum = n)
    (hne : l ∉ [spawnMinLabel, threadIdCounterLabel, minStackDlsymLabel, envLockLabel, statxStateLabel,
      dtorsKeyLabel])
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
  obtain ⟨n0, n1, n2, n3, n4, n5⟩ := hne
  obtain ⟨r, hr, hin⟩ := hp
  simp only [stdStatics, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact key (n' := 8) (by decide +kernel) n0 hin
  · exact key (n' := 8) (by decide +kernel) n1 hin
  · exact key (n' := 8) (by decide +kernel) n2 hin
  · exact key (n' := 12) (by decide +kernel) n3 hin
  · exact key (n' := 1) (by decide +kernel) n4 hin
  · exact key (n' := 16) (by decide +kernel) n5 (Nat.lt_of_lt_of_le hin (Nat.le_add_right 8 8))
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
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact key (n := 8) (by decide +kernel) hin
  · exact key (n := 8) (by decide +kernel) hin
  · exact key (n := 8) (by decide +kernel) hin
  · exact key (n := 12) (by decide +kernel) hin
  · exact key (n := 1) (by decide +kernel) hin
  · exact key (n := 16) (by decide +kernel) (Nat.lt_of_lt_of_le hin (Nat.le_add_right 8 8))
  · rintro ⟨a, ha, hap⟩
    refine (hMS p (hM p (.inr (.inr (.inr (.inr hin)))))).2.2 ⟨a, ?_, hap⟩
    rcases List.mem_append.mp ha with ha | ha
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ha))
    · exact List.mem_append_left _ (List.mem_append_right _ ha)

omit [Kraken.Labels] in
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
  rcases stdStatics_cases hr with ⟨n, hn, h⟩ | rfl
  · exact (hMS p (hM p (.inr (.inr (.inr (.inl hk)))))).2.2 ⟨(r.1, n), h, Nat.lt_of_lt_of_le hin hn⟩
  · have h34 := List.pairwise_iff_getElem.mp hsafe.2.2.2.2 3 4 (by show 3 < 5; decide) (by show 4 < 5; decide)
      (by decide)
    exact h34 (p - tb) (inRange_sub_base hk) (inRange_sub_base hin)

end

end ProverAsm.Statement.X64

#guard_axioms ProverAsm.Statement.X64.stdIdle_of_image
#guard_axioms ProverAsm.Statement.X64.stdReady_of_entry
#guard_axioms ProverAsm.Statement.X64.StdUsable.of_rtpost
#guard_axioms ProverAsm.Statement.X64.envLock_of_entry
#guard_axioms ProverAsm.Statement.X64.envLockAt_of_entry
#guard_axioms ProverAsm.Statement.X64.EnvLockAt.kept
#guard_axioms ProverAsm.Statement.X64.stdStatic_not_data
#guard_axioms ProverAsm.Statement.X64.stdStatic_not_ro
#guard_axioms ProverAsm.Statement.X64.stdStatic_not_keys
