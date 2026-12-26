module

public import ProverAsm.EntryChain
public import ProverAsm.Heavy
public import ProverAsm.Runtime.Fragment
public import ProverAsm.Runtime.Mono

/-!
# std's private statics at an entry

The pool's two setups ask for the statics of std that they write (`topoStatics`, `spawnStatics`) apart from the rest
(`StaticsReady`) and, with values they accept (`StdUsable`). Both come from the end statements' premises:

- `stdIdle_of_image`: the statics as the image holds them (`Fresh`) and `SPAWN_HOOKS` as `.tdata` holds it give
  `StdIdle`, so `StdUsable`: how a fresh process meets `StaticsOk`'s clause for a pool that is not set up. A call that
  sets no pool up keeps it (`StdUsable.of_agree`, `StaticsOk.of_agree`, `StdUsable.of_rtpost` across a call into the
  runtime).
- `envLock_of_entry`: `ENV_LOCK` is free and off the call's objects, the pool set up or not: what a lookup of the
  environment asks (`EnvVarPre`). `envLockAt_of_entry` carries it to a lookup in the call, and `EnvLockAt.kept`
  gives the free lock after a call into the runtime, a lookup too.
- `spawnReady_of_entry`, `topoReady_of_entry`: `EntryImg` gives `StaticsReady` at every stack budget within the entry's.
  All the statics are the image's (`proverData`) but one of each list: `SPAWN_HOOKS` and `KEYS`, two of the dispatcher's
  thread-local cells (`staticsReady_mixed`).
- `stdStatic_not_data`, `stdStatic_not_ro`, `stdStatic_not_tls`: they are off the program's other statics, the
  read-only and relocated tables, and the dispatcher's other thread-local cells.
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

/-- **What the image gives**: `ENV_LOCK`, `DLSYM` and `MIN` as the image holds them, and `SPAWN_HOOKS` as `.tdata`
holds it (no hook, its state byte `1`), are idle. -/
theorem stdIdle_of_image (hE : Fresh d envLockLabel) (hD : Fresh d minStackDlsymLabel)
    (hM : Fresh d spawnMinLabel) (hS : BytesAt d (spawnHooksCell tb) [0, 0, 0, 0, 0, 0, 0, 0, 1]) : StdIdle tb d := by
  have h1 := hE.bytes (bs := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
    (List.mem_of_getElem? (i := 3) (by decide +kernel))
  have h2 := hD.bytes (bs := [1, 0, 0, 0, 0, 0, 0, 0]) (List.mem_of_getElem? (i := 15) (by decide +kernel))
  have h3 := hM.bytes (bs := [0, 0, 0, 0, 0, 0, 0, 0]) (List.mem_of_getElem? (i := 0) (by decide +kernel))
  refine ⟨wordAt_of_digits (by decide) fun i hi ↦ ?_, wordAt_of_digits (by decide) fun i hi ↦ ?_,
    wordAt_of_digits (by decide) fun i hi ↦ ?_, ⟨1, le_refl _, wordAt_of_digits (by decide) fun i hi ↦ ?_⟩,
    wordAt_of_digits (by decide) fun i hi ↦ ?_⟩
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
  · exact (h3 i hi).trans (congrArg some
      ((by decide +kernel : ∀ i (h : i < 8), ([0, 0, 0, 0, 0, 0, 0, 0] : List UInt8)[i]'h =
        UInt8.ofNat (0 / 256 ^ i)) i hi))

/-! ## Their places -/

/-- One of the dispatcher's thread-local cells is apart from every region of the image. -/
theorem tlsCell_apart (hsafe : ImageSafe σ d) (hMS : StaticsMemSafe σ M) (hM : ∀ p, TlsCells tb cell off p → M p)
    {c : BitVec 64 × Nat} (hc : ∀ p, InRange c.1 c.2 p → TlsCells tb cell off p) (hc0 : 0 < c.2) (hn : NoWrap c.1 c.2)
    {r : BitVec 64 × Nat} (hr : r ∈ imageRegions) (h0 : 0 < r.2) : Apart r.1 r.2 c.1 c.2 := by
  have w := (hsafe.1 r hr).2.1
  have key : ∀ p, InRange r.1 r.2 p → ¬ InRange c.1 c.2 p := fun p hp hs ↦
    (hMS p (hM p (hc p hs))).2.2 ⟨r, hr, hp⟩
  unfold Apart
  refine Classical.byContradiction fun hna ↦ ?_
  rcases Nat.le_total r.1.toNat c.1.toNat with h | h
  · exact key _ ((NativeRustcX64.Sym.inRange_iff w).mpr ⟨h, by omega⟩)
      ((NativeRustcX64.Sym.inRange_iff hn).mpr ⟨Nat.le_refl _, by omega⟩)
  · exact key _ ((NativeRustcX64.Sym.inRange_iff w).mpr ⟨Nat.le_refl _, by omega⟩)
      ((NativeRustcX64.Sym.inRange_iff hn).mpr ⟨h, by omega⟩)

/-- The region of a static. -/
@[expose] def staticAt (l : Label × Nat) : BitVec 64 × Nat := (addrOf l.1, l.2)

/-- The labels `ls` are distinct statics of the image, each with its size, of a byte or more. -/
@[expose] def ImageStatics (ls : List (Label × Nat)) : Prop :=
  (∀ l ∈ ls, (∃ t ∈ proverData, t.1 = l.1 ∧ (t.2.map BinaryBridge.RelroItem.size).sum = l.2) ∧ 0 < l.2) ∧
    ls.Pairwise fun l l' ↦ l.1 ≠ l'.1

/-- **Statics of the image and one of the dispatcher's thread-local cells `c` are ready for a setup** (`StaticsReady`),
at the entry, off any bytes `R'` they do not meet. -/
theorem staticsReady_mixed {A B : List (Label × Nat)} {c : BitVec 64 × Nat}
    (hE : EntryImg tb cell off L M Lv stackSize unit R buf cap σ m) (hst : StackOk m stackSize) (hS : S ≤ stackSize)
    (hAB : ImageStatics (A ++ B)) (hc : ∀ p, InRange c.1 c.2 p → TlsCells tb cell off p) (hc0 : 0 < c.2)
    (hm : Mapped m.dmem c.1 c.2) (hn : NoWrap c.1 c.2)
    (hR : ∀ p, InStatics (A.map staticAt ++ c :: B.map staticAt) p → ¬ R' p) :
    StaticsReady S σ (A.map staticAt ++ c :: B.map staticAt) R' m := by
  obtain ⟨⟨hsafe, hcall, -⟩, hstat, hobj, hMS, -⟩ := hE
  have hM : ∀ p, TlsCells tb cell off p → M p := hstat.2.2.2.2.2.2.2.2.2.2.2
  have himg : ∀ l ∈ A ++ B, staticAt l ∈ imageRegions := fun l hl ↦ static_mem_image (hAB.1 l hl).1
  have hcase : ∀ r ∈ A.map staticAt ++ c :: B.map staticAt, r ∈ imageRegions ∨ r = c := fun r hr ↦ by
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hr
      exact .inl (himg l (List.mem_append_left _ hl))
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact .inr rfl
      · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hr
        exact .inl (himg l (List.mem_append_right _ hl))
  have hap : ∀ l ∈ A ++ B, Apart (staticAt l).1 (staticAt l).2 c.1 c.2 := fun l hl ↦
    tlsCell_apart hsafe hMS hM hc hc0 hn (himg l hl) (hAB.1 l hl).2
  have hpw : (A ++ B).Pairwise fun l l' ↦ Apart (staticAt l).1 (staticAt l).2 (staticAt l').1 (staticAt l').2 :=
    hAB.2.imp_of_mem fun hl hl' h ↦ statics_apart hsafe.2 (hAB.1 _ hl).1 (hAB.1 _ hl').1 h
  obtain ⟨pA, pB, pAB⟩ := List.pairwise_append.mp hpw
  refine ⟨fun r hr ↦ ?_, List.pairwise_append.mpr ⟨List.pairwise_map.mpr pA, List.pairwise_cons.mpr
    ⟨fun r hr ↦ ?_, List.pairwise_map.mpr pB⟩, fun r hr r' hr' ↦ ?_⟩, fun r hr p hp ↦ ?_⟩
  · rcases hcase r hr with h | rfl
    · obtain ⟨h1, h2, h3, -⟩ := hsafe.1 _ h
      exact ⟨h1, h2, h3⟩
    · exact ⟨hm, hn, hMS.gotApart fun p hp ↦ hM p (hc p hp)⟩
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hr
    exact Or.symm (hap l (List.mem_append_right _ hl))
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hr
    rcases List.mem_cons.mp hr' with rfl | hr'
    · exact hap l (List.mem_append_left _ hl)
    · obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hr'
      exact pAB l hl l' hl'
  · have hheld : M p ∨ InRegions imageRegions p := (hcase r hr).elim (fun h ↦ .inr ⟨r, h, hp⟩) fun h ↦
      .inl (hM p (hc p (h ▸ hp)))
    refine ⟨fun h ↦ ?_, fun h ↦ ?_, hR p ⟨r, hr, hp⟩⟩
    · have hco : CallObjects m stackSize unit R buf cap p := .inr (.inr (.inr (scratchRet_widen hst hS h)))
      exact hheld.elim (hobj p hco) fun h' ↦ hcall p h' hco
    · exact hheld.elim (fun h' ↦ (hMS p h').1 h) fun h' ↦ (image_byte hsafe h').2.1 h

/-- The image's statics that the pool's setup writes, before and after `SPAWN_HOOKS` in `spawnStatics`. -/
@[expose] def spawnFirst : List (Label × Nat) := [(spawnMinLabel, 8), (minStackDlsymLabel, 8), (envLockLabel, 12)]

/-- The image's statics that `TOPOLOGY`'s setup writes, before and after `KEYS` in `topoStatics`. -/
@[expose] def topoFirst : List (Label × Nat) := [(envLockLabel, 12), (statxStateLabel, 1)]
@[expose] def topoLast : List (Label × Nat) :=
  [(osFunctionsLabel, 8), (hrkDevice, 8), (hrkAvail, 1), (hrkInsecure, 1)]

theorem spawnStatics_eq :
    spawnStatics tb = spawnFirst.map staticAt ++ (spawnHooksCell tb, 16) :: startStatics.map staticAt :=
  rfl

theorem topoStatics_eq :
    topoStatics tb = topoFirst.map staticAt ++ (keysCell tb, keysBytes) :: topoLast.map staticAt :=
  rfl

omit [Kraken.Labels] in
theorem spawn_image : ImageStatics (spawnFirst ++ startStatics) :=
  ⟨by decide +kernel, by decide +kernel⟩

omit [Kraken.Labels] in
theorem topo_image : ImageStatics (topoFirst ++ topoLast) := ⟨by decide +kernel, by decide +kernel⟩

/-- **The statics that the pool's setup writes are ready for it** at the entry, off any bytes `R'` they do not meet. -/
theorem spawnReady_of_entry (hE : EntryImg tb cell off L M Lv stackSize unit R buf cap σ m) (hst : StackOk m stackSize)
    (hS : S ≤ stackSize) (hm : Mapped m.dmem (spawnHooksCell tb) 16) (hn : NoWrap (spawnHooksCell tb) 16)
    (hR : ∀ p, InStatics (spawnStatics tb) p → ¬ R' p) : StaticsReady S σ (spawnStatics tb) R' m := by
  rw [spawnStatics_eq] at hR ⊢
  exact staticsReady_mixed hE hst hS spawn_image (fun _ h ↦ .inr (.inr (.inr (.inr h)))) (Nat.succ_pos _) hm hn hR

/-- **The statics that `TOPOLOGY`'s setup writes are ready for it** at the entry, off any bytes `R'` they do not
meet. -/
theorem topoReady_of_entry (hE : EntryImg tb cell off L M Lv stackSize unit R buf cap σ m) (hst : StackOk m stackSize)
    (hS : S ≤ stackSize) (hR : ∀ p, InStatics (topoStatics tb) p → ¬ R' p) :
    StaticsReady S σ (topoStatics tb) R' m := by
  have hk := hE.2.1.2.2.2.2.2.2.2.2.2
  rw [topoStatics_eq] at hR ⊢
  exact staticsReady_mixed hE hst hS topo_image (fun _ h ↦ .inr (.inr (.inr (.inl h)))) (Nat.succ_pos _) hk.1 hk.2.1 hR

/-- **`std`'s private statics keep their values across a call into the runtime** that may write `G`, a region off them:
none of their bytes is the runtime's, on the stack, or unmapped. A lookup of the environment is such a call: it takes
and releases `ENV_LOCK`, and its contract says that the word is as before. -/
theorem StdUsable.of_rtpost {rt : Runtime} {σ' : RtState} {G : BitVec 64 → Prop} {m' : MachineData}
    (h : StdUsable tb m.dmem) (hr : StaticsReady S σ (spawnStatics tb) G m) (ht : StaticsReady S σ (topoStatics tb) G m)
    (hp : RtPost rt S σ σ' G m m') : StdUsable tb m'.dmem := by
  have key : ∀ {rs : List (BitVec 64 × Nat)}, StaticsReady S σ rs G m → ∀ p, InStatics rs p →
      m'.dmem.get? p = m.dmem.get? p := fun hr p ⟨r, hr', hin⟩ ↦ hp.2.2.2.1 p (by
    obtain ⟨h1, h2, h3⟩ := hr.2.2 r hr' p hin
    rintro (h | h | h | h)
    · exact h2 h
    · exact h1 (Nat.lt_of_lt_of_le h (Nat.le_add_right _ _))
    · exact h3 h
    · obtain ⟨i, hi, rfl⟩ := ProverAsm.Runtime.InRange.offset hin
      have hm := (hr.1 r hr').1 i hi
      rw [Option.isNone_iff_eq_none] at h
      rw [h] at hm
      exact Bool.false_ne_true hm)
  exact h.of_agree fun p hs ↦ hs.elim (key hr p) (key ht p)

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

/-- A byte of the statics that the setups write: of one of the image's, or of `SPAWN_HOOKS` or `KEYS`. -/
theorem stdStatic_cases {p : BitVec 64} (hp : InStatics (spawnStatics tb) p ∨ InStatics (topoStatics tb) p) :
    (∃ l ∈ (spawnFirst ++ startStatics) ++ (topoFirst ++ topoLast), InRange (addrOf l.1) l.2 p) ∨
      InRange (spawnHooksCell tb) 16 p ∨ InRange (keysCell tb) keysBytes p := by
  have key : ∀ {A B : List (Label × Nat)} {c : BitVec 64 × Nat}, InStatics (A.map staticAt ++ c :: B.map staticAt) p →
      (∃ l ∈ A ++ B, InRange (addrOf l.1) l.2 p) ∨ InRange c.1 c.2 p := by
    rintro A B c ⟨r, hr, hin⟩
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hr
      exact .inl ⟨l, List.mem_append_left _ hl, hin⟩
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact .inr hin
      · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hr
        exact .inl ⟨l, List.mem_append_right _ hl, hin⟩
  rcases hp with hp | hp
  · rw [spawnStatics_eq] at hp
    exact (key hp).imp (fun ⟨l, hl, h⟩ ↦ ⟨l, List.mem_append_left _ hl, h⟩) .inl
  · rw [topoStatics_eq] at hp
    exact (key hp).imp (fun ⟨l, hl, h⟩ ↦ ⟨l, List.mem_append_right _ hl, h⟩) .inr

omit [Kraken.Labels] in
theorem stdStatic_static {l : Label × Nat} (hl : l ∈ (spawnFirst ++ startStatics) ++ (topoFirst ++ topoLast)) :
    ∃ t ∈ proverData, t.1 = l.1 ∧ (t.2.map BinaryBridge.RelroItem.size).sum = l.2 :=
  (List.mem_append.mp hl).elim (fun h ↦ (spawn_image.1 l h).1) fun h ↦ (topo_image.1 l h).1

/-- Off another static of the program (`POOL`, `TOPOLOGY`, `GLOBAL_PANIC_COUNT`, …), of `n` bytes. -/
theorem stdStatic_not_data (hsafe : ImageSafe σ d) (hMS : StaticsMemSafe σ M) (hM : ∀ p, TlsCells tb cell off p → M p)
    {l : Label} {n : Nat} (hl : ∃ t ∈ proverData, t.1 = l ∧ (t.2.map BinaryBridge.RelroItem.size).sum = n)
    (hne : ∀ l' ∈ (spawnFirst ++ startStatics) ++ (topoFirst ++ topoLast), l ≠ l'.1)
    {p : BitVec 64} (hp : InStatics (spawnStatics tb) p ∨ InStatics (topoStatics tb) p) :
    ¬ InRange (addrOf l) n p := by
  intro h2
  have himg := (⟨_, static_mem_image hl, h2⟩ : InRegions imageRegions p)
  rcases stdStatic_cases hp with ⟨l', hl', h1⟩ | h | h
  · have ha := statics_apart hsafe.2 hl (stdStatic_static hl') (hne l' hl')
    have h1 := (NativeRustcX64.Sym.inRange_iff (hsafe.1 _ (static_mem_image (stdStatic_static hl'))).2.1).mp h1
    have h2 := (NativeRustcX64.Sym.inRange_iff (hsafe.1 _ (static_mem_image hl)).2.1).mp h2
    unfold Apart at ha
    simp only at h1 h2
    omega
  · exact (hMS p (hM p (.inr (.inr (.inr (.inr h)))))).2.2 himg
  · exact (hMS p (hM p (.inr (.inr (.inr (.inl h)))))).2.2 himg

/-- Off the read-only and the relocated tables (the setups' `Once` vtables among them). -/
theorem stdStatic_not_ro (hsafe : ImageSafe σ d) (hMS : StaticsMemSafe σ M) (hM : ∀ p, TlsCells tb cell off p → M p)
    {p : BitVec 64} (hp : InStatics (spawnStatics tb) p ∨ InStatics (topoStatics tb) p) :
    ¬ InRegions (tableRegions proverRodata ++ relroRegions proverRelro) p := by
  rintro ⟨a, ha, hap⟩
  have himg : InRegions imageRegions p := by
    refine ⟨a, ?_, hap⟩
    rcases List.mem_append.mp ha with ha | ha
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ha))
    · exact List.mem_append_left _ (List.mem_append_right _ ha)
  rcases stdStatic_cases hp with ⟨l, hl, h⟩ | h | h
  · obtain ⟨t, ht, h1, h2⟩ := stdStatic_static hl
    have hb : InRegions (relroRegions proverData) p := by
      refine ⟨_, List.mem_map_of_mem (f := fun t : Label × List BinaryBridge.RelroItem ↦
        ((Kraken.label! t.1).toBitVec, (t.2.map BinaryBridge.RelroItem.size).sum)) ht, ?_⟩
      show InRange (addrOf t.1) (t.2.map BinaryBridge.RelroItem.size).sum p
      rw [h1, h2]
      exact h
    obtain ⟨b, hb, hbp⟩ := hb
    rcases List.mem_append.mp ha with ha | ha
    · exact hsafe.2.1 p ⟨a, ha, hap⟩ ⟨b, List.mem_append_right _ hb, hbp⟩
    · exact hsafe.2.2.1 p ⟨a, List.mem_append_right _ ha, hap⟩ ⟨b, hb, hbp⟩
  · exact (hMS p (hM p (.inr (.inr (.inr (.inr h)))))).2.2 himg
  · exact (hMS p (hM p (.inr (.inr (.inr (.inl h)))))).2.2 himg

omit [Kraken.Labels] in
/-- A byte of a thread-local at `tb + o` is a byte of its offset's range in the block. -/
theorem inRange_sub_base {o p : BitVec 64} {n : Nat} (h : InRange (tb + o) n p) : InRange o n (p - tb) := by
  unfold InRange at h ⊢
  rwa [BitVec.sub_sub]

/-- Off the dispatcher's `SCRATCH` cell, `WORKER_ID` and `IN_TASK`, by the link's places of the five in the block. -/
theorem stdStatic_not_tls (hsafe : ImageSafe σ d) (hMS : StaticsMemSafe σ M)
    (hM : ∀ p, TlsCells tb (hostWorkerCell tb) hostScratchOff p → M p) {p : BitVec 64}
    (hp : InStatics (spawnStatics tb) p ∨ InStatics (topoStatics tb) p) :
    ¬ (InRange (scratchCell tb hostScratchOff) scratchCellBytes p ∨ InRange (hostWorkerCell tb) 8 p ∨
      InRange (tb + addrOf inTaskDtpoffLabel) 1 p) := by
  intro hq
  have hT : TlsCells tb (hostWorkerCell tb) hostScratchOff p := hq.imp_right (Or.imp_right .inl)
  -- the byte's place in the block, for each of the three
  have hq' : InRange (addrOf scratchDtpoffLabel) scratchCellBytes (p - tb) ∨
      InRange (addrOf workerIdDtpoffLabel) 8 (p - tb) ∨ InRange (addrOf inTaskDtpoffLabel) 1 (p - tb) := by
    rcases hq with h | h | h
    · unfold scratchCell hostScratchOff at h
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at h
      exact .inl (inRange_sub_base h)
    · exact .inr (.inl (inRange_sub_base h))
    · exact .inr (.inr (inRange_sub_base h))
  have hpw := hsafe.2.2.2.2
  unfold tlsCellOffs at hpw
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hpw
  obtain ⟨⟨-, -, s3, s4⟩, ⟨-, w3, w4⟩, ⟨t3, t4⟩, -⟩ := hpw
  rcases stdStatic_cases hp with ⟨l, hl, h⟩ | h | h
  · exact (hMS p (hM p hT)).2.2 ⟨_, static_mem_image (stdStatic_static hl), h⟩
  · have h := inRange_sub_base h
    exact hq'.elim (fun hq ↦ s4 _ hq h) fun hq ↦ hq.elim (fun hq ↦ w4 _ hq h) fun hq ↦ t4 _ hq h
  · have h := inRange_sub_base h
    exact hq'.elim (fun hq ↦ s3 _ hq h) fun hq ↦ hq.elim (fun hq ↦ w3 _ hq h) fun hq ↦ t3 _ hq h

end

end ProverAsm.Statement.X64

#guard_axioms ProverAsm.Statement.X64.stdIdle_of_image
#guard_axioms ProverAsm.Statement.X64.spawnReady_of_entry
#guard_axioms ProverAsm.Statement.X64.topoReady_of_entry
#guard_axioms ProverAsm.Statement.X64.StdUsable.of_rtpost
#guard_axioms ProverAsm.Statement.X64.envLock_of_entry
#guard_axioms ProverAsm.Statement.X64.envLockAt_of_entry
#guard_axioms ProverAsm.Statement.X64.EnvLockAt.kept
#guard_axioms ProverAsm.Statement.X64.stdStatic_not_data
#guard_axioms ProverAsm.Statement.X64.stdStatic_not_ro
#guard_axioms ProverAsm.Statement.X64.stdStatic_not_tls
