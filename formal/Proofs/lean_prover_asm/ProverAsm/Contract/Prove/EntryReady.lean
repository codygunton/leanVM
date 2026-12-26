module

public import ProverAsm.Contract.Prove.Dispatch
public import ProverAsm.Contract.Prove.RoImage
public import ProverAsm.Layout.FillJob.Inv
public import ProverAsm.StdEntry

/-!
# What the pool's setups read and write, at a call of an entry

A pool that is not set up is set up by the call, so the pool's state (`PoolEnv.Down`) holds what the two setups ask of
std's statics and of the loaded image (`SetupReady`, `StdHeld`); a pool that is set up holds the memory that its
threads may write (`PoolEnv.ThreadsOk`). Here all three come from the end statements' premises:

- `stdStatic_off_reads`: the statics that a setup writes are off every byte that the environment reads
  (`ProveUninitReads`);
- `setupReady_of_entry`, `stdHeld_of_entry`: `SetupReady` and `StdHeld`;
- `threadsOk_of_entry`: `PoolEnv.ThreadsOk`.
-/

namespace ProverAsm.Contract.Prove

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.X64 ProverAsm.Statement.Build.X64

public section

/-- The statics of the image that `TOPOLOGY`'s setup keeps and the pool's setup writes. -/
private abbrev keptImage : List (Label × Nat) := [(spawnMinLabel, 8), (minStackDlsymLabel, 8)]

private theorem kept_image : ∀ l ∈ keptImage,
    (∃ t ∈ proverData, t.1 = l.1 ∧ (t.2.map BinaryBridge.RelroItem.size).sum = l.2) ∧ 0 < l.2 := by
  decide +kernel

private theorem topo_kept_names : ∀ l ∈ topoFirst ++ topoLast, ∀ l' ∈ keptImage, l.1 ≠ l'.1 := by
  decide +kernel

private theorem setupIndex_mem : ∀ l ∈ setupTlsIndexes, l ∈ tlsIndexSyms := by
  decide +kernel

/-- Two regions without a common byte are apart. -/
private theorem apart_of_bytes {a b : BitVec 64} {n k : Nat} (ha : NoWrap a n) (hb : NoWrap b k) (hn : 0 < n)
    (hk : 0 < k) (key : ∀ p, InRange a n p → ¬ InRange b k p) : Apart a n b k := by
  unfold Apart
  refine Classical.byContradiction fun hna ↦ ?_
  rcases Nat.le_total a.toNat b.toNat with h | h
  · exact key _ ((NativeRustcX64.Sym.inRange_iff ha).mpr ⟨h, by omega⟩)
      ((NativeRustcX64.Sym.inRange_iff hb).mpr ⟨Nat.le_refl _, by omega⟩)
  · exact key _ ((NativeRustcX64.Sym.inRange_iff ha).mpr ⟨Nat.le_refl _, by omega⟩)
      ((NativeRustcX64.Sym.inRange_iff hb).mpr ⟨h, by omega⟩)

/-- The one byte of a region of one byte. -/
private theorem eq_of_inRange_one {a p : BitVec 64} (h : InRange a 1 p) : p = a := by
  have h0 : (p - a).toNat = 0 := Nat.lt_one_iff.mp h
  have e : a + BitVec.ofNat 64 (p - a).toNat = p := ProverAsm.Runtime.eq_add_off
  rw [h0] at e
  exact e.symm.trans (BitVec.add_zero a)

variable [Kraken.Labels] {σ : RtState} {m : MachineData} {d : DataMem} {tb cell : BitVec 64} {off T : Nat}
  {M : BitVec 64 → Prop} {pool wp : BitVec 64} {sc : Scratches} {p : BitVec 64}

/-! ## The bytes of std's statics -/

private theorem data_sub (h : InRegions (relroRegions proverData) p) : InRegions imageRegions p :=
  h.imp fun _ h ↦ ⟨List.mem_append_right _ h.1, h.2⟩

/-- A byte of std's statics that a setup writes is a static's of the image, or the dispatcher's `SPAWN_HOOKS`' or
`KEYS`'. -/
private theorem stdStatic_split (hp : InStatics (spawnStatics tb) p ∨ InStatics (topoStatics tb) p) :
    InRegions (relroRegions proverData) p ∨ InRange (spawnHooksCell tb) 16 p ∨ InRange (keysCell tb) keysBytes p :=
  (stdStatic_cases hp).imp_left fun ⟨l, hl, h⟩ ↦ by
    obtain ⟨t, ht, h1, h2⟩ := stdStatic_static hl
    refine ⟨_, List.mem_map_of_mem (f := fun t : Label × List BinaryBridge.RelroItem ↦
      ((Kraken.label! t.1).toBitVec, (t.2.map BinaryBridge.RelroItem.size).sum)) ht, ?_⟩
    show InRange (addrOf t.1) (t.2.map BinaryBridge.RelroItem.size).sum p
    rw [h1, h2]
    exact h

private theorem cells_mem (hM : ∀ p, TlsCells tb cell off p → M p)
    (h : InRange (spawnHooksCell tb) 16 p ∨ InRange (keysCell tb) keysBytes p) : M p :=
  hM p (h.elim (fun h ↦ .inr (.inr (.inr (.inr h)))) fun h ↦ .inr (.inr (.inr (.inl h))))

/-- Std's statics are off any bytes `X` of the image that are no static's. -/
private theorem stdStatic_off {X : BitVec 64 → Prop} (hMS : StaticsMemSafe σ M)
    (hM : ∀ p, TlsCells tb cell off p → M p) (hi : X p → InRegions imageRegions p)
    (hd : X p → ¬ InRegions (relroRegions proverData) p)
    (hp : InStatics (spawnStatics tb) p ∨ InStatics (topoStatics tb) p) : ¬ X p := fun hx ↦
  (stdStatic_split hp).elim (hd hx) fun h ↦ (hMS p (cells_mem hM h)).2.2 (hi hx)

private theorem imageRo_sub (h : InRegions imageRo p) : InRegions imageRegions p :=
  h.imp fun _ h ↦ ⟨imageRo_mem h.1, h.2⟩

/-- The image's read-only part is off its statics; for the `tls_index`es this is the loader's fact `hTI`. -/
private theorem imageRo_not_data (hI : ImageSafe σ d)
    (hTI : ∀ p, InRegions (tlsIndexRegions (tlsIndexSyms.map addrOf)) p →
      ¬ InRegions (relroRegions proverData) p)
    (h : InRegions imageRo p) : ¬ InRegions (relroRegions proverData) p := fun ⟨b, hb, hbp⟩ ↦ by
  obtain ⟨r, hr, hp⟩ := h
  rcases List.mem_append.mp hr with hr | hr
  · rcases List.mem_append.mp hr with hr | hr
    · exact hTI p ⟨r, hr, hp⟩ ⟨b, hb, hbp⟩
    · exact hI.2.1 p ⟨r, hr, hp⟩ ⟨b, List.mem_append_right _ hb, hbp⟩
  · exact hI.2.2.1 p ⟨r, List.mem_append_right _ hr, hp⟩ ⟨b, hb, hbp⟩

/-- **The statics that a setup writes are off what the environment reads without a pool** (`ProveUninitReads`). -/
theorem stdStatic_off_reads (hI : ImageSafe σ d) (hMS : StaticsMemSafe σ M)
    (hM : ∀ p, TlsCells tb cell off p → M p)
    (hTl : ∀ b ∈ σ.live, ∀ p, InRange b.1 b.2 p → ¬ TlsCells tb cell off p)
    (hTI : ∀ p, InRegions (tlsIndexRegions (tlsIndexSyms.map addrOf)) p →
      ¬ InRegions (relroRegions proverData) p)
    (hcell : cell = hostWorkerCell tb) (hoff : off = hostScratchOff) (h0 : sc.tbs 0 = tb) (ho : sc.off = off)
    (hlive : 0 < (sc.lines 0).2 → lineBlock (sc.lines 0) ∈ σ.live) (hg : GPowTablesAt σ d)
    (hp : InStatics (spawnStatics tb) p ∨ InStatics (topoStatics tb) p) : ¬ ProveUninitReads cell tb sc d p := by
  have hlv : ∀ b ∈ σ.live, ¬ InRange b.1 b.2 p := fun b hb h ↦ (stdStatic_split hp).elim
    (fun hd ↦ (image_byte hI (data_sub hd)).2.2.2 b hb h) fun hc ↦ hTl b hb p h
      (hc.elim (fun h ↦ .inr (.inr (.inr (.inr h)))) fun h ↦ .inr (.inr (.inr (.inl h))))
  subst hcell hoff
  have hcells := stdStatic_not_tls hI hMS hM hp
  rintro (h | h | h | h | h | ⟨r, hr, h⟩ | h | ⟨b, hb, h⟩ | ⟨r, hr, h⟩)
  · exact stdStatic_not_data hI hMS hM (l := topologyLabel) (n := 24) (by decide +kernel) (by decide +kernel) hp h
  · exact stdStatic_not_data hI hMS hM (l := poolLabel) (n := 16) (by decide +kernel) (by decide +kernel) hp h
  · exact stdStatic_not_data hI hMS hM (l := globalPanicCountLabel) (n := 8) (by decide +kernel)
      (by decide +kernel) hp h
  · exact hcells (.inr (.inl h))
  · exact hcells (.inr (.inr h))
  · obtain ⟨i, hi, hr⟩ := List.mem_flatMap.mp hr
    obtain rfl : i = 0 := Nat.lt_one_iff.mp (List.mem_range.mp hi)
    rcases List.mem_cons.mp hr with rfl | hr
    · have h' : InRange (scratchCell (sc.tbs 0) sc.off) scratchCellBytes p := h
      rw [h0, ho] at h'
      exact hcells (.inl h')
    · obtain rfl := List.mem_singleton.mp hr
      rcases Nat.eq_zero_or_pos (sc.lines 0).2 with hz | hz
      · have h' : (p - (sc.lines 0).1).toNat < lineBytes * (sc.lines 0).2 := h
        rw [hz, Nat.mul_zero] at h'
        exact Nat.not_lt_zero _ h'
      · exact hlv _ (hlive hz) h
  · exact stdStatic_not_data hI hMS hM (l := gPowTablesLabel) (n := 56) (by decide +kernel) (by decide +kernel) hp h
  · exact hlv b (ProverAsm.Contract.Layout.gPowBlocks_live hg.2 b hb) h
  · rcases List.mem_append.mp (proveRo_host r hr).2 with hr | hr
    · exact stdStatic_off (X := InRegions imageRo) hMS hM imageRo_sub (imageRo_not_data hI hTI) hp ⟨r, hr, h⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact stdStatic_not_data hI hMS hM (l := globalPanicCountLabel) (n := 8) (by decide +kernel)
          (by decide +kernel) hp h
      · exact stdStatic_not_data hI hMS hM (l := gPowTablesLabel) (n := 56) (by decide +kernel)
          (by decide +kernel) hp h

/-! ## The setups' lists -/

/-- The statics of one setup are pairwise apart: the image's by the link, the one thread-local cell `c` from them. -/
private theorem mixed_pairwise {A B : List (Label × Nat)} {c : BitVec 64 × Nat} (hI : ImageSafe σ d)
    (hMS : StaticsMemSafe σ M) (hM : ∀ p, TlsCells tb cell off p → M p) (hAB : ImageStatics (A ++ B))
    (hc : ∀ p, InRange c.1 c.2 p → TlsCells tb cell off p) (hc0 : 0 < c.2) (hn : NoWrap c.1 c.2) :
    (A.map staticAt ++ c :: B.map staticAt).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 := by
  have hap : ∀ l ∈ A ++ B, Apart (staticAt l).1 (staticAt l).2 c.1 c.2 := fun l hl ↦
    tlsCell_apart hI hMS hM hc hc0 hn (static_mem_image (hAB.1 l hl).1) (hAB.1 l hl).2
  have hpw : (A ++ B).Pairwise fun l l' ↦ Apart (staticAt l).1 (staticAt l).2 (staticAt l').1 (staticAt l').2 :=
    hAB.2.imp_of_mem fun hl hl' h ↦ statics_apart hI.2 (hAB.1 _ hl).1 (hAB.1 _ hl').1 h
  obtain ⟨pA, pB, pAB⟩ := List.pairwise_append.mp hpw
  refine List.pairwise_append.mpr ⟨List.pairwise_map.mpr pA, List.pairwise_cons.mpr
    ⟨fun r hr ↦ ?_, List.pairwise_map.mpr pB⟩, fun r hr r' hr' ↦ ?_⟩
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hr
    exact Or.symm (hap l (List.mem_append_right _ hl))
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hr
    rcases List.mem_cons.mp hr' with rfl | hr'
    · exact hap l (List.mem_append_left _ hl)
    · obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hr'
      exact pAB l hl l' hl'

/-- `KEYS` and `SPAWN_HOOKS` are apart in the dispatcher's block. -/
private theorem keys_apart_hooks (hI : ImageSafe σ d) (hkn : NoWrap (keysCell tb) keysBytes)
    (hhn : NoWrap (spawnHooksCell tb) 16) : Apart (keysCell tb) keysBytes (spawnHooksCell tb) 16 := by
  have hpw : [(addrOf scratchDtpoffLabel, scratchCellBytes), (addrOf workerIdDtpoffLabel, 8),
      (addrOf inTaskDtpoffLabel, 1), (addrOf keysDtpoffLabel, keysBytes),
      (addrOf spawnHooksDtpoffLabel, 16)].Pairwise
        fun a b ↦ ∀ p, InRange a.1 a.2 p → ¬ InRange b.1 b.2 p := hI.2.2.2.2
  have hk := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp
    (List.pairwise_cons.mp hpw).2).2).2).1 _ (List.mem_singleton_self _)
  exact apart_of_bytes hkn hhn (by decide) (by decide) fun q hq hq' ↦
    hk _ (inRange_sub_base hq) (inRange_sub_base hq')

/-- **`TOPOLOGY`'s setup writes statics that are apart from each other and from those it keeps.** -/
private theorem topo_kept_pairwise (hI : ImageSafe σ d) (hMS : StaticsMemSafe σ M)
    (hM : ∀ p, TlsCells tb cell off p → M p) (hkn : NoWrap (keysCell tb) keysBytes)
    (hhn : NoWrap (spawnHooksCell tb) 16) :
    (topoStatics tb ++ topoKeptStatics tb).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 := by
  have hk : ∀ p, InRange (keysCell tb) keysBytes p → TlsCells tb cell off p := fun _ h ↦
    .inr (.inr (.inr (.inl h)))
  have hh : ∀ p, InRange (spawnHooksCell tb) 16 p → TlsCells tb cell off p := fun _ h ↦
    .inr (.inr (.inr (.inr h)))
  -- a static of the image against the two cells
  have imgH : ∀ l : Label × Nat, (∃ t ∈ proverData, t.1 = l.1 ∧
      (t.2.map BinaryBridge.RelroItem.size).sum = l.2) ∧ 0 < l.2 →
      Apart (addrOf l.1) l.2 (spawnHooksCell tb) 16 := fun l hl ↦
    tlsCell_apart (c := (spawnHooksCell tb, 16)) hI hMS hM hh (show 0 < 16 by decide) hhn (static_mem_image hl.1) hl.2
  have imgK : ∀ l : Label × Nat, (∃ t ∈ proverData, t.1 = l.1 ∧
      (t.2.map BinaryBridge.RelroItem.size).sum = l.2) ∧ 0 < l.2 →
      Apart (addrOf l.1) l.2 (keysCell tb) keysBytes := fun l hl ↦
    tlsCell_apart (c := (keysCell tb, keysBytes)) hI hMS hM hk (show 0 < keysBytes by decide) hkn
      (static_mem_image hl.1) hl.2
  have k1 := kept_image (spawnMinLabel, 8) List.mem_cons_self
  have k2 := kept_image (minStackDlsymLabel, 8) (List.mem_cons_of_mem _ List.mem_cons_self)
  have himg : ∀ l ∈ topoFirst ++ topoLast, ∀ r' ∈ topoKeptStatics tb, Apart (addrOf l.1) l.2 r'.1 r'.2 :=
    fun l hl r' hr' ↦ by
      unfold topoKeptStatics at hr'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl | rfl
      · exact statics_apart hI.2 (topo_image.1 l hl).1 k1.1 (topo_kept_names l hl _ List.mem_cons_self)
      · exact statics_apart hI.2 (topo_image.1 l hl).1 k2.1
          (topo_kept_names l hl _ (List.mem_cons_of_mem _ List.mem_cons_self))
      · exact imgH l (topo_image.1 l hl)
  refine List.pairwise_append.mpr ⟨?_, ?_, fun r hr r' hr' ↦ ?_⟩
  · rw [topoStatics_eq]
    exact mixed_pairwise hI hMS hM topo_image hk (show 0 < keysBytes by decide) hkn
  · refine List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, List.pairwise_cons.mpr ⟨fun r hr ↦ ?_,
      List.pairwise_singleton _ _⟩⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact statics_apart hI.2 k1.1 k2.1 (by decide)
      · exact imgH _ k1
    · obtain rfl := List.mem_singleton.mp hr
      exact imgH _ k2
  · rw [topoStatics_eq] at hr
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hr
      exact himg l (List.mem_append_left _ hl) r' hr'
    · rcases List.mem_cons.mp hr with rfl | hr
      · unfold topoKeptStatics at hr'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
        rcases hr' with rfl | rfl | rfl
        · exact Or.symm (imgK _ k1)
        · exact Or.symm (imgK _ k2)
        · exact keys_apart_hooks hI hkn hhn
      · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hr
        exact himg l (List.mem_append_right _ hl) r' hr'

/-- A static that a setup writes is data memory that does not wrap around, apart from the GOT slots, none of the
runtime's. -/
private theorem setupStatic_ok (hI : ImageSafe σ d) (hMS : StaticsMemSafe σ M)
    (hM : ∀ p, TlsCells tb cell off p → M p) (hkm : Mapped d (keysCell tb) keysBytes)
    (hkn : NoWrap (keysCell tb) keysBytes) (hhm : Mapped d (spawnHooksCell tb) 16)
    (hhn : NoWrap (spawnHooksCell tb) 16) {r : BitVec 64 × Nat} (hr : r ∈ setupStatics tb) :
    Mapped d r.1 r.2 ∧ NoWrap r.1 r.2 ∧ GotApart r.1 r.2 ∧ ∀ p, InRange r.1 r.2 p → ¬ σ.own p := by
  have hc : r ∈ imageRegions ∨ r = (keysCell tb, keysBytes) ∨ r = (spawnHooksCell tb, 16) :=
    (List.mem_append.mp hr).elim (fun h ↦ (topoStatics_cases h).imp_right .inl) fun h ↦
      (spawnStatics_cases h).imp_right .inr
  rcases hc with h | rfl | rfl
  · obtain ⟨h1, h2, h3, -⟩ := hI.1 r h
    exact ⟨h1, h2, h3, fun p hp ↦ (image_byte hI ⟨r, h, hp⟩).2.1⟩
  · exact ⟨hkm, hkn, hMS.gotApart fun p hp ↦ cells_mem hM (.inr hp), fun p hp ↦ (hMS p (cells_mem hM (.inr hp))).1⟩
  · exact ⟨hhm, hhn, hMS.gotApart fun p hp ↦ cells_mem hM (.inl hp), fun p hp ↦ (hMS p (cells_mem hM (.inl hp))).1⟩

/-! ## The state's clauses -/

/-- **The loaded image as the setups read it**, from the end statements' facts on the image. -/
private theorem setupImage_of_entry (hI : ImageSafe σ m.dmem) (hImg : ImageData m) (hS : SetupSlots m)
    (hL : LoaderTls m) : SetupImage σ m.dmem := by
  refine ⟨fun r hr ↦ ?_, hI.2, fun m' h ↦ ⟨imageData_of_agree hImg fun r _ i _ ↦ by rw [h],
    setupSlots_of_agree hS fun r _ i _ ↦ by rw [h]⟩, fun l hl ↦ hL.1 l (setupIndex_mem l hl)⟩
  obtain ⟨h1, h2, h3, h4⟩ := hI.1 r ((List.mem_append.mp hr).elim slot_mem_image imageRo_mem)
  exact ⟨h1, h2, h3, fun i hi ↦ (h4 i hi).1⟩

/-- **`SetupReady` at an entry with a pool that is not set up.** -/
theorem setupReady_of_entry (hI : ImageSafe σ m.dmem) (hMS : StaticsMemSafe σ M)
    (hM : ∀ p, TlsCells tb cell off p → M p)
    (hTl : ∀ b ∈ σ.live, ∀ p, InRange b.1 b.2 p → ¬ TlsCells tb cell off p)
    (hImg : ImageData m) (hS : SetupSlots m) (hL : LoaderTls m)
    (hcell : cell = hostWorkerCell tb) (hoff : off = hostScratchOff) (h0 : sc.tbs 0 = tb) (ho : sc.off = off)
    (hlive : 0 < (sc.lines 0).2 → lineBlock (sc.lines 0) ∈ σ.live) (hg : GPowTablesAt σ m.dmem)
    (hstd : StdUsable tb m.dmem) (hkm : Mapped m.dmem (keysCell tb) keysBytes)
    (hkn : NoWrap (keysCell tb) keysBytes) (hhm : Mapped m.dmem (spawnHooksCell tb) 16)
    (hhn : NoWrap (spawnHooksCell tb) 16) (hnew : ∀ i, 0 < i → σ.tls i = 0) :
    SetupReady σ cell tb sc m.dmem := by
  refine ⟨hstd, fun r hr ↦ ?_, topo_kept_pairwise hI hMS hM hkn hhn, ?_, setupImage_of_entry hI hImg hS hL, hnew,
    fun q hq l hl h ↦ (hMS q (hM q (.inr (.inl hq)))).2.2 (data_sub (startStatics_data hl h))⟩
  · obtain ⟨h1, h2, h3, h4⟩ := setupStatic_ok hI hMS hM hkm hkn hhm hhn hr
    refine ⟨h1, h2, h3, fun p hp ↦ ?_⟩
    have hs : InStatics (spawnStatics tb) p ∨ InStatics (topoStatics tb) p :=
      (List.mem_append.mp hr).elim (fun h ↦ .inr ⟨r, h, hp⟩) fun h ↦ .inl ⟨r, h, hp⟩
    exact ⟨h4 p hp, stdStatic_off_reads hI hMS hM hTl hL.2 hcell hoff h0 ho hlive hg hs,
      stdStatic_off (X := InRegions setupSlotRegions) hMS hM (fun h ↦ h.imp fun _ h ↦ ⟨slot_mem_image h.1, h.2⟩)
        (fun h ↦ hI.2.2.1 p (h.imp fun _ h ↦ ⟨List.mem_append_left _ h.1, h.2⟩)) hs⟩
  · rw [spawnStatics_eq]
    exact mixed_pairwise hI hMS hM spawn_image (fun _ h ↦ .inr (.inr (.inr (.inr h))))
      (show 0 < 16 by decide) hhn

/-- **`StdHeld` at an entry**, the pool set up or not. -/
theorem stdHeld_of_entry (hI : ImageSafe σ d) (hlock : WordAt d (addrOf envLockLabel) 4 0)
    (hrand : RandomStatics d) : StdHeld σ d := by
  refine ⟨hlock, hrand, fun r hr ↦ ?_⟩
  have h : r ∈ imageRegions := by
    unfold stdHeldRegions at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact static_mem_image (l := envLockLabel) (by decide +kernel)
    · exact static_mem_image (l := hrkAvail) (by decide +kernel)
    · exact static_mem_image (l := hrkInsecure) (by decide +kernel)
    · exact static_mem_image (l := hrkDevice) (by decide +kernel)
  obtain ⟨h1, h2, h3, h4⟩ := hI.1 r h
  exact ⟨h1, h2, h3, fun i hi ↦ (h4 i hi).1⟩

/-- **The threads of a pool that is set up, at an entry** (`PoolEnv.ThreadsOk`): what a worker writes when it starts, or
while it waits, is in the statics' memory `M` or one of std's statics, so it is off the pool's words. -/
theorem threadsOk_of_entry {E : PoolEnv} (hthr : ∀ i, 0 < i → i < E.T → E.thr i = σ.thr i) (hI : ImageSafe σ d)
    (hla : LiveApart σ d) (hMS : StaticsMemSafe σ M) (hM : ∀ p, TlsCells tb cell off p → M p)
    (hR : PoolReady σ E.T E.pool E.wp cell E.sc d) (hW : WorkersMem σ E.T E.sc.tbs tb cell off M)
    (hTI : ThreadImage d) (htb : E.sc.tbs 0 = E.tb) : E.ThreadsOk σ d := by
  refine ⟨hthr, startReady_of_entry hI hla hMS hM hR.1 hW hTI, fun p hp ↦ ?_⟩
  obtain ⟨h2, hp⟩ := hp
  have hl : LateMem σ E.T E.sc.tbs p := by
    rcases hp with ⟨i, h0, hi, h | h | ⟨-, l, hl, h⟩⟩ | h
    · rw [hthr i h0 hi] at h
      exact .inl (.inl ⟨i, h0, hi, .inl h⟩)
    · exact .inr ⟨i, h0, hi, h⟩
    · exact .inl (.inl ⟨i, h0, hi, .inr ⟨l, hl, h⟩⟩)
    · exact .inl (.inr h)
  have hoff : ∀ {l : Label} {n : Nat},
      (∃ t ∈ proverData, t.1 = l ∧ (t.2.map BinaryBridge.RelroItem.size).sum = n) →
      (∀ l' ∈ (spawnFirst ++ startStatics) ++ (topoFirst ++ topoLast), l ≠ l'.1) → ¬ InRange (addrOf l) n p :=
    fun hd hne h ↦ by
      rcases lateMem_cases hW hl with hm | ⟨l', hl', h'⟩
      · exact (hMS p hm).2.2 ⟨_, static_mem_image hd, h⟩
      · exact stdStatic_not_data hI hMS hM hd hne (.inl ⟨(addrOf l'.1, l'.2), List.mem_append_right _
          (List.mem_map_of_mem (f := fun l : Label × Nat ↦ (addrOf l.1, l.2)) hl'), h'⟩) h
  refine ⟨hoff (l := topologyLabel) (by decide +kernel) (by decide +kernel),
    hoff (l := poolLabel) (by decide +kernel) (by decide +kernel),
    hoff (l := globalPanicCountLabel) (by decide +kernel) (by decide +kernel), fun h ↦ (hR.2.2.2 h2).1 ?_⟩
  rw [htb, ← eq_of_inRange_one h]
  exact hl

end

#guard_axioms stdStatic_off_reads
#guard_axioms setupReady_of_entry
#guard_axioms stdHeld_of_entry
#guard_axioms threadsOk_of_entry

end ProverAsm.Contract.Prove
