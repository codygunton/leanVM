module

public import ProverAsm.Contract.Prove.Env
public import ProverAsm.EntryChain

/-!
# `prove_execution`'s read-only regions in the image

`proveRo` (`Contract/Prove/Env`) lists the read-only data `prove_execution` and its callees read; `imageRo` the loaded
image's `tls_index` words, tables and relocated tables. `proveRo_host`: each region of the first is one of the second,
or one of two statics (the panic counter, `TABLES`), of a byte or more.

- The tables are lists of `proverRodata` (`tables_mem`), none empty (`tables_pos`).
- The vtables are entries of `proverRelro` of the stated size (`vts_relro`).
- `g_powers`' constant is one of `proverConstants`.
-/

namespace ProverAsm.Contract.Prove

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.X64 ProverAsm.Statement.Build.X64

public section

/-- The table lists of `proveTables`. -/
private abbrev tableLists : List (List (Label × List UInt8)) :=
  [buildTables, blockLanesTables, runRodata, ProverAsm.Statement.Keccak.linearTables, tableFillTables,
    keccakPaddingTables, ProverAsm.Statement.Keccak.keccakFTables, commitTables, oodTables,
    ProverAsm.Statement.Bus.balanceRodata, ProverAsm.Statement.Bus.tableRodata,
    ProverAsm.Statement.Whir.X64.openTables, ProverAsm.Statement.Whir.X64.calleeTables]

/-- No table is empty. -/
private theorem tables_pos : ∀ ts ∈ tableLists, ∀ t ∈ ts, 0 < t.2.length := by
  decide +kernel

/-- Entry `i` of the lists `proverRodata` is made of. -/
private theorem mem_rodata {i : Nat} {L : List (Label × List UInt8)} {t : Label × List UInt8}
    (hL : [ProverAsm.Statement.Bus.balanceRodata, blockLanesTables, buildTables,
      ProverAsm.Statement.Whir.X64.calleeTables, ProverAsm.Statement.Bus.clmulRodata, commitTables,
      ProverAsm.Statement.Keccak.firstNonceTables, ProverAsm.Statement.Bus.flushesArithRodata,
      ProverAsm.Statement.Bus.flushesRodata, ProverAsm.Statement.Whir.X64.foldRowsTables,
      ProverAsm.Statement.Keccak.hashManyTables, ProverAsm.Statement.Keccak.keccakFTables, keccakPaddingTables,
      keccakWindowsTables, ProverAsm.Statement.Bus.layoutConsts, layoutOfTables,
      ProverAsm.Statement.Keccak.linearTables, oodTables, ProverAsm.Statement.Whir.X64.openTables,
      ProverAsm.Statement.Bus.productsIntoRodata, ProverAsm.Statement.Bus.productsRodata,
      ProverAsm.Statement.KeccakGkr.proveLayerTables, ProverAsm.Statement.Whir.X64.recTables, runLayersTables,
      runRodata, ProverAsm.Statement.Bus.scaledTables, ProverAsm.Statement.Bus.squareRodata, standardTables,
      ProverAsm.Statement.Bus.stateDerivedRodata, tableFillTables, ProverAsm.Statement.Bus.tableRodata,
      ProverAsm.Statement.Bus.tablesRodata, transformTables, twiddleTables, unwrittenCellTables, weightsOfTables,
      proverConstants, proverRelroTargets][i]? = some L)
    (ht : t ∈ L) : t ∈ proverRodata := by
  rw [proverRodata, List.mem_eraseDups, List.mem_flatten]
  exact ⟨L, List.mem_of_getElem? hL, ht⟩

private theorem rodata_lists : ∃ Ls : List (List (Label × List UInt8)), proverRodata = Ls.flatten.eraseDups ∧
    ∀ L ∈ Ls, ∀ t ∈ L, t.2.isEmpty = false :=
  ⟨_, rfl, by decide +kernel⟩

/-- No read-only table of the image is empty. -/
private theorem rodata_pos {t : Label × List UInt8} (ht : t ∈ proverRodata) : 0 < t.2.length := by
  obtain ⟨Ls, e, hne⟩ := rodata_lists
  rw [e, List.mem_eraseDups, List.mem_flatten] at ht
  obtain ⟨L, hL, ht⟩ := ht
  have h := hne L hL t ht
  cases e' : t.2 with
  | nil => rw [e'] at h; cases h
  | cons a l => exact Nat.succ_pos _

/-- No relocated table of the image is empty. -/
private theorem relro_pos : ∀ t ∈ proverRelro, 0 < (t.2.map BinaryBridge.RelroItem.size).sum := by
  decide +kernel

/-- **A table `prove_execution` reads is one of the image's**, not empty. -/
private theorem tables_mem [Kraken.Labels] {t : Label × List UInt8} (ht : t ∈ proveTables) :
    t ∈ proverRodata ∧ 0 < t.2.length := by
  have hf : ∃ ts ∈ tableLists, t ∈ ts := by
    unfold proveTables at ht
    simp only [List.mem_append, or_assoc] at ht
    rcases ht with h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact ⟨_, List.mem_of_getElem? (i := 0) rfl, h⟩
    · exact ⟨_, List.mem_of_getElem? (i := 1) rfl, h⟩
    · exact ⟨_, List.mem_of_getElem? (i := 2) rfl, h⟩
    · exact ⟨_, List.mem_of_getElem? (i := 3) rfl, h⟩
    · exact ⟨_, List.mem_of_getElem? (i := 4) rfl, h⟩
    · exact ⟨_, List.mem_of_getElem? (i := 5) rfl, h⟩
    · exact ⟨_, List.mem_of_getElem? (i := 6) rfl, h⟩
    · exact ⟨_, List.mem_of_getElem? (i := 7) rfl, h⟩
    · exact ⟨_, List.mem_of_getElem? (i := 8) rfl, h⟩
    · exact ⟨_, List.mem_of_getElem? (i := 9) rfl, h⟩
    · exact ⟨_, List.mem_of_getElem? (i := 10) rfl, h⟩
    · exact ⟨_, List.mem_of_getElem? (i := 11) rfl, h⟩
    · exact ⟨_, List.mem_of_getElem? (i := 12) rfl, h⟩
  obtain ⟨ts, hts, h⟩ := hf
  refine ⟨?_, tables_pos ts hts t h⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hts
  rcases hts with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mem_rodata (i := 2) rfl h
  · exact mem_rodata (i := 1) rfl h
  · exact mem_rodata (i := 24) rfl h
  · exact mem_rodata (i := 16) rfl h
  · exact mem_rodata (i := 29) rfl h
  · exact mem_rodata (i := 12) rfl h
  · exact mem_rodata (i := 11) rfl h
  · exact mem_rodata (i := 5) rfl h
  · exact mem_rodata (i := 17) rfl h
  · exact mem_rodata (i := 0) rfl h
  · exact mem_rodata (i := 30) rfl h
  · exact mem_rodata (i := 18) rfl h
  · exact mem_rodata (i := 3) rfl h

/-- The vtables of `proveRo`, each with its size: the jobs' and closures', the `dyn Table` ones, `TABLES`'
initializer's, the Merkle flags' `Once` closure's, the grind's. -/
private abbrev proveVts : List (Label × Nat) :=
  dispatchVtables (buildJobVtables ++ tableFillVtables ++ commitVtables ++ transformVtables ++ mleEvalVtables ++
    fillEqVtables ++ ProverAsm.Statement.Bus.X64.balanceVtables ++ ProverAsm.Statement.Bus.X64.gkrVtables ++
    ProverAsm.Statement.Bus.X64.tableVtables ++ ProverAsm.Statement.Whir.X64.openVtables ++
    ProverAsm.Statement.Whir.X64.whirVtables ++ rowsVtables) ++
  [arithVtableLabel, setVtableLabel, derefVtableLabel, jumpVtableLabel, keccakVtableLabel].map (·, 56) ++
  [(gPowInitVtableLabel, 40), (claimOnceVtableLabel, 40), (TranscriptTier.grindVtableLabel, 48)]

/-- **Each of these vtables is a relocated table of its size.** -/
private theorem vts_relro : ∀ v ∈ proveVts, 0 < v.2 ∧
    ∃ t ∈ proverRelro, t.1 = v.1 ∧ (t.2.map BinaryBridge.RelroItem.size).sum = v.2 := by
  decide +kernel

private theorem gPowersConst_mem : ∃ t ∈ proverConstants, t.1 = gPowersConst ∧ t.2.length = 16 := by
  decide +kernel

private theorem tlsIndex_mem : ∀ l ∈ [inTaskTlsIndexLabel, workerIdTlsIndexLabel], l ∈ tlsIndexSyms := by
  decide +kernel

variable [Kraken.Labels]

private theorem rodata_ro {t : Label × List UInt8} (h : t ∈ proverRodata) :
    ((Kraken.label! t.1).toBitVec, t.2.length) ∈ imageRo :=
  List.mem_append_left _ (List.mem_append_right _
    (List.mem_map_of_mem (f := fun t : Label × List UInt8 ↦ ((Kraken.label! t.1).toBitVec, t.2.length)) h))

private theorem vt_ro {v : Label × Nat} (h : v ∈ proveVts) : 0 < v.2 ∧ (addrOf v.1, v.2) ∈ imageRo := by
  obtain ⟨hp, t, ht, e1, e2⟩ := vts_relro v h
  refine ⟨hp, ?_⟩
  rw [← e1, ← e2]
  exact List.mem_append_right _ (List.mem_map_of_mem (f := fun t : Label × List BinaryBridge.RelroItem ↦
    ((Kraken.label! t.1).toBitVec, (t.2.map BinaryBridge.RelroItem.size).sum)) ht)

private theorem tls_ro {l : Label} (h : l ∈ [inTaskTlsIndexLabel, workerIdTlsIndexLabel]) :
    (addrOf l, 16) ∈ imageRo :=
  List.mem_append_left _ (List.mem_append_left _
    (List.mem_map_of_mem (f := fun t : BitVec 64 ↦ (t, 16)) (List.mem_map_of_mem (tlsIndex_mem l h))))

/-- The image's read-only part is in the image. -/
theorem imageRo_mem {r : BitVec 64 × Nat} (hr : r ∈ imageRo) : r ∈ imageRegions := by
  unfold imageRo at hr
  simp only [List.mem_append] at hr
  rcases hr with (h | h) | h <;> simp only [imageRegions, List.mem_append, h, true_or, or_true]

/-- No region of the image's read-only part is empty. -/
private theorem imageRo_pos : ∀ r ∈ imageRo, 0 < r.2 := by
  intro r hr
  unfold imageRo at hr
  rcases List.mem_append.mp hr with hr | hr
  · rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨a, -, rfl⟩ := List.mem_map.mp hr
      exact Nat.succ_pos _
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
      exact rodata_pos ht
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    exact relro_pos t ht

/-- **The image's regions that `proveRo` may name**: the read-only part, the panic counter and `TABLES`. -/
@[expose] def roHost : List (BitVec 64 × Nat) :=
  imageRo ++ [(addrOf globalPanicCountLabel, 8), (addrOf gPowTablesLabel, 56)]

theorem roHost_mem {r : BitVec 64 × Nat} (hr : r ∈ roHost) : r ∈ imageRegions := by
  rcases List.mem_append.mp hr with hr | hr
  · exact imageRo_mem hr
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact static_mem_image (l := globalPanicCountLabel) (by decide +kernel)
    · exact static_mem_image (l := gPowTablesLabel) (by decide +kernel)

/-- **Each region of `proveRo` is one of these**, of a byte or more. -/
theorem proveRo_host : ∀ r ∈ proveRo, 0 < r.2 ∧ r ∈ roHost := by
  intro r hr
  have ro : ∀ {r : BitVec 64 × Nat}, r ∈ imageRo → r ∈ roHost := fun h ↦ List.mem_append_left _ h
  have hpan : (TranscriptTier.panicCountAddr, 8) ∈ roHost := List.mem_append_right _ List.mem_cons_self
  have hrc : (TranscriptTier.rcAddr, TranscriptTier.rcSize) ∈ roHost :=
    ro (rodata_ro (t := (ProverAsm.Statement.Keccak.rcLabel, ProverAsm.Statement.Keccak.rcBytes))
      (mem_rodata (i := 11) rfl (List.mem_singleton_self _)))
  unfold proveRo at hr
  rcases List.mem_append.mp hr with hr | hr
  swap
  · exact ⟨imageRo_pos r hr, ro hr⟩
  rcases List.mem_append.mp hr with hr | hr
  swap
  · unfold tlsIndexRegions at hr
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨Nat.succ_pos _, ro (tls_ro List.mem_cons_self)⟩
    · exact ⟨Nat.succ_pos _, ro (tls_ro (List.mem_cons_of_mem _ List.mem_cons_self))⟩
  rcases List.mem_append.mp hr with hr | hr
  swap
  · unfold ProverAsm.Statement.Bus.X64.busShared at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨Nat.succ_pos _, hpan⟩
    · exact ⟨Nat.succ_pos _, hrc⟩
  rcases List.mem_append.mp hr with hr | hr
  swap
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (vt_ro (v := (gPowInitVtableLabel, 40)) (List.mem_append_right _ List.mem_cons_self)).imp_right ro
    · exact (vt_ro (v := (claimOnceVtableLabel, 40))
        (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))).imp_right ro
    · exact (vt_ro (v := (TranscriptTier.grindVtableLabel, 48))
        (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))).imp_right ro
    · exact ⟨Nat.succ_pos _, hpan⟩
    · exact ⟨Nat.succ_pos _, hrc⟩
    · obtain ⟨t, ht, e1, e2⟩ := gPowersConst_mem
      have h := rodata_ro (mem_rodata (i := 36) rfl ht)
      rw [e1, e2] at h
      exact ⟨Nat.succ_pos _, ro h⟩
    · exact ⟨Nat.succ_pos _, List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  rcases List.mem_append.mp hr with hr | hr
  swap
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hr
    exact (vt_ro (List.mem_append_left _ (List.mem_append_right _ hv))).imp_right ro
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    obtain ⟨hm, hp⟩ := tables_mem ht
    exact ⟨hp, ro (rodata_ro hm)⟩
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hr
    exact (vt_ro (List.mem_append_left _ (List.mem_append_left _ hv))).imp_right ro

end

#guard_axioms proveRo_host

end ProverAsm.Contract.Prove
