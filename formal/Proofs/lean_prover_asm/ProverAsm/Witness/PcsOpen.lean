module

public import ProverAsm.Witness.WhirPre
public import ProverAsm.Contract.Whir.PcsEntry
public import ProverAsm.Heavy

/-!
# `pcs::open`'s entry hypotheses hold together

`pcsOpen_pre`: one state meets `PcsOpenPre`, so the precondition is not vacuous. The instance is that of
`Witness/WhirPre.lean`: `μ = 16`, `ρ = 1`, one lane of zeros, one thread, no claim but the out-of-domain one, whose
point
is 16 zeros. Its stack is `pcs::open`'s frame and the opening's frame (`pcsOpenStack`). The `WhirConfig` in the memory
of that file is not used: the call builds its own.
-/

@[expose] public section

namespace ProverAsm.Witness.WhirPre

open NativeRustcX64 LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier XmssAsm.Witness ProverAsm.Runtime
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Transcript
open ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64 ProverAsm.Contract.Whir
open ProverAsm.Witness.Commit (OffStackD vtHeads mapped_of mapped_at wordOf_at noWrap_of gotApart_at workerMem_one w z
  rt sponge)
open ProverAsm.Statement (TablesAt stackOf ApartTables tableRegions vtableRegions dispatchVtables tlsIndexRegions
  RodataSafe)

attribute [local instance] ProverAsm.Witness.WhirPre.labelsW

set_option maxRecDepth 100000

/-- The arguments. -/
def pa : PcsOpenArgs where
  ps := aPs
  sponge := sponge
  proof := []
  openings := []
  psBufs := ⟨(1, 0), (8, 0), []⟩
  committed := aData
  dataBufs := ⟨aEv, aTb, aNodes⟩
  μ := 16
  ρ := 1
  zBuf := aZ
  z := zW
  v := 0
  stackVec := aStackVec
  stackBuf := aStackBuf
  stack := stackW
  claims := aClaims
  claimPtrs := []
  rest := []
  ring := aRing
  ringBufs := ⟨aRingClaim, aPoint, aSlices⟩
  layout := layout0
  point := []
  slices := slices0
  owned := owned0

/-- The entry state. -/
def mP : MachineData :=
  { regs := { rsp := UInt64.ofBitVec rspP, rdi := UInt64.ofBitVec aPs, rsi := UInt64.ofBitVec aData,
              rdx := UInt64.ofBitVec aStackVec, rcx := UInt64.ofBitVec aClaims, r8 := 0,
              r9 := UInt64.ofBitVec aRing },
    dmem := dm, fsBase := 0 }

theorem stackOkP : StackOk mP Sp :=
  ⟨by decide, by decide, mapped_of (hold 20 (by decide) 1 (by decide)) (Sp + 8) (List.length_replicate (a := (0 : UInt8))).ge⟩

/-! ## The read-only data of `pcs::open` -/

/-- Array `i` is held at its address. -/
theorem hold_arr (i : Nat) (h : i < 35) : HoldsAt dm (arrAddr i) (arr i).2 :=
  hold_mem 19 (by decide) _ (List.mem_map.mpr ⟨i, List.mem_range.mpr h, rfl⟩)

/-- Array `i`'s label is its address, in `[0x10000, 0x11000)`. -/
theorem arr_facts : ∀ i < 35, (Kraken.label! (arr i).1).toBitVec = arrAddr i ∧ 0x10000 ≤ (arrAddr i).toNat ∧
    (arrAddr i).toNat + (arr i).2.length ≤ 0x11000 ∧
      (arrAddr i).toNat % ProverAsm.Statement.tableAlign (arr i).1 = 0 := by
  decide +kernel

theorem mem_arr {t : Label × List UInt8} (ht : t ∈ pcsOpenTables) : ∃ i < 35, arr i = t := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
  exact ⟨i, hi, by simp [arr, hi]⟩

theorem arrsAt : TablesAt mP Sp pcsOpenTables := by
  intro t ht
  obtain ⟨i, hi, rfl⟩ := mem_arr ht
  obtain ⟨hl, -, hb, hal⟩ := arr_facts i hi
  have hs : 0x11000 ≤ (stackOf mP Sp).toNat := by decide
  exact tableAt_of rfl (hold_arr i hi) hl (by omega) (by omega) hal

theorem tablesP : TablesAt mP Sp ((openTables ++ pcsOpenTables) ++ calleeTables) := by
  intro t ht
  simp only [List.mem_append] at ht
  have h : t ∈ allTables ∨ t ∈ pcsOpenTables := by simp only [allTables, List.mem_append]; tauto
  rcases h with h | h
  · obtain ⟨i, hi, rfl⟩ := mem_tbl h
    obtain ⟨hl, -, hb, hal⟩ := table_facts i hi
    have hs : 0x10000 ≤ (stackOf mP Sp).toNat := by decide
    exact tableAt_of rfl (hold_table i hi) hl (by omega) (by omega) hal
  · exact arrsAt t h

/-- Regions below `0x6200` or from `0x11000` on are apart from all the tables. -/
theorem apartP (rs : List (BitVec 64 × Nat))
    (h : ∀ r ∈ rs, r.1.toNat + r.2 ≤ 0x6200 ∨ (0x11000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 2 ^ 64)) :
    ∀ r ∈ rs, ApartTables r.1 r.2 ((openTables ++ pcsOpenTables) ++ calleeTables) := by
  intro r hr t ht
  simp only [List.mem_append] at ht
  have h' : t ∈ allTables ∨ t ∈ pcsOpenTables := by simp only [allTables, List.mem_append]; tauto
  unfold Apart
  rcases h' with h' | h'
  · obtain ⟨i, hi, rfl⟩ := mem_tbl h'
    obtain ⟨hl, h1, h2, -⟩ := table_facts i hi
    rw [hl]
    rcases h r hr with h' | ⟨h', -⟩ <;> omega
  · obtain ⟨i, hi, rfl⟩ := mem_arr h'
    obtain ⟨hl, h1, h2, -⟩ := arr_facts i hi
    rw [hl]
    rcases h r hr with h' | ⟨h', -⟩ <;> omega

/-- `WHIR_QUERIES` is in place. -/
theorem queriesAt : QueriesAt dm := by
  have h := hold 20 (by decide) 0 (by decide)
  have hv : ∀ k < 60, ((List.range 8).map fun i ↦ (queriesBytes.getD (16 * k + i) 0).toNat * 256 ^ i).sum =
        (addrOf (querySlot k).1).toNat ∧
      ((List.range 8).map fun i ↦ (queriesBytes.getD (16 * k + 8 + i) 0).toNat * 256 ^ i).sum =
        (querySlot k).2.length := by decide +kernel
  intro k hk
  have hk : k < 60 := hk
  have hl : queriesBytes.length = 960 := length_queriesBytes
  exact ⟨⟨mapped_at h (16 * k) 8 (by show _ ≤ queriesBytes.length; omega),
      (wordOf_at h (16 * k) 8 (by show _ ≤ queriesBytes.length; omega)).trans (hv k hk).1⟩,
    mapped_at h (16 * k + 8) 8 (by show _ ≤ queriesBytes.length; omega),
      (wordOf_at h (16 * k + 8) 8 (by show _ ≤ queriesBytes.length; omega)).trans (hv k hk).2⟩

/-- The array of the instance's query counts is at `0x10000`, 24 bytes. -/
theorem array_eq : pa.queryArray = (0x10000, 24) := by decide +kernel

theorem arrayPre [H : Host] (hl : @instLabelsOfHost H = labelsW) : QueryArrayPre σ0 1 0x4000 0x5000 tbW 0x6000 scW pa dm := by
  unfold QueryArrayPre
  rw [hl, array_eq]
  have hlt : ∀ p : BitVec 64, InRange 0x10000 24 p → 0x10000 ≤ p.toNat := fun p h ↦ by
    unfold InRange at h; bv_omega
  refine ⟨by decide, gotApart_at (g := 0x6500) (by decide +kernel) (by decide) (by decide) (.inl (by decide)),
    apartTables_of _ (fun _ h ↦ h) [(0x10000, 24)] (by decide) _ (List.mem_singleton_self _), fun p hp ↦
      ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ absurd h (by decide)⟩⟩
  · have := shared_lt h; have := hlt p hp; omega
  · have := inRange_lt (workerMem_one (cell := 0x6000) (by decide) h) (by decide)
    have := hlt p hp
    omega

/-! ## The `Committed` -/

/-- The entries that hold the `Committed`, in order: the group and the index. -/
def committedEnts : List (Nat × Nat) :=
  (List.range 7).map (4, ·) ++ [(18, 8)] ++ [(18, 9)] ++ (List.range 12).map (4, 7 + ·) ++ (List.range 7).map (18, ·)

/-- An entry's address and length. -/
def entAt (q : Nat × Nat) : BitVec 64 × Nat := ((layGroups.getD q.1 []).getD q.2 (0, 0))

/-- The ranges `l` follow each other from `a`. -/
def Follow : BitVec 64 → List (BitVec 64 × Nat) → Bool
  | _, [] => true
  | a, r :: l => r.1 == a && Follow (off a r.2) l

theorem mapped_follow : ∀ (l : List (BitVec 64 × Nat)) (a : BitVec 64), Follow a l = true →
    (∀ r ∈ l, Mapped dm r.1 r.2) → Mapped dm a (l.map (·.2)).sum
  | [], _, _, _ => fun _ hi ↦ absurd hi (Nat.not_lt_zero _)
  | r :: l, a, hf, hm => by
    simp only [Follow, Bool.and_eq_true, beq_iff_eq] at hf
    exact mapped_two (hf.1 ▸ hm r List.mem_cons_self)
      (mapped_follow l _ hf.2 fun x hx ↦ hm x (List.mem_cons_of_mem _ hx))

theorem committed_mapped : Mapped dm aData committedBytes := by
  have h : ∀ q ∈ committedEnts, ∃ hk : q.1 < groups.length, ∃ hi : q.2 < groups[q.1].length,
      (groups[q.1][q.2].1, groups[q.1][q.2].2.1) = entAt q := by
    intro q hq
    simp only [committedEnts, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hq
    rcases hq with (((⟨i, hi, rfl⟩ | rfl) | rfl) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩
    · exact ⟨show 4 < groups.length by decide, by change i < 19; omega, by interval_cases i <;> rfl⟩
    · exact ⟨by decide, by decide, rfl⟩
    · exact ⟨by decide, by decide, rfl⟩
    · exact ⟨show 4 < groups.length by decide, by change 7 + i < 19; omega, by interval_cases i <;> rfl⟩
    · exact ⟨show 18 < groups.length by decide, by change i < 10; omega, by interval_cases i <;> rfl⟩
  exact mapped_follow (committedEnts.map entAt) aData (by decide +kernel) fun r hr ↦ by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
    obtain ⟨hk, hi, he⟩ := h q hq
    rw [← he]
    exact mapped_ent q.1 hk q.2 hi

theorem committedAt : CommittedAt dm aData ⟨aEv, aTb, aNodes⟩ 16 1 stackW aZ zW 0 := by
  have u : ∀ i (hi : i < groups[18].length) {a : BitVec 64} {n : Nat}, groups[18][i].1 = a →
      groups[18][i].2.2 = w n → n < 2 ^ 64 → UsizeAt dm a n :=
    fun i hi _ _ ha hb hn ↦ usz 18 (by decide) i hi ha hb hn
  exact ⟨committed_mapped, dataAt, ⟨⟨vecAt_of (u 0 (by decide) rfl rfl (by decide))
      (u 1 (by decide) rfl rfl (by decide))
      (u 2 (by decide) rfl (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide),
      noWrap_of (by decide), hold 18 (by decide) 7 (by decide)⟩, u 3 (by decide) rfl rfl (by decide),
      hold 18 (by decide) 4 (by decide)⟩, u 5 (by decide) rfl rfl (by decide), u 6 (by decide) rfl rfl (by decide)⟩

theorem oodBlock_eq : pa.oodBlock dm = (aZ, 384) := by
  have h : wordOf dm (off pa.committed proverDataBytes) 8 = 16 :=
    (wordOf_hold 18 (by decide) 0 (by decide) (by decide)).trans (by decide)
  unfold PcsOpenArgs.oodBlock
  rw [h]
  rfl

/-- The taken blocks are the opening's, when the stack and the `ProverData` are. -/
theorem taken_congr {a : PcsOpenArgs} {b : OpenArgs} (h1 : a.stackVec = b.stackVec) (h2 : a.stackBuf = b.stackBuf)
    (h3 : a.committed = b.data) (h4 : a.dataBufs = b.dataBufs) (d : DataMem) : a.taken d = b.taken d := by
  unfold PcsOpenArgs.taken OpenArgs.taken
  dsimp only
  rw [h1, h2, h3, h4]

theorem takenP_eq : pa.taken dm = owned0 := (taken_congr rfl rfl rfl rfl dm).trans taken_eq

/-! ## The other read-only data -/

theorem mapped_ro : ∀ r ∈ pcsOpenRo, Mapped dm r.1 r.2 := by
  intro r hr
  unfold pcsOpenRo at hr
  rcases List.mem_append.1 hr with hr | hr
  · rcases List.mem_append.1 hr with hr | hr
    · simp only [vtableRegions, dispatchVtables, List.map_map, List.mem_map] at hr
      obtain ⟨v, hv, rfl⟩ := hr
      exact mapped_vtW (by simp only [vtW, List.mem_append] at hv ⊢; tauto)
    · obtain rfl := List.mem_singleton.1 hr
      exact mapped_of (hold 16 (by decide) 0 (by decide)) 48 (by decide)
  · obtain rfl := List.mem_singleton.1 hr
    exact mapped_of (hold 16 (by decide) 2 (by decide)) 16 (by decide)

set_option maxHeartbeats 1000000 in
/-- **`pcs::open`'s entry hypotheses hold together.** -/
theorem pcsOpen_pre [H : Host] (hl : @instLabelsOfHost H = labelsW) : PcsOpenPre rt Sp σ0 1 0x4000 0x5000 tbW 0x6000 scW pa mP := by
  unfold PcsOpenPre
  rw [hl, show mP.dmem = dm from rfl, oodBlock_eq, takenP_eq]
  refine ⟨rtPre_at mP rfl (by unfold GotOffStack scratchRet InRange; decide) stackOkP, poolReady, by decide, rfl,
    calleesPre_at mP rfl (by decide) _ tablesP _ (apartP _ (by decide +kernel)) (by decide +kernel)
      (by decide +kernel) (by decide +kernel), vtablesAt_open, queriesAt,
    (by decide +kernel : OffStackD mP Sp queriesRegion.1 queriesRegion.2), arrayPre hl,
    rodataSafe_of _ (by decide +kernel) mapped_ro,
    (by decide +kernel : ∀ r ∈ pcsOpenRo, OffStackD mP Sp r.1 r.2), ?_, rfl, psAt, rfl, committedAt, by decide,
    by decide, rfl, stackVecAt, by decide, by decide, by decide, rfl, by decide,
    ⟨noWrap_of (by decide), rfl, fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩, fun _ h ↦ absurd h List.not_mem_nil,
    rfl, ringAt, by decide, by decide, by decide, rfl, by decide, fun _ h ↦ List.mem_append_left _ h, by decide,
    fun _ h ↦ h, by decide, ?_, ?_, sharedApart_w Sp mP rfl _ (by decide +kernel) (by decide +kernel)⟩
  · exact fun p h h' ↦ scratchPre [(rspP - BitVec.ofNat 64 Sp, Sp + 8)] (by decide +kernel) p h
      ⟨_, List.mem_singleton_self _, h'⟩
  · exact regions_of mP Sp _ (by decide) (by decide) (by decide)
  · exact scratchPre _ (by decide +kernel)

set_option maxHeartbeats 1000000 in
/-- **The entry of the rows of `pcs::open` holds of a state.** -/
theorem pcs_entry [H : Host] (hl : @instLabelsOfHost H = labelsW) : PcsEntry rt Sp σ0 1 0x4000 0x5000 tbW 0x6000 scW pa mP where
  pre := pcsOpen_pre hl
  ro := by
    rw [hl, show mP.dmem = dm from rfl, oodBlock_eq]
    exact regionsRo_of mP Sp _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  counts := by rw [hl]; unfold Apart; decide +kernel
  consts := by rw [hl]; exact ⟨jobTablesAt mP rfl (by decide), jumpsW⟩
  tls := by rw [hl]; exact ⟨tlsIndexW _ (by decide), tlsIndexW _ (by decide)⟩
  safe := by rw [hl]; exact ⟨rodataSafe_of _ (by decide +kernel) openRo_mapped, scratchPre _ (by decide +kernel), by unfold OffStack NoWrap Apart; decide⟩
  once := by rw [hl]; exact ⟨claimOnceVtableAt_dm, ⟨(show gotAddr "__errno_location" = (0x6A40 : BitVec 64) by decide) ▸ mapped_of (hold 17 (by decide) 9 (by decide)) 8 (by decide), noWrap_of (by decide),
    by unfold scratchRet InRange; decide⟩⟩
  links := by rw [hl]; exact ⟨by unfold ScratchDtpoff; decide, by unfold CxaThreadAtexitLinked; decide⟩
  backing := dataBacking

/-- The stacks of the three entries are enough for the rows that start there. -/
theorem entry_stacks : openNeed rt.budget ≤ S0 ∧ pcsNeed rt.budget ≤ Sp := by decide

end ProverAsm.Witness.WhirPre

end

#guard_axioms ProverAsm.Witness.WhirPre.pcsOpen_pre
#guard_axioms ProverAsm.Witness.WhirPre.pcs_entry
