module

public import ProverAsm.Witness.TranscriptTier
public import ProverAsm.Contract.Layout.Build
public import ProverAsm.Heavy

/-!
# `block_lanes_into`'s precondition can hold

Checks of `formal-statements`' section 3 on `BlockLanesIntoPre`, on one concrete entry state `mB`
under the labels `labelsB` (its tables `0x100` apart from `0x2000`, the runtime's GOT slots from
`0x1800`): a stack of `stackBytes` below RSP `0x6FFFFFF8` with its return address, the result's 24
bytes, the slot (`None`, its tag word `0`), the tables and the round constants, with a runtime that
owns nothing (`σ1`) and `depth = 1`.

`blockLanesIntoPre_sat`: the precondition holds with a stack that leaves the callees the `S'` bytes
`blockLanesInto_spec` asks for, so that theorem's hypotheses hold together.
-/

@[expose] public section

namespace ProverAsm.Witness.X64.BlockLanes.Sat

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Witness ProverAsm.Statement
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.Keccak XmssAsm.Witness
open ProverAsm.Witness.TranscriptTier (storeAll segsOk holdsAt_storeAll mapped_of σ1 gotSegs)
open ProverAsm.Statement.Commit (UsizeAt)
open ProverAsm.Statement.Commit.X64 (Regions OffStack)
open ProverAsm.Contract.Layout (BlockLanesIntoPre)
open LeanVM.Protocol.KeccakHash (wordBytes)

/-- The tables the precondition places: `block_lanes_into`'s and its closure's, `linear`'s and
the round constants. -/
abbrev tabsW : List (Label × List UInt8) :=
  ProverAsm.Statement.Build.X64.blockLanesTables ++ linearTables ++ keccakFTables

/-- The tables' labels. -/
abbrev tabLabels : List Label := tabsW.map (·.1)

/-- Table `j` at `0x2000 + 0x100 j`, every other label at `0x1800`. -/
def labelAddr (l : Label) : Int64 :=
  if l ∈ tabLabels then Int64.ofNat (0x2000 + 0x100 * tabLabels.idxOf l) else 0x1800

/-- The GOT slot of the `j`-th of `runtimeSyms` at `0x1800 + 8 j`, holding `0x1800`, every runtime
symbol's label. -/
instance (priority := high) labelsB : Kraken.Labels :=
  ⟨fun l ↦ some (if l ∈ gotLabels then Int64.ofNat (0x1800 + 8 * gotLabels.idxOf l) else labelAddr l)⟩

/-- RSP at entry, and the stack below it. -/
abbrev rsp0 : Nat := 0x6FFFFFF8
abbrev stackBytes : Nat := 0x10000

/-- The result and the slot. -/
abbrev resA : Nat := 0x10000000
abbrev slotA : Nat := 0x10001000

/-- The tables' segments. -/
def tabSegs : List (BitVec 64 × List UInt8) :=
  tabsW.map fun t ↦ (BitVec.ofNat 64 (0x2000 + 0x100 * tabLabels.idxOf t.1), t.2)

/-- The memory's segments. -/
def segsB : List (BitVec 64 × List UInt8) :=
  [ (BitVec.ofNat 64 (rsp0 - stackBytes), List.replicate stackBytes 0),
    (BitVec.ofNat 64 rsp0, wordBytes 0x12345678),
    (BitVec.ofNat 64 resA, List.replicate 24 0),
    (BitVec.ofNat 64 slotA, List.replicate 24 0) ] ++ tabSegs ++ gotSegs

/-- The memory. Irreducible, as `TranscriptTier.dmT`: `holds` is the one place that opens it. -/
@[irreducible] def dmB : DataMem := storeAll ∅ segsB

/-- The segments' extents, the stack's length read off `List.replicate` (the kernel then never
builds the stack's `stackBytes` zeros). -/
theorem segs_map : segsB.map (fun s ↦ (s.1.toNat, s.2.length)) =
    ((BitVec.ofNat 64 (rsp0 - stackBytes)).toNat, stackBytes) :: ((BitVec.ofNat 64 rsp0).toNat, 8) ::
      ((BitVec.ofNat 64 resA).toNat, 24) :: ((BitVec.ofNat 64 slotA).toNat, 24) ::
      ((tabSegs ++ gotSegs).map fun s ↦ (s.1.toNat, s.2.length)) := by
  simp only [segsB, List.map_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    List.append_assoc, List.length_replicate, NativeRustc.length_wordBytes]

theorem segs_ok : segsOk (segsB.map fun s ↦ (s.1.toNat, s.2.length)) = true := by
  rw [segs_map]
  decide +kernel

/-- Every segment is in `dmB`. -/
theorem holds {a : BitVec 64} {bs : List UInt8} (h : (a, bs) ∈ segsB) : BytesAt dmB a bs := by
  unfold dmB; exact holdsAt_storeAll ∅ segsB segs_ok _ h

/-- The entry: RDI the result, RSI `depth = 1`, RDX the slot. -/
def mB : MachineData :=
  { regs := { rsp := 0x6FFFFFF8, rdi := 0x10000000, rsi := 1, rdx := 0x10001000 }, dmem := dmB }

theorem mB_rsp : rspOf mB = 0x6FFFFFF8#64 := rfl

/-! ## The runtime -/

theorem stackOk_mB {n : Nat} (hn : n ≤ stackBytes) : StackOk mB n := by
  have hs : BytesAt dmB (BitVec.ofNat 64 (rsp0 - stackBytes)) (List.replicate stackBytes 0) :=
    holds (by simp [segsB])
  have hret : BytesAt dmB (BitVec.ofNat 64 rsp0) (wordBytes 0x12345678) := holds (by simp [segsB])
  have hn' : n ≤ 0x10000 := hn
  refine ⟨by rw [mB_rsp]; show n ≤ 0x6FFFFFF8; omega, by rw [mB_rsp]; decide, fun i hi ↦ ?_⟩
  show (dmB.get? _).isSome
  rw [mB_rsp]
  by_cases hlt : i < n
  · have e : 0x6FFFFFF8#64 - BitVec.ofNat 64 n + BitVec.ofNat 64 i =
        BitVec.ofNat 64 (rsp0 - stackBytes) + BitVec.ofNat 64 (stackBytes - n + i) := by
      simp only [rsp0, stackBytes]; bv_omega
    rw [e, hs _ (by rw [List.length_replicate]; omega)]; rfl
  · have e : 0x6FFFFFF8#64 - BitVec.ofNat 64 n + BitVec.ofNat 64 i =
        BitVec.ofNat 64 rsp0 + BitVec.ofNat 64 (i - n) := by
      simp only [rsp0]; bv_omega
    rw [e, hret _ (by rw [NativeRustc.length_wordBytes]; omega)]; rfl

theorem gotAddr_eqB : ∀ l ∈ runtimeSyms, gotAddr l = BitVec.ofNat 64 (0x1800 + 8 * runtimeSyms.idxOf l) := by
  decide +kernel

theorem toNat_gotAddrB {l : Label} (hl : l ∈ runtimeSyms) :
    (gotAddr l).toNat = 0x1800 + 8 * runtimeSyms.idxOf l := by
  have := runtimeSyms_idxOf_lt l hl
  rw [gotAddr_eqB l hl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem gotSlotsB : GotSlots σ1 dmB := by
  have key : ∀ l ∈ runtimeSyms, (Kraken.Labels.label! l).toBitVec.toNat = 0x1800 := by decide +kernel
  refine ⟨fun l hl ↦ ⟨?_, ?_, fun _ _ h ↦ h⟩, fun _ hb ↦ by simp [σ1] at hb,
    gotPairwise_of (base := 0x1800) fun _ hl ↦ toNat_gotAddrB hl⟩
  · rw [key l hl]
    have hmem : (gotAddr l, wordBytes 0x1800) ∈ segsB := by
      rw [gotAddr_eqB l hl]
      exact List.mem_append_right _
        (List.mem_map.mpr ⟨_, List.mem_range.mpr (runtimeSyms_idxOf_lt l hl), rfl⟩)
    exact ProverAsm.Witness.TranscriptTier.wordAt8 (holds hmem)
  · have := runtimeSyms_idxOf_lt l hl
    unfold NoWrap
    rw [toNat_gotAddrB hl]
    omega

theorem rtPreB {n : Nat} (hn : n ≤ stackBytes) : RtPre trivialRuntime n σ1 mB := by
  refine ⟨stackOk_mB hn, trivial,
    ⟨fun _ hb ↦ by simp [σ1] at hb, by simp [LiveDisjoint, σ1], fun _ hb ↦ by simp [σ1] at hb⟩,
    fun _ _ h ↦ h, gotSlotsB, fun l hl i hi h ↦ ?_⟩
  have := runtimeSyms_idxOf_lt l hl
  rw [gotAddr_eqB l hl] at h
  simp only [scratchRet, InRange, mB_rsp] at h
  simp only [stackBytes] at hn
  bv_omega

/-! ## The tables -/

/-- Each table's label is its address in `tabSegs`, below `0x3000`, with an alignment dividing
`0x100`. -/
theorem tab_facts : ∀ t ∈ tabsW,
    (Kraken.label! t.1).toBitVec = BitVec.ofNat 64 (0x2000 + 0x100 * tabLabels.idxOf t.1) ∧
      tabLabels.idxOf t.1 < 13 ∧ t.2.length ≤ 0x100 ∧ 0x100 % tableAlign t.1 = 0 := by
  decide +kernel

/-- Each table at its label, off the stack, aligned. -/
theorem tablesAtB {n : Nat} (hn : n ≤ stackBytes) : TablesAt mB n tabsW := by
  intro t ht
  obtain ⟨ha, hj, hlen, hal⟩ := tab_facts t ht
  have hseg : (BitVec.ofNat 64 (0x2000 + 0x100 * tabLabels.idxOf t.1), t.2) ∈ segsB :=
    List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem ht))
  have hn' : n ≤ 0x10000 := hn
  have hst : (stackOf mB n).toNat = 0x6FFFFFF8 - n := by
    unfold stackOf; rw [mB_rsp]; bv_omega
  have hA : (BitVec.ofNat 64 (0x2000 + 0x100 * tabLabels.idxOf t.1)).toNat =
      0x2000 + 0x100 * tabLabels.idxOf t.1 := by
    rw [BitVec.toNat_ofNat]; omega
  rw [TableAt, TableDataAt, BufAt, ha]
  refine ⟨⟨holds hseg, ?_⟩, mapped_of (holds hseg) (Nat.le_refl _), ?_, Or.inl ?_⟩
  · rw [hA, show 0x2000 + 0x100 * tabLabels.idxOf t.1 = 0x100 * (0x20 + tabLabels.idxOf t.1) by omega]
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hal) (Nat.dvd_mul_right _ _))
  · unfold NoWrap; rw [hA]; omega
  · rw [hA, hst]; omega

/-! ## The precondition -/

/-- The result's and the slot's regions: off the stack, apart from the GOT slots and each other. -/
theorem regionsB {n : Nat} (hn : n ≤ stackBytes) :
    Regions σ1 mB n [(BitVec.ofNat 64 resA, 24), (BitVec.ofNat 64 slotA, 24)] := by
  have hn' : n ≤ 0x10000 := hn
  have off : ∀ a : Nat, a + 24 ≤ 0x6FFE0000 → 0x2000 ≤ a → OffStack mB n (BitVec.ofNat 64 a) 24 ∧
      (∀ i < 24, ¬ σ1.own (ProverAsm.Statement.Commit.off (BitVec.ofNat 64 a) i)) ∧
      GotApart (BitVec.ofNat 64 a) 24 := fun a h1 h2 ↦ by
    refine ⟨⟨?_, Or.inl ?_⟩, fun _ _ h ↦ h, fun l hl i hi hin ↦ ?_⟩
    · unfold NoWrap; rw [BitVec.toNat_ofNat]; omega
    · rw [mB_rsp, BitVec.toNat_ofNat]; bv_omega
    · have := runtimeSyms_idxOf_lt l hl
      rw [gotAddr_eqB l hl] at hin
      simp only [InRange] at hin
      bv_omega
  refine ⟨fun r hr ↦ ?_, List.Pairwise.cons (fun r hr ↦ ?_) (List.pairwise_singleton _ _)⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact off resA (by decide) (by decide)
    · exact off slotA (by decide) (by decide)
  · simp only [List.mem_singleton] at hr
    subst hr
    unfold Apart
    exact Or.inl (by decide)

/-- The 24 zero bytes at `a`, a segment. -/
theorem zeros24 {a : Nat} (h : (BitVec.ofNat 64 a, List.replicate 24 (0 : UInt8)) ∈ segsB) {i : Nat}
    (hi : i < 24) : dmB.get? (BitVec.ofNat 64 a + BitVec.ofNat 64 i) = some 0 := by
  rw [holds h i (by rw [List.length_replicate]; exact hi), List.getElem_replicate]

/-- **`block_lanes_into`'s precondition holds** at `mB` with a stack of `n ≤ stackBytes` bytes. -/
theorem blockLanesIntoPreB {n : Nat} (hn : n ≤ stackBytes) :
    BlockLanesIntoPre trivialRuntime n σ1 1 mB := by
  have htab := tablesAtB hn
  have hrc : RcAt mB.dmem := (htab (rcLabel, rcBytes) (by simp [keccakFTables])).1.1
  have hres : (BitVec.ofNat 64 resA, List.replicate 24 (0 : UInt8)) ∈ segsB := by simp [segsB]
  have hslot : (BitVec.ofNat 64 slotA, List.replicate 24 (0 : UInt8)) ∈ segsB := by simp [segsB]
  have hw0 : wordBytes (0 : Nat).toUInt64 = List.replicate 8 0 := by decide
  refine ⟨rtPreB hn, by rw [mB_rsp]; decide, rfl, rfl, by decide, by decide,
    ⟨by decide, ?_⟩, fun i hi ↦ ?_, fun i hi ↦ ?_, regionsB hn, htab, hrc, fun _ _ _ _ h ↦ h⟩
  · rw [hw0]
    intro i hi
    rw [List.length_replicate] at hi
    rw [show reg mB .rdx = BitVec.ofNat 64 slotA from rfl, show mB.dmem = dmB from rfl,
      zeros24 hslot (by omega), List.getElem_replicate]
  · rw [show reg mB .rdx = BitVec.ofNat 64 slotA from rfl, show mB.dmem = dmB from rfl,
      zeros24 hslot hi]
    rfl
  · rw [show reg mB .rdi = BitVec.ofNat 64 resA from rfl, show mB.dmem = dmB from rfl,
      zeros24 hres hi]
    rfl

/-- **`blockLanesInto_spec`'s hypotheses on the stack hold with its precondition**: with
`S' = linearStack` and `S = S' + 1400`, `BlockLanesIntoPre` holds at `mB`. -/
theorem blockLanesIntoPre_sat :
    ∃ S S', S' + 1400 ≤ S ∧ linearStack ≤ S' ∧ 744 ≤ S' ∧
      BlockLanesIntoPre trivialRuntime S σ1 1 mB :=
  ⟨linearStack + 1400, linearStack, le_rfl, le_rfl, by decide,
    blockLanesIntoPreB (by decide)⟩

end ProverAsm.Witness.X64.BlockLanes.Sat

#guard_axioms ProverAsm.Witness.X64.BlockLanes.Sat.blockLanesIntoPre_sat
