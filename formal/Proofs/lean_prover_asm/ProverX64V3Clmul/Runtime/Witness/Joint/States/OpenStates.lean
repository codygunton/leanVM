module

public import ProverX64V3Clmul.Runtime.Witness.Joint.States.OpenMem
public import ProverAsm.Contract.Whir.PcsEntry
import ProverX64V3Clmul.Runtime.Witness.Joint.States.RecImage
import ProverAsm.Contract.Whir.OpenFixed
import ProverAsm.Heavy

/-!
# The entries of the opening's two outer functions, with two threads

One memory (`Mem`: a pool of two threads, one of which has not started; the blocks that the calls free live in the library's heap) and two states in it:

- `mP`, the entry of `pcs::open`: `pcs_entry_two` is `PcsEntry`, `PcsOpenPre` among its parts;
- `mO`, the entry of `open_batch_mixed_whir_stacked`: `open_pre_two` is `OpenPre`, on all claims.

Each holds on each host with the facts `HostFacts` and `ThreadFacts`, for each stack of at most `0xF0000` bytes. The arguments are those of `OpenData.lean`. No run is shown to reach these states.
-/

namespace ProverAsm.Witness.TwoState.OpenTwo

open NativeRustcX64 LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Protocol LeanVM.Protocol.Compile
open XmssAsm.Witness ProverAsm.Runtime
open ProverAsm.Runtime.LibcWitness.Two (End tbE pE wE)
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.ImageWindows ProverAsm.Witness.EntryProve
open ProverAsm.Witness.WarmProve
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64 ProverAsm.Contract.Whir
open ProverAsm.Statement (TablesAt TlsIndexAt tableRegions vtableRegions dispatchVtables tlsIndexRegions RodataSafe ApartTables)
open ProverAsm.Witness.Commit (w usizeAt_of sponge noWrap_of)
open ProverAsm.Witness.WhirPre (levels ladder_eq)

set_option maxRecDepth 100000

@[expose] public section

/-! ## The arguments -/

/-- `pcs::open`'s. -/
def pa : PcsOpenArgs where
  ps := aPs
  sponge := sponge
  proof := proofW
  openings := []
  psBufs := ⟨(aProof, 32), (8, 0), []⟩
  committed := aData
  dataBufs := ⟨aEv, aTb, aNodes⟩
  μ := 16
  ρ := 1
  zBuf := aZ
  z := zW
  v := vW
  stackVec := aStackVec
  stackBuf := aStackBuf
  stack := stackW
  claims := aClaims
  claimPtrs := ptrsW
  rest := restW
  ring := aRing
  ringBufs := ⟨aRingClaim, aPoint, aSlices⟩
  layout := layoutW
  point := pointW
  slices := slicesW
  owned := ownedW

/-- `open_batch_mixed_whir_stacked`'s. -/
def oa : OpenArgs where
  ps := aPs
  sponge := sponge
  proof := proofW
  openings := []
  psBufs := ⟨(aProof, 32), (8, 0), []⟩
  μ := 16
  ρ := 1
  levels := levels
  stackVec := aStackVec
  stackBuf := aStackBuf
  stack := stackW
  data := aData
  dataBufs := ⟨aEv, aTb, aNodes⟩
  config := aConfig
  configBufs := ⟨aRates, aFolds, aQueries⟩
  claims := aClaims
  claimPtrs := allPtrs
  rest := allW
  ring := aRing
  ringBufs := ⟨aRingClaim, aPoint, aSlices⟩
  layout := layoutW
  point := pointW
  slices := slicesW
  owned := ownedW

/-- The points of the claims on columns. -/
def ptsR : List (BitVec 64 × Nat) := (List.range 145).map fun i ↦ (BitVec.ofNat 64 (0x200C0000 + 24 * i), 24)

/-- The regions of the two calls. -/
def rsP : List (BitVec 64 × Nat) := [(aPs, 288), (aData, 240), (aStackVec, 24), (aClaims, 8120), (aRing, 32), (aRingClaim, 48), (aPoint, 240), (aSlices, 1536)] ++
  ptsR ++ ownedW ++ [(aZ, 384)] ++ [(aProof, 32)]
def rsO : List (BitVec 64 × Nat) := [(aPs, 288), (aStackVec, 24), (aData, 168), (aConfig, 64), (aClaims, 8176), (aRing, 32), (aRingClaim, 48), (aPoint, 240), (aSlices, 1536)] ++
  [(aRates, 24), (aFolds, 24), (aQueries, 24)] ++ (ptsR ++ [(aZc, 384)]) ++ ownedW ++ [(aProof, 32)]

/-! ## The states -/

def mP (d : DataMem) : MachineData where
  regs := { rsp := 0x21100008, rdi := 0x20060000, rsi := 0x20080000, rdx := 0x20070000, rcx := 0x200A4000, r8 := 145, r9 := 0x200A0000 }
  dmem := d
  fsBase := 0

def mO (d : DataMem) : MachineData where
  regs := { rsp := 0x21300008, rdi := 0x20060000, rsi := 16, rdx := 0x20070000, rcx := 0x20080000, r8 := 0x20090000, r9 := 0x200A4000 }
  dmem := d
  fsBase := 0

end

public section

/-! ## The regions -/

/-- The claims' points, as regions. -/
theorem rest_regions : (List.zip ptrsW restW).map (fun pc ↦ (pc.1, 24 * (pointOf 16 pc.2).lowPoint.length)) = ptsR := by
  refine List.ext_getElem (by simp only [List.length_map, List.length_zip, ptrs_len, rest_len, ptsR, List.length_range]; rfl) fun i h1 h2 ↦ ?_
  have hi : i < 145 := by simpa [ptsR] using h2
  have hc : i < ccsW.length := by rw [ccs_len]; exact hi
  have h3 := (ccs_ok _ (List.getElem_mem hc)).2.2
  simp only [List.getElem_map, List.getElem_zip, ptsR, List.getElem_range, ptrsW, restW]
  exact Prod.ext rfl (show 24 * ccsW[i].point.length = 24 by rw [h3])

theorem all_regions : (List.zip allPtrs allW).map (fun pc ↦ (pc.1, 24 * (pointOf 16 pc.2).lowPoint.length)) = ptsR ++ [(aZc, 384)] := by
  unfold allPtrs allW
  rw [List.zip_append (by rw [ptrs_len, rest_len]), List.map_append, rest_regions]
  rfl

section
variable [Host] [End] {G C : Label → Nat} {rt : Runtime} {σ : RtState} {d : DataMem} {rs : List (BitVec 64 × Nat)} {m : MachineData}
  {S lo R : Nat}

theorem ood_block (hM : Mem G C rt σ d) : pa.oodBlock d = (aZ, 384) := by
  unfold PcsOpenArgs.oodBlock
  rw [show wordOf d (off pa.committed proverDataBytes) 8 = 16 from hM.word (a := off aData 168) (by decide +kernel)]
  rfl

theorem regions_pcs (hM : Mem G C rt σ d) : pa.regions ++ pa.owned ++ [pa.oodBlock d] ++ pa.psBufs.blocks = rsP := by
  have h1 : pa.regions = [(aPs, 288), (aData, 240), (aStackVec, 24), (aClaims, 8120), (aRing, 32), (aRingClaim, 48), (aPoint, 240), (aSlices, 1536)] ++ ptsR := by
    unfold PcsOpenArgs.regions
    rw [show ((List.zip pa.claimPtrs pa.rest).map fun pc ↦ (pc.1, 24 * (pointOf pa.μ pc.2).lowPoint.length)).filter (0 < ·.2) = ptsR from
        (congrArg (List.filter _) rest_regions).trans (by decide +kernel),
      show pa.rest.length = 145 from rest_len]
    rfl
  rw [h1, ood_block hM]
  rfl

omit [Host] [End] in
theorem regions_open : oa.regions ++ oa.owned ++ oa.psBufs.blocks = rsO := by
  have h1 : oa.regions = [(aPs, 288), (aStackVec, 24), (aData, 168), (aConfig, 64), (aClaims, 8176), (aRing, 32), (aRingClaim, 48), (aPoint, 240), (aSlices, 1536)] ++
      [(aRates, 24), (aFolds, 24), (aQueries, 24)] ++ (ptsR ++ [(aZc, 384)]) := by
    unfold OpenArgs.regions
    rw [show ((List.zip oa.claimPtrs oa.rest).map fun pc ↦ (pc.1, 24 * (pointOf oa.μ pc.2).lowPoint.length)).filter (0 < ·.2) = ptsR ++ [(aZc, 384)] from
        (congrArg (List.filter _) all_regions).trans (by decide +kernel),
      show oa.rest.length = 146 from all_len]
    rfl
  rw [h1]
  rfl

theorem live_block (hM : Mem G C rt σ d) {b : BitVec 64 × Nat} (h : b ∈ blocksW) : b ∈ σ.live := by
  rw [hM.near.live]
  exact List.mem_append_left _ (List.mem_reverse.mpr (blocks_eq ▸ h))

/-- **The arguments and the blocks are calm**: in the free bytes, or a live block. -/
theorem args_of (hF : HostFacts G C) (hM : Mem G C rt σ d) (hlo : 0x20000000 ≤ lo)
    (h : ∀ r ∈ rs, (0x20000000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x28000000 ∧ (r.1.toNat + r.2 ≤ lo ∨ R + 8 ≤ r.1.toNat)) ∨ r ∈ blocksW)
    (hp : rs.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) : HeapRegs σ rs lo R where
  calm r hr q hq := by
    rcases h r hr with ⟨h1, h2, -⟩ | hb
    · have := (NativeRustcX64.Sym.inRange_iff (by omega)).mp hq
      have ha : Area q := ⟨by omega, by omega⟩
      refine ⟨free_busy hF (.inl ha), fun ho ↦ ?_, by omega, by omega⟩
      have := hM.near.own_at ho
      omega
    · have h3 := hM.near.place r (List.mem_reverse.mpr (blocks_eq ▸ hb))
      have h4 := (NativeRustcX64.Sym.inRange_iff (by omega)).mp hq
      refine ⟨fun hy ↦ ?_, fun ho ↦ ?_, by omega, by omega⟩
      · rcases hy with hy | hy | ⟨s, -, hy⟩
        · omega
        · omega
        · have := win_low hF hy
          omega
      · obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
        exact hM.near.rt.2.1.1 r (live_block hM hb) i hi ho
  place r hr := by
    rcases h r hr with ⟨h1, h2, h3⟩ | hb
    · exact ⟨by omega, h2, h3⟩
    · have h3 := hM.near.place r (List.mem_reverse.mpr (blocks_eq ▸ hb))
      exact ⟨by omega, by omega, .inl (by omega)⟩
  apart := hp

theorem args_pcs (hF : HostFacts G C) (hM : Mem G C rt σ d) : HeapRegs σ rsP 0x21010008 0x21100008 :=
  args_of hF hM (by decide) (by decide +kernel) (by unfold Apart; decide +kernel)
theorem args_open (hF : HostFacts G C) (hM : Mem G C rt σ d) : HeapRegs σ rsO 0x21210008 0x21300008 :=
  args_of hF hM (by decide) (by decide +kernel) (by unfold Apart; decide +kernel)

omit [Host] [End] in
theorem stack_pcs (hS : S ≤ 0xF0000) : StackAt (mP d) S 0x21010008 0x21100008 := ⟨rfl, by omega, by decide, by decide⟩
omit [Host] [End] in
theorem stack_open (hS : S ≤ 0xF0000) : StackAt (mO d) S 0x21210008 0x21300008 := ⟨rfl, by omega, by decide, by decide⟩

/-! ## The image -/

omit [Host] [End] in
theorem openTables_mem : ∀ t ∈ openTables ++ calleeTables, t ∈ proveImageAll.tables := by heavy_decide
omit [Host] [End] in
theorem pcsTables_mem : ∀ t ∈ pcsOpenTables, t ∈ proveImageAll.tables := by heavy_decide
omit [Host] [End] in
theorem jobTables_mem : ∀ t ∈ openJobTables, t ∈ proveImageAll.tables := by heavy_decide
omit [Host] [End] in
theorem jumps_mem : ∀ j ∈ openJumps, j ∈ proveImageAll.jumps := by heavy_decide
omit [Host] [End] in
theorem callee_slots : ∀ v ∈ whirVtables ++ transformVtables ++ rowsVtables ++ fillEqVtables,
    (v.1, vtableCall, v.2) ∈ proveImageAll.slots := by heavy_decide
omit [Host] [End] in
theorem open_slots : ∀ v ∈ openVtables, (v.1, vtableCall, v.2) ∈ proveImageAll.slots := by heavy_decide
omit [Host] [End] in
theorem grind_slot : ∀ v ∈ [(Statement.TranscriptTier.grindVtableLabel, Statement.TranscriptTier.grindClaimSym)],
    (v.1, vtableCall, v.2) ∈ proveImageAll.slots := by heavy_decide
omit [Host] [End] in
theorem once_slot : ∀ v ∈ [(claimOnceVtableLabel, claimOnceClosureLabel)], (v.1, vtableCallMut, v.2) ∈ proveImageAll.slots := by heavy_decide
omit [Host] [End] in
theorem index_mem : ∀ l ∈ [inTaskTlsIndexLabel, scratchTlsIndexLabel, workerIdTlsIndexLabel], l ∈ proveImageAll.tls := by heavy_decide

omit [Host] [End] in
/-- `WHIR_QUERIES`' entries: each an address and a length. -/
theorem queries_mem : ∀ k ∈ List.range queriesSlots.length, (queriesTableLabel, 16 * k, (querySlot k).1) ∈ proveImageAll.slots ∧
    (queriesTableLabel, 16 * k + 8, w (querySlot k).2.length) ∈ proveImageAll.parts ∧ (querySlot k).2.length < 2 ^ 64 := by heavy_decide

/-- The label of the array of the query counts at `(16, 1)`, and that it is no label of the other data. -/
abbrev arrayL : Label := ".Lanon.94652743c5a109e45c8ff487e7f2c5e1.152"

omit [Host] [End] in
theorem array_mem : (arrayL, ProverAsm.Statement.Bus.wordsLE [223, 56, 30]) ∈ pcsOpenTables := by heavy_decide

omit [Host] [End] in
theorem array_other : (∀ t ∈ openTables ++ calleeTables ++ openJobTables, t.1 ≠ arrayL) ∧ (∀ j ∈ openJumps, j.1 ≠ arrayL) ∧
    (∀ l ∈ [inTaskTlsIndexLabel, scratchTlsIndexLabel, workerIdTlsIndexLabel], l ≠ arrayL) ∧ claimOnceVtableLabel ≠ arrayL ∧
    (∀ v ∈ openVtables ++ whirVtables ++ transformVtables ++ rowsVtables ++ fillEqVtables, v.1 ≠ arrayL) ∧ Statement.TranscriptTier.grindVtableLabel ≠ arrayL ∧
    arrayL ∉ roLabels ∧ ∀ s ∈ busyStatics, s.1 ≠ arrayL := by heavy_decide

omit [Host] [End] in
theorem array_label : arrayL ∈ proveLabels := table_label (pcsTables_mem _ array_mem)

omit [End] in
theorem array_eq : pa.queryArray = (addrOf arrayL, 24) := by
  have h : querySlot (PcsOpen.slotIdx 16 1) = (arrayL, [223, 56, 30]) := by decide +kernel
  show (addrOf (querySlot (PcsOpen.slotIdx 16 1)).1, 8 * (querySlot (PcsOpen.slotIdx 16 1)).2.length) = _
  rw [h]
  rfl

omit [End] in
/-- Parts of two objects are apart. -/
theorem apart_labels (hF : HostFacts G C) {l l' : Label} (hl : l ∈ proveLabels) (hl' : l' ∈ proveLabels) (hne : l ≠ l') {o n o' n' : Nat}
    (hn : o + n ≤ 0x4000) (hn' : o' + n' ≤ 0x4000) : Apart (addrOf l + BitVec.ofNat 64 o) n (addrOf l' + BitVec.ofNat 64 o') n' := by
  obtain ⟨e, -, -⟩ := part_at hF hl hn
  obtain ⟨e', -, -⟩ := part_at hF hl' hn'
  have := idxAddr_apart hl hl' hne
  unfold Apart
  rw [e, e']
  omega

omit [End] in
/-- An object is apart from the array. -/
theorem apart_array (hF : HostFacts G C) {l : Label} (hl : l ∈ proveLabels) (hne : l ≠ arrayL) {n : Nat} (hn : n ≤ 0x4000) :
    Apart (addrOf l) n (addrOf arrayL) 24 := by
  have h := apart_labels hF hl array_label hne (o := 0) (n := n) (o' := 0) (n' := 24) (by omega) (by decide)
  rwa [show ∀ a : BitVec 64, a + BitVec.ofNat 64 0 = a from BitVec.add_zero, show ∀ a : BitVec 64, a + BitVec.ofNat 64 0 = a from BitVec.add_zero] at h

omit [End] in
theorem read_grind (hF : HostFacts G C) : Read (addrOf Statement.TranscriptTier.grindVtableLabel, 48) :=
  read_vtables hF grind_slot _ List.mem_cons_self

omit [End] in
theorem read_once (hF : HostFacts G C) : Read claimOnceSlot := by
  have h := once_slot _ List.mem_cons_self
  exact read_part hF (slot_label h) (slots_calm _ h) (by decide)

omit [End] in
/-- All that the opening's jobs read is only read, and apart from the array of the query counts. -/
theorem read_open (hF : HostFacts G C) : ∀ r ∈ openRo, Read r ∧ Apart r.1 r.2 (addrOf arrayL) 24 := fun r hr ↦ by
  obtain ⟨n1, n2, n3, n4, n5, n6, -⟩ := array_other
  unfold openRo at hr
  rcases List.mem_append.mp hr with hr | hr
  · rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · rcases List.mem_append.mp hr with hr | hr
        · rcases List.mem_append.mp hr with hr | hr
          · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
            have hm := jobTables_mem t ht
            exact ⟨read_tables hF jobTables_mem _ (List.mem_map.mpr ⟨t, ht, rfl⟩),
              apart_array hF (table_label hm) (n1 t (List.mem_append_right _ ht)) (prove_fits.tables t hm)⟩
          · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hr
            have hm := jumps_mem j hj
            exact ⟨read_jump hF hm, apart_array hF (jump_label hm) (n2 j hj) (prove_fits.jumps j hm)⟩
        · have hr' := hr
          obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
          obtain ⟨l, hl, rfl⟩ := List.mem_map.mp (show t ∈ [inTaskTlsIndexLabel, scratchTlsIndexLabel, workerIdTlsIndexLabel].map addrOf from ht)
          exact ⟨read_index hF index_mem _ hr', apart_array hF (tls_label (index_mem l hl)) (n3 l hl) (show 16 ≤ 0x4000 by decide)⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · refine ⟨read_once hF, ?_⟩
          have h := apart_labels hF (slot_label (once_slot _ List.mem_cons_self)) array_label n4 (o := vtableCallMut) (n := 8) (o' := 0) (n' := 24) (by decide) (by decide)
          rwa [show addrOf arrayL + BitVec.ofNat 64 0 = addrOf arrayL from BitVec.add_zero _] at h
        · refine ⟨errno_read hF, .inl ?_⟩
          obtain ⟨e, h1, h2⟩ := errno_at hF
          have h3 := (read_obj hF array_label array_other.2.2.2.2.2.2.2 (n := 24) (by decide))
          obtain ⟨e', h4, -⟩ := part_at hF array_label (o := 0) (n := 24) (by decide)
          rw [show addrOf arrayL + BitVec.ofNat 64 0 = addrOf arrayL from BitVec.add_zero _] at e'
          dsimp only
          omega
    · have hm : ∀ v ∈ openVtables ++ whirVtables ++ transformVtables ++ rowsVtables ++ fillEqVtables, (v.1, vtableCall, v.2) ∈ proveImageAll.slots := fun v hv ↦ by
        simp only [List.append_assoc, List.mem_append] at hv
        rcases hv with h | h | h | h | h
        · exact open_slots v h
        all_goals exact callee_slots v (by simp only [List.mem_append]; tauto)
      refine ⟨read_vtables hF hm r hr, ?_⟩
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hp
      exact apart_array hF (slot_label (hm v hv)) (n5 v hv) (show vtableCall + 8 ≤ 0x4000 by decide)
  · obtain rfl := List.mem_singleton.mp hr
    exact ⟨read_grind hF, apart_array hF (slot_label (grind_slot _ List.mem_cons_self)) n6 (show 48 ≤ 0x4000 by decide)⟩

omit [End] in
theorem pcsRo_sub : ∀ r ∈ pcsOpenRo, r ∈ openRo := by
  intro r hr
  unfold pcsOpenRo at hr
  unfold openRo
  rcases List.mem_append.mp hr with hr | hr
  · rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hp
      refine List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨v, ?_, rfl⟩, rfl⟩))
      simp only [List.mem_append] at hv ⊢
      tauto
    · exact List.mem_append_right _ hr
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨t, ?_, rfl⟩))))
    rw [List.mem_singleton.mp ht]
    exact List.mem_cons_self

/-- **`WHIR_QUERIES` is in place.** -/
theorem queries_at (hF : HostFacts G C) (hM : Mem G C rt σ d) : QueriesAt d := fun k hk ↦ by
  obtain ⟨h1, h2, h3⟩ := queries_mem k (List.mem_range.mpr hk)
  exact ⟨(hM.near.file hF).slot (queriesTableLabel, 16 * k, (querySlot k).1) h1,
    ProverAsm.Bus.X64.wordAt_of_usizeAt (usizeAt_of ((hM.near.file hF).part (queriesTableLabel, 16 * k + 8, w (querySlot k).2.length) h2) h3)⟩

/-! ## The callees' needs -/

/-- What `grind` reads besides its state: bytes that a dispatch uses, `IN_TASK`'s among them. -/
theorem grind_busy (hF : HostFacts G C) (hT : ThreadFacts C) (hM : Mem G C rt σ d) {q : BitVec 64}
    (h : Statement.TranscriptTier.GrindShared pE wE 2 (tbE 0) cellW d q) : Busy q ∧ ¬ InRegions ((scW C).regions 2) q := by
  have key : DispatchReads pE wE 2 cellW d q ∨ q = itT := by
    rcases h with (h | h | h | h) | h | h
    · exact .inl (.inl h)
    · exact .inl (.inr (.inl h))
    · exact .inl (.inr (.inr (.inl h)))
    · exact .inl (.inr (.inr (.inr (.inl h))))
    · exact .inl (.inr (.inr (.inr (.inr h))))
    · exact .inr (byte_one h)
  rcases key with h | rfl
  · exact ⟨hM.near.busy hF hT (.inl h), reads_cell hF hT hM.near.data (hM.near.uses (.inl h))⟩
  · exact ⟨it_busy hT, it_scratch hT⟩

omit [End] in
theorem read_rc (hF : HostFacts G C) : Read (Statement.TranscriptTier.rcAddr, Statement.TranscriptTier.rcSize) :=
  read_obj hF (table_label rc_table) (tables_calm _ rc_table) (by decide)

/-- **The callees' needs.** -/
theorem callees_two {ts : List (Label × List UInt8)} (hF : HostFacts G C) (hT : ThreadFacts C) (hM : Mem G C rt σ d) (hm : m.dmem = d)
    (hts : ∀ t ∈ ts ++ calleeTables, t ∈ proveImageAll.tables) (hr : HeapRegs σ rs lo R) (hs : StackAt m S lo R) :
    CalleesPre S σ 2 pE wE (tbE 0) cellW ts (rs ++ (scW C).regions 2) m := by
  have hN := hM.near
  have hst := read_tables hF hts
  have hx := hN.index hF (index_mem _ List.mem_cons_self)
  unfold CalleesPre
  refine ⟨Near.panic hF hT hs hr.calm, by rw [hm]; exact ((hN.file hF).table _ rc_table).1, hN.tables hF hm hs hts, fun r h t ht ↦ ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, fun q hq ↦ ?_⟩
  · have ht := hst _ (List.mem_map.mpr ⟨t, ht, rfl⟩)
    rcases List.mem_append.mp h with h | h
    · exact .inr (Nat.le_trans ht.2.1 (Nat.le_trans (by decide) (hr.place r h).1))
    · exact scratch_read hT h ht
  · rw [hm]
    refine hN.rodata fun r h ↦ ?_
    rcases List.mem_append.mp h with h | h
    · exact ⟨(hst r h).1, (hst r h).2.1⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · have := panic_low hF
        exact ⟨Nat.le_trans (by decide) this.2, this.1⟩
      · exact ⟨(read_rc hF).1, (read_rc hF).2.1⟩
      · exact ⟨(read_grind hF).1, (read_grind hF).2.1⟩
  · rw [hm]
    exact hN.slot hF (grind_slot _ List.mem_cons_self)
  · rw [hm]
    exact fun v hv ↦ hN.vtable hF callee_slots hv
  · rw [hm]
    exact hx.1
  · rw [hm]
    exact hx.2.2
  · rw [hm]
    exact hN.inTask hF hT
  · rw [hm] at hq
    obtain ⟨hb, hc⟩ := grind_busy hF hT hM hq
    refine ⟨fun ⟨r, h', hin⟩ ↦ ?_, hN.own_busy hF hb⟩
    rcases List.mem_cons.mp h' with rfl | h'
    · exact busy_area (fun _ h ↦ (win_low hF h).2) hb (hs.area hin)
    rcases List.mem_append.mp h' with h' | h'
    · exact (hst r h').2.2.2 q hin hb
    rcases List.mem_append.mp h' with h' | h'
    · exact (hr.calm r h' q hin).1 hb
    · exact hc ⟨r, h', hin⟩

omit [End] in
/-- The scratches are off the arguments and the tables. -/
theorem scratch_args {ts : List (Label × List UInt8)} (hF : HostFacts G C) (hT : ThreadFacts C) (hts : ∀ t ∈ ts, t ∈ proveImageAll.tables)
    (hr : HeapRegs σ rs lo R) : ScratchPre 2 (scW C) (rs ++ tableRegions ts) :=
  scratchPre hT fun r h ↦ (List.mem_append.mp h).elim (fun h ↦ .inl (hr.calm r h)) fun h ↦ .inr (.inr (read_tables hF hts r h))

/-! ## The blocks that the calls take -/

theorem taken_eq (hM : Mem G C rt σ d) : oa.taken d = ownedW := by
  unfold OpenArgs.taken
  have e : wordOf d oa.data 8 = 0 := hM.word (a := aData) (n := 0) (by decide +kernel)
  rw [ite_eq_right (by rw [e]; decide : ¬ wordOf d oa.data 8 = 2)]
  dsimp only [oa]
  rw [hM.word (a := aStackVec) (n := 2048) (by decide +kernel), hM.word (a := off aData 72) (n := 66) (by decide +kernel),
    hM.word (a := off aData 96) (n := 11) (by decide +kernel), hM.word (a := off aData 120) (n := 4095) (by decide +kernel),
    hM.word (a := off aData 56) (n := aCw.toNat) (by decide +kernel), hM.word (a := off aData 48) (n := 16384) (by decide +kernel)]
  decide

theorem taken_pcs (hM : Mem G C rt σ d) : pa.taken d = ownedW := (taken_eq hM)

theorem owned_live (hM : Mem G C rt σ d) : ∀ b ∈ ownedW, b ∈ σ.live := fun b hb ↦
  live_block hM ((by decide +kernel : ∀ b ∈ ownedW, b ∈ blocksW) b hb)

theorem proof_live (hM : Mem G C rt σ d) : ∀ b ∈ (⟨(aProof, 32), (8, 0), []⟩ : PsBufs).blocks, b ∈ σ.live := fun b hb ↦
  live_block hM ((by decide +kernel : ∀ b ∈ (⟨(aProof, 32), (8, 0), []⟩ : PsBufs).blocks, b ∈ blocksW) b hb)

omit [Host] [End] in
theorem placement_vars : (layoutW.placement Verifier.qkeccak).variableCount = 10 := by heavy_decide

/-! ## `pcs::open` -/

theorem array_pre (hF : HostFacts G C) (hT : ThreadFacts C) (hM : Mem G C rt σ d) : QueryArrayPre σ 2 pE wE (tbE 0) cellW (scW C) pa d := by
  obtain ⟨n1, -, -, -, -, -, n7, n8⟩ := array_other
  have hr : Read (addrOf arrayL, 24) := read_obj hF array_label n8 (show 24 ≤ 0x4000 by decide)
  unfold QueryArrayPre
  rw [array_eq]
  refine ⟨?_, hr.2.2.1, fun t ht ↦ ?_, fun p hp ↦ ⟨fun h ↦ hr.2.2.2 p hp (grind_busy hF hT hM h).1, fun h ↦ hr.2.2.2 p hp (hM.near.busy hF hT (.inr h)),
    fun _ h ↦ free_ro hF (.inr ⟨arrayL, ⟨array_label, n8, n7⟩, win_of0 hF array_label (show 24 ≤ 0x4000 by decide) hp⟩) h⟩⟩
  · obtain ⟨e, -, -⟩ := part_at hF array_label (o := 0) (n := 24) (by decide)
    rw [show addrOf arrayL + BitVec.ofNat 64 0 = addrOf arrayL from BitVec.add_zero _] at e
    dsimp only
    rw [e]
    unfold idxAddr
    omega
  · have hm := openTables_mem t ht
    exact (apart_array hF (table_label hm) (n1 t (List.mem_append_left _ ht)) (prove_fits.tables t hm)).symm

omit [Host] [End] in
theorem queries_label : queriesTableLabel ∈ proveLabels := slot_label (queries_mem 0 (List.mem_range.mpr (by decide))).1

/-- **`PcsOpenPre` holds at `mP`**, with two threads and `S` bytes of stack. -/
theorem pcs_pre_two (hF : HostFacts G C) (hT : ThreadFacts C) (hM : Mem G C rt σ d) (hS : S ≤ 0xF0000) :
    PcsOpenPre rt S σ 2 pE wE (tbE 0) cellW (scW C) pa (mP d) := by
  have hN := hM.near
  have hs : StackAt (mP d) S 0x21010008 0x21100008 := stack_pcs hS
  have hr := args_pcs hF hM
  have hro := fun r h ↦ (read_open hF r (pcsRo_sub r h)).1
  have hts : ∀ t ∈ (openTables ++ pcsOpenTables) ++ calleeTables, t ∈ proveImageAll.tables := fun t ht ↦ by
    simp only [List.mem_append] at ht
    rcases ht with (h | h) | h
    · exact openTables_mem t (List.mem_append_left _ h)
    · exact pcsTables_mem t h
    · exact openTables_mem t (List.mem_append_right _ h)
  unfold PcsOpenPre
  dsimp only
  rw [show (mP d).dmem = d from rfl, regions_pcs hM, ood_block hM, taken_pcs hM]
  refine ⟨hN.rtPre hF rfl hs, hN.pool hF hT, show (0x21100008#64).toNat % 16 = 8 by decide, rfl,
    callees_two hF hT hM rfl hts hr hs, fun v hv ↦ hN.vtable hF open_slots hv, queries_at hF hM,
    hs.low_off (read_obj hF queries_label (slots_calm _ (queries_mem 0 (List.mem_range.mpr (by decide))).1) (show 16 * queriesSlots.length ≤ 0x4000 by decide)).2.1, array_pre hF hT hM,
    hN.rodata fun r h ↦ ⟨(hro r h).1, (hro r h).2.1⟩, fun r h ↦ hs.low_off (hro r h).2.1, fun p h ↦ hs.scratch hF hT h, rfl, ps_at hM, rfl, committed_at hM, by decide,
    zW_len, rfl, stack_at hM, ?_, by decide, by decide, rfl, ?_, claims_rest hM, fun c h ↦ sliced_all c (List.mem_append_left _ h), rfl, ring_at hM, ?_,
    ?_, by decide, rfl, ?_, owned_live hM, live_block hM (by decide), fun _ h ↦ h, proof_live hM,
    (hN.regionsRo hF hr (ts := []) (fun _ h ↦ absurd h List.not_mem_nil) hs).1, scratch_args hF hT hts hr, hN.shared hF hT rfl hs hr.calm⟩
  · decide
  · exact rest_len.symm
  · exact (List.length_replicate).trans placement_vars.symm
  · show (layoutW.placement Verifier.qkeccak).variableCount ≤ 16
    rw [placement_vars]
    decide
  · decide

/-- The opening's constants are read only. -/
theorem read_image (hF : HostFacts G C) : ∀ r ∈ openReadOnly, Read r := fun r hr ↦ by
  rcases List.mem_append.mp hr with hr | hr
  · rcases List.mem_append.mp hr with hr | hr
    · exact read_tables hF openTables_mem r hr
    · exact (read_open hF r hr).1
  · exact read_vtables hF grind_slot r hr

/-- **`PcsImage` holds at `mP`.** -/
theorem pcs_image_two (hF : HostFacts G C) (hT : ThreadFacts C) (hM : Mem G C rt σ d) (hS : S ≤ 0xF0000) :
    PcsImage S σ 2 pE wE (tbE 0) cellW (scW C) aPs (mP d) := by
  have hN := hM.near
  have hs : StackAt (mP d) S 0x21010008 0x21100008 := stack_pcs hS
  have hro := read_image hF
  have hit := it_at hT
  have lt : ∀ r ∈ openReadOnly, ∀ q, InRange r.1 r.2 q → r.1.toNat ≤ q.toNat ∧ q.toNat < 0x5000000 := fun r h q hq ↦ by
    have := (hro r h).2.1
    have := (NativeRustcX64.Sym.inRange_iff (by omega)).mp hq
    omega
  have live : ∀ b ∈ σ.live, ∀ q, InRange b.1 b.2 q → 0x10000000 ≤ q.toNat ∧ q.toNat < 0x20000000 := fun b hb q hq ↦ by
    rw [hN.live] at hb
    rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨h1, h2⟩ := hN.place b hb
      have := (NativeRustcX64.Sym.inRange_iff (by omega)).mp hq
      omega
    · have := live_at hb hq
      omega
  refine ⟨link_ok hF, ⟨fun r h ↦ ?_, fun r h hq ↦ ?_⟩, fun r h ↦ Nat.le_trans (by decide) (hro r h).1, fun q ⟨r, h, hq⟩ ⟨b, hb, hq'⟩ ↦ ?_, fun q ⟨r, h, hq⟩ ⟨r', h', hq'⟩ ↦ ?_,
    got_free hF fun q hq ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hro r h
    exact ⟨(open_fixed r h).2, by unfold NoWrap; omega, h3, fun q hq ↦ hN.some q (by have := lt r h q hq; omega) (by have := lt r h q hq; omega), fun q hq ho ↦ by have := lt r h q hq; have := hN.own_at ho; omega,
      fun q hq hx ↦ by have := lt r h q hq; have := (hs.area hx).1; omega, fun q hq hx ↦ h4 q hq (hN.busy hF hT hx), fun q hq hx ↦ h4 q hq (scratch_busy hT hx)⟩
  · have := lt r h _ hq
    have h5 : 0x30000000 ≤ (tbE 0 + addrOf inTaskDtpoffLabel).toNat := hit.1
    omega
  · have := lt r h q hq
    have := live b hb q hq'
    omega
  · have := lt r (List.mem_append_right _ h) q hq
    obtain rfl := List.mem_singleton.mp h'
    have := rgN (A := 0x20060000) (n := 288) hq' (by decide)
    omega
  · obtain rfl : q = itT := byte_one hq
    omega
  · rcases h with h | ⟨i, hi, h⟩
    · exact it_used hF hT hN.data (hN.uses (.inl h))
    · exact it_scratch hT ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, h⟩
  · obtain ⟨r, h1, h2⟩ := ro_fixed h
    have h3 := (fixed_off hF h1 h2).1
    have h5 : 0x30000000 ≤ (tbE 0 + addrOf inTaskDtpoffLabel).toNat := hit.1
    unfold inTaskAt at h3
    omega
  · have h1 := (hN.rt.2.1.2.2 b hb).2.1
    have h2 := (hN.rt.2.1.2.2 b hb).2.2.2.2.1
    have h3 := live b hb (b.1 + BitVec.ofNat 64 (b.2 - 1)) (ProverAsm.Runtime.inRange_add (by omega))
    have e : (b.1 + BitVec.ofNat 64 (b.2 - 1)).toNat = b.1.toNat + (b.2 - 1) := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      unfold NoWrap at h1
      omega
    unfold Apart
    rw [hs.sub]
    omega

/-- **`PcsEntry` holds at `mP`.** -/
theorem pcs_entry_two (hF : HostFacts G C) (hT : ThreadFacts C) (hM : Mem G C rt σ d) (hS : S ≤ 0xF0000) :
    PcsEntry rt S σ 2 pE wE (tbE 0) cellW (scW C) pa (mP d) := by
  have hN := hM.near
  have hs : StackAt (mP d) S 0x21010008 0x21100008 := stack_pcs hS
  have hro := read_open hF
  exact {
    pre := pcs_pre_two hF hT hM hS
    ro := by
      rw [show (mP d).dmem = d from rfl, regions_pcs hM]
      exact hN.regionsRo hF (args_pcs hF hM) (fun r h ↦ (hro r h).1) hs
    counts := by
      rw [array_eq]
      exact fun r h ↦ (hro r h).2
    consts := ⟨hN.tables hF rfl hs jobTables_mem, fun j hj ↦ hN.jump hF (jumps_mem j hj)⟩
    tls := ⟨hN.index hF (index_mem _ (by decide)), hN.index hF (index_mem _ (by decide))⟩
    safe := ⟨hN.rodata fun r h ↦ ⟨(hro r h).1.1, (hro r h).1.2.1⟩, scratchPre (σ := σ) hT fun r h ↦ .inr (.inr (hro r h).1), fun _ h ↦ hs.scratch hF hT h⟩
    once := ⟨hN.slot hF (once_slot _ List.mem_cons_self), hN.errno hF rfl hs⟩
    links := ⟨(hN.loader (m := mP d) hF rfl).scratch, hF.cxa⟩
    backing := backing_at hM
    image := pcs_image_two hF hT hM hS }

/-! ## `open_batch_mixed_whir_stacked` -/

/-- **`OpenPre` holds at `mO`**, with two threads and `S` bytes of stack. -/
theorem open_pre_two (hF : HostFacts G C) (hT : ThreadFacts C) (hM : Mem G C rt σ d) (hS : S ≤ 0xF0000) :
    OpenPre rt S σ 2 pE wE (tbE 0) cellW (scW C) oa (mO d) := by
  have hN := hM.near
  have hs : StackAt (mO d) S 0x21210008 0x21300008 := stack_open hS
  have hr := args_open hF hM
  have hro := fun r h ↦ (read_open hF r h).1
  unfold OpenPre
  rw [show (mO d).dmem = d from rfl, regions_open, taken_eq hM]
  refine ⟨hN.rtPre hF rfl hs, hN.pool hF hT, show (0x21300008#64).toNat % 16 = 8 by decide, rfl,
    callees_two hF hT hM rfl openTables_mem hr hs, fun v hv ↦ hN.vtable hF open_slots hv, rfl, ps_at hM, rfl, ladder_eq, rfl, stack_at hM, ?_, by decide, by decide, rfl, data_at hM,
    rfl, config_at hM, rfl, ?_, claims_at hM, sliced_all, hM.word (a := off rspO 16) (n := aRing.toNat) (by decide +kernel), ring_at hM, ?_, ?_, by decide, rfl, ?_,
    hN.mapped (a := off rspO 8) (by decide) (by decide), owned_live hM, fun _ h ↦ h, proof_live hM,
    hN.regionsRo hF hr hro hs, scratch_args hF hT openTables_mem hr, hN.shared hF hT rfl hs hr.calm, hN.tables hF rfl hs jobTables_mem, fun j hj ↦ hN.jump hF (jumps_mem j hj),
    hN.index hF (index_mem _ (by decide)), hN.index hF (index_mem _ (by decide)), hN.rodata fun r h ↦ ⟨(hro r h).1, (hro r h).2.1⟩, scratchPre (σ := σ) hT fun r h ↦ .inr (.inr (hro r h)),
    fun _ h ↦ hs.scratch hF hT h, hN.slot hF (once_slot _ List.mem_cons_self), hN.errno hF rfl hs, (hN.loader (m := mO d) hF rfl).scratch, hF.cxa, ?_⟩
  · decide
  · exact (hM.word (a := off rspO 8) (n := 146) (by decide +kernel)).trans all_len.symm
  · exact (List.length_replicate).trans placement_vars.symm
  · show (layoutW.placement Verifier.qkeccak).variableCount ≤ 16
    rw [placement_vars]
    decide
  · decide
  · show allW.length + 1 ≤ _
    rw [all_len]
    decide

end

end

#guard_axioms pcs_image_two
#guard_axioms pcs_entry_two
#guard_axioms open_pre_two

end ProverAsm.Witness.TwoState.OpenTwo
