module

public import ProverX64V3Clmul.Runtime.Witness.Joint.States.Kit
public import ProverAsm.Witness.WhirPre
import ProverAsm.Commit.X64.RegionsRo
import ProverAsm.Heavy

/-!
# States of the opening, with two threads

The preconditions of `open_batch_mixed_whir_stacked` (`open_pre_two`), of `recursive_prover_with_prepared_basis`
(`rec_pre_two`), of the fragments of the two functions (`fragment_pre_two`) and of the ring switch in the first
(`ring_pre_two`) hold, each at one state with a pool of two threads, one of which has not started, and with at most
`0xF0000` bytes of stack.

The arguments are those of `ProverAsm/Witness/WhirPre.lean`: `μ = 16`, `ρ = 1`, one lane of `2 ^ 10` zero words, no claim,
a ring claim with 64 zero slices. They are in `Area` here. The heap blocks that the two functions take (`ownedW`) are
live. It is no state that a run is shown to reach.
-/

namespace ProverAsm.Witness.TwoState.WhirTwo

open NativeRustcX64 LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash XmssAsm.Witness ProverAsm.Runtime
open ProverAsm.Runtime.LibcWitness.Two (End tbE pE wE)
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.ImageWindows ProverAsm.Witness.EntryProve
open ProverAsm.Witness.WarmProve
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Transcript
open ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64 ProverAsm.Contract.Whir
open ProverAsm.Statement (TablesAt tableRegions vtableRegions dispatchVtables tlsIndexRegions RodataSafe ApartTables)
open ProverAsm.Witness.Commit (Ent w usizeAt_of sponge spongeBytes spongeBytes_state length_spongeBytes noWrap_of)
open ProverAsm.Contract.Commit (length_flatMap_toBytes length_nttTables)
open ProverAsm.Witness.WhirPre (stackW stackW_len levels ladder_eq layout0 terms0 basis0 word0 slices0 cutNodes_len
  nttEvals_len length_flatMap_E length_flatMap_digest emptyVec termsEnts)

set_option maxRecDepth 100000

@[expose] public section

/-! ## The data -/

abbrev aPs : BitVec 64 := 0x20060000
abbrev aStackVec : BitVec 64 := 0x20070000
abbrev aData : BitVec 64 := 0x20080000
abbrev aConfig : BitVec 64 := 0x20090000
abbrev aRates : BitVec 64 := 0x20091000
abbrev aFolds : BitVec 64 := 0x20092000
abbrev aQueries : BitVec 64 := 0x20093000
abbrev aRing : BitVec 64 := 0x200A0000
abbrev aRingClaim : BitVec 64 := 0x200A1000
abbrev aSlices : BitVec 64 := 0x200A2000
abbrev aPoint : BitVec 64 := 0x200A3000
abbrev aClaims : BitVec 64 := 0x200A4000
abbrev aBasis : BitVec 64 := 0x200B0000
abbrev aTarget : BitVec 64 := 0x200B1000
abbrev aStackBuf : BitVec 64 := 0x20100000
abbrev aEv : BitVec 64 := 0x20200000
abbrev aTb : BitVec 64 := 0x20300000
abbrev aNodes : BitVec 64 := 0x20400000
/-- The stack pointers of the two calls and of the fragments. -/
abbrev rspO : BitVec 64 := 0x21100008
abbrev rspR : BitVec 64 := 0x21300008
abbrev rspF : BitVec 64 := 0x21500000

/-- An empty `Vec`, its dangling pointer `8`. -/
def emptyW (a : BitVec 64) : List (BitVec 64 × Nat) := [(a, 0), (off a 8, 8), (off a 16, 0)]

/-- The words. -/
def wsW : List (BitVec 64 × Nat) := [
  -- The `ProverState` after its sponge: an empty proof, no opening.
  (off aPs 240, 0), (off (off aPs 240) 8, 1), (off (off aPs 240) 16, 0), (off aPs 264, 0), (off aPs 272, 8), (off aPs 280, 0),
  -- The stack's `Vec`.
  (aStackVec, 1024), (off aStackVec 8, 0x20100000), (off aStackVec 16, 1024),
  -- The `ProverData`.
  (aData, 2), (off aData 8, 11), (off aData 16, 8), (off aData 24, 1), (off aData 32, 1), (off aData 40, 0), (off aData 48, 1),
  (off aData 72, 66), (off (off aData 72) 8, 0x20200000), (off (off aData 72) 16, 66),
  (off (off aData 72) 24, 11), (off (off (off aData 72) 24) 8, 0x20300000), (off (off (off aData 72) 24) 16, 11),
  (off aData 120, 4095), (off (off aData 120) 8, 0x20400000), (off (off aData 120) 16, 4095),
  (off (off aData 120) 24, 0), (off (off aData 120) 32, 2048), (off aData 160, 8),
  -- The `WhirConfig` and its buffers.
  (aConfig, 3), (off aConfig 8, 0x20091000), (off aConfig 16, 3), (off aConfig 24, 3), (off (off aConfig 24) 8, 0x20092000),
  (off (off aConfig 24) 16, 3), (off aConfig 48, 0x20093000), (off aConfig 56, 3),
  (off aRates (8 * 0), 1), (off aRates (8 * 1), 4), (off aRates (8 * 2), 7),
  (off aFolds (8 * 0), 6), (off aFolds (8 * 1), 4), (off aFolds (8 * 2), 4),
  (off aQueries (8 * 0), 223), (off aQueries (8 * 1), 56), (off aQueries (8 * 2), 30),
  -- The `RingSwitchOpen` and its claim.
  (aRing, 1), (off aRing 8, 0x200A1000), (off aRing 16, 1), (off aRing 24, 0),
  (aRingClaim, 0), (off aRingClaim 8, 0x200A3000), (off aRingClaim 16, 0),
  (off aRingClaim 24, 64), (off (off aRingClaim 24) 8, 0x200A2000), (off (off aRingClaim 24) 16, 64),
  -- The stack words of the two calls, and the fragment's frame's.
  (off rspO 8, 0), (off rspO 16, 0x200A0000), (off rspR 8, 0x20060000),
  (off rspF 104, 0x200A1000), (off rspF 280, 0x20060000), (off rspF 18072, 0x200A0000)] ++
  -- The basis.
  emptyW aBasis ++ (emptyW (off aBasis 24) ++ emptyW (off (off aBasis 24) 24) ++ emptyW (off (off aBasis 24) 48) ++
    emptyW (off (off aBasis 24) 72) ++ emptyW (off (off aBasis 24) 96) ++
    [(off (off aBasis 24) 120, 10), (off (off aBasis 24) 128, 10)])

/-- The sponge, the slices, the target, and the buffers. Only their lengths are computed. -/
def osW : List Ent := [
  (aPs, 240, spongeBytes), (aSlices, 1536, slices0.flatMap E.toBytes), (aTarget, 24, (0 : E).toBytes),
  (aStackBuf, 8192, stackW.flatMap K.toBytes), (aEv, 528, (nttEvals 11).flatMap K.toBytes),
  (aTb, 67584, (nttTables 11).flatMap K.toBytes),
  (aNodes, 131040, (cutNodes 11 (cutOf 11) word0).flatMap digestBytes)]

def esW : List Ent := wsW.map (fun p ↦ (p.1, 8, w p.2)) ++ osW

/-- Their places. -/
def layW : List (BitVec 64 × Nat) := wsW.map (fun p ↦ (p.1, 8)) ++
  [(aPs, 240), (aSlices, 1536), (aTarget, 24), (aStackBuf, 8192), (aEv, 528), (aTb, 67584), (aNodes, 131040)]

/-- The heap blocks of the stack and of the `ProverData`. -/
def ownedW : List (BitVec 64 × Nat) := [(aStackBuf, 8192), (aEv, 528), (aTb, 67584), (aNodes, 131040)]

/-- `open_batch_mixed_whir_stacked`'s arguments. -/
def oa : OpenArgs where
  ps := aPs
  sponge := sponge
  proof := []
  openings := []
  psBufs := ⟨(1, 0), (8, 0), []⟩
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
  claimPtrs := []
  rest := []
  ring := aRing
  ringBufs := ⟨aRingClaim, aPoint, aSlices⟩
  layout := layout0
  point := []
  slices := slices0
  owned := ownedW

/-- `recursive_prover_with_prepared_basis`'s arguments. -/
def ra : RecArgs where
  config := aConfig
  configBufs := ⟨aRates, aFolds, aQueries⟩
  μ := 16
  ρ := 1
  levels := levels
  stackVec := aStackVec
  stackBuf := aStackBuf
  stack := stackW
  basis := aBasis
  B := basis0
  target := aTarget
  targetVal := 0
  data := aData
  dataBufs := ⟨aEv, aTb, aNodes⟩
  ps := aPs
  sponge := sponge
  proof := []
  openings := []
  psBufs := ⟨(1, 0), (8, 0), []⟩
  owned := ownedW

/-- The regions of the two calls. -/
def rsO : List (BitVec 64 × Nat) := [(aPs, 288), (aStackVec, 24), (aData, 168), (aConfig, 64), (aClaims, 0), (aRing, 32),
  (aRingClaim, 48), (aPoint, 0), (aSlices, 1536), (aRates, 24), (aFolds, 24), (aQueries, 24)] ++ ownedW
def rsR : List (BitVec 64 × Nat) := [(aPs, 288), (aStackVec, 24), (aBasis, 160), (aTarget, 24), (aData, 168), (aConfig, 64),
  (aRates, 24), (aFolds, 24), (aQueries, 24)] ++ ownedW

section
variable [Kraken.Labels] [End]

/-- The entry of `open_batch_mixed_whir_stacked`. -/
def mO (G C : Label → Nat) : MachineData where
  regs := { rsp := 0x21100008, rdi := 0x20060000, rsi := 16, rdx := 0x20070000, rcx := 0x20080000, r8 := 0x20090000,
            r9 := 0x200A4000 }
  dmem := dT G C esW

/-- The entry of `recursive_prover_with_prepared_basis`. -/
def mR (G C : Label → Nat) : MachineData where
  regs := { rsp := 0x21300008, rdi := 0x20090000, rsi := 16, rdx := 0x20070000, rcx := 0x200B0000, r8 := 0x200B1000,
            r9 := 0x20080000 }
  dmem := dT G C esW

/-- A fragment's start, in the frame of `open_batch_mixed_whir_stacked`; RBX the ring claims' count. -/
def mF (G C : Label → Nat) : MachineData where
  regs := { rsp := 0x21500000, rbx := 1 }
  dmem := dT G C esW

end

end

public section

theorem lay_whir : esW.map (fun e ↦ (e.1, e.2.1)) = layW := by
  unfold esW layW
  rw [List.map_append, List.map_map]
  rfl

theorem data_whir : Data esW where
  len e he := by
    rcases List.mem_append.mp he with he | he
    · obtain ⟨p, -, rfl⟩ := List.mem_map.mp he
      exact NativeRustc.length_wordBytes _
    · have h : ∀ e ∈ osW, e.2.2.length = e.2.1 := by
        unfold osW
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, length_spongeBytes,
          length_flatMap_toBytes, length_flatMap_E, length_flatMap_digest, length_nttTables, nttEvals_len, cutNodes_len,
          stackW_len, slices0, List.length_replicate]
        decide
      exact h e he
  lay := by
    rw [lay_whir]
    decide +kernel
  area x hx := by
    have h : ∀ r ∈ layW, 0x20000000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x28000000 := by decide +kernel
    exact h (x.1, x.2.1) (lay_whir ▸ List.mem_map.mpr ⟨x, hx, rfl⟩)

theorem blocks_whir : Blocks ownedW := ⟨by decide, by unfold Apart; decide⟩

theorem place_open : ∀ r ∈ rsO, (0x20000000 ≤ r.1.toNat ∨ r = (qT, 64)) ∧ r.1.toNat + r.2 ≤ 0x28000000 ∧
    (r.1.toNat + r.2 ≤ 0x21010008 ∨ 0x21100008 + 8 ≤ r.1.toNat) := by decide

theorem place_rec : ∀ r ∈ rsR, (0x20000000 ≤ r.1.toNat ∨ r = (qT, 64)) ∧ r.1.toNat + r.2 ≤ 0x28000000 ∧
    (r.1.toNat + r.2 ≤ 0x21210008 ∨ 0x21300008 + 8 ≤ r.1.toNat) := by decide

theorem regions_open : oa.regions ++ oa.owned ++ oa.psBufs.blocks = rsO := rfl

theorem regions_rec : ra.regions ++ ra.owned ++ ra.psBufs.blocks = rsR := rfl

/-! ## The image -/

theorem openTables_mem : ∀ t ∈ openTables ++ calleeTables, t ∈ proveImageAll.tables := by decide +kernel
theorem recTables_mem : ∀ t ∈ recTables ++ calleeTables, t ∈ proveImageAll.tables := by decide +kernel
theorem jobTables_mem : ∀ t ∈ openJobTables, t ∈ proveImageAll.tables := by decide +kernel
theorem jumps_mem : ∀ j ∈ openJumps, j ∈ proveImageAll.jumps := by decide +kernel
theorem callee_slots : ∀ v ∈ whirVtables ++ transformVtables ++ rowsVtables ++ fillEqVtables,
    (v.1, vtableCall, v.2) ∈ proveImageAll.slots := by decide +kernel
theorem open_slots : ∀ v ∈ openVtables, (v.1, vtableCall, v.2) ∈ proveImageAll.slots := by decide +kernel
theorem grind_slot : ∀ v ∈ [(Statement.TranscriptTier.grindVtableLabel, Statement.TranscriptTier.grindClaimSym)],
    (v.1, vtableCall, v.2) ∈ proveImageAll.slots := by decide +kernel
theorem once_slot : ∀ v ∈ [(claimOnceVtableLabel, claimOnceClosureLabel)], (v.1, vtableCallMut, v.2) ∈ proveImageAll.slots := by
  decide +kernel
theorem index_mem : ∀ l ∈ [inTaskTlsIndexLabel, scratchTlsIndexLabel, workerIdTlsIndexLabel], l ∈ proveImageAll.tls := by
  decide +kernel

section
variable [Kraken.Labels] {G C : Label → Nat} {S lo R : Nat} {m : MachineData} {es : List Ent} {rs : List (BitVec 64 × Nat)}

theorem still_grind (hF : HostFacts G C) : Still (addrOf Statement.TranscriptTier.grindVtableLabel, 48) :=
  still_vtables hF grind_slot _ List.mem_cons_self

theorem still_once (hF : HostFacts G C) : Still claimOnceSlot := by
  have h := once_slot _ List.mem_cons_self
  exact still_part hF (slot_label h) (slots_calm _ h) (by decide)

/-- All that the opening's jobs read is only read. -/
theorem read_open (hF : HostFacts G C) : ∀ r ∈ openRo, Read r := fun r hr => by
  unfold openRo at hr
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with (((h | h) | h) | h | h) | h
  · exact read_still hF (still_tables hF jobTables_mem r h)
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
    exact read_still hF (still_jump hF (jumps_mem j hj))
  · exact read_still hF (still_index hF index_mem r h)
  · exact h ▸ read_still hF (still_once hF)
  · exact h ▸ errno_read hF
  · refine read_still hF (still_vtables hF (vs := openVtables ++ whirVtables ++ transformVtables ++ rowsVtables ++ fillEqVtables) ?_ r h)
    intro v hv
    simp only [List.append_assoc, List.mem_append] at hv
    rcases hv with h | h | h | h | h
    · exact open_slots v h
    all_goals exact callee_slots v (by simp only [List.mem_append]; tauto)
  · exact h ▸ read_still hF (still_grind hF)

/-- A calm region is apart from a region of the image. -/
theorem calm_still {r t : BitVec 64 × Nat} (hr : 0x10000000 ≤ r.1.toNat) (ht : Still t) : Apart r.1 r.2 t.1 t.2 :=
  .inr (Nat.le_trans ht.2.1 (Nat.le_trans (by decide) hr))

/-- A scratch's region is apart from a region of the image. -/
theorem scratch_still (hT : ThreadFacts C) {r t : BitVec 64 × Nat} (hr : r ∈ (scW C).regions 2) (ht : Still t) :
    Apart r.1 r.2 t.1 t.2 := by
  obtain ⟨i, hi, hr⟩ := List.mem_flatMap.mp hr
  have hi : i < 2 := List.mem_range.mp hi
  rcases List.mem_cons.mp hr with rfl | hr
  · have h := local_block hT hi scratch_mem (q := tbE i + addrOf scratchDtpoffLabel) (by
      unfold InRange
      rw [BitVec.sub_self]
      decide)
    rw [← cell_eq hT] at h
    exact calm_still (r := (scratchCell ((scW C).tbs i) (scW C).off, scratchCellBytes)) (by
      have h : (0x30000000 ≤ (scratchCell ((scW C).tbs i) (scW C).off).toNat ∧ (scratchCell ((scW C).tbs i) (scW C).off).toNat < 0x30000098) ∨
        (0x10000390 ≤ (scratchCell ((scW C).tbs i) (scW C).off).toNat ∧ (scratchCell ((scW C).tbs i) (scW C).off).toNat < 0x10000428) := h
      dsimp only
      omega) ht
  · obtain rfl := List.mem_singleton.mp hr
    have h1 := ht.1
    have h2 : (lineBlock ((scW C).lines i)) = (0x40#64, 0) := rfl
    rw [h2]
    exact .inl (Nat.le_trans (by decide) h1)

theorem args_open (hF : HostFacts G C) : ArgRegs rsO 0x21010008 0x21100008 := arg_regs hF place_open (by unfold Apart; decide)
theorem args_rec (hF : HostFacts G C) : ArgRegs rsR 0x21210008 0x21300008 := arg_regs hF place_rec (by unfold Apart; decide)

variable [End]

theorem stack_open (hS : S ≤ 0xF0000) : StackAt (mO G C) S 0x21010008 0x21100008 := ⟨rfl, by omega, by decide, by decide⟩
theorem stack_rec (hS : S ≤ 0xF0000) : StackAt (mR G C) S 0x21210008 0x21300008 := ⟨rfl, by omega, by decide, by decide⟩
theorem stack_frag (hS : S ≤ 0xF0000) : StackAt (mF G C) S 0x21410000 0x21500000 := ⟨rfl, by omega, by decide, by decide⟩

/-- What `grind` reads beside its state: bytes that a dispatch uses, and `IN_TASK`'s. -/
theorem grind_busy (hF : HostFacts G C) (hT : ThreadFacts C) (hD : Data es) {q : BitVec 64}
    (h : Statement.TranscriptTier.GrindShared pE wE 2 (tbE 0) cellW (dT G C es) q) :
    DispatchReads pE wE 2 cellW (dT G C es) q ∨ q = itT := by
  rcases h with (h | h | h | h) | h | h
  · exact .inl (.inl h)
  · exact .inl (.inr (.inl h))
  · exact .inl (.inr (.inr (.inl h)))
  · exact .inl (.inr (.inr (.inr (.inl h))))
  · exact .inl (.inr (.inr (.inr (.inr h))))
  · exact .inr (byte_one h)

/-- **The callees' needs**, for the read-only data `ts` of the image and calm regions `rs`. -/
theorem callees_two {L : List (BitVec 64 × Nat)} {ts : List (Label × List UInt8)} (hF : HostFacts G C) (hT : ThreadFacts C)
    (hD : Data es) (hm : m.dmem = dT G C es) (hts : ∀ t ∈ ts ++ calleeTables, t ∈ proveImageAll.tables)
    (hr : ArgRegs rs lo R) (hs : StackAt m S lo R) :
    CalleesPre S (withLive L) 2 pE wE (tbE 0) cellW ts (rs ++ (scW C).regions 2) m := by
  have hst := still_tables hF hts
  have hx := index_args hF hT hD
  unfold CalleesPre
  refine ⟨args_panic hF hT hD hm (ts := []) (fun r h => .inl (hr.calm r h)) (fun _ h => absurd h List.not_mem_nil) hs,
    by rw [hm]; exact rc_at hF hD, hs.tables hF hD hm hts, fun r h t ht => ?_, rodata_low hD hm fun r h => ?_, ?_, ?_, ?_, ?_, ?_,
    fun q hq => ?_⟩
  · have ht := hst _ (List.mem_map.mpr ⟨t, ht, rfl⟩)
    exact (List.mem_append.mp h).elim (fun h => calm_still (hr.place r h).1 ht) fun h => scratch_still hT h ht
  · rcases List.mem_append.mp h with h | h
    · exact (hst r h).2.1
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · exact panic_place hF
      · exact (still_rc hF).2.1
      · exact (still_grind hF).2.1
  · rw [hm]
    exact vtables_at hF hD grind_slot List.mem_cons_self
  · rw [hm]
    exact fun v hv => vtables_at hF hD callee_slots hv
  · rw [hm]
    exact hx.1.1
  · rw [hm]
    exact hx.1.2
  · rw [hm]
    exact hx.2
  · rw [hm] at hq
    have hi := it_at hT
    rcases grind_busy hF hT hD hq with h | rfl
    · have hb := reads_busy hF hT hD h
      have hw : ∀ l, Win l q → q.toNat < 0x5000000 := fun l h => (win_low hF h).2
      refine ⟨fun ⟨r, h', hin⟩ => ?_, busy_own hb hw⟩
      rcases List.mem_cons.mp h' with rfl | h'
      · exact busy_area hw hb (hs.area hin)
      rcases List.mem_append.mp h' with h' | h'
      · exact ((hst r h').2.2 q hin).2 hb
      rcases List.mem_append.mp h' with h' | h'
      · exact (hr.calm r h' q hin).1 hb
      · exact reads_cell hF hT hD (.inl h) ⟨r, h', hin⟩
    · refine ⟨fun ⟨r, h', hin⟩ => ?_, fun ho => by have := (own_at (show sT.own itT from ho)).1; omega⟩
      rcases List.mem_cons.mp h' with rfl | h'
      · have := hs.area hin
        unfold Area at this
        omega
      rcases List.mem_append.mp h' with h' | h'
      · have := ((hst r h').2.2 _ hin).1
        omega
      rcases List.mem_append.mp h' with h' | h'
      · have := (hr.calm r h' _ hin).2.2
        omega
      · exact it_scratch hT ⟨r, h', hin⟩

/-! ## The data in memory -/

theorem wsW_lt : ∀ p ∈ wsW, p.2 < 2 ^ 64 := by decide +kernel

/-- A word. -/
theorem uW {a : BitVec 64} {n : Nat} (h : (a, n) ∈ wsW) : UsizeAt (dT G C esW) a n :=
  usizeAt_of (dT_holds data_whir (a, 8, w n) (List.mem_append_left _ (List.mem_map.mpr ⟨_, h, rfl⟩))) (wsW_lt _ h)

theorem eW (i : Nat) (h : i < osW.length) : HoldsAt (dT G C esW) (osW[i]'h).1 (osW[i]'h).2.2 :=
  dT_holds data_whir _ (List.mem_append_right _ (List.getElem_mem h))

theorem wordW {a : BitVec 64} {n : Nat} (h : (a, n) ∈ wsW) : wordOf (dT G C esW) a 8 = n :=
  (ProverAsm.Bus.X64.wordAt_of_usizeAt (uW h)).2

/-- A `Vec`'s header. -/
theorem vecW {a p : BitVec 64} {cap len : Nat} (h0 : (a, cap) ∈ wsW) (h1 : (off a 8, p.toNat) ∈ wsW) (h2 : (off a 16, len) ∈ wsW)
    (hl : len ≤ cap ∧ cap < 2 ^ 63 ∧ p ≠ 0 ∧ p.toNat % 8 = 0) : VecAt (dT G C esW) a p len :=
  ⟨cap, uW h0, uW h1, uW h2, hl.1, hl.2.1, hl.2.2.1, hl.2.2.2⟩

theorem emptyAt {α : Type} {a : BitVec 64} {size align : Nat} {elem : BitVec 64 → α → Prop} (h : ∀ p ∈ emptyW a, p ∈ wsW)
    (ha : 8 % align = 0) : VecOfAt (dT G C esW) a 8 size align elem [] :=
  ⟨⟨0, uW (h _ (by simp [emptyW])), Nat.le_refl _, by decide⟩, uW (h (off a 8, 8) (by simp [emptyW])), uW (h _ (by simp [emptyW])),
    by decide, ha, noWrap_of (by simp), fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩

theorem ps_whir : ProverStateAt (dT G C esW) aPs sponge [] [] ⟨(1, 0), (8, 0), []⟩ :=
  ⟨⟨spongeBytes, spongeBytes_state, eW 0 (by decide)⟩,
    ⟨uW (by decide +kernel), uW (by decide +kernel), uW (by decide +kernel), Nat.le_refl _, by decide, by decide, noWrap_of (by decide),
      fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩,
    uW (by decide +kernel), uW (by decide +kernel), uW (by decide +kernel), Nat.le_refl _, by decide, by decide, by decide,
    noWrap_of (by decide), rfl, fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩

theorem stackVec_whir : VecKAt (dT G C esW) aStackVec aStackBuf stackW :=
  ⟨by rw [stackW_len]; exact vecW (cap := 1024) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide),
    noWrap_of (by rw [stackW_len]; decide), eW 3 (by decide)⟩

theorem data_at : ProverDataAt (dT G C esW) aData ⟨aEv, aTb, aNodes⟩ 16 1 stackW := by
  unfold ProverDataAt
  rw [stackW_len]
  refine ⟨⟨uW (by decide +kernel), uW (by decide +kernel), uW (by decide +kernel), 1, 0, uW (by decide +kernel), uW (by decide +kernel),
      Nat.le_refl _, by decide, .inr (.inr ⟨uW (by decide +kernel), 1, uW (by decide +kernel), fun t ↦ rfl⟩)⟩,
    ⟨⟨by rw [nttEvals_len]; exact vecW (cap := 66) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide),
        noWrap_of (by rw [nttEvals_len]; decide), eW 4 (by decide)⟩,
      vecW (cap := 11) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide),
      noWrap_of (by rw [length_nttTables]; decide), eW 5 (by decide)⟩,
    ⟨by rw [show (cutNodes (16 - 6 + 1) (cutOf (16 - 6 + 1)) (committedWord 16 1 stackW)).length = 4095 from cutNodes_len]
        exact vecW (cap := 4095) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide),
      ⟨noWrap_of (by
        rw [show (cutNodes (16 - 6 + 1) (cutOf (16 - 6 + 1)) (committedWord 16 1 stackW)).length = 4095 from cutNodes_len]
        decide), eW 6 (by decide)⟩, uW (by decide +kernel), uW (by decide +kernel)⟩, uW (by decide +kernel)⟩

theorem config_at : WhirConfigAt (dT G C esW) aConfig ⟨aRates, aFolds, aQueries⟩ levels := by
  refine ⟨⟨vecW (cap := 3) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide), noWrap_of (by decide), fun i h ↦ ?_⟩,
    ⟨vecW (cap := 3) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide), noWrap_of (by decide), fun i h ↦ ?_⟩,
    uW (by decide +kernel), uW (by decide +kernel), by decide, by decide, noWrap_of (by decide), fun i h ↦ ?_⟩
  all_goals
    have h : i < 3 := h
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    all_goals exact uW (by decide +kernel +revert)

theorem ring_at : RingOpenAt (dT G C esW) aRing ⟨aRingClaim, aPoint, aSlices⟩ (ringBlock 16 layout0) [] slices0 :=
  ⟨vecW (cap := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide), uW (by decide +kernel),
    ⟨vecW (cap := 0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide), noWrap_of (by decide),
      fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩,
    ⟨vecW (cap := 64) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide), noWrap_of (by decide), eW 1 (by decide)⟩⟩

theorem basis_at : ProverAsm.Contract.Whir.BasisAt (dT G C esW) aBasis basis0 :=
  ⟨⟨8, emptyAt (by decide +kernel) (by decide)⟩, ⟨8, emptyAt (by decide +kernel) (by decide)⟩, ⟨8, emptyAt (by decide +kernel) (by decide)⟩,
    ⟨8, emptyAt (by decide +kernel) (by decide)⟩, ⟨8, emptyAt (by decide +kernel) (by decide)⟩,
    ⟨8, emptyAt (by decide +kernel) (by decide)⟩, uW (by decide +kernel), uW (by decide +kernel)⟩

theorem taken_whir : ∀ b ∈ oa.taken (dT G C esW), b ∈ ownedW := by
  unfold OpenArgs.taken
  dsimp only [oa]
  rw [wordW (a := aStackVec) (n := 1024) (by decide +kernel), wordW (a := off aData 72) (n := 66) (by decide +kernel),
    wordW (a := off aData 96) (n := 11) (by decide +kernel), wordW (a := off aData 120) (n := 4095) (by decide +kernel),
    wordW (a := aData) (n := 2) (by decide +kernel)]
  decide

/-! ## The two calls -/

/-- **`open_batch_mixed_whir_stacked`'s precondition holds at `mO`**, with two threads and `S` bytes of stack. -/
theorem open_pre_two (hF : HostFacts G C) (hT : ThreadFacts C) (hS : S ≤ 0xF0000) :
    OpenPre rtB S (withLive ownedW) 2 pE wE (tbE 0) cellW (scW C) oa (mO G C) := by
  have hD := data_whir
  have hs : StackAt (mO G C) S 0x21010008 0x21100008 := stack_open hS
  have hr := args_open hF
  have hro := read_open hF
  have hq := regions_open
  have hst := still_tables hF openTables_mem
  unfold OpenPre
  rw [hq]
  refine ⟨hs.rtBlocks hF hD rfl blocks_whir, ready_blocks hF hT hD blocks_whir, show (0x21100008#64).toNat % 16 = 8 by decide, rfl,
    callees_two hF hT hD rfl openTables_mem hr hs, fun v hv => vtables_at hF hD open_slots hv, rfl, ps_whir, by decide, ladder_eq, rfl,
    stackVec_whir, by decide, by decide, by decide, rfl, data_at, rfl, config_at, rfl, wordW (by decide +kernel),
    ⟨noWrap_of (by decide), rfl, fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩, fun _ h ↦ absurd h List.not_mem_nil,
    wordW (by decide +kernel), ring_at, by decide, by decide, by decide, rfl, by decide, dT_mapped (A := 0x21100010) hD (by decide),
    fun _ h ↦ List.mem_append_left _ h, taken_whir, fun _ h ↦ absurd h List.not_mem_nil, hr.regionsArgs hF hT hro hs,
    scratch_read hT fun r h => (List.mem_append.mp h).elim (fun h => .inl (hr.calm r h)) fun h => .inr (.inr (read_still hF (hst r h))),
    args_shared hF hT hD rfl (fun r h => .inl (hr.calm r h)) (fun _ h => absurd h List.not_mem_nil) hs,
    hs.tables hF hD rfl jobTables_mem, fun j hj => jump_at hF hD (jumps_mem j hj), index_at hF hD (index_mem _ (by decide)),
    index_at hF hD (index_mem _ (by decide)), rodata_low hD rfl fun r h => (hro r h).1, scratch_read hT fun r h => .inr (.inr (hro r h)),
    hs.scratch_off hT, vtables_at hF hD once_slot List.mem_cons_self, hs.errno hF hD rfl, (loader_at (m := mO G C) hF hD rfl).scratch, hF.cxa⟩

/-- **`recursive_prover_with_prepared_basis`'s precondition holds at `mR`**, with two threads and `S` bytes of stack. -/
theorem rec_pre_two (hF : HostFacts G C) (hT : ThreadFacts C) (hS : S ≤ 0xF0000) :
    RecPre rtB S (withLive ownedW) 2 pE wE (tbE 0) cellW (scW C) ra (mR G C) := by
  have hD := data_whir
  have hs : StackAt (mR G C) S 0x21210008 0x21300008 := stack_rec hS
  have hr := args_rec hF
  have hq := regions_rec
  have hst := still_tables hF recTables_mem
  unfold RecPre
  rw [hq]
  exact ⟨hs.rtBlocks hF hD rfl blocks_whir, ready_blocks hF hT hD blocks_whir, show (0x21300008#64).toNat % 16 = 8 by decide, rfl,
    callees_two hF hT hD rfl recTables_mem hr hs, rfl, config_at, ladder_eq, by decide, rfl, stackVec_whir, by decide, by decide, by decide,
    rfl, basis_at, rfl, eW 2 (by decide), rfl, data_at, wordW (by decide +kernel), ps_whir, dT_mapped (A := 0x21300010) hD (by decide),
    fun _ h ↦ List.mem_append_left _ h, fun _ h ↦ absurd h List.not_mem_nil,
    (hr.regionsArgs hF hT (ts := []) (fun _ h => absurd h List.not_mem_nil) hs).1,
    scratch_read hT fun r h => (List.mem_append.mp h).elim (fun h => .inl (hr.calm r h)) fun h => .inr (.inr (read_still hF (hst r h))),
    args_shared hF hT hD rfl (fun r h => .inl (hr.calm r h)) (fun _ h => absurd h List.not_mem_nil) hs⟩

/-! ## The fragments -/

/-- **`FragmentPre` holds at `mF`**, with two threads and `S` bytes of stack, for all regions `rs` in `Area` off the stack
and slots `frame` of the frame that are apart from them. -/
theorem fragment_pre_two {frame : List (BitVec 64 × Nat)} (hF : HostFacts G C) (hT : ThreadFacts C) (hS : S ≤ 0xF0000)
    (hr : ArgRegs (rs ++ frame) 0x21410000 0x21500000) :
    FragmentPre rtB S (withLive ownedW) 2 pE wE (tbE 0) cellW (scW C) frame rs (mF G C) := by
  have hD := data_whir
  have hs : StackAt (mF G C) S 0x21410000 0x21500000 := stack_frag hS
  have hst := still_tables hF openTables_mem
  have hR := (hr.regionsArgs hF hT (ts := []) (fun _ h => absurd h List.not_mem_nil) hs).1
  refine ⟨hs.rtBlocks hF hD rfl blocks_whir, ready_blocks hF hT hD blocks_whir, show (0x21500000#64).toNat % 16 = 0 by decide, rfl,
    callees_two hF hT hD rfl openTables_mem hr hs, ⟨fun r h => hR.1 r (List.mem_append_left _ h), (List.pairwise_append.mp hR.2).1⟩,
    ⟨fun r h => ?_, fun q ⟨r, h, hin⟩ ⟨r', h', hin'⟩ => ?_⟩,
    scratch_read hT fun r h => (List.mem_append.mp h).elim (fun h => .inl (hr.calm r h)) fun h => .inr (.inr (read_still hF (hst r h))),
    args_shared hF hT hD rfl (fun r h => .inl (hr.calm r h)) (fun _ h => absurd h List.not_mem_nil) hs⟩
  · obtain ⟨-, h2, -⟩ := hr.place r (List.mem_append_right _ h)
    intro i hi
    have := (NativeRustcX64.Sym.inRange_iff (by omega)).mp (ProverAsm.Runtime.inRange_add (a := r.1) hi)
    exact dT_some hD (by omega)
  · have h1 := (List.pairwise_append.mp hR.2).2.2 r' h' r h
    obtain ⟨-, h2, -⟩ := hr.place r (List.mem_append_right _ h)
    obtain ⟨-, h3, -⟩ := hr.place r' (List.mem_append_left _ h')
    have h4 := (NativeRustcX64.Sym.inRange_iff (by omega)).mp hin
    have h5 := (NativeRustcX64.Sym.inRange_iff (by omega)).mp hin'
    unfold Apart at h1
    omega

end

end

#guard_axioms open_pre_two
#guard_axioms rec_pre_two
#guard_axioms fragment_pre_two

end ProverAsm.Witness.TwoState.WhirTwo
