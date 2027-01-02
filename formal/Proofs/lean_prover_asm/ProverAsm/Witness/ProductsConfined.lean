module

public import ProverAsm.Witness.GkrSlot
public import ProverAsm.Witness.ProductsChunks
public import ProverAsm.Bus.X64.Products.Slots.Confined
public import ProverAsm.Bus.X64.Products.Slots.Tramp.Frame
public import ProverAsm.Bus.X64.Products.Chunks.Confined
public import ProverX64V3Clmul.Runtime.Ghost.Bound
public import ProverAsm.Heavy

/-!
# The confined runs' premises hold together

The product argument's jobs, confined (`SlotRunIn`, `ChunksRunIn`), speak of a claim's entry under several premises. Each is a state of a pool of two threads in
which the second thread enters a claim:

- `slotClaim_premises`: a `drain_into_slots` job on two workers' slots (`yS`), on `GkrSlot`'s memory;
- `foldScalar_premises`, `nextLevel_premises`: the two `for_each_chunks_mut` jobs, on `ProductsChunks`'s memory.

The claim has any `S ≤ 2 ^ 44` bytes of stack. `exists_wide`: the memory has the thread's stack and the two workers' numbers besides the job's bytes.
-/

@[expose] public section

namespace ProverAsm.Witness.ProductsConfined

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement ProverAsm.Statement.Bus ProverAsm.Bus.X64.Products ProverAsm.Witness.Commit XmssAsm.Witness

/-- The second thread's stack pointer. -/
abbrev spW : BitVec 64 := 0x200000000008

/-- The workers' numbers. -/
abbrev numW (w : Nat) : BitVec 64 := 0x400000000000 + BitVec.ofNat 64 (8 * w)

/-- **A memory with the thread's stack**: `d` below `2 ^ 44`, and from there on mapped, zero but for the second worker's number. -/
theorem exists_wide (d : DataMem) : ∃ d' : DataMem, (∀ q : BitVec 64, q.toNat < 2 ^ 44 → d'.get? q = d.get? q) ∧
    (∀ q : BitVec 64, 2 ^ 44 ≤ q.toNat → (d'.get? q).isSome) ∧ ∀ w < 2, WordAt d' (numW w) 8 w := by
  obtain ⟨d', h⟩ := exists_mem fun q : BitVec 64 ↦ if q.toNat < 2 ^ 44 then d.get? q else if q = numW 1 then some 1 else some 0
  refine ⟨d', fun q hq ↦ by rw [h, ite_eq_left hq], fun q hq ↦ ?_, fun w hw ↦ ?_⟩
  · rw [h, ite_eq_right (by omega)]
    split <;> rfl
  · refine wordAt_of_digits (by omega) fun i hi ↦ ?_
    rw [h]
    interval_cases w <;> interval_cases i <;> rfl

/-- The second thread at the entry of the job's claim of its first task, for the data at `data` and the memory `d`. -/
def enter (data : BitVec 64) (d : DataMem) : MachineData :=
  { regs := { rsp := UInt64.ofBitVec spW, rdi := UInt64.ofBitVec data, rsi := 0, rdx := 1 }, dmem := d, fsBase := 0 }

/-- The claim. -/
abbrev second : Claim := ⟨0, 1, 1⟩

section
variable [Kraken.Labels] {data : BitVec 64} {d : DataMem} {S : Nat}

omit [Kraken.Labels] in
/-- The stack's bytes are above `2 ^ 44`. -/
theorem stack_hi (hS : S ≤ 2 ^ 44) {q : BitVec 64} (h : scratchRet (enter data d) S q) : 2 ^ 44 ≤ q.toNat ∧ q.toNat < 2 ^ 46 := by
  have e : rspOf (enter data d) = spW := rfl
  unfold scratchRet InRange at h
  rw [e] at h
  bv_omega

omit [Kraken.Labels] in
theorem stack_ok (hS : S ≤ 2 ^ 44) (hd : ∀ q : BitVec 64, 2 ^ 44 ≤ q.toNat → (d.get? q).isSome) : StackOk (enter data d) S := by
  have e : rspOf (enter data d) = spW := rfl
  refine ⟨by rw [e]; exact Nat.le_trans hS (by decide), by rw [e]; decide, fun i hi ↦ hd _ ?_⟩
  rw [e]
  bv_omega

omit [Kraken.Labels] in
/-- The entry's own part of `ClaimPre`. -/
theorem claimPre (hS : S ≤ 2 ^ 44) (hd : ∀ q : BitVec 64, 2 ^ 44 ≤ q.toNat → (d.get? q).isSome) (hn : WordAt d (numW 1) 8 1) {job : Job} (hj : job.data = data)
    {Inv : DataMem → Prop} (hI : Inv d) {J : BitVec 64 → Prop} (hJ : ∀ q, J q → q.toNat < 2 ^ 44) :
    ClaimPre S job (numW 1) Inv J (fun _ _ ↦ True) second (enter data d) :=
  ⟨hj.symm, rfl, rfl, stack_ok hS hd, show spW.toNat % 16 = 8 by decide, fun q h h' ↦ by have := stack_hi hS h; have := hJ q h'; omega, hn, hI, trivial, rfl⟩

/-- No stack byte is in a GOT slot, where the slots are below. -/
theorem got_stack (hS : S ≤ 2 ^ 44) (hg : ∀ l ∈ runtimeSyms, ∀ i < 8, (gotAddr l + BitVec.ofNat 64 i).toNat < 2 ^ 44) {q : BitVec 64}
    (h : scratchRet (enter data d) S q) : GotApart q 1 := fun l hl i hi hin ↦ by
  have e : gotAddr l + BitVec.ofNat 64 i = q := by unfold InRange at hin; bv_omega
  have := hg l hl i hi
  rw [e] at this
  have := stack_hi hS h
  omega

/-- Bytes in regions apart from the GOT's. -/
theorem got_apart {rs gs : List (BitVec 64 × Nat)} (h : RegionsApart rs gs) (hg : ∀ l ∈ runtimeSyms, (gotAddr l, 8) ∈ gs) {q : BitVec 64}
    (hq : InRegions rs q) : GotApart q 1 := fun l hl i hi hin ↦ by
  have e : gotAddr l + BitVec.ofNat 64 i = q := by unfold InRange at hin; bv_omega
  refine h q hq ⟨_, hg l hl, ?_⟩
  rw [← e]
  exact ProverX64V3Clmul.Runtime.inRange_add (n := 8) (by decide) hi

end

/-- A list of regions below `2 ^ 44`. -/
theorem low_of {rs : List (BitVec 64 × Nat)} (h : ∀ r ∈ rs, r.1.toNat + r.2 ≤ 2 ^ 44) {q : BitVec 64} (hq : InRegions rs q) : q.toNat < 2 ^ 44 := by
  obtain ⟨r, hr, hq⟩ := hq
  have := h r hr
  unfold InRange at hq
  bv_omega

/-- **The slots' invariant reads only the job's bytes.** -/
theorem good_congr [Kraken.Labels] {y : SlotView} {P : DataMem → Prop} {inputs W : BitVec 64 → Prop} {d d' : DataMem} (h : y.Good P inputs W d)
    (hd : ∀ q, y.Bytes inputs W q → d'.get? q = d.get? q) : y.Good P inputs W d' := by
  obtain ⟨⟨hw, hm, hnw, hst, ht, hts, hdn, hvn⟩, hro, hr, h1, h2⟩ := h
  have hin : ∀ {a : BitVec 64} {n i : Nat}, a.toNat + n ≤ 2 ^ 64 → i < n → InRange a n (a + BitVec.ofNat 64 i) := fun hn hi ↦
    ProverAsm.Bus.X64.Products.Tramp.inRange_add_lt hi (by omega)
  refine ⟨⟨fun w hw' ↦ ⟨(hw w hw').1.of_agree fun i hi ↦ hd _ (.inr (.inl (.inl ⟨w, hw', hin (hw w hw').2.1 hi⟩))), (hw w hw').2⟩, fun i hi ↦ ?_, hnw, hst,
    ⟨fun i hi ↦ ?_, ht.2.1, ht.2.2.of_agree fun i hi ↦ hd _ (.inr (.inl (.inr (.inl ?_))))⟩, hts, hdn, hvn⟩, fun t h ↦ ?_, fun d'' hd'' ↦ hr d'' fun p hp ↦
      (hd'' p hp).trans (hd p (.inr (.inl (.inr (.inr (.inr hp)))))), h1, h2⟩
  · rw [hd _ (.inl (hin (by omega) hi))]; exact hm i hi
  · rw [hd _ (.inr (.inl (.inr (.inl (hin ht.2.1 hi)))))]; exact ht.1 i hi
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hin ht.2.1 (by omega)
  · obtain ⟨h1, h2, h3⟩ := hro t h
    exact ⟨fun i hi ↦ (hd _ (.inr (.inl (.inr (.inr (.inl ⟨_, List.mem_map_of_mem h, hin h2 hi⟩)))))).trans (h1 i hi), h2, h3⟩

/-! ## The slot jobs -/

section
open ProverAsm.Witness.GkrSlot
attribute [local instance high] ProverAsm.Witness.GkrSlot.labelsS

/-- The job's regions. -/
def jobRegs : List (BitVec 64 × Nat) := jobEnts.map fun e ↦ (e.1, e.2.1)

theorem gotS : ∀ l ∈ runtimeSyms, (gotAddr l, 8, w (Kraken.label! l).toBitVec.toNat) ∈ gotEnts ∧ (Kraken.label! l).toBitVec.toNat < 2 ^ 64 := by
  decide +kernel

theorem bytes_regs {st k : Nat} (hst : st ≤ 384) {W : BitVec 64 → Prop} (hW : ∀ p, W p → WS p) {p : BitVec 64} (h : (yS st k).Bytes inS W p) :
    InRegions jobRegs p := by
  have mem : ∀ {r : BitVec 64 × Nat}, r ∈ jobRegs → InRange r.1 r.2 p → InRegions jobRegs p := fun hr h ↦ ⟨_, hr, h⟩
  rcases h with h | (⟨x, hx, h⟩ | h | ⟨r, hr, h⟩ | ⟨r, hr, h⟩) | h
  · obtain ⟨r, hr, h⟩ := slots_le hst h
    rw [List.mem_singleton] at hr
    subst hr
    exact mem (by decide +kernel) h
  · refine ⟨(x.1, 8), ?_, h⟩
    simp only [SlotView.words, yS, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · rw [addr_tls] at h
    by_cases h8 : (p - 0x70000#64).toNat < 8
    · exact mem (r := (0x70000, 8)) (by decide +kernel) h8
    · exact mem (r := (0x70008, 8)) (by decide +kernel) (by unfold InRange at h ⊢; bv_omega)
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    exact mem (List.mem_map.mpr ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨t, ht, rfl⟩), rfl⟩) h
  · simp only [inRegs, List.mem_singleton] at hr
    subst hr
    exact mem (by decide +kernel) h
  · obtain ⟨r, hr, h⟩ := hW p h
    simp only [outRegs, List.mem_singleton] at hr
    subst hr
    exact mem (by decide +kernel) h

/-- **`SlotRunIn`'s premises hold together** where the second of two threads enters a claim, for slots of `st ≤ 384` bytes holding `k` `F192`s, the map
closure's environment `PS` and outputs within `WS`. The memory at the dispatch's start is that at the claim's entry, and its worker has run no claim. -/
theorem slotClaim_premises {st k : Nat} (hst : st ≤ 384) (hk : 8 + 24 * k ≤ st) {W : BitVec 64 → Prop} (hW : ∀ p, W p → WS p) {S : Nat} (hS : S ≤ 2 ^ 44)
    (i : Fin 6) (vt : BitVec 64) (val : Nat → List E) :
    ∃ (tbs : Nat → BitVec 64) (m : MachineData), let y := yS st k
      y.T = 2 ∧ y.Good PS inS W m.dmem ∧ GotOff (y.Bytes inS W) ∧ ClaimOf y.T 1 second ∧
      ClaimPre S ⟨y.data, vt, 1, Kraken.label! (trampoline i)⟩ (numW 1) (fun _ ↦ True) (y.Bytes inS W) (fun _ _ ↦ True) second m ∧ GotSeen m S ∧
      NumSeen S (y.Bytes inS W) (tbs 1) 1 m ∧ (∀ q, y.Bytes inS W q → (m.dmem.get? q).isSome) ∧ (y.keep val m.dmem).I 1 [] m.dmem := by
  obtain ⟨d, h1, h2, h3⟩ := exists_wide dS
  have hlow : ∀ r ∈ GkrSlot.ents.map fun e ↦ (e.1, e.2.1), r.1.toNat + r.2 ≤ 2 ^ 44 := by decide +kernel
  have hjob : ∀ q, (yS st k).Bytes inS W q → q.toNat < 2 ^ 44 := fun q hq ↦ by
    obtain ⟨r, hr, h⟩ := bytes_regs hst hW hq
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
    exact low_of hlow ⟨_, List.mem_map.mpr ⟨e, List.mem_append_left _ he, rfl⟩, h⟩
  have hgl : ∀ l ∈ runtimeSyms, ∀ i < 8, (gotAddr l + BitVec.ofNat 64 i).toNat < 2 ^ 44 := fun l hl i hi ↦
    low_of hlow ⟨_, List.mem_map.mpr ⟨_, List.mem_append_right _ (gotS l hl).1, rfl⟩, ProverX64V3Clmul.Runtime.inRange_add (n := 8) (by decide) hi⟩
  have hnum : ∀ q, InRange (numW 1) 8 q → 2 ^ 46 ≤ q.toNat := fun q h ↦ by unfold InRange numW at h; bv_omega
  have hgood := slot_inv hst hk hW
  have hcell : (numW 1 - addrOf workerIdDtpoffLabel) + addrOf workerIdDtpoffLabel = numW 1 := BitVec.sub_add_cancel _ _
  have hg : (yS st k).Good PS inS W dS := ⟨hgood.1, hgood.2.1, hgood.2.2.1, fun q hq ↦ by
    rcases hq with ⟨x, hx, h⟩ | h | h | h
    · refine ⟨fun hs ↦ ?_, fun hw ↦ ?_⟩
      · refine (hgood.1.1 x hx).2.2 (q - x.1).toNat h ?_
        rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
      · have ha := regionsApart_of ((yS st k).words.map fun x ↦ (x.1, 8)) outRegs (by
          simp only [SlotView.words, yS, List.map_cons, List.map_nil]; decide +kernel)
        exact ha q ⟨_, List.mem_map.mpr ⟨x, hx, rfl⟩, h⟩ (hW q hw)
    · refine ⟨fun hs ↦ ?_, fun hw ↦ ?_⟩
      · refine hgood.1.2.2.2.2.2.1 (q - addrOf tlsIndex).toNat h ?_
        rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
      · rw [addr_tls] at h
        exact regionsApart_of [(0x70000, 16)] outRegs (by decide +kernel) q ⟨_, List.mem_singleton_self _, h⟩ (hW q hw)
    · exact hgood.2.2.2.1 q (.inr h)
    · exact hgood.2.2.2.1 q (.inl h), hgood.2.2.2.2.1⟩
  refine ⟨fun _ ↦ numW 1 - addrOf workerIdDtpoffLabel, enter (yS st k).data d, rfl, good_congr hg fun q hq ↦ h1 q (hjob q hq),
    ⟨by unfold Apart; decide +kernel, fun q hq ↦ got_apart (gs := gotEnts.map fun e ↦ (e.1, e.2.1)) (regionsApart_of jobRegs _ (by decide +kernel))
      (fun l hl ↦ List.mem_map.mpr ⟨_, (gotS l hl).1, rfl⟩) (bytes_regs hst hW hq)⟩,
    ⟨by decide, by decide, by show 1 < 2; decide⟩, claimPre hS h2 (h3 1 (by decide)) rfl trivial hjob, ⟨fun l hl ↦ ⟨?_, ?_⟩, fun q hq ↦ got_stack hS hgl hq⟩,
    ⟨by rw [hcell]; exact h3 1 (by decide), by rw [hcell]; unfold NoWrap; decide, fun q hq hs ↦ ?_, fun q hq hJ ↦ ?_⟩, fun q hq ↦ ?_, fun _ _ ↦ rfl⟩
  · refine WordAt.of_agree ?_ fun i hi ↦ h1 _ (hgl l hl i hi)
    have hw := ProverAsm.Witness.TranscriptTier.wordAt8 (GkrSlot.hold (List.mem_append_right _ (gotS l hl).1))
    rwa [Nat.toUInt64, UInt64.toNat_ofNat_of_lt' (gotS l hl).2] at hw
  · have := hlow _ (List.mem_map.mpr ⟨_, List.mem_append_right _ (gotS l hl).1, rfl⟩)
    exact Nat.le_trans this (by decide)
  · unfold Num at hq
    rw [hcell] at hq
    have := hnum q hq
    have := stack_hi hS hs
    omega
  · unfold Num at hq
    rw [hcell] at hq
    have := hnum q hq
    have := hjob q hJ
    omega
  · show (d.get? q).isSome
    rw [h1 q (hjob q hq)]
    obtain ⟨r, hr, h⟩ := bytes_regs hst hW hq
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
    have he' : e ∈ GkrSlot.ents := List.mem_append_left _ he
    exact mapped_inRange (mapped_of (GkrSlot.hold he') e.2.1 (by rw [GkrSlot.ents_len e he'])) h

end

/-! ## The `chunks_mut` jobs -/

section
open ProverAsm.Witness.ProductsChunks ProverAsm.Witness.BusEntry
attribute [local instance high] ProverAsm.Witness.BusEntry.labelsE

/-- The two jobs' regions and the constants. -/
def chunkRegs : List (BitVec 64 × Nat) := (entsC.map fun e ↦ (e.1, e.2.1)) ++ tableRegions productsRodata

/-- **`ChunksRunIn`'s premises hold together** where the second of two threads enters a claim of a job whose invariant holds on `ProductsChunks`'s memory. -/
theorem chunkClaim_premises {y : ChunksView} {P : DataMem → Prop} {ins : List Ent} (hg : y.Good P (inputsOf ins) dmC) (ht : y.tasks = 1)
    (hsub : ∀ p, y.Bytes (inputsOf ins) p → InRegions chunkRegs p) {S : Nat} (hS : S ≤ 2 ^ 44) (i : Fin 6) (vt : BitVec 64) :
    ∃ m : MachineData, GotOff (y.Bytes (inputsOf ins)) ∧ ClaimOf 2 y.tasks second ∧
      ClaimPre S ⟨y.data, vt, y.tasks, Kraken.label! (trampoline i)⟩ (numW 1) (y.Good P (inputsOf ins)) (y.Bytes (inputsOf ins)) (fun _ _ ↦ True) second m ∧
      GotSeen m S := by
  obtain ⟨d, h1, h2, h3⟩ := exists_wide dmC
  have hlow : ∀ r ∈ chunkRegs, r.1.toNat + r.2 ≤ 2 ^ 44 := by decide +kernel
  have hjob : ∀ q, y.Bytes (inputsOf ins) q → q.toNat < 2 ^ 44 := fun q hq ↦ low_of hlow (hsub q hq)
  have hga : ∀ l ∈ runtimeSyms, (gotAddr l, 8) ∈ (List.range 13).map fun i ↦ ((0x91000 : BitVec 64) + BitVec.ofNat 64 (8 * i), 8) := by decide +kernel
  have hgl : ∀ l ∈ runtimeSyms, ∀ i < 8, (gotAddr l + BitVec.ofNat 64 i).toNat < 2 ^ 44 := fun l hl i hi ↦
    low_of (rs := (List.range 13).map fun i ↦ ((0x91000 : BitVec 64) + BitVec.ofNat 64 (8 * i), 8)) (by decide +kernel)
      ⟨_, hga l hl, ProverX64V3Clmul.Runtime.inRange_add (n := 8) (by decide) hi⟩
  have hap := regionsApart_of chunkRegs ((List.range 13).map fun i ↦ ((0x91000 : BitVec 64) + BitVec.ofNat 64 (8 * i), 8)) (by decide +kernel)
  have hoff : GotOff (y.Bytes (inputsOf ins)) := ⟨gotSlotsE.2.2, fun q hq ↦ got_apart hap hga (hsub q hq)⟩
  have hgood : y.Good P (inputsOf ins) d := hg.congr (fun q hq ↦ h1 q (by
    rcases hq with h | h | h | h
    · exact hjob q (.inl (.inr h))
    · exact hjob q (.inr (.inl h))
    · exact hjob q (.inr (.inr h))
    · obtain ⟨l, hl, h⟩ := h
      have hl' : l ∈ runtimeSyms := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl | rfl <;> simp [runtimeSyms]
      have := hgl l hl' (q - gotAddr l).toNat h
      rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this)) fun q hq ↦ by
    rw [h1 q (hjob q (.inl (.inl hq)))]
    exact mapped_inRange hg.1.2.1 hq
  refine ⟨enter y.data d, hoff, ⟨by decide, Nat.le_of_eq ht.symm, by decide⟩, claimPre hS h2 (h3 1 (by decide)) rfl hgood hjob, fun l hl ↦ ?_,
    fun q hq ↦ got_stack hS hgl hq⟩
  obtain ⟨hw, hn, -⟩ := gotSlotsE.1 l hl
  refine ⟨hw.of_agree fun i hi ↦ (h1 _ (hgl l hl i hi)).trans ?_, hn⟩
  unfold dmC
  refine get?_storeAll_out _ entsC dmE fun e he j hj h ↦ ?_
  refine hap (gotAddr l + BitVec.ofNat 64 i) ⟨_, List.mem_append_left _ (List.mem_map.mpr ⟨e, he, rfl⟩), ?_⟩
    ⟨_, hga l hl, ProverX64V3Clmul.Runtime.inRange_add (n := 8) (by decide) hi⟩
  rw [← h]
  rw [entsC_len e he] at hj
  exact ProverAsm.Bus.X64.Products.Tramp.inRange_add_lt hj (by have := layOkC.1 _ (List.mem_map.mpr ⟨e, he, rfl⟩); omega)

/-- The bytes of a job are in its regions. -/
private theorem regs_of {y : ChunksView} {ins : List Ent} (hw : ∀ x ∈ y.words, (x.1, 8) ∈ chunkRegs) (hd : (y.dst, 24 * y.len) ∈ chunkRegs)
    (hi : ∀ e ∈ ins, (e.1, e.2.1) ∈ chunkRegs) : ∀ p, y.Bytes (inputsOf ins) p → InRegions chunkRegs p := by
  rintro p ((h | ⟨x, hx, h⟩) | ⟨r, hr, h⟩ | ⟨r, hr, h⟩)
  · exact ⟨_, hd, h⟩
  · exact ⟨_, hw x hx, h⟩
  · exact ⟨_, List.mem_append_right _ hr, h⟩
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
    exact ⟨_, hi e he, h⟩

/-- **`fold_scalar`'s.** The other premises of `FoldScalarRunIn` are `foldScalar_inv`'s. -/
theorem foldScalar_premises {S : Nat} (hS : S ≤ 2 ^ 44) (vt : BitVec 64) :
    ∃ m : MachineData, GotOff (fsY.Bytes (inputsOf inF)) ∧ ClaimOf 2 fsY.tasks second ∧
      ClaimPre S ⟨fsY.data, vt, fsY.tasks, Kraken.label! (trampoline 4)⟩ (numW 1)
        (fsY.Good (fun d ↦ FoldWindowEnvAt (inputsOf inF) d eF identityF valuesF rF) (inputsOf inF)) (fsY.Bytes (inputsOf inF)) (fun _ _ ↦ True) second m ∧
      GotSeen m S := by
  obtain ⟨-, -, -, -, -, -, -, -, ht, hg⟩ := foldScalar_inv
  exact chunkClaim_premises hg ht (regs_of (by decide +kernel) (by decide +kernel) (by decide +kernel)) hS 4 vt

/-- **`next_level`'s.** The other premises of `NextLevelRunIn` are `nextLevel_inv`'s. -/
theorem nextLevel_premises {S : Nat} (hS : S ≤ 2 ^ 44) (vt : BitVec 64) :
    ∃ m : MachineData, GotOff (nlY.Bytes (inputsOf inN)) ∧ ClaimOf 2 nlY.tasks second ∧
      ClaimPre S ⟨nlY.data, vt, nlY.tasks, Kraken.label! (trampoline 5)⟩ (numW 1)
        (nlY.Good (fun d ↦ EsAt d cpN curN) (inputsOf inN)) (nlY.Bytes (inputsOf inN)) (fun _ _ ↦ True) second m ∧ GotSeen m S := by
  obtain ⟨-, -, -, -, -, -, -, ht, hg⟩ := nextLevel_inv
  exact chunkClaim_premises hg ht (regs_of (by decide +kernel) (by decide +kernel) (by decide +kernel)) hS 5 vt

end

#guard_axioms slotClaim_premises
#guard_axioms foldScalar_premises
#guard_axioms nextLevel_premises

end ProverAsm.Witness.ProductsConfined

end
