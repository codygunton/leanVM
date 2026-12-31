module

public import ProverAsm.Runtime.X64.Topology.HashSet.Kit

/-!
# What a function of `TOPOLOGY`'s setup finds mapped after its calls (x86-64)

`Body.kept` says that each byte that was data memory at the entry still is, but for the runtime's and those of the blocks that the function takes (`KeptOff (Zone σ take m0)`): the C library may unmap its own pages. So a range of a
walk stays mapped if it is off these bytes. Here are the ranges that each function has: the caller's bytes (`caller_kept`, `caller_nil`), its own stack (`stack_kept`), a GOT slot (`slot_kept`); and `kept_start`, the entry itself.
-/

namespace ProverAsm.Runtime.Topo.HashSet

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Runtime.Hrk
open ProverX64V3Clmul.KeccakGkr (stackOk_mapped)

public section

variable [Kraken.Labels] {rt : Runtime} {S n : Nat} {σ0 : RtState} {take : List Blk} {m0 m : MachineData} {a p : BitVec 64}

omit [Kraken.Labels] in
/-- A mapped byte that is not the runtime's, for a function that takes no block. -/
theorem zone_nil (hm : (m0.dmem.get? p).isSome) (ho : ¬ σ0.own p) : ¬ Zone σ0 [] m0 p := fun h ↦
  h.elim ho fun h ↦ h.elim (ProverX64V3Clmul.KeccakGkr.not_isNone_of_isSome hm) not_inBlks_nil

omit [Kraken.Labels] in
/-- The entry. -/
theorem kept_start : KeptOff (Zone σ0 take m0) m0.dmem m0.dmem := fun _ _ h ↦ h

omit [Kraken.Labels] in
/-- The caller's bytes, in no block that the function takes. -/
theorem caller_kept (hk : KeptOff (Zone σ0 take m0) m0.dmem m.dmem) (hc : CallerBytes σ0 S m0 a n)
    (ht : ∀ i < n, ¬ InBlks take (a + BitVec.ofNat 64 i)) (hn : 0 < n) : Win S m0 m (a, n) :=
  ⟨hn, fun i hi ↦ hk _ (not_zone hc ht i hi) (hc.1 i hi), hc.2.1, fun i hi ↦ (hc.2.2 i hi).2⟩

omit [Kraken.Labels] in
/-- The caller's bytes, for a function that takes no block. -/
theorem caller_nil (hk : KeptOff (Zone σ0 [] m0) m0.dmem m.dmem) (hc : CallerBytes σ0 S m0 a n) (hn : 0 < n) : Win S m0 m (a, n) :=
  caller_kept hk hc (fun _ _ ↦ not_inBlks_nil) hn

/-- The function's stack. -/
theorem stack_kept (hk : KeptOff (Zone σ0 take m0) m0.dmem m.dmem) (h0 : RtPre rt S σ0 m0) (ht : ∀ p, InBlks take p → ¬ scratchRet m0 S p) :
    StackAt S m0 m := fun p hp ↦ hk p (zone_off_stack h0 ht hp) (stackOk_mapped h0.1 hp)

/-- A GOT slot, for a function that takes no block. -/
theorem slot_kept {l : Label} (hk : KeptOff (Zone σ0 [] m0) m0.dmem m.dmem) (h0 : RtPre rt S σ0 m0) (hl : l ∈ runtimeSyms) : Win S m0 m (gotAddr l, 8) :=
  let ⟨h1, h2, h3⟩ := h0.2.2.2.2.1.1 l hl
  ⟨Nat.succ_pos _, fun i hi ↦ hk _ (zone_nil (h1.1 i hi) (h3 i hi)) (h1.1 i hi), h2, fun i hi ↦ h0.2.2.2.2.2 l hl i hi⟩

/-- A GOT slot, for a function that takes live blocks. -/
theorem slot_taken {l : Label} (hk : KeptOff (Zone σ0 take m0) m0.dmem m.dmem) (h0 : CallOk rt S σ0 take m0) (hl : l ∈ runtimeSyms) : Win S m0 m (gotAddr l, 8) :=
  let ⟨h1, h2, h3⟩ := h0.1.1.2.2.2.2.1.1 l hl
  ⟨Nat.succ_pos _, fun i hi ↦ hk _ (fun h ↦ h.elim (h3 i hi) fun h ↦ h.elim
    (ProverX64V3Clmul.KeccakGkr.not_isNone_of_isSome (h1.1 i hi)) fun ⟨b, hb, hin⟩ ↦
      let ⟨_, hR⟩ := h0.2.1
      h0.1.1.2.2.2.2.1.2.1 b (hR.mem_iff.mpr (List.mem_append_left _ hb)) l hl i hi hin) (h1.1 i hi), h2,
    fun i hi ↦ h0.1.1.2.2.2.2.2 l hl i hi⟩

omit [Kraken.Labels] in
/-- The caller's bytes where all data memory is kept. -/
theorem caller_all (hk : Kept m0.dmem m.dmem) (hc : CallerBytes σ0 S m0 a n) (hn : 0 < n) : Win S m0 m (a, n) :=
  ⟨hn, fun i hi ↦ hk _ (hc.1 i hi), hc.2.1, fun i hi ↦ (hc.2.2 i hi).2⟩

/-- A GOT slot where all data memory is kept. -/
theorem slot_all {l : Label} (hk : Kept m0.dmem m.dmem) (h0 : RtPre rt S σ0 m0) (hl : l ∈ runtimeSyms) : Win S m0 m (gotAddr l, 8) :=
  let ⟨h1, h2, _⟩ := h0.2.2.2.2.1.1 l hl
  ⟨Nat.succ_pos _, fun i hi ↦ hk _ (h1.1 i hi), h2, fun i hi ↦ h0.2.2.2.2.2 l hl i hi⟩

end

end ProverAsm.Runtime.Topo.HashSet
