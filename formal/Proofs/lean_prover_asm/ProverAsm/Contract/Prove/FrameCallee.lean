module

public import ProverAsm.Contract.Prove.Env
public import ProverAsm.Bus.X64.Kit
public import ProverAsm.Bus.X64.LayoutTables.Kit

/-!
# `ProveFrame` at a callee

`ProveFrame` reads the stack pointer and read-only data. `ProveFrame.callee`: a callee entered `n` bytes further down
the stack, with `Sc + n ≤ S` bytes of its own and its RSP `8` modulo `16`, in memory that keeps the read-only data
(`proveRo`), has `ProveFrame Sc`.
-/

namespace ProverAsm.Contract.Prove

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64

@[expose] public section

section
variable [Kraken.Labels]

omit [Kraken.Labels] in
private theorem inR {a : BitVec 64} {n i : Nat} (h : i < n) : InRange a n (a + BitVec.ofNat 64 i) := by
  unfold InRange
  rw [ProverAsm.Bus.X64.LayoutTables.add_ofNat_sub]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) h

omit [Kraken.Labels] in
private theorem inR_off {a : BitVec 64} {n o i : Nat} (h : o + i < n) :
    InRange a n (a + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact inR h

omit [Kraken.Labels] in
/-- Bytes `o + i` of a region of `R` in memory that agrees on `R`. -/
private theorem agree_off {R : List (BitVec 64 × Nat)} {d d' : DataMem}
    (h : ∀ p, InRegions R p → d'.get? p = d.get? p) {a : BitVec 64} {n : Nat} (hr : (a, n) ∈ R)
    {o k : Nat} (hok : o + k ≤ n) :
    ∀ i < k, d'.get? (a + BitVec.ofNat 64 o + BitVec.ofNat 64 i) =
      d.get? (a + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
  fun _ hi ↦ h _ ⟨_, hr, inR_off (by omega)⟩

omit [Kraken.Labels] in
private theorem agree_at {R : List (BitVec 64 × Nat)} {d d' : DataMem}
    (h : ∀ p, InRegions R p → d'.get? p = d.get? p) {a : BitVec 64} {n : Nat} (hr : (a, n) ∈ R) :
    ∀ i < n, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i) :=
  fun _ hi ↦ h _ ⟨_, hr, inR hi⟩

omit [Kraken.Labels] in
private theorem vtableSlotAt_agree {d d' : DataMem} {vt : BitVec 64} {o : Nat} {e : Int64}
    (h : VtableSlotAt d vt o e)
    (hb : ∀ i < 8, d'.get? (vt + BitVec.ofNat 64 o + BitVec.ofNat 64 i) =
      d.get? (vt + BitVec.ofNat 64 o + BitVec.ofNat 64 i)) : VtableSlotAt d' vt o e :=
  ⟨h.1.of_agree hb, h.2⟩

/-! ### The regions of `proveRo` -/

private theorem mem_tables {r : BitVec 64 × Nat} (h : r ∈ tableRegions proveTables) : r ∈ proveRo :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ h)))))

private theorem mem_vtables {r : BitVec 64 × Nat} (h : r ∈ vtableRegions (dispatchVtables proveVtables)) :
    r ∈ proveRo :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_right _ h)))))

private theorem mem_tableVtables {v : TableVtable} (hv : v ∈ tableVtables) : (addrOf v.vtable, 56) ∈ proveRo := by
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_map.mpr ⟨(v.vtable, 56), List.mem_map.mpr ⟨v.vtable, ?_, rfl⟩, rfl⟩)))))
  simp only [tableVtables, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [arithVtable, setVtable, derefVtable, jumpVtable,
    keccakVtable]

private theorem mem_consts {r : BitVec 64 × Nat}
    (h : r ∈ [(addrOf gPowInitVtableLabel, 40), (addrOf claimOnceVtableLabel, 40),
      (addrOf TranscriptTier.grindVtableLabel, 48),
      (TranscriptTier.panicCountAddr, 8), (TranscriptTier.rcAddr, TranscriptTier.rcSize),
      (addrOf gPowersConst, 16), (addrOf gPowTablesLabel, 56)]) : r ∈ proveRo :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h)))

private theorem mem_tls {r : BitVec 64 × Nat}
    (h : r ∈ tlsIndexRegions [addrOf inTaskTlsIndexLabel, addrOf workerIdTlsIndexLabel]) : r ∈ proveRo :=
  List.mem_append_left _ (List.mem_append_right _ h)

omit [Kraken.Labels] in
private theorem rcBytes_length : ProverAsm.Statement.Keccak.rcBytes.length = 192 := by
  have hw : ∀ w, (LeanVM.Protocol.KeccakHash.wordBytes w).length = 8 := fun w ↦ by
    simp [LeanVM.Protocol.KeccakHash.wordBytes]
  rw [ProverAsm.Statement.Keccak.rcBytes, List.length_flatMap]
  simp only [hw]
  rfl

/-! ### `ProveFrame` for a callee -/

/-- **`ProveFrame` for a callee**: entered `n` bytes below the caller's RSP (the return address and
the caller's pushes and frame), with `Sc + n ≤ S`, its RSP `8` modulo `16`, in memory that keeps the
read-only data (`proveRo`). -/
theorem ProveFrame.callee {S Sc n : Nat} {m d : MachineData} (h : ProveFrame S m)
    (hS : S ≤ (rspOf m).toNat) (hn : Sc + n ≤ S) (hrsp : rspOf d = rspOf m - BitVec.ofNat 64 n)
    (h16 : (rspOf d).toNat % 16 = 8)
    (ro : ∀ p, InRegions proveRo p → d.dmem.get? p = m.dmem.get? p) : ProveFrame Sc d := by
  obtain ⟨-, hmi, hwi, ⟨hmw, hnw, hww⟩, ht, hv, htv, hgi, hco, hgr, hrc, hgc, hgca, hgt, hpc⟩ := h
  have tlsIn : ((addrOf inTaskTlsIndexLabel, 16) : BitVec 64 × Nat) ∈ proveRo := mem_tls (by simp [tlsIndexRegions])
  have tlsW : ((addrOf workerIdTlsIndexLabel, 16) : BitVec 64 × Nat) ∈ proveRo :=
    mem_tls (by simp [tlsIndexRegions])
  have offStack : ∀ {a : BitVec 64} {k : Nat}, OffStack m S a k → OffStack d Sc a k := fun ⟨hw, hap⟩ ↦ by
    refine ⟨hw, ?_⟩
    have h1 : (rspOf m - BitVec.ofNat 64 n).toNat = (rspOf m).toNat - n :=
      ProverAsm.Bus.X64.LayoutTables.rsp_sub (by omega)
    unfold Apart at hap ⊢
    rw [ProverAsm.Bus.X64.LayoutTables.rsp_sub hS] at hap
    rw [hrsp, ProverAsm.Bus.X64.LayoutTables.rsp_sub (by omega), h1]
    omega
  refine ⟨h16, fun i hi ↦ ?_, hwi.of_agree (agree_off ro tlsIn (o := 8) (k := 8) (by decide)),
    ⟨fun i hi ↦ ?_, hnw, hww.of_agree (agree_off ro tlsW (o := 8) (k := 8) (by decide))⟩,
    ProverAsm.Bus.X64.LayoutTables.tablesAt_below ht hS hn hrsp fun t ht' i hi ↦
      agree_at ro (mem_tables (List.mem_map_of_mem ht')) i hi,
    fun v hv' ↦ vtableSlotAt_agree (hv v hv') (agree_off ro (mem_vtables (List.mem_map_of_mem
      (List.mem_map_of_mem hv'))) (o := vtableCall) (k := 8) (by unfold vtableCall; omega)),
    fun v hv' ↦ ?_, vtableSlotAt_agree hgi (agree_off ro (mem_consts (r := (addrOf gPowInitVtableLabel, 40)) (by simp)) (o := 32) (k := 8) (by omega)),
    vtableSlotAt_agree hco (agree_off ro (mem_consts (r := (addrOf claimOnceVtableLabel, 40)) (by simp))
      (o := vtableCallMut) (k := 8) (by unfold vtableCallMut; omega)),
    vtableSlotAt_agree hgr (agree_off ro
      (mem_consts (r := (addrOf TranscriptTier.grindVtableLabel, 48)) (by simp)) (o := vtableCall) (k := 8) (by unfold vtableCall; omega)),
    fun i hi ↦ (agree_at ro (mem_consts (r := (TranscriptTier.rcAddr, TranscriptTier.rcSize)) (by simp)) i (by rw [rcBytes_length] at hi; exact hi)).trans (hrc i hi),
    hgc.of_agree (agree_at ro (mem_consts (r := (addrOf gPowersConst, 16)) (by simp))), hgca, offStack hgt, offStack hpc⟩
  · rw [agree_at ro tlsIn i hi]; exact hmi i hi
  · rw [agree_at ro tlsW i hi]; exact hmw i hi
  · obtain ⟨h1, h2, h3⟩ := htv v hv'
    have hr := mem_tableVtables hv'
    exact ⟨vtableSlotAt_agree h1 (agree_off ro hr (o := tableNCommitted) (k := 8) (by unfold tableNCommitted; omega)),
      vtableSlotAt_agree h2 (agree_off ro hr (o := tablePadding) (k := 8) (by unfold tablePadding; omega)),
      vtableSlotAt_agree h3 (agree_off ro hr (o := tableFill) (k := 8) (by unfold tableFill; omega))⟩

end

end

end ProverAsm.Contract.Prove
