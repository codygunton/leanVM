module

public import ProverAsm.Contract.Bus.TableInputs
public import ProverAsm.Witness.Commit

/-!
# The preconditions of `table_inputs`' callees hold

One memory `dmT`, the bytes of a list of apart regions (`entsT`), and one entry state per contract on which every
hypothesis of the contract holds at once: `powers_pre` (three powers of zero, as the call site asks for three) and
`scaled_pre` (a form of two coefficients and one product). The runtime owns nothing and has no live block; its GOT slots
are the 13 words from `0x91000`. The labels (`labelsT`) put the read-only data the two functions read at their own
addresses, aligned as the code needs.
-/

@[expose] public section

namespace ProverAsm.Witness.BusTableInputs

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.TableInputs ProverAsm.Model.Bus.Balance
open ProverAsm.Witness.Commit XmssAsm.Witness

/-- The read-only data's addresses. -/
def tabT : List (Label × Int64) := [(".LCPI764_2", 0x84000), (".LCPI764_1", 0x84010), (".LCPI334_0", 0x84020)]

/-- The GOT slot of the `j`-th of `runtimeSyms` at `0x91000 + 8 j`, the read-only data at `tabT`, the rest at
`0x90000`. -/
@[instance_reducible, local instance high] def labelsT : Kraken.Labels where
  label? l := some <| if l ∈ gotLabels then Int64.ofNat (0x91000 + 8 * gotLabels.idxOf l)
    else (tabT.lookup l).getD 0x90000

/-- A form of two coefficients and one product. -/
def formT : BusForm := ⟨#[0, 0], [(0, 1, 0)], 0⟩

/-- The regions: the read-only data, the GOT slots, the result, a scalar, the form, its two buffers, the stack's return
address. -/
def entsT : List Ent := [
  (0x84000, 4, [1, 0, 0, 0]), (0x84010, 16, reduceNibbles), (0x84020, 16, reduceNibbles),
  (0x91000, 104, (List.replicate 13 (w 0x90000)).flatten),
  (0x100000, 72, z 72), (0x110000, 24, (0 : E).toBytes),
  (0x120000, 72, w 2 ++ w 0x121000 ++ w 2 ++ (w 1 ++ w 0x122000 ++ w 1) ++ (0 : E).toBytes),
  (0x121000, 48, [(0 : E), 0].flatMap E.toBytes), (0x122000, 40, w 0 ++ w 1 ++ (0 : E).toBytes),
  (0x700008, 8, z 8)]

theorem entsT_len : ∀ e ∈ entsT, e.2.2.length = e.2.1 := by decide +kernel

theorem entsT_lay : LayOk (entsT.map fun e ↦ (e.1, e.2.1)) := by decide +kernel

/-- The memory. -/
@[irreducible] def dmT : DataMem := storeAll {} entsT

theorem holdT (i : Nat) (h : i < entsT.length) : HoldsAt dmT entsT[i].1 entsT[i].2.2 := by
  unfold dmT
  exact holdsAt_storeAll entsT {} entsT_len entsT_lay _ (List.getElem_mem h)

/-- The runtime owns nothing, no block is live. -/
def σT : RtState := ⟨fun _ ↦ False, [], ProverAsm.Runtime.Witness.oneTls 0x37000, fun _ ↦ 0, fun _ ↦ 0⟩

theorem gotAddrT : ∀ l ∈ runtimeSyms, gotAddr l = BitVec.ofNat 64 (0x91000 + 8 * runtimeSyms.idxOf l) := by
  decide +kernel

theorem gotSlotsT : GotSlots σT dmT :=
  gotSlots_at (g := 0x91000) (v := 0x90000) gotAddrT (by decide +kernel)
    (gotWords_of (holdT 3 (by decide)) (by decide) (by decide +kernel)) (by decide) (fun _ h ↦ h) fun _ h ↦ nomatch h

/-- The entry state of both calls: the result at RDI, the return address at RSP. -/
def sT (rsi rdx : UInt64) : MachineData :=
  { fsBase := 0, regs := { rsp := 0x700008, rdi := 0x100000, rsi := rsi, rdx := rdx }, dmem := dmT }

theorem rspT (rsi rdx : UInt64) : rspOf (sT rsi rdx) = 0x700008 := rfl

theorem rdiT (rsi rdx : UInt64) : reg (sT rsi rdx) .rdi = 0x100000 := rfl

theorem rtPreT (rsi rdx : UInt64) : RtPre rt 0 σT (sT rsi rdx) := by
  refine ⟨⟨Nat.zero_le _, by rw [rspT]; decide, ?_⟩, ProverAsm.Runtime.Witness.one_inv,
    ⟨(fun _ h ↦ nomatch h), List.Pairwise.nil, (fun _ h ↦ nomatch h)⟩, (fun _ _ h ↦ h), gotSlotsT,
    fun l hl i hi hs ↦ ?_⟩
  · rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero]
    exact mapped_of (holdT 9 (by decide)) 8 (by decide)
  · exact gotApart_at gotAddrT (a := rspOf (sT rsi rdx) - BitVec.ofNat 64 0) (n := 8) (by rw [rspT]; decide) (by decide)
      (.inl (by rw [rspT]; decide)) l hl i hi hs

/-- Regions off the stack and the GOT, the written ones apart from the read ones. -/
theorem regionsT (rsi rdx : UInt64) (n : Nat) (ro : List (BitVec 64 × Nat)) (hn : n ≤ 72)
    (h : ∀ r ∈ ro, r.1.toNat + r.2 ≤ 0x91000 ∨ 0x110000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x700000) :
    RegionsRo σT (sT rsi rdx) 0 [(reg (sT rsi rdx) .rdi, n)] ro := by
  have hsp : (rspOf (sT rsi rdx) - BitVec.ofNat 64 0).toNat = 0x700008 := by rw [rspT]; decide
  have hdi : (reg (sT rsi rdx) .rdi).toNat = 0x100000 := by rw [rdiT]; decide
  have hoff : ∀ (a : BitVec 64) (l : Nat), a.toNat + l ≤ 0x700000 → OffStack (sT rsi rdx) 0 a l := fun a l h ↦ by
    unfold OffStack NoWrap Apart
    rw [hsp]
    omega
  refine ⟨⟨fun r hr ↦ ?_, List.pairwise_singleton _ _⟩, fun r hr ↦ ⟨hoff _ _ (by have := h r hr; omega), fun _ _ h ↦ h,
    gotApart_at gotAddrT (by have := h r hr; omega) (by decide) (by have := h r hr; omega)⟩, fun r hr r' hr' ↦ ?_⟩
  · rw [List.mem_singleton] at hr
    subst hr
    exact ⟨hoff _ _ (by simp only [hdi]; omega), fun _ _ h ↦ h,
      gotApart_at gotAddrT (by simp only [hdi]; omega) (by decide) (.inl (by simp only [hdi]; omega))⟩
  · rw [List.mem_singleton] at hr'
    subst hr'
    have := h r hr
    unfold Apart
    simp only [hdi]
    omega

/-- A table of the memory, at its label. -/
theorem tableT (rsi rdx : UInt64) {i : Nat} (hi : i < entsT.length) {t : Label × List UInt8}
    (ha : (Kraken.label! t.1).toBitVec = entsT[i].1) (hb : entsT[i].2.2 = t.2)
    (hal : (Kraken.label! t.1).toBitVec.toNat % Statement.tableAlign t.1 = 0)
    (hh : (Kraken.label! t.1).toBitVec.toNat + t.2.length ≤ 0x700000) : Statement.TableAt (sT rsi rdx) 0 t := by
  have h := holdT i hi
  rw [← ha, hb] at h
  refine ⟨⟨h, hal⟩, mapped_of h _ le_rfl, by unfold NoWrap; omega, ?_⟩
  have hsp : (Statement.stackOf (sT rsi rdx) 0).toNat = 0x700008 := by
    rw [Statement.stackOf, rspT]; decide
  unfold Apart
  rw [hsp]
  omega

/-- The scalar. -/
theorem scalarT : EsAt dmT 0x110000 [0] := ⟨by unfold NoWrap; decide, holdT 5 (by decide)⟩

/-- **`powers`' precondition holds**, for three powers. -/
theorem powers_pre : PowersPre rt 0 σT 0 3 (sT 0x110000 3) := by
  refine ⟨rtPreT _ _, rfl, by decide, mapped_of (holdT 4 (by decide)) 24 (by decide), by decide, by decide, scalarT,
    fun t ht ↦ ?_, regionsT _ _ 24 _ (by decide) (by decide)⟩
  simp only [powersTables, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact tableT _ _ (i := 0) (by decide) (by decide) rfl (by decide) (by decide)
  · exact tableT _ _ (i := 1) (by decide) (by decide) rfl (by decide) (by decide)

/-- A word of the form's header. -/
theorem wordT {i j n : Nat} (hi : i < entsT.length) (hl : j + 8 ≤ entsT[i].2.2.length) (hn : n < 2 ^ 64)
    (h : (entsT[i].2.2.drop j).take 8 = w n) : UsizeAt dmT (entsT[i].1 + BitVec.ofNat 64 j) n := by
  refine usizeAt_of ?_ hn
  rw [show LeanVM.Protocol.KeccakHash.wordBytes n.toUInt64 = _ from h.symm]
  exact hold_sub (holdT i hi) j 8 hl

/-- The form's 72 bytes and its buffers. -/
theorem formT_at : FormAt dmT 0x120000 0x121000 0x122000 formT := by
  refine ⟨⟨⟨2, wordT (i := 6) (j := 0) (by decide) (by decide) (by decide) (by decide),
      wordT (i := 6) (j := 8) (by decide) (by decide) (by decide) (by decide),
      wordT (i := 6) (j := 16) (by decide) (by decide) (by decide) (by decide), by decide, by decide, by decide,
      by decide⟩, by unfold NoWrap; decide, holdT 7 (by decide)⟩,
    ⟨⟨1, wordT (i := 6) (j := 24) (by decide) (by decide) (by decide) (by decide),
      wordT (i := 6) (j := 32) (by decide) (by decide) (by decide) (by decide),
      wordT (i := 6) (j := 40) (by decide) (by decide) (by decide) (by decide), by decide, by decide, by decide,
      by decide⟩, by unfold NoWrap; decide, fun i hi ↦ ?_⟩,
    hold_sub (holdT 6 (by decide)) 48 24 (by decide)⟩
  obtain rfl : i = 0 := by simp [formT] at hi; exact hi
  exact ⟨wordT (i := 8) (j := 0) (n := 0) (by decide) (by decide) (by decide) (by decide),
    wordT (i := 8) (j := 8) (n := 1) (by decide) (by decide) (by decide) (by decide),
    hold_sub (holdT 8 (by decide)) 16 24 (by decide)⟩

/-- **`scaled`'s precondition holds**, on a form of two coefficients and one product. -/
theorem scaled_pre : ScaledPre rt 0 σT formT 0 0x121000 0x122000 (sT 0x120000 0x110000) := by
  refine ⟨rtPreT _ _, ⟨by rw [rspT]; decide, rfl⟩, mapped_of (holdT 4 (by decide)) 72 (by decide), formT_at, scalarT, fun t ht ↦ ?_, by decide,
    regionsT _ _ 72 _ le_rfl (by decide)⟩
  simp only [scaledTables, List.mem_singleton] at ht
  subst ht
  exact tableT _ _ (i := 2) (by decide) (by decide) rfl (by decide) (by decide)

end ProverAsm.Witness.BusTableInputs

end
