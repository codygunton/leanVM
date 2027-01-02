module

public import ProverAsm.Witness.Commit
public import ProverAsm.Bus.X64.Products.Closure.KitLanes
import all ProverAsm.Contract.Bus.Lanes

/-!
# `leave_groups`' precondition holds

One entry state on which every hypothesis of `LeaveGroupsPre` holds at once (`leaveGroups_pre`),
so it is not vacuous. The layer state at `sa` has no rows (a block of one scalar at `vb`), two
groups (a block of two at `gb`): the first unwritten and covered by the one run of identity rows `[(0, 16)]` at
`ob`, the second written, all zero; and a `spare` block of one group at `sb`. The three blocks are the runtime's
live blocks. 64 bytes of stack below RSP `0x70008`; the runtime is `ProverAsm.Witness.Commit`'s, whose invariant
always holds, owning nothing; the GOT slots are the 13 words from `0`. The memory is the bytes of a
list of apart regions (`storeAll`), the state one word a region.
-/

@[expose] public section

namespace ProverAsm.Witness.LeaveGroups

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Contract.Bus.Callees ProverAsm.Witness.Commit XmssAsm.Witness
open LeanVM.Parameters ProverAsm.Model.Gkr ProverAsm.Bus.X64.Products.Closure ProverAsm.FieldLanes

set_option maxRecDepth 100000

/-- The GOT slot of the `j`-th of `runtimeSyms` at `8 j`, `F192::ONE` at `0x80370`, the rest at `0x90000`. -/
@[instance_reducible, local instance high] def labels : Kraken.Labels where
  label? l := some <| if l ∈ gotLabels then Int64.ofNat (8 * gotLabels.idxOf l)
    else if l = oneLabel then 0x80370 else 0x90000

/-- RSP at the entry. -/
abbrev rsp : BitVec 64 := 0x70008

/-- The state, the rows' block, the groups' block, the spare block, the runs. -/
abbrev sa : BitVec 64 := 0x10000
abbrev vb : BitVec 64 := 0x20000
abbrev gb : BitVec 64 := 0x30000
abbrev sb : BitVec 64 := 0x40000
abbrev ob : BitVec 64 := 0x50000

/-- The state's thirteen words: `values`' capacity, pointer and length, `groups`', `spare`'s, `ones`',
`logical_rows`. -/
def stateBytes : List UInt8 :=
  [1, 0x20000, 0, 2, 0x30000, 2, 1, 0x40000, 0, 1, 0x50000, 1, 32].flatMap w

/-- The regions: the GOT slots, the stack and the return address, the state, the three blocks, the run, `F192::ONE`
at its label. -/
def ents : List Ent := [
  (0, 104, (List.replicate 13 (w 0x90000)).flatten), (rsp - BitVec.ofNat 64 64, 72, z 72), (sa, 104, stateBytes),
  (vb, 24, z 24), (gb, 3072, z 3072), (sb, 1536, z 1536), (ob, 16, w 0 ++ w 16),
  (0x80370, 24, wordsLE [1, 0, 0])]

theorem layOk : LayOk (ents.map fun e ↦ (e.1, e.2.1)) := by decide +kernel

theorem ents_len : ∀ e ∈ ents, e.2.2.length = e.2.1 := by decide +kernel

/-- The memory. -/
def dm : DataMem := storeAll {} ents

/-- Region `i` of the memory holds its bytes. -/
theorem hold (i : Nat) (h : i < ents.length) : HoldsAt dm ents[i].1 ents[i].2.2 :=
  holdsAt_storeAll ents {} ents_len layOk _ (List.getElem_mem h)

theorem hState : HoldsAt dm sa stateBytes := hold 2 (by decide)
theorem hValues : HoldsAt dm vb (z 24) := hold 3 (by decide)
theorem hGroups : HoldsAt dm gb (z 3072) := hold 4 (by decide)
theorem hSpare : HoldsAt dm sb (z 1536) := hold 5 (by decide)
theorem hOnes : HoldsAt dm ob (w 0 ++ w 16) := hold 6 (by decide)

/-- The word `j` bytes into a region. -/
theorem usize {a : BitVec 64} {bs : List UInt8} (h : HoldsAt dm a bs) (j : Nat) (hj : j + 8 ≤ bs.length) {n : Nat}
    (hb : (bs.drop j).take 8 = w n) (hn : n < 2 ^ 64) : UsizeAt dm (off a j) n :=
  usizeAt_of (fun i hi ↦ by
    have hi' : i < 8 := by simp only [← hb, List.length_take, List.length_drop] at hi; omega
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add, h (j + i) (by omega)]
    simp only [← hb, List.getElem_take, List.getElem_drop]) hn

/-- The state's word `j`. -/
theorem sw (j : Nat) {n : Nat} (hj : j + 8 ≤ 104 := by decide) (hb : (stateBytes.drop j).take 8 = w n := by decide)
    (hn : n < 2 ^ 64 := by decide) : UsizeAt dm (off sa j) n :=
  usize hState j (by rw [show stateBytes.length = 104 by decide]; exact hj) hb hn

theorem sw0 {n : Nat} (hb : (stateBytes.take 8) = w n := by decide) (hn : n < 2 ^ 64 := by decide) :
    UsizeAt dm sa n := by
  simpa [off] using sw 0 (n := n) (by decide) (by simpa using hb) hn

/-- Zero bytes within the groups' block. -/
theorem zeros_gb {j : Nat} (hj : j + 96 ≤ 3072) : BytesAt dm (gb + BitVec.ofNat 64 j) (z 96) := fun i hi ↦ by
  simp only [List.length_replicate] at hi
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, hGroups (j + i) (by simp; omega)]
  simp

/-- The zero `F192x4`'s bytes mean four zeros. -/
theorem x4_zero {d : DataMem} {a : BitVec 64} (h : BytesAt d a (z 96)) : X4At d a fun _ ↦ 0 :=
  ⟨⟨fun _ ↦ 0⟩, (show regBytes (fun _ ↦ 0) = z 96 by decide) ▸ h, by decide⟩

/-- An all-zero group. -/
def zeroGroup : Vertical.Group := fun _ _ ↦ 0

/-- The state: no rows, the groups unwritten then zero, one run covering the first group's sixteen rows. -/
def st : Layer := ⟨#[], 32, #[none, some zeroGroup], [(0, 16)]⟩

/-- The state's buffers. -/
def bufs : LayerBufs := ⟨vb, 1, gb, 2, sb, 1, ob⟩

theorem blocks_eq : bufs.blocks = [(vb, 24), (gb, 3072), (sb, 1536)] := rfl

/-- The runtime owns nothing; the three blocks are live. -/
def σ : RtState :=
  ⟨fun _ ↦ False, [(vb, 24), (gb, 3072), (sb, 1536)], ProverAsm.Runtime.Witness.oneTls 0x37000, fun _ ↦ 0, fun _ ↦ 0⟩

theorem gotAddr_eq : ∀ l ∈ runtimeSyms, gotAddr l = BitVec.ofNat 64 (0 + 8 * runtimeSyms.idxOf l) := by
  decide +kernel

/-- The entry: RDI the state. -/
def m0 : MachineData := { regs := { rsp := UInt64.ofBitVec rsp, rdi := UInt64.ofBitVec sa }, dmem := dm }

theorem rtPre : RtPre rt 64 σ m0 := by
  have hst : StackOk m0 64 :=
    ⟨by decide, by decide, mapped_of (hold 1 (by decide)) 72 (by decide)⟩
  refine ⟨hst, ProverAsm.Runtime.Witness.one_inv, ⟨fun _ _ _ _ h ↦ h, by unfold LiveDisjoint Apart; decide, fun b hb ↦ ?_⟩,
    fun _ _ h ↦ h, ?_, fun l hl i hi h ↦ ?_⟩
  · simp only [σ, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact ⟨mapped_of hValues 24 (by decide), noWrap_of (by decide), by decide, by decide⟩
    · exact ⟨mapped_of hGroups 3072 (by decide), noWrap_of (by decide), by decide, by decide⟩
    · exact ⟨mapped_of hSpare 1536 (by decide), noWrap_of (by decide), by decide, by decide⟩
  · exact gotSlots_at (g := 0) (v := 0x90000) gotAddr_eq (by decide +kernel)
      (gotWords_of (hold 0 (by decide) : HoldsAt dm (BitVec.ofNat 64 0) (List.replicate 13 (w 0x90000)).flatten) (by decide)
        (by decide +kernel))
      (by decide) (fun _ h ↦ h) (by decide)
  · rw [gotAddr_eq l hl] at h
    have hj := runtimeSyms_idxOf_lt l hl
    revert h
    generalize runtimeSyms.idxOf l = j at hj ⊢
    have : i < 8 := hi
    simp only [scratchRet, InRange]
    interval_cases j <;> interval_cases i <;> decide

/-- The second group, all zero. -/
theorem groupAt_zero : GroupAt dm (off gb 1536) (some zeroGroup) := fun j ↦ by
  have hv : (fun p ↦ if h : p < 8 then zeroGroup j ⟨p, h⟩ else (0 : E)) = fun _ ↦ 0 := by
    funext p; split <;> rfl
  have hj := j.isLt
  rw [hv]
  refine ⟨x4_zero ?_, x4_zero ?_⟩
  · show BytesAt dm (gb + BitVec.ofNat 64 1536 + BitVec.ofNat 64 (192 * j.val)) (z 96)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact zeros_gb (by omega)
  · show BytesAt dm (gb + BitVec.ofNat 64 1536 + BitVec.ofNat 64 (192 * j.val) + BitVec.ofNat 64 96) (z 96)
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    exact zeros_gb (by omega)

/-- The state's 104 bytes. -/
theorem mapped_sa : Mapped dm sa 104 := mapped_of hState 104 (by decide)

/-- The state's regions, after the constant's. -/
abbrev regs : List (BitVec 64 × Nat) := [(0x80370, 24), (sa, 104), (ob, 16), (vb, 24), (gb, 3072), (sb, 1536)]

theorem addr_one : (Kraken.label! oneLabel).toBitVec = 0x80370 := by decide

theorem tableRegions_eq : Statement.tableRegions leaveGroupsRodata ++ (reg m0 .rdi, 104) ::
    ([(bufs.op, 16 * st.ones.length)].filter (0 < ·.2) ++ bufs.blocks) = regs := by
  simp only [Statement.tableRegions, leaveGroupsRodata, List.map_cons, List.map_nil, addr_one]; rfl

/-- `F192::ONE` at its label. -/
theorem tablesAt : Statement.TablesAt m0 64 leaveGroupsRodata := by
  intro t ht
  simp only [leaveGroupsRodata, List.mem_singleton] at ht
  subst ht
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;> rw [addr_one]
  · exact hold 7 (by decide)
  · decide
  · exact mapped_of (hold 7 (by decide)) 24 (by decide)
  · exact noWrap_of (by decide)
  · unfold Apart Statement.stackOf; decide

/-- **`leave_groups`' precondition holds**, with 64 bytes of stack. -/
theorem leaveGroups_pre : LeaveGroupsPre rt 64 σ st bufs m0 := by
  refine ⟨rtPre, ⟨by decide, rfl⟩, ⟨⟨⟨1, sw0, sw 8,
      sw 16, by decide, by decide, by decide, by decide⟩,
      noWrap_of (by decide), fun i h ↦ absurd h (by simp [st])⟩,
      sw0,
      ⟨gb, ⟨2, sw 24, sw 32,
        sw 40, le_rfl, by decide, by decide, by decide⟩, fun i hi ↦ ?_⟩,
      ⟨ob, ⟨1, sw 72, sw 80,
        sw 88, le_rfl, by decide, by decide, by decide⟩,
        ⟨noWrap_of (by decide), fun i hi ↦ ?_⟩⟩,
      sw 96⟩,
    ⟨sw0, sw 8,
      sw 24, sw 32,
      sw 48, sw 56,
      sw 80⟩, mapped_sa, ?_, by decide, tablesAt, ?_,
    ⟨List.pairwise_singleton _ _, by simp [st]⟩, fun i hi hn ↦ ?_⟩
  · have hi : i < 2 := hi
    interval_cases i
    · exact mapped_of hGroups 1536 (by decide)
    · exact groupAt_zero
  · have hi : i < 1 := hi
    interval_cases i
    exact ⟨show UsizeAt dm (off ob 0) 0 from usize hOnes 0 (by decide) (by decide) (by decide),
      show UsizeAt dm (off ob 8) 16 from usize hOnes 8 (by decide) (by decide) (by decide)⟩
  · intro x hx
    rw [blocks_eq] at hx
    exact hx
  · rw [tableRegions_eq]
    refine ⟨fun r hr ↦ ⟨⟨noWrap_of ?_, ?_⟩, fun _ _ h ↦ h, gotApart_at gotAddr_eq ?_ (by decide) ?_⟩, ?_⟩
    · change r ∈ regs at hr
      revert r; decide
    · change r ∈ regs at hr
      revert r; unfold Apart; decide
    · change r ∈ regs at hr
      revert r; decide
    · change r ∈ regs at hr
      revert r; decide
    · show regs.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2
      unfold Apart; decide
  · have hi : i < 2 := hi
    interval_cases i
    · decide
    · change (some zeroGroup : Option Vertical.Group) = none at hn
      cases hn

end ProverAsm.Witness.LeaveGroups

end
