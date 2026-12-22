module

public import ProverAsm.Witness.Commit
public import ProverAsm.Bus.X64.Products.Closure.Kit

/-!
# `leave_groups`' precondition holds

One entry state on which every hypothesis of `LeaveGroupsPre` holds at once, at the field library's lanes
(`leaveGroups_pre`), so it is not vacuous. The layer state at `sa` has no rows (a block of one scalar at `vb`), two
groups (a block of two at `gb`): the first unwritten and covered by the one run of identity rows `[(0, 16)]` at
`ob`, the second written, all zero; and a `spare` block of one group at `sb`. The three blocks are the runtime's
live blocks. 64 bytes of stack below RSP `0x70008`; the runtime is `ProverAsm.Witness.Commit`'s, whose invariant
always holds, owning nothing; its labels put every runtime GOT slot at `0`, holding `0`. The memory is the bytes of a
list of apart regions (`storeAll`), the state one word a region.
-/

@[expose] public section

namespace ProverAsm.Witness.LeaveGroups

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Contract.Bus.Callees ProverAsm.Witness.Commit XmssAsm.Witness
open LeanVM.Parameters ProverAsm.Model.Gkr ProverAsm.Bus.X64.Products.Closure ProverAsm.FieldLanes

set_option maxRecDepth 100000

/-- RSP at the entry. -/
abbrev rsp : BitVec 64 := 0x70008

/-- The state, the rows' block, the groups' block, the spare block, the runs. -/
abbrev sa : BitVec 64 := 0x10000
abbrev vb : BitVec 64 := 0x20000
abbrev gb : BitVec 64 := 0x30000
abbrev sb : BitVec 64 := 0x40000
abbrev ob : BitVec 64 := 0x50000

/-- The regions: the GOT slots, the stack and the return address, the state's thirteen words (`values`' capacity,
pointer and length, `groups`', `spare`'s, `ones`', `logical_rows`), the three blocks, the run's two words, `F192::ONE` at its label. -/
def ents : List Ent := [
  (0, 104, z 104), (rsp - BitVec.ofNat 64 64, 72, z 72),
  (sa, 8, w 1), (off sa 8, 8, w 0x20000), (off sa 16, 8, w 0),
  (off sa 24, 8, w 2), (off sa 32, 8, w 0x30000), (off sa 40, 8, w 2),
  (off sa 48, 8, w 1), (off sa 56, 8, w 0x40000), (off sa 64, 8, w 0),
  (off sa 72, 8, w 1), (off sa 80, 8, w 0x50000), (off sa 88, 8, w 1),
  (off sa 96, 8, w 32),
  (vb, 24, z 24), (gb, 3072, z 3072), (sb, 1536, z 1536), (ob, 8, w 0), (off ob 8, 8, w 16),
  (0x80370, 24, wordsLE [1, 0, 0])]

theorem layOk : LayOk (ents.map fun e ↦ (e.1, e.2.1)) := by decide +kernel

theorem ents_len : ∀ e ∈ ents, e.2.2.length = e.2.1 := by decide +kernel

/-- The memory. -/
def dm : DataMem := storeAll {} ents

/-- Region `i` of the memory holds its bytes. -/
theorem hold (i : Nat) (h : i < ents.length) : HoldsAt dm ents[i].1 ents[i].2.2 :=
  holdsAt_storeAll ents {} ents_len layOk _ (List.getElem_mem h)

/-- The word of region `i`. -/
theorem usize (i : Nat) (h : i < ents.length) {a : BitVec 64} {n : Nat} (ha : ents[i].1 = a)
    (hb : ents[i].2.2 = w n) (hn : n < 2 ^ 64) : UsizeAt dm a n :=
  usizeAt_of (by have := hold i h; rw [ha, hb] at this; exact this) hn

theorem hValues : HoldsAt dm vb (z 24) := hold 15 (by decide)
theorem hGroups : HoldsAt dm gb (z 3072) := hold 16 (by decide)
theorem hSpare : HoldsAt dm sb (z 1536) := hold 17 (by decide)

/-- Zero bytes within the groups' block. -/
theorem zeros_gb {j : Nat} (hj : j + 96 ≤ 3072) : BytesAt dm (gb + BitVec.ofNat 64 j) (z 96) := fun i hi ↦ by
  simp only [List.length_replicate] at hi
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, hGroups (j + i) (by simp; omega)]
  simp

/-- The zero `F192x4`'s bytes mean four zeros. -/
theorem x4_zero : lanes.x4 (z 96) fun _ ↦ 0 :=
  ⟨⟨fun _ ↦ 0⟩, by decide, by decide⟩

/-- An all-zero group. -/
def zeroGroup : Vertical.Group := fun _ _ ↦ 0

/-- The state: no rows, the groups unwritten then zero, one run covering the first group's sixteen rows. -/
def st : Layer := ⟨#[], 32, #[none, some zeroGroup], [(0, 16)]⟩

/-- The state's buffers. -/
def bufs : LayerBufs := ⟨vb, 1, gb, 2, sb, 1, ob⟩

theorem blocks_eq : bufs.blocks = [(vb, 24), (gb, 3072), (sb, 1536)] := rfl

/-- The runtime owns nothing; the three blocks are live. -/
def σ : RtState := ⟨fun _ ↦ False, [(vb, 24), (gb, 3072), (sb, 1536)]⟩

/-- The entry: RDI the state. -/
def m0 : MachineData := { regs := { rsp := UInt64.ofBitVec rsp, rdi := UInt64.ofBitVec sa }, dmem := dm }

theorem rtPre : RtPre rt 64 σ m0 := by
  have hst : StackOk m0 64 :=
    ⟨by decide, by decide, mapped_of (hold 1 (by decide)) 72 (by decide)⟩
  refine ⟨hst, trivial, ⟨fun _ _ _ _ h ↦ h, by unfold LiveDisjoint Apart; decide, fun b hb ↦ ?_⟩,
    fun _ _ h ↦ h, ?_, fun l hl i hi h ↦ ?_⟩
  · simp only [σ, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact ⟨mapped_of hValues 24 (by decide), noWrap_of (by decide), by decide, by decide⟩
    · exact ⟨mapped_of hGroups 3072 (by decide), noWrap_of (by decide), by decide, by decide⟩
    · exact ⟨mapped_of hSpare 1536 (by decide), noWrap_of (by decide), by decide, by decide⟩
  · exact gotSlots_at (g := 0) (v := 0) gotAddr_dm (by decide)
      (gotWords_of (hold 0 (by decide) : HoldsAt dm (BitVec.ofNat 64 0) (z 104)) (by decide) (by decide))
      (by decide) (fun _ h ↦ h) (by decide)
  · rw [gotAddr_dm l hl] at h
    have hj := runtimeSyms_idxOf_lt l hl
    revert h
    generalize runtimeSyms.idxOf l = j at hj ⊢
    have : i < 8 := hi
    simp only [scratchRet, InRange]
    interval_cases j <;> interval_cases i <;> decide

/-- The second group, all zero. -/
theorem groupAt_zero : GroupAt lanes dm (off gb 1536) (some zeroGroup) := fun j ↦ by
  have hv : (fun p ↦ if h : p < 8 then zeroGroup j ⟨p, h⟩ else (0 : E)) = fun _ ↦ 0 := by
    funext p; split <;> rfl
  have hj := j.isLt
  rw [hv]
  refine ⟨⟨z 96, rfl, ?_, x4_zero⟩, ⟨z 96, rfl, ?_, x4_zero⟩⟩
  · show BytesAt dm (gb + BitVec.ofNat 64 1536 + BitVec.ofNat 64 (192 * j.val)) (z 96)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact zeros_gb (by omega)
  · show BytesAt dm (gb + BitVec.ofNat 64 1536 + BitVec.ofNat 64 (192 * j.val) + BitVec.ofNat 64 96) (z 96)
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    exact zeros_gb (by omega)

/-- The state's regions, after the constant's. -/
abbrev regs : List (BitVec 64 × Nat) := [(0x80370, 24), (sa, 104), (ob, 16), (vb, 24), (gb, 3072), (sb, 1536)]

theorem addr_one : (Kraken.label! oneLabel).toBitVec = 0x80370 := by decide

theorem tableRegions_eq : Statement.tableRegions leaveGroupsRodata ++ (reg m0 .rdi, 104) ::
    (bufs.op, 16 * st.ones.length) :: bufs.blocks = regs := by
  simp only [Statement.tableRegions, leaveGroupsRodata, List.map_cons, List.map_nil, addr_one]; rfl

/-- `F192::ONE` at its label. -/
theorem tablesAt : Statement.TablesAt m0 64 leaveGroupsRodata := by
  intro t ht
  simp only [leaveGroupsRodata, List.mem_singleton] at ht
  subst ht
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_⟩ <;> rw [addr_one]
  · exact hold 20 (by decide)
  · exact mapped_of (hold 20 (by decide)) 24 (by decide)
  · exact noWrap_of (by decide)
  · unfold Apart Statement.stackOf; decide
  · decide

/-- **`leave_groups`' precondition holds**, at the field library's lanes, with 64 bytes of stack. -/
theorem leaveGroups_pre : LeaveGroupsPre lanes rt 64 σ st bufs m0 := by
  refine ⟨rtPre, rfl, ⟨⟨⟨1, usize 2 (by decide) rfl rfl (by decide), usize 3 (by decide) rfl rfl (by decide),
      usize 4 (by decide) rfl rfl (by decide), by decide, by decide, by decide, by decide⟩,
      noWrap_of (by decide), fun i h ↦ absurd h (by simp [st])⟩,
      usize 2 (by decide) rfl rfl (by decide),
      ⟨gb, ⟨2, usize 5 (by decide) rfl rfl (by decide), usize 6 (by decide) rfl rfl (by decide),
        usize 7 (by decide) rfl rfl (by decide), le_rfl, by decide, by decide, by decide⟩, fun i hi ↦ ?_⟩,
      ⟨ob, ⟨1, usize 11 (by decide) rfl rfl (by decide), usize 12 (by decide) rfl rfl (by decide),
        usize 13 (by decide) rfl rfl (by decide), le_rfl, by decide, by decide, by decide⟩,
        ⟨noWrap_of (by decide), fun i hi ↦ ?_⟩⟩,
      usize 14 (by decide) rfl rfl (by decide)⟩,
    ⟨usize 2 (by decide) rfl rfl (by decide), usize 3 (by decide) rfl rfl (by decide),
      usize 5 (by decide) rfl rfl (by decide), usize 6 (by decide) rfl rfl (by decide),
      usize 8 (by decide) rfl rfl (by decide), usize 9 (by decide) rfl rfl (by decide),
      usize 12 (by decide) rfl rfl (by decide)⟩, ?_, by decide, tablesAt, ?_,
    ⟨List.pairwise_singleton _ _, by simp [st]⟩, fun i hi hn ↦ ?_⟩
  · have hi : i < 2 := hi
    interval_cases i
    · exact mapped_of (hold 16 (by decide)) 1536 (by decide)
    · exact groupAt_zero
  · have hi : i < 1 := hi
    interval_cases i
    exact ⟨usize 18 (by decide) rfl rfl (by simp [st]), usize 19 (by decide) rfl rfl (by simp [st])⟩
  · intro x hx
    rw [blocks_eq] at hx
    exact hx
  · rw [tableRegions_eq]
    refine ⟨fun r hr ↦ ⟨⟨noWrap_of ?_, ?_⟩, fun _ _ h ↦ h, gotApart_at gotAddr_dm ?_ (by decide) ?_⟩, ?_⟩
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
