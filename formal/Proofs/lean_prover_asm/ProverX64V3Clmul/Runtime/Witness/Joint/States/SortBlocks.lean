import ProverX64V3Clmul.Runtime.Witness.Joint.States.Table
import ProverAsm.Contract.Sort.Specs

/-!
# The stable sort of pointers to `LeafBlock`s with two threads

**`sort_blocks_two`**: on `ColdLib.host2` with the model library `States.holeLib`, the placed code, the library's contracts and what the two stable sorts of `leaf::prove_balance` ask (`SortPre`, at most `512` pointers, `OffsetsAt`) hold
together at one state, in which the pool is ready with two threads and the second one has not started. There are 22 pointers, so `driftsort_main` is the sort that the caller takes; the blocks' offsets are any numbers. The pointers and the
blocks are in two live blocks that the model library gave out.

**What it does not show**: that a run comes to this state. The host is the model of `States/Table.lean`.
-/

namespace ProverAsm.Witness.SortBlocksTwo

open NativeRustcX64 ProverAsm.Runtime XmssAsm.Witness
open ProverAsm.Runtime.LibcWitness.Two (End tbE pE wE)
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.EntryProve
open ProverAsm.Witness.Commit (Ent)
open ProverAsm.Witness.BusEntry (holdsAt_append length_w)
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Sort
open ProverAsm.Witness.TwoState ProverAsm.Witness.HeapState
open ProverX64V3Clmul.Runtime.Witness.Joint (blocksAt nexts)

/-- The pointers' buffer, and the blocks'. -/
abbrev sA : BitVec 64 := 0x10000520#64
abbrev bA : BitVec 64 := 0x100005E0#64

def sizesS : List Nat := [176, 1936]

/-- **The call's heap blocks.** -/
def blocksS : List (BitVec 64 × Nat) := [(sA, 176), (bA, 1936)]

/-- The address of block `j`, and of its `offset`. -/
def ptr (j : Nat) : Nat := 0x100005E0 + 88 * j
def offA (j : Nat) : BitVec 64 := BitVec.ofNat 64 (0x100005E0 + 88 * j + 32)

/-- The pointers, in the blocks' order. -/
def ps : List Nat := (List.range 22).map ptr

/-- What the call reads: each pointer, and each block's `offset` `K j`. -/
def ents (K : Nat → Nat) : List Ent := (List.range 22).map (fun j ↦ (sA + BitVec.ofNat 64 (8 * j), 8, Commit.w (ptr j))) ++ (List.range 22).map fun j ↦ (offA j, 8, Commit.w (K j))

/-- Their places. -/
def places : List (BitVec 64 × Nat) := (List.range 22).map (fun j ↦ (sA + BitVec.ofNat 64 (8 * j), 8)) ++ (List.range 22).map fun j ↦ (offA j, 8)

/-- **The entry.** -/
def mS (d : DataMem) : MachineData where
  regs := { rsp := 0x20200008, rdi := 0x10000520, rsi := 22 }
  dmem := d
  fsBase := ProverAsm.Runtime.LibcWitness.modelTp

theorem blocks_eq : blocksAt bump0 sizesS = blocksS := by decide +kernel

theorem ents_places (K : Nat → Nat) : (ents K).map (fun e ↦ (e.1, e.2.1)) = places := by
  simp only [ents, places, List.map_append, List.map_map]
  rfl

theorem ents_len (K : Nat → Nat) : ∀ e ∈ ents K, e.2.2.length = e.2.1 := fun e he ↦ by
  rcases List.mem_append.mp he with he | he <;> obtain ⟨j, -, rfl⟩ := List.mem_map.mp he <;> exact length_w _

theorem ents_lay (K : Nat → Nat) : Commit.LayOk ((ents K).map fun e ↦ (e.1, e.2.1)) := by
  rw [ents_places]
  decide +kernel

theorem place_all : ∀ r ∈ places, (0x20000000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x28000000) ∨ ∃ b ∈ blocksS, Within r b := by
  unfold Within
  decide +kernel

theorem ents_place (K : Nat → Nat) : ∀ e ∈ ents K, (0x20000000 ≤ e.1.toNat ∧ e.1.toNat + e.2.1 ≤ 0x28000000) ∨ ∃ b ∈ blocksS, Within (e.1, e.2.1) b := fun e he ↦
  place_all (e.1, e.2.1) (by rw [← ents_places K]; exact List.mem_map.mpr ⟨e, he, rfl⟩)

/-- The slice and one block's `offset`. -/
def two (j : Nat) : List (BitVec 64 × Nat) := [(sA, 176), (offA j, 8)]

theorem two_place : ∀ j < 22, ∀ r ∈ two j, ((0x20000000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x28000000) ∨ ∃ b ∈ blocksS, Within r b) ∧ (r.1.toNat + r.2 ≤ 0x20100000 ∨ 0x20200008 + 8 ≤ r.1.toNat) := by
  unfold Within
  decide +kernel

theorem two_apart : ∀ j < 22, (two j).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 := by
  unfold Apart
  decide +kernel

theorem ps_len : ps.length = 22 := by decide
theorem ps_get (j : Nat) (h : j < ps.length) : ps[j] = ptr j := by simp [ps]
theorem ps_up : ps.Pairwise (· < ·) := by decide +kernel

section
variable [Host] {G C : Label → Nat} {S : Nat} {σ : RtState} {d : DataMem} [End]

/-- **What the sorts ask holds at `mS`**, with `S` bytes of stack, for each runtime whose invariant holds there; `n0` is the least number of pointers that the sort takes. -/
theorem sort_pre_two (K : Nat → Nat) (hK : ∀ j, K j < 2 ^ 64) {rt : Runtime} (H : Grown G C σ d blocksS) (hd : ∀ e ∈ ents K, HoldsAt d e.1 e.2.2) (hi : rt.Inv σ d) (hF : HostFacts G C) (hS : S ≤ 0x100008) {n0 : Nat} (hn : n0 ≤ 22) :
    SortPre rt S σ UsizeAt 8 n0 ps (mS d) ∧ ps.length ≤ 512 ∧ OffsetsAt σ S (mS d) (reg (mS d) .rdi) ps (fun p ↦ K ((p - 0x100005E0) / 88)) := by
  have hs : StackAt (mS d) S 0x20100000 0x20200008 := ⟨rfl, by omega, by decide, by decide⟩
  have hr : ∀ j < 22, Regions σ (mS d) S (two j) := fun j hj ↦ (H.regionsRo hF (H.regs hF (two_place j hj) (two_apart j hj)) (ts := []) (fun _ h ↦ absurd h List.not_mem_nil) hs).1
  have h0 := hr 0 (by decide)
  refine ⟨⟨H.rtPre hF hi rfl hs, fun j hj ↦ ?_, rfl, hn, show (0x10000520#64).toNat + 8 * ps.length < 2 ^ 64 by decide, by decide, ⟨fun r hr ↦ ?_, List.pairwise_singleton _ _⟩, rfl, show (0x20200008#64).toNat % 16 = 8 by decide⟩, by decide, ps_up, fun p hp ↦ ?_⟩
  · have hj' : j < 22 := by rwa [ps_len] at hj
    rw [ps_get j hj]
    refine ⟨show 0x100005E0 + 88 * j < 2 ^ 64 by omega, ?_⟩
    exact hd _ (List.mem_append_left _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj', rfl⟩))
  · obtain rfl := List.mem_singleton.mp hr
    exact h0.1 (sA, 176) List.mem_cons_self
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
    have hj := List.mem_range.mp hj
    have e : off (BitVec.ofNat 64 (ptr j)) 32 = offA j := (BitVec.ofNat_add ..).symm
    rw [e]
    have ek : (ptr j - 0x100005E0) / 88 = j := by unfold ptr; omega
    exact ⟨⟨hK _, by simp only [ek]; exact hd _ (List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩))⟩, hr j hj⟩

end

/-! ## With the library -/

section
open ProverAsm.Witness.ColdLib ProverAsm.Witness.PlaceCells ProverAsm.Witness.Place.All ProverAsm.Witness.States
open ProverAsm.Contract.Bus.Rows (BusCalls)
open ProverAsm.Witness.WarmProve

attribute [local instance high] host2
attribute [local instance high] instLabelsOfHost

/-- **What the stable sorts of pointers to blocks ask holds together with two threads**, for any offsets `K`: the library's contracts, and the state at the entry, in which the pool is ready with two threads. -/
theorem sort_blocks_two (K : Nat → Nat) (hK : ∀ j, K j < 2 ^ 64) : ∃ (_ : End) (σ : RtState) (d : DataMem) (key : Nat → Nat), HoleOff holeLib ∧ BusCalls holeLib holeLib.budget workerStack tbP cellW TableTwo.scT.off ∧
    PoolReady σ 2 pE wE cellW TableTwo.scT d ∧ SortPre holeLib 0x20000 σ UsizeAt 8 21 ps (mS d) ∧ ps.length ≤ 512 ∧ OffsetsAt σ 0x20000 (mS d) (reg (mS d) .rdi) ps key := by
  obtain ⟨_⟩ := WarmProve.end_exists
  have hC := busCalls_two (startOf cellsAt scratchDtpoffLabel)
  obtain ⟨σ, d, H, hi, hd⟩ := grown (ns := sizesS) hostFacts2 (by decide) (by decide +kernel) (ents_len K) (ents_lay K) (by rw [blocks_eq]; exact ents_place K)
  rw [blocks_eq] at H
  have hU : ∀ q, InHole q → 0x40001000 ≤ q.toNat := fun q hq ↦ Nat.le_trans (by decide) hq.1
  have hinv : holeLib.Inv (σ.addOwn InHole) d := ⟨σ, rfl, ⟨_, hi⟩, fun q hq ↦ H.none (hU q hq)⟩
  have H' := H.addOwn hU
  exact ⟨inferInstance, σ.addOwn InHole, d, _, holeOff_lib, hC, H'.ready hostFacts2 ColdFill.threads2, sort_pre_two K hK H' hd hinv hostFacts2 (by decide) (by decide)⟩

end

#guard_axioms sort_pre_two
#guard_axioms sort_blocks_two

end ProverAsm.Witness.SortBlocksTwo
