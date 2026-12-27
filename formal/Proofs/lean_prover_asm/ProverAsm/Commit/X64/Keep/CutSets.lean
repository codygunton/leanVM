module

public import ProverAsm.Commit.X64.Absorb.AI
public import ProverAsm.Commit.X64.Absorb.AM
public import ProverAsm.Commit.X64.Absorb.AW
public import ProverAsm.Commit.X64.Keep.SegLeaves

/-!
# The accesses of a cut tree's callees are the block's

In a cut tree `absorb` hashes each chunk of rows into a scratch in its frame, climbs the chunk to the cut there, and
copies the chunk's tops into the nodes' buffer. This file puts the accesses of the three callees in the sets of
`Keep/SegLeaves.lean` (`blockRd`, `blockWr`), from the calls' arguments:

- `chunk_sets`: `LeafHasher::hash` of a chunk's rows, its digests in the scratch's first half (`HashArgs`): what the
  premise `hargs` of `cL_stepR` needs (`leaf_sets` is the uncut tree's);
- `hashMany_sets`: `hash_many_from_state_uninit` of a level, between the scratch's halves (`ManyArgs`): the premise
  `hacc` of `cK_stepR`;
- `tops_sets`: `memcpy` of a chunk's tops (`TopsArgs`): the premise `hacc` of `cM_topsR` and `cK_nextR`.

Only `memcpy` writes off the stack: the tops of its chunk, which are among the block's.
-/

namespace ProverAsm.Commit.X64.Absorb

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Merkle ProverAsm.Contract.Commit.Merkle ProverAsm.Commit.X64.Finish
open ProverAsm.Statement (tableRegions)
open ProverAsm.Statement.Keccak (leafHashStack hashManyStack)
open ProverAsm.Keccak.X64 (hashManyRd hashManyWr)
open LeanVM.Parameters

@[expose] public section

/-- A byte of the `l` bytes from `b + o` is one of the `n` bytes from `b`, for `o + l ≤ n`. -/
private theorem inRange_of_add {b q : BitVec 64} {o l n : Nat} (h : o + l ≤ n)
    (hq : InRange (b + BitVec.ofNat 64 o) l q) : InRange b n q := by
  unfold InRange at hq ⊢
  have e : q - b = q - (b + BitVec.ofNat 64 o) + BitVec.ofNat 64 o := by
    generalize BitVec.ofNat 64 o = c
    bv_omega
  rw [e, BitVec.toNat_add, BitVec.toNat_ofNat]
  generalize (q - (b + BitVec.ofNat 64 o)).toNat = x at hq ⊢
  omega

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 : RtState} {st : Builder} {np : BitVec 64} {first : Nat}
  {xs : List K} {m0 : MachineData}

/-- The scratch's halves are on `absorb`'s stack. -/
theorem bufs_scratch (hrt : RtPre rt S σ0 m0) (hS : fsz ≤ S) {x y : BitVec 64} (hb : Bufs m0 x y) {n : Nat}
    (hn : n ≤ 8192) {q : BitVec 64} (hq : InRange x n q) : scratchRet m0 S q := by
  obtain ⟨hS0, -⟩ := stack_facts hrt
  obtain ⟨h1, h2⟩ := bufs_range hrt hS hb hn hq
  have h16 : 16480 ≤ fsz + 8 := Nat.le_of_ble_eq_true rfl
  exact frame_scratch_of hrt hS (by omega) (by omega)

/-- **The accesses of `LeafHasher::hash` are the block's**, called by `absorb` in a cut tree on chunk `k` of the rows,
`len` bytes a chunk, with its `cnt` digests in the scratch's first half. The premise `hargs` of `cL_stepR` gives `ha`,
`hlen` and `hcnt`. -/
theorem chunk_sets (hrt : RtPre rt S σ0 m0) {Sl : Nat} (hSl : leafHashStack Sl + fsz ≤ S) {k len cnt : Nat}
    {m : MachineData} (ha : HashArgs m0 (k * len) len cnt (frameAt m0 96) m)
    (hlen : (k + 1) * len ≤ 8 * xs.length) (hcnt : cnt ≤ 256) :
    (∀ q, LeafHash.leafHashWr Sl m q → blockWr S m0 st np first xs q) ∧
      ∀ q, LeafHash.leafHashRd Sl m q → blockRd S m0 st np first xs q := by
  obtain ⟨hrsp, hrdi, hrsi, hrdx, hrcx, hr8⟩ := ha
  have hS : fsz ≤ S := by omega
  have hW : ∀ q, LeafHash.leafHashWr Sl m q → blockWr S m0 st np first xs q := fun q hq ↦ by
    rcases hq with hq | hq
    · exact .inl (callee_stack hrt hSl hrsp hq).1
    · rw [hrcx, hr8] at hq
      exact .inl (bufs_scratch hrt hS (y := frameAt m0 8288) (.inl ⟨rfl, rfl⟩) (by omega) hq)
  refine ⟨hW, fun q hq ↦ ?_⟩
  rcases hq with hq | hq | hq | ⟨t, ht, hq⟩ | hq | hq
  · exact .inl (hW q hq)
  · rw [hrdi] at hq
    exact .inr (.inl (ProverAsm.Runtime.MerkleInst.inRange_mono hq (by decide)))
  · rw [hrsi, hrdx] at hq
    exact .inr (.inr (.inl (inRange_of_add (by rw [← Nat.succ_mul]; exact hlen) hq)))
  · exact .inr (.inr (.inr (.inl ⟨t, List.mem_cons_of_mem _ ht, hq⟩)))
  · exact .inr (.inr (.inr (.inr (.inl hq))))
  · exact .inr (.inr (.inr (.inr (.inr hq))))

/-- **The accesses of `hash_many_from_state_uninit` are the block's**, called by `absorb` on a level of a chunk's climb:
the premise `hacc` of `cK_stepR`. It writes the stack alone. -/
theorem hashMany_sets (hrt : RtPre rt S σ0 m0) {Sh : Nat} (hSh : hashManyStack Sh + fsz ≤ S) {m : MachineData}
    (ha : ManyArgs m0 m) :
    (∀ q, hashManyRd Sh m q → blockRd S m0 st np first xs q) ∧
      ∀ q, hashManyWr Sh m q → blockWr S m0 st np first xs q := by
  obtain ⟨hrsp, x, y, n, hb, -, -, hn, hrdi, hrsi, -, hrcx, hr8, hr9⟩ := ha
  have hS : fsz ≤ S := by omega
  have hW : ∀ q, hashManyWr Sh m q → blockWr S m0 st np first xs q := fun q hq ↦ by
    rcases hq with hq | hq
    · exact .inl (callee_stack hrt hSh hrsp hq).1
    · rw [hr8, hr9] at hq
      exact .inl (bufs_scratch hrt hS hb.swap (by omega) hq)
  refine ⟨fun q hq ↦ ?_, hW⟩
  rcases hq with hq | hq | hq | ⟨t, ht, hq⟩ | hq
  · exact .inl (hW q hq)
  · rw [hrdi, hrsi] at hq
    exact .inl (.inl (bufs_scratch hrt hS hb (by omega) hq))
  · -- `ZERO_STATE`
    have hZ : zeroStateTable ∈ absorbTables := List.mem_cons_self
    have hR : ((Kraken.label! zeroStateTable.1).toBitVec, zeroStateTable.2.length) ∈ tableRegions absorbTables :=
      List.mem_map.mpr ⟨_, hZ, rfl⟩
    rw [hrcx, show 200 = zeroStateTable.2.length from rfl] at hq
    exact .inr (.inr (.inr (.inl ⟨_, hR, hq⟩)))
  · exact .inr (.inr (.inr (.inl ⟨t, List.mem_cons_of_mem _ ht, hq⟩)))
  · exact .inr (.inr (.inr (.inr (.inr hq))))

/-- **The accesses of `memcpy` are the block's**, called by `absorb` on a chunk's tops: the premise `hacc` of `cM_topsR`
and `cK_nextR`. It writes the stack and the chunk's tops, which are among the block's `n >> cut`. -/
theorem tops_sets (hrt : RtPre rt S σ0 m0) {Sm : Nat} (hSm : Sm + fsz ≤ S) {m : MachineData}
    (ha : TopsArgs m0 st np first xs m) :
    (∀ q, InRange (reg m .rsi) (reg m .rdx).toNat q ∨ scratchRet m Sm q → blockRd S m0 st np first xs q) ∧
      ∀ q, InRange (reg m .rdi) (reg m .rdx).toNat q ∨ scratch m Sm q → blockWr S m0 st np first xs q := by
  obtain ⟨hrsp, x, y, a, w, hb, -, hw, hle, hrdi, hrsi, hrdx⟩ := ha
  have hS : fsz ≤ S := by omega
  refine ⟨fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · rcases hq with hq | hq
    · rw [hrsi, hrdx] at hq
      exact .inl (.inl (bufs_scratch hrt hS hb (by omega) hq))
    · exact .inl (.inl (callee_stack hrt hSm hrsp hq).1)
  · rcases hq with hq | hq
    · rw [hrdi, hrdx, Nat.mul_add, ← addr_add] at hq
      exact .inr (inRange_of_add (by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ hle) hq)
    · exact .inl (callee_stack hrt hSm hrsp (scratchRet_of_scratch hq)).1

end

end

#guard_axioms chunk_sets
#guard_axioms hashMany_sets
#guard_axioms tops_sets

end ProverAsm.Commit.X64.Absorb
