module

public import ProverX64V3Clmul.Execute.ExecOnce.MemRun
public import ProverAsm.Model.Segments.Glue
public import ProverAsm.Model.Execute.GPow
import ProverAsm.Model.Execute.MemFacts
import ProverX64V3Clmul.Execute.SegWalk.Kit.Fresh
import ProverX64V3Clmul.Runtime.Join
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): the `Mem` before the walk is the model's

- `pubMem`: the memory of `u` g-powers and `n` cells with the public input in cells 0 and 1; `startMem_eq`: it is the
  model's `startMem`;
- `memFull`: the `Mem` in the frame (`MemS`) holds it, as `walk` and `segments::run` ask (`MemFullAt`), its links the
  static empty table.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region VecHdr)
open ProverAsm.Model.Execute (Cell Mem Plan)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (RawTable startMem initMem)
open ProverX64V3Clmul.Execute.WalkMem (MemHdrs MemFullAt)
open ProverX64V3Clmul.Execute.SegRun (LinksAt pageCells)
open ProverX64V3Clmul.Hints (GPowHdr)
open LeanVM.Parameters (E)

@[expose] public section

/-- hashbrown's empty table, as the links'. -/
def noLink : RawTable (List Nat) := ⟨0, 0, fun _ ↦ HashTable.ctrlEmpty, fun _ ↦ 0, fun _ ↦ []⟩

/-- **The memory before the walk**: `n` cells, the public input `v0`, `v1` in the first two. -/
def pubMem (u n : Nat) (v0 v1 : E) : Mem GPow :=
  ⟨pubCells v0 v1, (n - 1) / 65536 + 1, n, 0, fun _ ↦ [], #[], GPow.new u⟩

/-- Its headers: the page table `pt`, the pages `pg`, the static empty group, the g-power table `h`. -/
def pubHdrs [Kraken.Labels] (pt : VecHdr) (pg : Nat → BitVec 64) (h : GPowHdr) : MemHdrs :=
  ⟨pt, pg, addrOf anon14, noLink, [], ⟨0, 4⟩, h⟩

end

public section

private theorem noLink_nf (i : Nat) : ¬ (noLink.ctrl i).toNat < 0x80 := by
  show ¬ HashTable.ctrlEmpty.toNat < 0x80
  decide

/-- The empty table holds no link. -/
private theorem noLink_rep : noLink.Rep fun _ ↦ none where
  full i _ h := absurd h (noLink_nf i)
  reach _ _ h := by cases h
  items _ _ := rfl

/-- **`execute_once`'s memory is the model's `startMem`.** -/
theorem startMem_eq (plan : Plan) (v0 v1 : E) : startMem GPow plan (v0, v1) =
    .ok (pubMem (max (plan.prog.size + 2) plan.mainFrame) (max plan.mainFrame 2) v0 v1) := by
  have hn : 2 ≤ max plan.mainFrame 2 := Nat.le_max_right _ _
  have h0 : initMem GPow plan = ⟨fun _ ↦ .unwritten, (max plan.mainFrame 2 - 1) / 65536 + 1, max plan.mainFrame 2, 0,
      fun _ ↦ [], #[], GPow.new (max (plan.prog.size + 2) plan.mainFrame)⟩ := by
    unfold initMem Mem.ensure Mem.new
    rw [ite_eq_left (Nat.zero_le _)]
    unfold Mem.grow Mem.reserve
    simp only [Mem.mk.injEq, true_and]
    refine ⟨?_, by omega, rfl⟩
    show max 0 ((max plan.mainFrame 2 - 1) / 65536 + 1) = _
    exact Nat.max_eq_right (Nat.zero_le _)
  have put : ∀ (m : Mem GPow) (i : Nat) (v : E), i < m.used → m.cells i = .unwritten →
      m.put i v = .ok { m with cells := putC m.cells i v } := fun m i v hi hc ↦ by
    have he : m.ensure i = m := by
      unfold Mem.ensure
      exact ite_eq_right (by omega)
    rw [ProverAsm.Model.Execute.put_eq, ProverAsm.Model.Execute.store_eq, hc, he]
    rfl
  unfold startMem
  rw [h0]
  rw [put _ 0 v0 (by show 0 < max plan.mainFrame 2; omega) rfl]
  simp only [Except.mapError, bind, Except.bind]
  rw [put _ 1 v1 (by show 1 < max plan.mainFrame 2; omega) rfl]
  rfl

variable [Kraken.Labels] {c : Call} {u : Nat} {h : GPowHdr} {pt : VecHdr} {pg : Nat → BitVec 64} {n : Nat} {v0 v1 : E}
  {d : DataMem}

/-- The links' table in the frame is hashbrown's static empty one. -/
private theorem links_at (hw : MemW c d) (hg : BytesAt d (addrOf anon14) (List.replicate 16 HashTable.ctrlEmpty)) :
    LinksAt d (memA c + 696#64) (addrOf anon14) noLink fun _ ↦ [] where
  hdr :=
    { ptr := by
        rw [show (696#64 : BitVec 64) = BitVec.ofNat 64 696 from rfl, addr_add]
        exact hw.lkC
      mask := by
        rw [show (696#64 : BitVec 64) = BitVec.ofNat 64 696 from rfl, addr_add, addr_add]
        exact hw.lkM
      items := by
        rw [show (696#64 : BitVec 64) = BitVec.ofNat 64 696 from rfl, addr_add, addr_add]
        exact hw.lkI
      ctrlBytes := fun j hj ↦ by
        have hj' : j < 16 := by simpa [noLink] using hj
        rw [hg j (by simpa using hj'), List.getElem_replicate]
        rfl }
  full i _ hf := absurd hf (noLink_nf i)
  rep := ⟨_, noLink_rep, fun _ ↦ rfl⟩
  nonempty i _ hf := absurd hf (noLink_nf i)

/-- **The `Mem` before the walk**, as the walk asks for it. `hg`: the static empty group's bytes, from the image. -/
theorem memFull (hs : MemS c u h pt pg ((n - 1) / 65536 + 1) n (pubCells v0 v1) d) (hn : 2 ≤ n)
    (hu : u < ProverAsm.Model.Hints.maxIndex) (hcap : 8 * pt.cap.toNat < 2 ^ 63)
    (hg : BytesAt d (addrOf anon14) (List.replicate 16 HashTable.ctrlEmpty)) (hal : (addrOf anon14).toNat % 16 = 0)
    (hpt : pt.ptr ≠ 0 ∧ pt.ptr.toNat % 8 = 0) :
    MemFullAt d (memA c) (pubHdrs pt pg h) (pubMem u n v0 v1) where
  mem :=
    { pages := hs.pages
      links := links_at hs.w hg
      used := by
        rw [show (736#64 : BitVec 64) = BitVec.ofNat 64 736 from rfl, addr_add]
        exact hs.used
      usedLe := by
        show n ≤ 65536 * ((n - 1) / 65536 + 1)
        omega
      counts := by
        rw [show (760#64 : BitVec 64) = BitVec.ofNat 64 760 from rfl, addr_add]
        exact ProverX64V3Clmul.Runtime.wordAt_zero_iff.mpr fun i hi ↦
          ProverX64V3Clmul.Runtime.wordAt_zero_iff.mp hs.w.cnt i (by omega) }
  gpow := by
    rw [show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl, addr_add]
    exact hs.gp
  inv := (GPow.Inv.new hu).1
  reads := by
    rw [show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl]
    refine ⟨⟨?_, ?_, ?_, Nat.le_refl _⟩, fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩
    · rw [addr_add]
      exact hs.w.rdC
    · rw [addr_add, addr_add]
      exact hs.w.rdP
    · rw [addr_add, addr_add]
      exact hs.w.rdL
  fresh i hi := by
    have hi' : 65536 * ((n - 1) / 65536 + 1) ≤ i := hi
    show pubCells v0 v1 i = _
    unfold pubCells putC
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  linksLt _ _ hp := by cases hp
  linksGen := by
    have e : ∀ o, memA c + 696#64 + BitVec.ofNat 64 o = c.fr.base + BitVec.ofNat 64 (2192 + o) := fun o ↦ by
      rw [show (696#64 : BitVec 64) = BitVec.ofNat 64 696 from rfl, addr_add, addr_add]
      congr 2
      omega
    refine SegWalk.Kit.genTable_empty ?_ ?_ ?_ ?_ hal hg rfl rfl (fun _ ↦ rfl) (fun _ ↦ 0) (fun _ ↦ rfl)
      (Vector.replicate 28 0)
    · rw [show (696#64 : BitVec 64) = BitVec.ofNat 64 696 from rfl, addr_add]
      exact hs.w.lkC
    · rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, e]
      exact hs.w.lkM
    · rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, e]
      exact hs.w.lkG
    · rw [show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, e]
      exact hs.w.lkI
  ptCap := hcap
  linkVecs := ⟨fun _ ↦ ⟨0, 0⟩, by
      show [] = _
      simp [linkBlocks, pubHdrs, noLink, HashTable.ctrlEmpty],
    fun i _ hf ↦ absurd hf (noLink_nf i)⟩
  ptForm := hpt

/-- **The `Mem`'s blocks** are the page table's, the pages and the g-power table's (`memBlk`). -/
theorem pubHdrs_blocks : (pubHdrs pt pg h).blocks (pubMem u n v0 v1) = memBlk pt pg ((n - 1) / 65536 + 1) h u := by
  have h1 : HashTable.block 32 (addrOf anon14) 0 = [] := by simp [HashTable.block]
  have h2 : (⟨0, 4⟩ : VecHdr).block 4 = [] := by simp [VecHdr.block]
  show pt.block 8 ++ WalkMem.pageRegs pg _ ++ HashTable.block 32 (addrOf anon14) 0 ++ [] ++ (⟨0, 4⟩ : VecHdr).block 4 ++
    h.blocks _ = _
  rw [h1, h2]
  simp only [List.append_nil]
  rfl

#guard_axioms startMem_eq
#guard_axioms memFull

end

end ProverX64V3Clmul.Execute.ExecOnce
