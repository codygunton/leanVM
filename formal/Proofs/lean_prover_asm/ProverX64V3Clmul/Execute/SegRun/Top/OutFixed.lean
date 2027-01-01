module

public import ProverX64V3Clmul.Execute.WalkMem.FixFields
public import ProverX64V3Clmul.Execute.SegRun.Worker.OutRows
import ProverAsm.Heavy

/-!
# An output's rows after its fixups (x86-64)

`outRows_fixed`: the segment's rows in memory, each count that the merge marked increased by its cell's delta, are the rows made serial.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverX64V3Clmul.Execute.WalkMem (RowsHdr RowsAt RowSetHolds FixPlace InsMatch rowSetBlocks rowBytes
  tableHdr tableOf cntFields fixPlace_of rowsFixed rmws_same)
open ProverX64V3Clmul.Execute.SegRun (passRows)
open ProverAsm.Model.Execute (Plan PassRow)
open ProverAsm.Model.Segments (Segment Over RawTable layRow layRows_spec fixRow opCounts)

public section

/-- **What an output's fixups add, by the places of its segment's rows**: each fixup's count's address and the delta `D` of its cell. `hD`: `D` is the overlay's delta, and
zero on the segment's own cells. -/
theorem fixups_places {rs : List PassRow} {d : DataMem} {o : BitVec 64} {s : Segment} {fp ctrl : BitVec 64} {t : RawTable Over} {cp : Nat → BitVec 64}
    {nch : Nat → Nat} {addr : Nat → BitVec 64} {l : List (BitVec 64 × Nat)}
    (hS : SegFixupsAt d o s fp ctrl t cp nch addr l) {own : Nat → Bool}
    (hfx : s.fixups.toList =
      ((rs.map fun r ↦ (tableOf r.emit.ins, r.emit.cells)).foldl (layRow own) ([], fun _ ↦ 0)).1)
    {rh : List RowsHdr} (hR : ∀ j < 6, ∃ N, RowsAt d (o + 48#64 + BitVec.ofNat 64 (32 * j)) (tableHdr rh j) N) {D : Nat → Nat}
    (hD : ∀ c, D c = if own c then 0 else ((s.overlay c).map (·.delta)).getD 0) :
    l = ((rs.map fun r ↦ (tableOf r.emit.ins, r.emit.cells)).foldl (layRow own) ([], fun _ ↦ 0)).1.map fun f ↦
      (FixPlace.addr rh ⟨f.table, f.row, countOff f.table f.field⟩, D f.cell % 2 ^ 32) := by
  have hown : ∀ f ∈ s.fixups.toList, own f.cell = false := fun f hf ↦ by
    rw [hfx] at hf
    obtain ⟨_, -, -, h⟩ := ((layRows_spec own _).2.1 f).1 hf
    exact h
  choose! N hN using hR
  rw [← hfx, hS.list]
  refine List.ext_getElem (by simp) fun k h1 h2 ↦ ?_
  have hk : k < s.fixups.size := by simpa using h1
  rw [List.getElem_ofFn, List.getElem_map, Array.getElem_toList, (fixPlace_of hS hN hk).1, hD,
    hown _ (Array.getElem_mem_toList hk)]
  rfl

/-- **An output's rows after its fixups are its segment's rows made serial**: `s` the merged segment (its
overlay's deltas), `D` the deltas by cell, zero on the segment's own cells. -/
theorem outRows_fixed {plan : Plan} {prog : LeanVM.Semantics.LeanIsaProgram} (hM : InsMatch plan prog)
    {rs : List PassRow}
    (hcells : ∀ r ∈ rs, ∃ (i : Nat) (hi : i < plan.prog.size), r.emit.ins = ProverAsm.Model.Trace.insAt prog i ∧
      r.emit.cells.length ≤ opCounts plan.prog[i])
    {d : DataMem} {o : BitVec 64} {s : Segment} {fp ctrl : BitVec 64} {t : RawTable Over} {cp : Nat → BitVec 64}
    {nch : Nat → Nat} {addr : Nat → BitVec 64} {l : List (BitVec 64 × Nat)}
    (hS : SegFixupsAt d o s fp ctrl t cp nch addr l) {own : Nat → Bool}
    (hfx : s.fixups.toList =
      ((rs.map fun r ↦ (tableOf r.emit.ins, r.emit.cells)).foldl (layRow own) ([], fun _ ↦ 0)).1)
    {rh : List RowsHdr} (H : RowSetHolds d (o + 48#64) rh fun j ↦ passRows j rs)
    (hd : Disjoint (rowSetBlocks rh)) {D : Nat → Nat}
    (hD : ∀ c, D c = if own c then 0 else ((s.overlay c).map (·.delta)).getD 0)
    (hb : ∀ r ∈ rs, ∀ v ∈ (fixRow D (fun _ ↦ 0) r).reads, v < 2 ^ 32) {j : Nat} (hj : j < 6) {i : Nat}
    {fs' : List (Nat × Nat × Nat)}
    (hi : (((rs.map (fixRow D fun _ ↦ 0)).filter fun r ↦ tableOf r.emit.ins = j).map cntFields)[i]? = some fs')
    {f : Nat × Nat × Nat} (hf : f ∈ fs') :
    WordAt (l.foldl (fun d x ↦ rmw32 x.1 x.2 d) d)
      (WalkMem.rowAddr (tableHdr rh j) (rowBytes.getD j 0) i + BitVec.ofNat 64 f.1) f.2.1 f.2.2 := by
  rw [fixups_places hS hfx (fun j hj ↦ ⟨_, (H.2 j hj).1⟩) hD]
  exact rowsFixed hM hcells H hd (fun c hc ↦ by rw [hD, hc]; rfl) hb hj hi hf

end

#guard_axioms outRows_fixed

end ProverX64V3Clmul.Execute.SegRun.Top
