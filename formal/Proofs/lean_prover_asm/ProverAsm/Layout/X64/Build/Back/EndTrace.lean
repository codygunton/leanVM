module

public import ProverAsm.Contract.Layout.TraceFrame
public import ProverAsm.Bus.X64.LayoutTables.Pair.Frame
public import ProverAsm.Bus.X64.Kit
import ProverAsm.Heavy

/-!
# A `Trace` moved in memory

`trace_move`: where the 224 bytes at `y` are those of a `Trace` at `x`, `y` holds the same trace, with the same heap
blocks.
-/

namespace ProverAsm.Layout.X64.Build.Back

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout

set_option Elab.async false

public section

theorem off_off (x : BitVec 64) (i j : Nat) : off (off x i) j = off x (i + j) := add_ofNat_add x i j

section
variable {d : DataMem} {x y : BitVec 64}

/-- `wordOf` of a moved word. -/
theorem wordOf_move {d d' : DataMem} {x y : BitVec 64}
    (h : ∀ i < 8, d'.get? (y + BitVec.ofNat 64 i) = d.get? (x + BitVec.ofNat 64 i)) :
    ProverAsm.Runtime.wordOf d' y 8 = ProverAsm.Runtime.wordOf d x 8 := by
  unfold ProverAsm.Runtime.wordOf
  congr 1
  refine List.map_congr_left fun i hi ↦ ?_
  rw [h i (List.mem_range.1 hi)]

/-- A word of the moved bytes. -/
theorem usize_move (h : BytesAt d y (bytesOf d x 224)) {o v : Nat} (ho : o + 8 ≤ 224) (hv : UsizeAt d (off x o) v) :
    UsizeAt d (off y o) v :=
  ProverAsm.Bus.X64.UsizeAt.of_bytesOf h ho hv

theorem noWrap_off (hw : NoWrap y 224) {o n : Nat} (ho : o + n ≤ 224) (hn : 0 < n) : NoWrap (off y o) n := by
  unfold NoWrap at hw ⊢
  have : (off y o).toNat = y.toNat + o := toNat_add_ofNat _ _ (by omega)
  omega

theorem owned_move (h : BytesAt d y (bytesOf d x 224)) {o : Nat} (ho : o + 16 ≤ 224) {cap : Nat} {p : BitVec 64}
    (h0 : UsizeAt d (off x o) cap)
    (h1 : UsizeAt d (off (off x o) 8) p.toNat) (elem : Nat) : ownedBlock d (off y o) elem = ownedBlock d (off x o)
    elem := by
  rw [ownedBlock_of h0 h1, ownedBlock_of (usize_move h (by omega) h0) (by
    rw [off_off] at h1 ⊢
    exact usize_move h (by omega) h1)]

/-- **A table's rows moved.** -/
theorem rows_move {α : Type} {size : Nat} {rowAt : DataMem → BitVec 64 → α → Prop} {rows : Array α}
    (h : BytesAt d y (bytesOf d x 224))
    (hw : NoWrap y 224) {o : Nat} (ho : o + 32 ≤ 224) (hr : RowsAt size rowAt d (off x o) rows) :
    RowsAt size rowAt d (off y o) rows ∧ rowsBlocks d (off y o) size = rowsBlocks d (off x o) size := by
  obtain ⟨-, h2, cp, nc, ⟨cap, c0, c1, c2, c3⟩, h4⟩ := hr
  have mv : ∀ {j v}, j + 8 ≤ 32 → UsizeAt d (off (off x o) j) v → UsizeAt d (off (off y o) j) v := fun hj hv ↦ by
    rw [off_off] at hv ⊢
    exact usize_move h (by omega) hv
  have m1 := mv (by decide) c1
  have m2 := mv (by decide) c2
  refine ⟨⟨noWrap_off hw ho (by decide), mv (by decide) h2, cp, nc, ⟨cap, usize_move h (by omega) c0, m1, m2, c3⟩, h4⟩,
      ?_⟩
  unfold rowsBlocks
  dsimp only
  rw [owned_move h (by omega) c0 c1, wordOf_usizeAt c1, wordOf_usizeAt m1, wordOf_usizeAt c2, wordOf_usizeAt m2]

/-- **A `Trace` moved**: the same trace, the same heap blocks. -/
theorem trace_move {tr : ProverAsm.Model.Witness.Tables.Trace} {bc : Array Nat} {n : Nat}
    (h : BytesAt d y (bytesOf d x 224)) (hw : NoWrap y 224)
    (ht : TraceAt32 d x tr bc n) : TraceAt32 d y tr bc n ∧ traceBlocks d y = traceBlocks d x := by
  obtain ⟨t0, t1, t2, t3, t4, t5, ⟨p, ⟨cap, c0, c1, c2, c3⟩, hbc⟩, hn⟩ := ht
  rw [← off_zero x] at t0
  obtain ⟨r0, e0⟩ := rows_move h hw (by decide) t0
  obtain ⟨r1, e1⟩ := rows_move h hw (by decide) t1
  obtain ⟨r2, e2⟩ := rows_move h hw (by decide) t2
  obtain ⟨r3, e3⟩ := rows_move h hw (by decide) t3
  obtain ⟨r4, e4⟩ := rows_move h hw (by decide) t4
  obtain ⟨r5, e5⟩ := rows_move h hw (by decide) t5
  rw [off_zero] at r0
  rw [off_zero, off_zero] at e0
  have mv : ∀ {j v}, j + 8 ≤ 24 → UsizeAt d (off (off x 192) j) v → UsizeAt d (off (off y 192) j) v := fun hj hv ↦ by
    rw [off_off] at hv ⊢
    exact usize_move h (by omega) hv
  refine ⟨⟨r0, r1, r2, r3, r4, r5, ⟨p, ⟨cap, usize_move h (by decide) c0, mv (by decide) c1, mv (by decide) c2, c3⟩,
      hbc⟩, usize_move h
    (by decide) hn⟩, ?_⟩
  unfold traceBlocks
  rw [e0, e1, e2, e3, e4, e5, owned_move h (by decide) c0 c1]

end

end

#guard_axioms trace_move

end ProverAsm.Layout.X64.Build.Back
