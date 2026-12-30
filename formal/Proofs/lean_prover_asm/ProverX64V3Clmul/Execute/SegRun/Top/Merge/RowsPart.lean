module

public import ProverX64V3Clmul.Execute.SegRun.Launch.Done
public import ProverX64V3Clmul.Execute.SegWalk.Kit.Heap

/-!
# An output's rows while the merge changes the output (x86-64)

`segments::merge` writes output `j`'s overlay and frees its links, but none of its rows. `OutRowsRan.part`: the
output's rows stay where memory agrees on the `RowSet`'s 192 bytes and on the rows' blocks alone (`rowBlocks`, as
`HeapParts.rows` names them), for any list of the output's blocks that still has them in order. The `RowSet`'s bytes
fix its headers (`rowSetAt_unique`), so the blocks `OutRowsRan` speaks of are these.
-/

namespace ProverX64V3Clmul.Execute.SegRun

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

open ProverAsm.Model.Execute (Plan WalkState GPowTable)

open ProverAsm.Model.Segments (Prediction Arg SharedGPowTable SegOut Stop)

open ProverX64V3Clmul.Execute.SegWalk (RowTable RowTableAt rowBlocks AgreeAt)

open ProverX64V3Clmul.Execute.SegWalk.Kit (rowHdrs rowSetAt_rowHdrs)

open ProverX64V3Clmul.Execute.WalkMem (RowsHdr RowSetAt rowSetBlocks rowsAt_unique tableHdr_eq
  RowSetHolds.move passRows_le)

public section

/-- **The bytes fix a `RowSet`'s headers.** -/
theorem rowSetAt_unique {d : DataMem} {a : BitVec 64} {rh rh' : List RowsHdr} (H : RowSetAt d a rh)
    (H' : RowSetAt d a rh') : rh = rh' :=
  List.ext_getElem (H.1.trans H'.1.symm) fun j h1 h2 ↦
    let ⟨_, hn⟩ := H.2 j h1
    let ⟨_, hn'⟩ := H'.2 j h2
    (rowsAt_unique hn hn').1

/-- The blocks of six tables' headers are the tables' blocks, in the same order. -/
theorem rowSetBlocks_rowHdrs (rs : Nat → RowTable) : rowSetBlocks (rowHdrs rs) = rowBlocks rs := by
  simp [rowSetBlocks, rowHdrs, rowBlocks, RowsHdr.blocks, RowTable.blocks, WalkMem.rowBytes, SegWalk.rowBytes,
    List.range_succ, List.flatMap_map]

variable {T : Type} [GPowTable T] [SharedGPowTable T]

/-- **A walk's rows stay** where memory agrees on the `RowSet`'s bytes and on the rows' blocks `rowBlocks rs`, which
are among `bl'` in order. -/
theorem RowsRan.part {plan : Plan} {stop : Stop} {x : WalkState T × SegOut} {o : BitVec 64} {bl bl' : List Region}
    {d d' : DataMem} {rs : Nat → RowTable} (h : RowsRan plan stop x (o + 48#64) bl d)
    (hrs : ∀ t < 6, RowTableAt d (o + BitVec.ofNat 64 (48 + 32 * t)) (rs t))
    (hhd : AgreeAt d d' (o + 48#64) 192) (hb : ∀ q, InRegions (rowBlocks rs) q → d'.get? q = d.get? q)
    (hsub : (rowBlocks rs).Sublist bl') : RowsRan plan stop x (o + 48#64) bl' d' := by
  intro prog hp
  obtain ⟨rows, rh, h1, h2, -, hal⟩ := h prog hp
  have hset : RowSetAt d (o + 48#64) rh := ⟨h2.1, fun j hj ↦ by
    have hj6 : j < 6 := h2.1 ▸ hj
    have := (h2.2 j hj6).1
    rw [tableHdr_eq h2.1 hj6] at this
    exact ⟨_, this⟩⟩
  have e : rowSetBlocks rh = rowBlocks rs := by
    rw [rowSetAt_unique hset (rowSetAt_rowHdrs hrs), rowSetBlocks_rowHdrs]
  exact ⟨rows, rh, h1, RowSetHolds.move (F := fun j ↦ passRows j rows) h2 (fun _ _ _ hi ↦ passRows_le hi) hhd
    fun p hin ↦ hb p (by rwa [← e]), by rwa [e], hal⟩

/-- **Output `c`'s rows stay** while the merge changes the output elsewhere (`RowsRan.part`). -/
theorem OutRowsRan.part {plan : Plan} {s : WalkState T} {p : Prediction Arg} {bs : List Nat} {c : Nat}
    {o : BitVec 64} {bl bl' : List Region} {d d' : DataMem} {rs : Nat → RowTable}
    (h : OutRowsRan plan s p bs c o bl d)
    (hrs : ∀ t < 6, RowTableAt d (o + BitVec.ofNat 64 (48 + 32 * t)) (rs t))
    (hhd : AgreeAt d d' (o + 48#64) 192) (hb : ∀ q, InRegions (rowBlocks rs) q → d'.get? q = d.get? q)
    (hsub : (rowBlocks rs).Sublist bl') : OutRowsRan plan s p bs c o bl' d' :=
  RowsRan.part h hrs hhd hb hsub

end

#guard_axioms OutRowsRan.part

end ProverX64V3Clmul.Execute.SegRun
