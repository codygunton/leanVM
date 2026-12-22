module

public import ProverX64V3Clmul.Execute.WalkMem.Handler
public import ProverX64V3Clmul.Execute.WalkMem.Callees
public import ProverAsm.Runtime.Bytes

/-!
# `walk::<Mem>`'s handlers: the error copied to the result (x86-64)

A handler that fails calls `ExecError::new` (or `Mem::conflict`, `Mem::spread`) into a frame
buffer (`NewErrAt`), then copies its 104 bytes to the walk's result (`.LBB484_1029`,
`.LBB484_1031`) and jumps to the error exit (`.LBB484_1099`, 7658), where `HintPost`/`OpPost` ask
`ErrAt` at the result. `ErrAt.of_copy`: the copy of a `NewErrAt` whose fault's tag is not `5` is
an `ErrAt`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun (ErrAt)
open ProverX64V3Clmul.Execute.SegWalk (NewErrAt errBytes)

@[expose] public section

/-- **A word copied**: the `n` bytes at `o` of `a`, copied to `o` of `a'`, hold the word they held. -/
theorem wordAt_copy {d d' : DataMem} {a a' : BitVec 64} {o n v : Nat}
    (hc : ∀ i < n, d'.get? (a' + BitVec.ofNat 64 (o + i)) = d.get? (a + BitVec.ofNat 64 (o + i)))
    (hw : WordAt d (a + BitVec.ofNat 64 o) n v) : WordAt d' (a' + BitVec.ofNat 64 o) n v := by
  have he : ∀ i < n, d'.get? (a' + BitVec.ofNat 64 o + BitVec.ofNat 64 i) =
      d.get? (a + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hc i hi
  refine ⟨fun i hi ↦ by rw [he i hi]; exact hw.1 i hi, ?_⟩
  rw [← hw.2]
  unfold wordOf
  congr 1
  exact List.map_congr_left fun i hi ↦ by rw [he i (List.mem_range.mp hi)]

/-- **The error copied**: memory whose 104 bytes at `res` are those of a `NewErrAt` at `out`, its
fault's tag `t` not `5`, holds the `ErrAt` at `res`, owning the same block. -/
theorem ErrAt.of_copy {d d' : DataMem} {out res : BitVec 64} {f : Nat → Option UInt8}
    {pc t : Nat} {eb : List Region} (h : NewErrAt d out f pc eb)
    (ht : WordAt d (out + 24#64) 4 t) (h5 : t ≠ 5)
    (hc : ∀ i < errBytes, d'.get? (res + BitVec.ofNat 64 i) = d.get? (out + BitVec.ofNat 64 i)) :
    ErrAt d' res eb := by
  obtain ⟨cap, ptr, hcap, hlt, hptr, heb, -, -⟩ := h
  have cp : ∀ {o n v : Nat}, o + n ≤ errBytes → WordAt d (out + BitVec.ofNat 64 o) n v →
      WordAt d' (res + BitVec.ofNat 64 o) n v := fun hle hw ↦
    wordAt_copy (fun i hi ↦ hc _ (by omega)) hw
  have h0 : ∀ a : BitVec 64, a + BitVec.ofNat 64 0 = a := fun a ↦ BitVec.add_zero a
  have hcap' := cp (o := 0) (n := 8) (v := cap) (by decide) (by rw [h0]; exact hcap)
  rw [h0] at hcap'
  refine ⟨cap, ptr, t, hcap', hlt, cp (o := 8) (n := 8) (v := ptr) (by decide) hptr, ?_,
    cp (o := 24) (n := 4) (v := t) (by decide) ht, fun h ↦ absurd h h5⟩
  rcases heb with ⟨rfl, -⟩ | ⟨-, rfl⟩
  · exact .inl rfl
  · exact .inr List.mem_cons_self

end

end ProverX64V3Clmul.Execute.WalkMem
