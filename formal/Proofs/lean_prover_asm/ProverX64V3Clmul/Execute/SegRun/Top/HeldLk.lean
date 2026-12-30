module

public import ProverX64V3Clmul.Execute.SegRun.Top.Held

/-!
# `segments::run`'s cuts (x86-64): the function's own blocks by name

`OwnHeld` says which blocks are the function's own, from `Launch` to the tail, and where the frame has
their headers and pointers. `OwnHeld.agree`: it stays where memory agrees on the words `heldW`, on the
`Run`'s counts' length and on the function's blocks. `OwnHeld.sub`: for another list of own blocks and
other outputs' blocks.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

open ProverAsm.Model.Execute (WalkState)

open ProverAsm.Model.Hints (GPow)

open ProverX64V3Clmul.Hints (GPowHdr GPowAt gpowBytes)

open ProverX64V3Clmul.Execute.SegWalk (AgreeAt)

open ProverAsm.Commit.X64 (InRange.exists)

public section

variable [Kraken.Labels] {c : Ctx} {yp : WalkState GPow} {own own' : List Region}
  {outs outs' : Region → Prop} {h : Hdrs} {buf : List Region} {d d' : DataMem}

/-- The outputs' block is none of the table's. -/
theorem OwnHeld.table_ne (H : OwnHeld c yp own outs h buf d) :
    ∀ b ∈ h.hg.blocks yp.1.g, b ≠ (h.ob, outBytes * h.cap) := fun b hb e ↦ by
  refine (List.nodup_append.mp H.nodup).2.2 _ ?_ b (List.mem_append_left _ hb) e.symm
  simp [Hdrs.vecs]

end

end ProverX64V3Clmul.Execute.SegRun.Top
