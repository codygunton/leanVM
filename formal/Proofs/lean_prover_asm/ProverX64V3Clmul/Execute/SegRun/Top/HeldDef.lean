module

public import ProverX64V3Clmul.Execute.SegRun.Top.CutsDef

/-!
# Part of `Held` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.SegRun.Top.Held`:
`kept`, `linksKept_of`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

open ProverAsm.Model.Execute (WalkState)

open ProverAsm.Model.Hints (GPow)

open ProverX64V3Clmul.Execute.SegWalk (AgreeAt)

public section

variable [Kraken.Labels] {c : Ctx} {yp : WalkState GPow} {own own' : List Region}
  {outs outs' : Region → Prop} {h : Hdrs} {buf : List Region} {d d' : DataMem}

omit [Kraken.Labels] in
/-- **The links' table's two words the same**: an empty table was empty, at the same group. -/
theorem linksKept_of {d d' : DataMem} {a : BitVec 64} (h : SegWalk.AgreeAt d d' (a + 696#64) 16) : WalkMem.LinksKept a d d' := fun _ h1 h2 ↦
  ⟨WordAt.of_agree h1 fun i hi ↦ (h i (by omega)).symm, WordAt.of_agree h2 fun i hi ↦ by
    rw [show a + 704#64 + BitVec.ofNat 64 i = a + 696#64 + BitVec.ofNat 64 (8 + i) by
      rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_assoc a 696#64, show (696#64 : BitVec 64) + BitVec.ofNat 64 8 = 704#64 by decide]]
    exact (h (8 + i) (by omega)).symm⟩

/-- **The links' static group, after a run that kept the table where it is empty.** -/
theorem _root_.ProverX64V3Clmul.Execute.ExecOnce.LinksStatic.kept {d d' : DataMem} {a : BitVec 64} (h : ExecOnce.LinksStatic d a)
    (hl : WalkMem.LinksKept a d d') : ExecOnce.LinksStatic d' a := fun ctrl h1 h2 ↦
  have ⟨k1, k2⟩ := hl ctrl h1 h2
  h ctrl k1 k2

end

end ProverX64V3Clmul.Execute.SegRun.Top
