module

public import ProverX64V3Clmul.Execute.SegRun.Top.CutsPart

/-!
# Part of `Held` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.SegRun.Top.Held`:
`sub`, `heldW_le`, `agree`, `heldW`, `linksW_in`, `table_sub`, `countsLen_in`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

open ProverAsm.Model.Execute (WalkState)

open ProverAsm.Model.Hints (GPow)

open ProverX64V3Clmul.Execute.SegWalk (AgreeAt)

open ProverAsm.Commit.X64 (InRange.exists)

@[expose] public section

/-- The frame's words `OwnHeld` reads (offset from `R`, bytes). -/
def heldW : List (Nat × Nat) :=
  [(7, 1), (48, 8), (112, 8), (328, 24), (360, 24), (384, 24), (776, 24), (1744, 648)]

end

public section

variable [Kraken.Labels] {c : Ctx} {yp : WalkState GPow} {own own' : List Region}
  {outs outs' : Region → Prop} {h : Hdrs} {buf : List Region} {d d' : DataMem}

/-- **`OwnHeld` where memory agrees** on the frame's words `heldW`, the `Run`'s counts' length and the
g-power table's blocks. -/
theorem OwnHeld.agree (H : OwnHeld c yp own outs h buf d)
    (hf : ∀ r ∈ heldW, AgreeAt d d' (c.R + BitVec.ofNat 64 r.1) r.2)
    (hr : AgreeAt d d' (c.ra + 40#64) 8)
    (ho : ∀ q, InRegions (h.hg.blocks yp.1.g) q → d'.get? q = d.get? q) :
    OwnHeld c yp own outs h buf d' where
  table := H.table.of_agree fun q hq ↦ by
    rcases hq with hq | hq
    · obtain ⟨i, hi, rfl⟩ := InRange.exists hq
      exact hf (1744, 648) (by decide) i hi
    · exact ho q hq
  pages := H.pages.imp fun _ hv ↦ SegWalk.VecHdrAt.agree hv (hf (776, 24) (by decide))
  cursors := H.cursors.imp fun _ hv ↦ SegWalk.VecHdrAt.agree hv (hf (328, 24) (by decide))
  steps := H.steps.imp fun _ hv ↦ SegWalk.VecHdrAt.agree hv (hf (360, 24) (by decide))
  args := H.args.imp fun _ hv ↦ SegWalk.VecHdrAt.agree hv (hf (384, 24) (by decide))
  bounds := H.bounds.of_agree (hf (112, 8) (by decide))
  flag := H.flag.imp fun _ ⟨h1, h2⟩ ↦ ⟨h1.of_agree (hf (7, 1) (by decide)), h2.imp_right
    fun ⟨h3, b, h4, h5⟩ ↦ ⟨h3, b, h4, h5.of_agree (hf (48, 8) (by decide))⟩⟩
  len := H.len.of_agree hr
  mem := H.mem
  nodup := H.nodup
  off := H.off

/-- **`OwnHeld` for other outputs' blocks `outs'`**, none of the named ones. -/
theorem OwnHeld.sub (H : OwnHeld c yp own outs h buf d)
    (hm : ∀ b, b ∈ own' ↔ b ∈ h.all yp.1.g buf ∨ outs' b) (hoff : ∀ b, outs' b → b ∉ h.all yp.1.g buf) :
    OwnHeld c yp own' outs' h buf d :=
  { H with mem := hm, off := hoff }

/-- The table's blocks are the function's. -/
theorem OwnHeld.table_sub (H : OwnHeld c yp own outs h buf d) : h.hg.blocks yp.1.g ⊆ own :=
  fun b hb ↦ (H.mem b).mpr (.inl (List.mem_append_right _ (List.mem_append_left _ hb)))

omit [Kraken.Labels] in
/-- The words of `heldW` are in the frame. -/
theorem heldW_le : ∀ r ∈ heldW, r.1 + r.2 ≤ 2448 := by decide

omit [Kraken.Labels] in
/-- The `Run`'s counts' length is in the `Run`. -/
theorem countsLen_in {a : BitVec 64} {i : Nat} (hi : i < 8) :
    InRange a SegRun.runBytes (a + 40#64 + BitVec.ofNat 64 i) := by
  show (a + 40#64 + BitVec.ofNat 64 i - a).toNat < 288
  bv_omega

omit [Kraken.Labels] in
/-- A byte of the links' table's two words is one of the `Mem`'s. -/
theorem linksW_in {a : BitVec 64} {i : Nat} (hi : i < 16) : InRange a WalkMem.memBytes (a + 696#64 + BitVec.ofNat 64 i) := by
  show (a + 696#64 + BitVec.ofNat 64 i - a).toNat < 768
  bv_omega

end

end ProverX64V3Clmul.Execute.SegRun.Top
