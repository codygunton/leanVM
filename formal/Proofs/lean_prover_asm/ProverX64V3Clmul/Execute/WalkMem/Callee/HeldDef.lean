module

public import ProverX64V3Clmul.Execute.WalkMem.BridgeDef
public import ProverX64V3Clmul.Execute.SegWalk.HeldAgreePart

/-!
# Part of `Held` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.WalkMem.Callee.Held`:
`links_words`, `of_rt`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open LeanVM LeanVM.Parameters
open ProverX64V3Clmul.Hints
open ProverAsm.Model.Execute (Mem)
open ProverAsm.Model.Hints (GPow)

public section

variable [Kraken.Labels] {σ σ' : RtState} {d d' : DataMem} {ma : BitVec 64} {hm : MemHdrs}
  {x : Mem GPow} {tb : Option GPowHdr}

omit [Kraken.Labels] in
/-- The links' header words, at the `Mem`'s `696` and `704`. -/
theorem links_words (H : MemFullAt d ma hm x) :
    WordAt d (ma + 696#64) 8 hm.ctrl.toNat ∧ WordAt d (ma + 704#64) 8 hm.t.mask := by
  have hl := H.mem.links.hdr
  refine ⟨hl.ptr, ?_⟩
  have e : ma + 696#64 + 8#64 = ma + 704#64 := by rw [BitVec.add_assoc]; rfl
  have := hl.mask
  rwa [e] at this

/-- **`TABLE` with the runtime in a later state**: its bytes not the runtime's, its blocks, once
built, live. -/
theorem DlogTableAt.of_rt (h : DlogTableAt σ d tb) (hno : NotOwned σ' [(addrOf tableLabel, tableBytes)])
    (hlive : ∀ g, tb = some g → ∀ b ∈ g.blocks ProverAsm.Model.Hints.babyTable, b ∈ σ'.live) : DlogTableAt σ' d tb := by
  obtain ⟨hmap, hnw, -, hgot, hw⟩ := h
  refine ⟨hmap, hnw, hno, hgot, ?_⟩
  cases tb with
  | none => exact hw
  | some g =>
    obtain ⟨hw0, hg, hgi, hbl, hdj⟩ := hw
    exact ⟨hw0, hg, hgi, fun b hb ↦ ⟨hlive g rfl b hb, (hbl b hb).2⟩, hdj⟩

end

end ProverX64V3Clmul.Execute.WalkMem
