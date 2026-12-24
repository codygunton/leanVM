module

public import ProverX64V3Clmul.Execute.ExecOnce.Callees
public import ProverX64V3Clmul.Execute.ExecOnce.MemDrop.Blocks
public import ProverX64V3Clmul.Shim.Drop.Run

/-!
# `drop_glue::<Mem>` (x86-64): its frame, the blocks in the order it frees them, `Run`'s form

The drop runs in `Shim.Drop.Run`'s form: its frame `mF` (seven pushes, 56 bytes, the last, RAX's,
the local where it keeps the links' `bucket_mask`), its object the `Mem`'s 768 bytes, and the blocks
it gives back in the order it frees them (`memFree`): the pages, the page table's buffer, the links'
`Vec<u32>`s (in bucket order), the links' table, the unwritten reads' buffer, the g-power table's
five. These are the `Mem`'s blocks (`MemHdrs.blocks`) in another order (`memFree_perm`), so a
`Run`'s post with `memFree` is `GluePost` with them (`gluePost_of_post`), and `MemDropPre` gives
`Run`'s precondition (`pre_of_memDropPre`).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.MemDrop

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.KeccakGkr (eraseAll InBlocks)
open ProverX64V3Clmul.Shim.Drop (Fr Pre Post Blk)
open ProverX64V3Clmul.Execute.WalkMem (MemHdrs MemFullAt memBytes)
open ProverAsm.Model.Execute (Mem)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- **The drop's frame**: seven pushes (56 bytes), RAX's at the bottom the local (8 bytes), the
callee-saved registers above it. -/
def mF : Fr := ⟨56, 8, savedAt⟩

/-- **The blocks the drop gives back, in the order it frees them.** -/
def memFree (hm : MemHdrs) (y : Mem GPow) : List Region :=
  WalkMem.pageRegs hm.pg y.pages ++ hm.pt.block 8 ++ hm.lv ++
    ProverAsm.Runtime.HashTable.block 32 hm.ctrl hm.t.mask ++ hm.rd.block 4 ++ hm.gh.blocks y.g

end

public section

theorem mF_ok : mF.Ok := ⟨by decide, by decide⟩

/-- The drop's order is the `Mem`'s blocks' in another order. -/
theorem memFree_perm (hm : MemHdrs) (y : Mem GPow) : (memFree hm y).Perm (hm.blocks y) := by
  unfold memFree MemHdrs.blocks
  exact List.perm_iff_count.mpr fun x ↦ by simp only [List.count_append]; omega

/-- Freeing blocks in another order leaves the same live blocks. -/
theorem eraseAll_perm {l₁ l₂ : List Region} (h : l₁.Perm l₂) (L : List Region) :
    eraseAll l₁ L = eraseAll l₂ L := by
  induction h generalizing L with
  | nil => rfl
  | cons x _ ih => exact ih (L.erase x)
  | swap x y l =>
    show eraseAll l ((L.erase y).erase x) = eraseAll l ((L.erase x).erase y)
    rw [List.erase_comm]
  | trans _ _ ih₁ ih₂ => exact (ih₁ L).trans (ih₂ L)

theorem inBlocks_perm {l₁ l₂ : List Region} (h : l₁.Perm l₂) (a : BitVec 64) :
    InBlocks l₁ a ↔ InBlocks l₂ a :=
  ⟨fun ⟨b, hb, hi⟩ ↦ ⟨b, h.subset hb, hi⟩, fun ⟨b, hb, hi⟩ ↦ ⟨b, h.symm.subset hb, hi⟩⟩

variable [Kraken.Labels]

/-- **`Run`'s precondition from `MemDropPre`**, with the callees' stack `S - 64`. -/
theorem pre_of_memDropPre {rt : Runtime} {S : Nat} {σ : RtState} {hm : MemHdrs} {y : Mem GPow}
    {bl : List Region} {m : MachineData} (hS : 64 ≤ S) (h : MemDropPre rt S σ hm y bl m) :
    Pre mF rt (S - 64) σ [(reg m .rdi, memBytes)] (memFree hm y) m ∧
      ∀ b ∈ memFree hm y, 0 < b.2 := by
  obtain ⟨-, rfl, hrt, hdf, hco, hga, -, hnd, hlive, hbk, -⟩ := h
  have hS64 : S - 64 + mF.P + 8 = S := by show S - 64 + 56 + 8 = S; omega
  have hp := memFree_perm hm y
  refine ⟨⟨mF_ok, by rw [hS64]; exact hrt, hdf, fun o ho ↦ ?_, List.pairwise_singleton _ _,
    fun b hb ↦ (hlive b (hp.subset hb)).1, hp.nodup_iff.mpr hnd, fun b hb i hi ↦ ?_⟩,
    fun b hb ↦ (hlive b (hp.subset hb)).2⟩
  · rw [List.mem_singleton] at ho
    subst ho
    obtain ⟨hmp, hnw, hs⟩ := hco _ List.mem_cons_self
    exact ⟨hmp, hnw, fun i hi ↦ ⟨(hs i hi).1, by rw [hS64]; exact (hs i hi).2⟩,
      hga _ List.mem_cons_self⟩
  · obtain ⟨ho, hs⟩ := hbk b (hp.subset hb) i hi
    exact ⟨by rw [hS64]; exact hs, ho⟩

/-- **`GluePost` from `Run`'s post**, with the callees' stack `S - 64`. -/
theorem gluePost_of_post {rt : Runtime} {S : Nat} {σ : RtState} {hm : MemHdrs} {y : Mem GPow}
    {m m' : MachineData} (hS : 64 ≤ S) (h : Post mF rt (S - 64) σ (memFree hm y) m m') :
    WalkMem.Glue.GluePost rt S σ (hm.blocks y) m m' := by
  obtain ⟨σ', hpost, hl, hdf⟩ := h
  have hS64 : S - 64 + mF.P + 8 = S := by show S - 64 + 56 + 8 = S; omega
  have hp := memFree_perm hm y
  rw [hS64] at hpost
  refine ⟨σ', ?_, by rw [hl, eraseAll_perm hp], hdf⟩
  have e : InBlocks (memFree hm y) = InBlocks (hm.blocks y) := funext fun a ↦ propext (inBlocks_perm hp a)
  rw [← e]
  exact hpost

end

end ProverX64V3Clmul.Execute.ExecOnce.MemDrop
