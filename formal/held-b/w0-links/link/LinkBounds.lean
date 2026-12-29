import ProverAsm.Wave0.Aligned
import ProverAsm.Wave0.ExtraInventory
import ProverX64V3Clmul.Execute.ExecOnce.Contract

/-!
# `ImageBounds` from the accepted file (x86-64), held

For every file that `verifyX64Elf` accepts with the pinned spec, and every external runtime with `structuralOkExt`: the constant pools
of `segments::run` are at multiples of 16, `TOPOLOGY` does not wrap around, and the checker's inventory has each body of `extraCode`.
`imageBounds_of_P02` takes the frozen P.02. The addresses are the file's; `roAlign_bias` keeps the alignment at a page-aligned load.
-/

namespace Wave0.LoadBind

open NativeRustcX64 NativeRustcX64.BinaryBridge NativeRustc.ElfWitness ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Statement.X64 Wave0.Host
open ProverX64V3Clmul.Execute (extraCode)
open ProverX64V3Clmul.Execute.ExecOnce (runRoData)

/-- A copy of `ImageBounds` of `drafts/narrow/proposed/Execution.lean`, which does not compile on this base: the same three fields. -/
structure ImageBounds [Kraken.Labels] (fns : List (Kraken.Label × List Directive)) : Prop where
  roAlign : ∀ q ∈ runRoData, (addrOf q.1).toNat % 16 = 0
  topoWrap : NoWrap (addrOf topologyLabel) 20
  extra : extraCode ⊆ fns.map Prod.snd

variable {elfBytes : ByteArray} {lay : X64ElfLayout} {X : List (FlatSec Instr ConstExpr)}

/-- The pools are tables of the pinned spec, and its alignment for them is 16. -/
theorem runRoData_pinned : ∀ q ∈ runRoData, q ∈ proverRodata ∧ tableAlign q.1 = 16 := by
  intro q hq
  have h := (show ∀ q ∈ runRoData, q ∈ proverConstants4 ∧ tableAlign q.1 = 16 by decide +kernel) q hq
  refine ⟨?_, h.2⟩
  rw [proverRodata, List.mem_eraseDups, List.mem_flatten]
  exact ⟨proverConstants, List.mem_of_getElem? (i := 36) rfl, List.mem_flatten.mpr
    ⟨proverConstants4, List.mem_of_getElem? (i := 4) rfl, h.1⟩⟩

theorem runRoData_aligned (hok : verifyX64Elf proverX64ElfSpec elfBytes lay = .ok ())
    (hX : lay.structuralOkExt proverX64ElfSpec X = true) :
    letI : _root_.Host := mkX64HostExt proverX64ElfSpec lay X hX
    ∀ q ∈ runRoData, (addrOf q.1).toNat % 16 = 0 := by
  let _ : _root_.Host := mkX64HostExt proverX64ElfSpec lay X hX
  intro q hq
  obtain ⟨hm, ha⟩ := runRoData_pinned q hq
  have h := (table_placed hok hX q hm).1
  rwa [ha] at h

theorem topology_static : ∃ t ∈ proverData, t.1 = topologyLabel ∧ (t.2.map RelroItem.size).sum = 24 :=
  ⟨_, List.mem_flatten.mpr ⟨proverData0, List.mem_of_getElem? (i := 0) rfl, List.mem_of_getElem? (i := 1) rfl⟩, rfl,
    by decide +kernel⟩

/-- `TOPOLOGY`'s 24 bytes do not wrap around: from the layout's structure alone. -/
theorem topology_noWrap (hX : lay.structuralOkExt proverX64ElfSpec X = true) :
    letI : _root_.Host := mkX64HostExt proverX64ElfSpec lay X hX
    NoWrap (addrOf topologyLabel) 24 := by
  let _ : _root_.Host := mkX64HostExt proverX64ElfSpec lay X hX
  obtain ⟨t, ht, e, hs⟩ := topology_static
  obtain ⟨v, hsec⟩ := relSec_of_mem (layout_lengths hX).2 (by rw [spec_dataSecs]; exact ht)
  obtain ⟨-, hw⟩ := region_of_sec hX (dataSecs_sub hsec)
  rw [e, hs] at hw
  exact hw

/-- **`ImageBounds` for every accepted file**, with the checker's inventory as the list of functions. -/
theorem imageBounds_of_verify (hok : verifyX64Elf proverX64ElfSpec elfBytes lay = .ok ())
    (hX : lay.structuralOkExt proverX64ElfSpec X = true) :
    letI : _root_.Host := mkX64HostExt proverX64ElfSpec lay X hX
    ImageBounds proverFunctions := by
  let _ : _root_.Host := mkX64HostExt proverX64ElfSpec lay X hX
  refine ⟨runRoData_aligned hok hX, ?_, extraCode_sub⟩
  have h := topology_noWrap hX
  unfold NoWrap at h ⊢
  omega

/-- The same from the frozen P.02. -/
theorem imageBounds_of_P02 {calls : Entry → CallSite} {hX : lay.structuralOkExt pinnedSpec X = true}
    (h : P02 elfBytes lay calls X hX) :
    letI : _root_.Host := mkX64HostExt pinnedSpec lay X hX
    ImageBounds proverFunctions := imageBounds_of_verify h.2.2.1 hX

/-- A page-aligned load keeps the alignment. -/
theorem roAlign_bias [Kraken.Labels] {fns : List (Kraken.Label × List Directive)} (h : ImageBounds fns) {base : Nat}
    (hb : base % 4096 = 0) : ∀ q ∈ runRoData, (base + (addrOf q.1).toNat) % 16 = 0 := fun q hq => by
  have := h.roAlign q hq
  omega

#print axioms imageBounds_of_verify
#print axioms imageBounds_of_P02
#print axioms roAlign_bias

end Wave0.LoadBind
