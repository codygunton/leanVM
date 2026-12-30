module

public import ProverAsm.Runtime.X64.LoadedBytes
public import ProverX64V3Clmul.Execute.ExecOnce.ImageFrom
public import Bridge.ProverAsm.StatementX64.Rodata
import ProverAsm.Heavy

/-!
# The executor's own objects in memory, from the file and the loader's rule

`execOnly` (`Execute/ExecOnce/ImageFrom.lean`) lists 12 parts, 13 objects of which only the size is asked, and 8 relocated
words. 11 of these are in 11 read-only tables that the inventory lists (`execTables`). `execOnly_rest` names the others:
two parts and 11 objects in vtables, which the loader relocates, and `walk`'s table of the hints' names, whose words are
relative (`hintNamesRelLabel`).

`execOnly_file`, `execOnly_held`: the bodies of `ExecOnlyAt.file` and `ExecOnlyAt.held`, from the file's tables, the
loader's rule and these named objects.
-/

namespace ProverAsm.Runtime.X64

open NativeRustc.Binary.Elf64 NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Statement.X64 ProverX64V3Clmul.Execute ProverX64V3Clmul.Execute.ExecOnce

@[expose] public section

/-- The listed tables that hold objects of `execOnly`, by their places in the inventory. -/
def execTables : List (Label × List UInt8) :=
  [203, 204, 237, 238, 239, 249, 109, 240, 258, 250, 261].filterMap (proverConstants[·]?)

end

public section

/-- They are of the inventory's read-only tables. -/
theorem execTables_sub : execTables ⊆ proverRodata := fun t h ↦ by
  obtain ⟨i, -, h⟩ := List.mem_filterMap.mp h
  rw [proverRodata, List.mem_eraseDups, List.mem_flatten]
  exact ⟨proverConstants, List.mem_of_getElem? (i := 36) rfl, List.mem_of_getElem? h⟩

/-- **What the file's tables do not hold of `execOnly`**, beside its 8 relocated words. -/
theorem execOnly_rest : (execOnly.rest execTables).parts.map (fun p ↦ (p.1, p.2.1, p.2.2.length)) =
      [(SegRun.segWorkerVt, 0, 24), (strWriteVtLabel, 8, 16)] ∧
    (execOnly.rest execTables).reads = [(WalkMem.hintNamesRelLabel, 64), (SegRun.segWorkerVt, 48),
      (strWriteVtLabel, 32), (fixVt, 48), (cntVt, 48), (Disp.eoVt, 48)] ++ appendVts.map fun v ↦ (v.1, vtableCall + 8) := by
  decide +kernel

variable [Kraken.Labels] {f : File} {m : MachineData}

/-- **The body of `ExecOnlyAt.file`.** -/
theorem execOnly_file (hT : TablesIn f proverRodata) (hL : ReadOnlyLoaded f m.dmem)
    (hr : FileAt (execOnly.rest execTables) m.dmem) : FileAt execOnly m.dmem :=
  fileAt_of_rest (hT.mono execTables_sub) hL (fun _ h ↦ absurd h List.not_mem_nil) hr

/-- **The body of `ExecOnlyAt.held`.** `ho` is the process's: no byte is the runtime's, the heap's or the call's. -/
theorem execOnly_held (hT : TablesIn f proverRodata) (hL : ReadOnlyLoaded f m.dmem) {σ : RtState} {n unit cap : Nat}
    {R : BitVec 64 → Prop} {buf : BitVec 64}
    (hr : ∀ r ∈ (execOnly.rest execTables).readOnly, Mapped m.dmem r.1 r.2)
    (ho : ∀ r ∈ execOnly.readOnly, ∀ q, InRange r.1 r.2 q → OffRun σ n unit R buf cap m q) :
    ∀ r ∈ execOnly.readOnly, Mapped m.dmem r.1 r.2 ∧
      ∀ q, InRange r.1 r.2 q → OffRun σ n unit R buf cap m q :=
  held_of_rest (hT.mono execTables_sub) hL hr ho

end

#guard_axioms execTables_sub
#guard_axioms execOnly_rest
#guard_axioms execOnly_file
#guard_axioms execOnly_held

end ProverAsm.Runtime.X64
