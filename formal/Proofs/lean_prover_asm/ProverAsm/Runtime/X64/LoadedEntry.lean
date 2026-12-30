module

public import ProverAsm.Runtime.X64.LoadedFile
public import ProverAsm.Contract.Prove.ImageListsAll
public import ProverX64V3Clmul.Execute.ExecOnce.ImageFrom
import ProverAsm.Heavy

/-!
# The two lists of `prove_published` and `ExecOnlyAt` in memory, from the file

`FileAt` for `proveImageAll` and for `execOnly`, and that their read-only objects are data memory, from two checks on
the linked file and the loader's rule (`LoadedFile.lean`).
-/

namespace ProverAsm.Runtime.X64

open NativeRustc.Binary.Elf64 NativeRustcX64 ProverX64V3Clmul.Execute.ExecOnce
open ProverAsm.Contract.Prove.EntryImage

public section

/-- **The file part of both images at a state with the memory `d`.** `hL` is the loader's rule, `hadr` the labels'
addresses; `hP` and `hE` are checks on the file. -/
theorem entry_images [Kraken.Labels] {f : File} {d : DataMem} {adr : Label → Option Nat} (hL : FileLoaded f d)
    (hadr : ∀ l a, adr l = some a → (addrOf l).toNat = a) (hP : imageOk f adr proveImageAll = true)
    (hE : imageOk f adr execOnly = true) :
    FileAt proveImageAll d ∧ (∀ r ∈ proveImageAll.readOnly, Mapped d r.1 r.2) ∧
      FileAt execOnly d ∧ ∀ r ∈ execOnly.readOnly, Mapped d r.1 r.2 :=
  ⟨fileAt_of_check hL hadr hP, mapped_of_check hL hadr hP, fileAt_of_check hL hadr hE, mapped_of_check hL hadr hE⟩

end

#guard_axioms entry_images

end ProverAsm.Runtime.X64
