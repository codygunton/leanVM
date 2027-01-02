module

public import ProverEnd.CallOnFile
public import ProverX64V3Clmul.Shim.StartK.PathMaskEntry
import ProverX64V3Clmul.Shim.StartK.RandomStateLoaded

/-!
# The path's constant from a checked file

`hashmap_random_keys` tests its path `/dev/urandom` with the 16 bytes at `.LCPI1124_0`. `proverFileOk` checks that the object is in the file, not its value. `pathMaskFileOk` checks the value.

- **`pathMask_of_file`**: with this check and the loader's rule the constant is in memory at Prove's entry (`PathMaskAt`).

**Open**: as `proverFileOk`, the check is not shown to pass for a linked file here.
-/

namespace ProverEnd

open NativeRustcX64 NativeRustcX64.BinaryBridge
open ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverAsm.Runtime.X64
open NativeRustc.ElfWitness (FlatSec)
open ProverX64V3Clmul.Shim.StartK (pathMaskImage pathMask_of_check)

-- a witness in the imports has a concrete `Host`; this theorem is for every layout
set_option linter.concreteInstances false

@[expose] public section

/-- **The file has the 16 bytes of the path's constant** at the layout's address of `.LCPI1124_0`. -/
def pathMaskFileOk (spec : X64ElfSpec) (lay : X64ElfLayout) (X : List (FlatSec Instr ConstExpr)) (bs : ByteArray) : Bool :=
  match NativeRustc.Binary.Elf64.parse bs with
  | .ok f => imageOk f (layoutAddr spec lay X) pathMaskImage
  | .error _ => false

end

public section

/-- **The constant in memory**, from the check and the loader's rule. -/
theorem pathMask_of_file {Lb Rf tp} {spec : X64ElfSpec} {lay : X64ElfLayout} {X : List (FlatSec Instr ConstExpr)} {bs : ByteArray} (hX : lay.structuralOkExt spec X = true)
    (h : pathMaskFileOk spec lay X bs = true) {d : DataMem} (hL : BytesLoaded bs d) :
    letI : Host := mkX64HostExt spec lay X hX Lb Rf tp
    PathMaskAt d := by
  let : Host := mkX64HostExt spec lay X hX Lb Rf tp
  unfold pathMaskFileOk at h
  split at h
  · next f hf => exact pathMask_of_check (hL f hf) (layoutAddr_host hX) h
  · cases h

end

#guard_axioms pathMask_of_file

end ProverEnd
