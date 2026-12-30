module

public import ProverAsm.Runtime.X64.LoadedBytes
public import ProverX64V3Clmul.Shim.StartK.PathMaskEntry
import ProverAsm.Heavy

/-!
# The path's constant at `start`'s call, from the loaded file

- `pathMask_of_loaded`: a file that has the statement's read-only tables, and the loader's rule for read-only segments, give the 16 bytes at `.LCPI1124_0`.
- **`startPreK_value`**: `start`'s precondition at its call in Prove together with the value there, from the value at Prove's entry.

The value is a fact of the image. It says nothing of the kernel, and no stop of a run is named here.

**Open**: `PathMaskAt` at Prove's entry, or the file and `ReadOnlyLoaded` there.
-/

namespace ProverX64V3Clmul.Shim.StartK

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverAsm.Runtime.X64 ProverAsm.Statement
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.TranscriptTier (InRegions)
open ProverAsm.Statement.Build.X64 (gPowBlocks)
open ProverX64V3Clmul.Shim (Ctx EntryBase frameSize)

public section

/-- **The value from the loaded file.** -/
theorem pathMask_of_loaded [Kraken.Labels] {f : NativeRustc.Binary.Elf64.File} {d : DataMem} (hT : TablesIn f ProverAsm.Statement.X64.proverRodata) (hL : ReadOnlyLoaded f d) :
    PathMaskAt d := bytes_of_loaded hT hL pathMask_pinned

variable [Host] {b : Ctx} {x : Input} {R : BitVec 64 → Prop} {tb : BitVec 64} {off : Nat} {m : MachineData}

/-- **`start`'s precondition at its call, and the value there**, from the value at Prove's entry. -/
theorem startPreK_value (himg : CallImage proveImageAll b.σ₀ tb off (frameSize + b.S) 1 R b.buf b.cap b.m0) (hmask : PathMaskAt b.m0.dmem) (hpath : addrOf hrkPathError ≠ 0)
    (hh : HoleUnmapped b.m0.dmem) (he : EntryBase b x R) (hrnd : RandomStatics b.m0.dmem)
    (hlive : StackOffLive b.σ₀ (b.base - BitVec.ofNat 64 b.S) (b.S + frameSize + 8))
    (hout : ∀ q, InRegions (gPowBlocks b.m0.dmem) q → ¬ InRange b.outp 32 q) (hat : AtStart b m)
    (hpre : StartPre b.rt b.S (fun _ ↦ False) b.σ₀ x R b.buf b.cap m) :
    StartPreK b.rt b.S (InRegions (startWrites tb)) tb b.σ₀ x R b.buf b.cap m ∧ PathMaskAt m.dmem :=
  startPreK_pathMask himg (pathMaskImage_iff.mpr hmask) hpath hh he hrnd hlive hout hat hpre

end

#guard_axioms pathMask_of_loaded
#guard_axioms startPreK_value

end ProverX64V3Clmul.Shim.StartK
