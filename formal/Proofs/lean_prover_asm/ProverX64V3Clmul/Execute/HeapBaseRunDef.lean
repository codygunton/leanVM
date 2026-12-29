module

public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverX64V3Clmul.Pool.Basic
public import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Execute.MemoryWord
public import ProverX64V3Clmul.Execute.SegRun.Repr
public import ProverAsm.Model.Execute.GPow
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteMem2
public import ProverAsm.Runtime.LibcWitness.Heap
public import Bridge.ProverX64V3Clmul.Code.Execute.StreamPop
public import Bridge.ProverX64V3Clmul.Code.Execute.MemGrow
public import ProverX64V3Clmul.Hints.Words

/-!
# Part of `HeapBaseRun` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.HeapBaseRun`:
`wordAt4_of_byteOf`.
-/

namespace ProverX64V3Clmul.Execute.HeapBase

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Calib
open ProverAsm.Statement.TranscriptTier ProverAsm.Model.Hints ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.ExecuteMem2

public section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {pp pg x : BitVec 64}
  {h : GPowHdr} {t : GPow} {tb : Option GPowHdr} {m0 : MachineData} {y1 y2 : BitVec 64}

omit [Host] in
/-- Four bytes written little-endian are the word, below `2 ^ 32`. -/
theorem wordAt4_of_byteOf {d : DataMem} {a x : BitVec 64} (hx : x.toNat < 2 ^ 32)
    (h : BytesAt d a ((List.range 4).map (byteOf x))) : WordAt d a 4 x.toNat :=
  wordAt_of_digits (by simpa using hx) fun i hi ↦ by
    have := h i (by simpa using hi)
    simp only [List.getElem_map, List.getElem_range] at this
    rw [this, ProverAsm.Runtime.LibcWitness.byteOf_eq]

end

end ProverX64V3Clmul.Execute.HeapBase
