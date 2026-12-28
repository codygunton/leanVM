module

public import Bridge.ProverAsm.Statement.RawVec
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteMem2
public import Bridge.ProverX64V3Clmul.Code.Execute.MemGrow
public import Bridge.ProverX64V3Clmul.Code.Execute.StreamPop
public import Elf.X64.Sym.WalkCmd
public import ProverAsm.Model.Execute.GPow
public import ProverAsm.Model.Execute.Machine
public import ProverAsm.Model.Hints.ByG
public import ProverAsm.Model.Hints.GPow
public import ProverAsm.Runtime.LibcWitness.Heap
public import ProverX64V3Clmul.Execute.SegRun.Repr
public import ProverX64V3Clmul.Hints.Contract
public import ProverX64V3Clmul.Hints.Words
public import ProverX64V3Clmul.KeccakGkr.Frame
public import ProverX64V3Clmul.Shim.Spec

/-!
# `heap_base::<Mem>`'s run (x86-64): the entry

The entry's walk for a cell below `used` (`wEnt`, `HeapEnt`): past `used` and past the table
contradict it; a word outside `K` returns `NotInK` (`Ret`, `NotKOut`); else the run reaches 38 with
RBX the word's low limb and the pushes written (`Base`). For a cell past `used` (`wUn`, `un_step`)
the code reads `Cell::UNWRITTEN`'s zero word and reaches 38 with RBX zero.
-/

namespace ProverX64V3Clmul.Execute.HeapBase

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Calib

open ProverAsm.Statement.TranscriptTier ProverAsm.Model.Hints ProverX64V3Clmul.Hints


open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt scratchRet_iff scratch_iff)

/-! ## The entry -/

public section

variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {pp pg x : BitVec 64}
  {h : GPowHdr} {t : GPow} {tb : Option GPowHdr} {m0 : MachineData} {y1 y2 : BitVec 64}

/-! ## The run's state from 38 -/

omit [Host] in
/-- Four bytes written little-endian are the word, below `2 ^ 32`. -/
theorem wordAt4_of_byteOf {d : DataMem} {a x : BitVec 64} (hx : x.toNat < 2 ^ 32)
    (h : BytesAt d a ((List.range 4).map (byteOf x))) : WordAt d a 4 x.toNat :=
  wordAt_of_digits (by simpa using hx) fun i hi ↦ by
    have := h i (by simpa using hi)
    simp only [List.getElem_map, List.getElem_range] at this
    rw [this, ProverAsm.Runtime.LibcWitness.byteOf_eq]

section

variable [Kraken.Labels] {env : Env}

end

end

/-! ## Ranges and memory as the run keeps them -/

public section

variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {pp pg x : BitVec 64}
  {h : GPowHdr} {t : GPow} {tb : Option GPowHdr} {m0 : MachineData} {y1 y2 : BitVec 64}

end

end ProverX64V3Clmul.Execute.HeapBase
