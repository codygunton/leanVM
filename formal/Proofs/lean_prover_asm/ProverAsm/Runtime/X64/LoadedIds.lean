module

public import ProverAsm.Runtime.X64.LoadedBlock
public import ProverAsm.Runtime.X64.PoolInit.Many
import ProverAsm.Heavy

/-!
# Std's counter of thread ids at the first call, from the file (x86-64)

`ThreadId::new` adds one to `COUNTER` for each new id. The file has it as eight zero bytes. So at the first call of a process it is `0`, if no code has written it before (`FirstLoaded`).

- `counterOk`: the check on the file: the counter is one of Prove's statics, and its first value is `0`;
- **`counter_of_loaded`**: the counter's value at the first call.

At a later call `FirstLoaded` does not hold: the counter then has the number of ids that this copy of std gave.

**Open**: `counterOk` is not shown for a linked file, as `proverFirstOk` is not.
-/

namespace ProverAsm.Runtime.X64

open NativeRustc.Binary.Elf64 NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Runtime
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Runtime.X64.PoolInit (threadIdCounterLabel)

@[expose] public section

/-- **The file's first value of the counter is `0`.** -/
def counterOk (spec : X64ElfSpec) (lay : X64ElfLayout) (X : List (FlatSec Instr ConstExpr)) (bs : ByteArray) : Bool :=
  match NativeRustc.Binary.Elf64.parse bs with
  | .ok f => staticWord f (layoutAddr spec lay X) proveImageAll threadIdCounterLabel 0 8 == some 0
  | .error _ => false

end

public section

/-- The counter is one of the statics that `BytesFirst` speaks of. -/
theorem counter_static : (threadIdCounterLabel, 8) ∈ proveImageAll.statics := by decide +kernel

/-- **At the first call of a process that loaded the file, no thread id is given yet.** -/
theorem counter_of_loaded {spec : X64ElfSpec} {lay : X64ElfLayout} {X : List (FlatSec Instr ConstExpr)} {bs : ByteArray} (hX : lay.structuralOkExt spec X = true)
    (h : counterOk spec lay X bs = true) {k : Nat} {blk : BitVec 64} {d : DataMem} (hF : BytesFirst spec lay X bs k blk d) {Lb Rf tp} :
    letI : Host := mkX64HostExt spec lay X hX Lb Rf tp
    WordAt d (addrOf threadIdCounterLabel) 8 0 := by
  let : Host := mkX64HostExt spec lay X hX Lb Rf tp
  unfold counterOk at h
  split at h
  · next f hf => exact staticWord_zero (hF f hf) (layoutAddr_host hX) (beq_iff_eq.mp h)
  · cases h

end

#guard_axioms counter_static
#guard_axioms counter_of_loaded

end ProverAsm.Runtime.X64
