module

public import ProverAsm.Runtime.X64.LoadedBlock
import ProverAsm.Heavy

/-!
# What stays for the process at any call

`processAt_first` (`LoadedBlock.lean`) needs the statics' first bytes, so it speaks of a first call only. The places do not
change between calls. So the file, the layout and the place of the thread's block give them at each call.

- `ProcessHeld`: **what stays**: `ProcessLeft`, and that the statics and the thread-locals are data memory.
- `processAt_any`: from it, the checks on the file, the loader's rule for the bytes that the program can not write, and the
  thread's block, `ProcessAt`.
-/

namespace ProverAsm.Runtime.X64

open NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Runtime
open ProverAsm.Contract.Prove.EntryImage
open ProverX64V3Clmul.Execute.ExecOnce (execOnly)

@[expose] public section

/-- **What stays for the process** at the entry `m` of any call: `ProcessLeft`, and the statics and the thread-locals are
data memory. -/
structure ProcessHeld [Host] (I J : Image) (σ : RtState) (tb : BitVec 64) (n unit : Nat)
    (R : BitVec 64 → Prop) (buf : BitVec 64) (cap : Nat) (m : MachineData) : Prop
    extends ProcessLeft I J σ tb n unit R buf cap m where
  mapped : ∀ r ∈ I.writable ++ I.cells tb, Mapped m.dmem r.1 r.2

end

public section

variable {spec : X64ElfSpec} {lay : X64ElfLayout} {X : List (FlatSec Instr ConstExpr)} {bs : ByteArray}

/-- **`ProcessAt` at any call**, from the checks on the file, the thread's block and what stays for the process. `hoff`: the
layout's `@DTPOFF` of `SCRATCH`. -/
theorem processAt_any {Lb Rf tp} (hX : lay.structuralOkExt spec X = true) {k size top off : Nat}
    (h : proverFirstOk spec lay X bs k size top = true) (hoff : layoutAddr spec lay X scratchDtpoffLabel = some off)
    {blk : BitVec 64} (hB : BlockAt blk size top) {σ : RtState} {n unit cap : Nat} {R : BitVec 64 → Prop}
    {buf : BitVec 64} {m : MachineData} (hld : BytesLoaded bs m.dmem) :
    letI : Host := mkX64HostExt spec lay X hX Lb Rf tp
    ProcessHeld proveImageAll execOnly σ (blk + BitVec.ofNat 64 k) n unit R buf cap m →
      ProcessAt proveImageAll execOnly σ (blk + BitVec.ofNat 64 k) off n unit R buf cap m := by
  let : Host := mkX64HostExt spec lay X hX Lb Rf tp
  intro L
  have hadr := layoutAddr_host (Lb := Lb) (Rf := Rf) (tp := tp) hX
  obtain ⟨hp, h⟩ := Bool.and_eq_true_iff.mp h
  split at h
  · next f hf =>
    have hi := index_of_file (hld f hf) hadr (Bool.and_eq_true_iff.mp h).2
    obtain ⟨c1, c2, c3, c4⟩ := cells_placed hadr rfl hB hp
    exact {
      loader := ⟨L.got, L.weak, fun l hl ↦ (hi l hl).2, (addr_ofNat hadr hoff).symm, L.cxa⟩
      words := fun r hr ↦ (List.mem_append.mp hr).elim (fun hr ↦ by
        obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hr
        exact (hi l hl).1) fun hr ↦ L.mapped r (List.mem_append_left _ hr)
      offRun := fun r hr ↦ L.offRun r (List.mem_append_left _ hr)
      cells := fun r hr ↦ ⟨L.mapped r (List.mem_append_right _ hr), L.offRun r (List.mem_append_right _ hr)⟩
      cellsNoWrap := c1
      cellsGot := c2
      cellsOff := c3
      cellsApart := c4 }
  · cases h

end

#guard_axioms processAt_any

end ProverAsm.Runtime.X64
