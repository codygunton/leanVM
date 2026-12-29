module

public import ProverAsm.Contract.Prove.ImageTables

/-!
# Static data that Prove's image has

Each lemma says that an object is in `proveImageAll`: the round constants, the threads' symbols, index and vtables,
and the index of the sample after the commitment. `read_fixed`: a byte of a read-only object is one that the image
fixes.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.Commit.X64

open LeanVM LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Semantics

set_option Elab.async false

@[expose] public section

/-! ## The lists -/

theorem rc_mem : (ProverAsm.Statement.Keccak.rcLabel, ProverAsm.Statement.Keccak.rcBytes) ∈ proveImageAll.tables :=
  keccakFTables_sub List.mem_cons_self

theorem threadSyms_mem : ∀ l ∈ threadSyms, l ∈ proveImageAll.got := by decide +kernel

theorem threadIndex_mem : ∀ l ∈ threadTlsIndexes, l ∈ proveImageAll.tls := by decide +kernel

theorem threadVtables_mem : (startVtableLabel, 32) ∈ proveImageAll.reads ∧
    (handleVtableLabel, 40) ∈ proveImageAll.reads := by
  decide +kernel

theorem oodIndex_mem : inTaskTlsIndexLabel ∈ proveImageAll.tls ∧ workerIdTlsIndexLabel ∈ proveImageAll.tls := by
  decide +kernel

section
variable [Kraken.Labels] {σ σ' : RtState} {tb : BitVec 64} {off n unit : Nat} {R : BitVec 64 → Prop} {buf : BitVec 64}
  {cap : Nat} {m m' : MachineData} {sc : Scratches} {bs : List (BitVec 64 × Nat)} {Z : BitVec 64 → Prop} {S : Nat}

/-- A read-only object whose bytes no contract asks is one of the read-only bytes. -/
theorem read_fixed {I : Image} {l : Label × Nat} (hl : l ∈ I.reads) : (addrOf l.1, l.2) ∈ I.fixed :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _
    (List.mem_append_right _ (List.mem_map.mpr ⟨l, hl, rfl⟩))))

end

end

end ProverAsm.Contract.Prove.EntryImage
