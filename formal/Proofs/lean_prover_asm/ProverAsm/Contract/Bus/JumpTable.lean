module

public import Bridge.ProverAsm.Statement.Runtime.Pool

/-!
# Relative jump tables in data memory

A `match` that LLVM lowers to a jump through a relative table (`.LJTI…`: `leaq .LJTI(%rip)`, `movslq` of the entry,
`addq`, `jmpq *%r`) reads the table's `i32` entries from data memory. `Placed` fixes the program, not those bytes,
so a contract whose code jumps through a table assumes them (`JumpTableAt`), and a host's witness derives them from
the image it places.
-/

@[expose] public section

namespace ProverAsm.Contract.Bus

open NativeRustcX64 ProverAsm.Runtime

variable [Kraken.Labels]

/-- **A relative jump table in `d`**: entry `j`, the `i32` at the table's label `jt` plus `4 j`, is its target
`arms[j]`'s offset from the table (`.long .LBB…-.LJTI…`). -/
def JumpTableAt (d : DataMem) (jt : Label) (arms : List Label) : Prop :=
  ∀ j (hj : j < arms.length), ∃ v : BitVec 32,
    WordAt d (addrOf jt + BitVec.ofNat 64 (4 * j)) 4 v.toNat ∧
      addrOf jt + v.signExtend 64 = (Kraken.label! arms[j]).toBitVec

/-- A jump table's region: `4` bytes an entry. -/
def jumpTableRegion (jt : Label) (arms : List Label) : BitVec 64 × Nat := (addrOf jt, 4 * arms.length)

end ProverAsm.Contract.Bus

end
