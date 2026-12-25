module

public import Bridge.ProverAsm.Statement.Runtime.Pool

/-!
# Relative jump tables in data memory

A `match` that LLVM lowers to a jump through a relative table (`.LJTI…`: `leaq .LJTI(%rip)`, `movslq` of the entry,
`addq`, `jmpq *%r`) reads the table's `i32` entries from data memory. `Placed` fixes the program, not those bytes,
so a contract whose code jumps through a table assumes them (`RelJtAt`), and a host's witness derives them from the
image it places. `cli/DumpJumpTables.lean` lists every closed `RelJtAt` its roots state, for `rodata.sh`'s check
against the pinned assembly.
-/

namespace ProverX64V3Clmul.Shim

open NativeRustcX64

@[expose] public section

/-- **A relative jump table** at `jt` (`.long target - jt`, rustc's), its `j`th `i32` the offset of
`targets[j]`'s address from the table. -/
def RelJtAt [Kraken.Labels] (d : DataMem) (jt : Label) (targets : List Label) : Prop :=
  let t := (Kraken.label! jt).toBitVec
  Mapped d t (4 * targets.length) ∧ NoWrap t (4 * targets.length) ∧
    ∀ j (h : j < targets.length), ∃ v : BitVec 32,
      BytesAt d (t + BitVec.ofNat 64 (4 * j)) ((List.range 4).map fun i ↦ (v.toNat / 256 ^ i % 256).toUInt8) ∧
      t + v.signExtend 64 = (Kraken.label! targets[j]).toBitVec

end

end ProverX64V3Clmul.Shim
