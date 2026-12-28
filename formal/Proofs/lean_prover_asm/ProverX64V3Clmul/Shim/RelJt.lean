module

public import Bridge.ProverAsm.Statement.Runtime.Basic

/-!
# A relative jump table in the read-only data

`RelJtAt`: what a contract whose code jumps through a relative table asks of memory.
-/

namespace ProverX64V3Clmul.Shim

open NativeRustcX64 ProverAsm.Runtime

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
