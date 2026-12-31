module

public import ProverAsm.Runtime.X64.Topology.Stops
public import ProverAsm.Runtime.X64.Topology.PathBack.Contract
public import ProverX64V3Clmul.Shim.Start.Callees

/-!
# The contract of `PathBuf::pop`, and the table of `from_utf8`

Apart from `Contract.lean` because `Utf8Table` needs the width table of `from_utf8`.
-/

namespace ProverAsm.Runtime.Topo.PathBack

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Hrk
open ProverX64V3Clmul.Shim (utf8WidthLabel utf8WidthBytes)

@[expose] public section

/-- `from_utf8`'s width table, off the call's stack. -/
def Utf8Table [Kraken.Labels] (S : Nat) (m : MachineData) : Prop :=
  ProverAsm.Statement.TablesAt m S [(utf8WidthLabel, utf8WidthBytes)]

/-- **`PathBuf::pop(self)`** (RDI) of the `n` bytes at `p`: the vector at `self` keeps its block, its length becomes
`n'`. The bytes of the path stay (they are none of the bytes written). A last
name of three bytes or more goes with its separator; a path of three bytes or more that is only a name, or a name after
the root, leaves at most a byte. -/
def PopSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ p cap n, TopoOrStop (Kraken.label! popLabel)
    (fun m ↦ CallOk rt S σ [] m ∧ OutOk σ S m (reg m .rdi) 24 ∧ VecAt m.dmem (reg m .rdi) p cap n ∧
      CallerBytes σ S m p n ∧ (0 < n → Apart (reg m .rdi) 24 p n))
    (fun m m' ↦ ∃ n', Eff rt S σ σ (InRange (reg m .rdi + 16#64) 8) [] [] m m' ∧
      VecAt m'.dmem (reg m .rdi) p cap n' ∧ n' ≤ n ∧ (n' = n → ¬ PathOrd m.dmem p n) ∧
      (∀ s, 0 < s → s + 4 ≤ n → bt m.dmem (p + BitVec.ofNat 64 s) = 47 →
        (∀ i, s < i → i < n → bt m.dmem (p + BitVec.ofNat 64 i) ≠ 47) → n' ≤ s) ∧
      (3 ≤ n → (∀ i, 1 ≤ i → i < n → bt m.dmem (p + BitVec.ofNat 64 i) ≠ 47) → n' ≤ 1))

end

end ProverAsm.Runtime.Topo.PathBack
