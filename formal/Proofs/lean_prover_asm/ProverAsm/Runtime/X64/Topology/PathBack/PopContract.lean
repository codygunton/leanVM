module

public import ProverAsm.Runtime.X64.Topology.Stops
public import ProverAsm.Runtime.X64.Topology.PathBack.Contract
public import ProverX64V3Clmul.Shim.Start.Callees

/-!
# The contracts of `PathBuf::pop` and of its check for a character's boundary

Apart from `Contract.lean` because they need `from_utf8`'s contract (`FromUtf8Spec`) and its width table: `pop` checks
that it does not cut a character (`slow_path`).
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
      CallerBytes σ S m p n ∧ (0 < n → Apart (reg m .rdi) 24 p n) ∧ Utf8Table S m)
    (fun m m' ↦ ∃ n', Eff rt S σ σ (InRange (reg m .rdi + 16#64) 8) [] [] m m' ∧
      VecAt m'.dmem (reg m .rdi) p cap n' ∧ n' ≤ n ∧ (n' = n → ¬ PathOrd m.dmem p n) ∧
      (∀ s, 0 < s → s + 4 ≤ n → bt m.dmem (p + BitVec.ofNat 64 s) = 47 →
        (∀ i, s < i → i < n → bt m.dmem (p + BitVec.ofNat 64 i) ≠ 47) → n' ≤ s) ∧
      (3 ≤ n → (∀ i, 1 ≤ i → i < n → bt m.dmem (p + BitVec.ofNat 64 i) ≠ 47) → n' ≤ 1))

/-- The entry of `slow_path(bytes, index)` (RDI, RSI, RDX). -/
structure SlowPre [Kraken.Labels] (S : Nat) (p : BitVec 64) (n x : Nat) (m : MachineData) : Prop where
  stk : StackOk m S
  df : m.df = false
  path : Off S m p n
  rdi : reg m .rdi = p
  rsi : (reg m .rsi).toNat = n
  rdx : (reg m .rdx).toNat = x
  table : Utf8Table S m

/-- **`slow_path(bytes, index)`**: it writes nothing; its answer is any. -/
def SlowPathSpec [Host] (S : Nat) : Prop :=
  ∀ p n x, Spec (Kraken.label! slowPathLabel) (SlowPre S p n x) (fun m m' ↦ MemEff S NoG m m')

/-- What `slow_path` takes of `from_utf8(out, ptr, len)` (RDI, RSI, RDX): it writes its result and its stack only. -/
def Utf8Mem [Host] (S : Nat) : Prop :=
  Spec (Kraken.label! ProverX64V3Clmul.Isa.ConvertsFromUtf8.entryLabel)
    (fun m ↦ StackOk m S ∧ m.df = false ∧ Off S m (reg m .rdi) 24 ∧ Off S m (reg m .rsi) (reg m .rdx).toNat ∧
      (reg m .rdx).toNat < 2 ^ 63 ∧ Utf8Table S m)
    (fun m m' ↦ MemEff S (InRange (reg m .rdi) 24) m m')

end

end ProverAsm.Runtime.Topo.PathBack
