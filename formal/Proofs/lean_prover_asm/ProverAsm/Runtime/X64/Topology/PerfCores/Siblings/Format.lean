module

public import ProverAsm.Runtime.X64.Topology.Effect
public import Bridge.ProverAsm.Statement.Runtime.Setup

/-!
# The path of a CPU's siblings: `format!("/sys/devices/system/cpu/cpu{cpu}/topology/thread_siblings_list")`

The one contract of `format!` at the loop's template (`topoTemplate`) and its one argument, a `usize`: the loop needs a
`String` with a block, and nothing of its bytes. Producer: `format_inner`'s contract `FormatInnerSpec`
(`ProverAsm/Contract/Runtime/Format.lean`), as for a worker's name in the spawn loop.
-/

namespace ProverAsm.Runtime.Topo

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Hrk

@[expose] public section

/-- `alloc::fmt::format::format_inner`. -/
def cpuFormatLabel : Label := "_RNvNvNtCsgFX3jaOk65H_5alloc3fmt6format12format_inner"

/-- `<usize as Display>::fmt`. -/
def cpuDisplayLabel : Label := "_RNvXsd_NtNtNtCskADBYZwJmSU_4core3fmt3num3impyNtB9_7Display3fmt"

/-- The table of the 100 pairs of decimal digits. -/
def cpuDigitsLabel : Label := ".Lanon.0f363c1c2085502831f1e7e323c26323.194"

/-- **`format_inner(out, template, args)`** (RDI, RSI, RDX) for a CPU's path, the CPU's number at `a`: a new `String`,
whose capacity `c` is not `0`. -/
def CpuFormatSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ i a, SpecOrStop (Kraken.label! cpuFormatLabel)
    (fun m ↦ CallOk rt S σ [] m ∧ OutOk σ S m (reg m .rdi) 24 ∧ (reg m .rdx).toNat % 2 = 0 ∧
      BytesAt m.dmem (reg m .rsi) topoTemplate ∧
      (WordAt m.dmem (reg m .rdx) 8 a.toNat ∧
        WordAt m.dmem (reg m .rdx + 8#64) 8 (Kraken.label! cpuDisplayLabel).toBitVec.toNat ∧ WordAt m.dmem a 8 i) ∧
      (BytesAt m.dmem (Kraken.label! cpuDigitsLabel).toBitVec topoDigits ∧
        WordAt m.dmem ((Kraken.label! topoStrWriteTable).toBitVec + 24#64) 8
          (Kraken.label! topoWriteStr).toBitVec.toNat) ∧
      ∀ r ∈ [(reg m .rsi, 61), (reg m .rdx, 16), (a, 8), ((Kraken.label! cpuDigitsLabel).toBitVec, 200),
          ((Kraken.label! topoStrWriteTable).toBitVec, 48)],
        CallerBytes σ S m r.1 r.2 ∧ Apart (reg m .rdi) 24 r.1 r.2)
    (fun m m' ↦ ∃ σ' p c n, Eff rt S σ σ' (InRange (reg m .rdi) 24) [] [(p, c)] m m' ∧ 0 < c ∧
      VecAt m'.dmem (reg m .rdi) p c n)

end

end ProverAsm.Runtime.Topo
