module

public import ProverAsm.Runtime.X64.BcmpDf
public import ProverAsm.Runtime.X64.Topology.InitDf
public import ProverX64V3Clmul.Runtime.DispKit.InitInvDef
public import ProverX64V3Clmul.Runtime.DispKit.ColdHead
public import Bridge.ProverAsm.Statement.Runtime
import ProverAsm.Heavy

/-!
# The direction flag at the library's calls

The ABI has the direction flag clear at each call and at each return. The contracts of `memcpy`, `memmove`, `memset`, the
allocator, `syscall`, `__tls_get_addr`, `__cxa_thread_atexit_impl`, `drain` and `Once::call` state both. Three contracts that
the proofs use do not state it at the return: those of `bcmp`, of `TOPOLOGY`'s setup and of `POOL`'s setup. `LibDf` is that
statement, for these three labels alone. It says nothing of the instructions in between.

**`POOL`'s setup may end in a set `Ep`** that the user of `LibDf` chooses; `bcmp` cannot stop, and `TOPOLOGY`'s setup may stop at any
stop entry. Where the setup is in `Ep`, nothing is said of the flag or of what follows. So an end theorem that takes `LibDf Ep`
must have `Ep` in the stop case of its conclusion: with too wide a set the field says nothing. `LibDf.known` (`LibDfKnown`) has a named refusal for `Ep`, which need not be a stop entry.

**`LibDf` is an assumption on the process.** Nothing here shows it for glibc or another real library. No end theorem takes it yet:
they take `DfKept`.

- `LibDf.of_kept`: from the three contracts, on a host where every step keeps the flag (`DfKept`), with the stop entries for `Ep`.
- `LibDf.of_contracts`: the same from the end theorems' `RuntimeContracts`.
- `topoInitIn_of_df`: `TOPOLOGY`'s setup in a process with no pool. The other two fields are used as they are.
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64 hiding rcAddr
open ProverAsm.Runtime
open ProverAsm.Contract.Prove.EntryImage

@[expose] public section

/-- **The direction flag at the library's calls whose contracts do not state it**: `bcmp` and the two setups, called with the
flag clear, return with it clear; `POOL`'s setup, or it is at an end in `Ep`. An assumption, for the C library's `bcmp` in any case. -/
structure LibDf [Host] (Ep : MachineState → Prop) (rt : Runtime) (S : Nat) (tb : BitVec 64) (off : Nat) : Prop where
  bcmp : BcmpSpecDf S
  topology : Topo.TopologyInitDfIn AtStop rt S tb
  pool : PoolInitIn Ep rt S tb off

end

public section

variable [Host] {rt : Runtime} {S off : Nat} {tb : BitVec 64}

/-- **From the contracts, on a host where every step keeps the flag.** -/
theorem LibDf.of_kept (hk : DfKept) (hb : BcmpSpec S) (ht : TopologyInitSpec rt S tb) (hp : PoolInitSpec rt S tb off) :
    LibDf AtStop rt S tb off where
  bcmp := .of_kept hk hb
  topology := fun σ m hm ↦ (Eventually.dfKept hk (ht σ m hm)).mono fun _ h ↦
    h.1.imp (fun ⟨h1, h2, σ', T, a, b, c, d, e, f, g, u, v⟩ ↦
      ⟨h1, h2, σ', T, a, b, c, d, e, f, g, u, v, h.2.trans hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩) fun h ↦ ⟨h, h⟩
  pool := .of_spec hk hp

/-- **`LibDf` asks for no more than the end theorems do today**: their contracts, at the same runtime, budget, thread block and
offset, with `DfKept`, give it. -/
theorem LibDf.of_contracts {Sw : Nat} {cell : BitVec 64} (hk : DfKept) (h : RuntimeContracts rt S Sw tb cell off) :
    LibDf AtStop rt S tb off := by
  obtain ⟨⟨-, -, -, -, -, hb, -, -, -, -, -, -, -, -, -, -, ht, hp, -, -⟩, -⟩ := h
  exact .of_kept hk hb ht hp

/-- **`TOPOLOGY`'s setup in a process with no pool**, from its contract with the flag. -/
theorem topoInitIn_of_df {I : Image} {line : BitVec 64 × Nat} (hspec : Topo.TopologyInitDfIn AtStop rt S tb) (hl : ImageLink I tb)
    (hI : setupImage.Sub I) :
    TopoInitIn AtStop rt S (ColdCall I rt S tb off line) (InStatics (topoStatics tb)) := fun σ ↦ by
  rintro m ⟨h1, -, -, -, -, hdf, hal, h, ht, hs⟩
  have hS : SetupStack I S σ tb line m := ⟨h1.1, fun q hq ↦ ⟨h1.2.2.2.1 q hq, hs q hq⟩, h1.2.2.2.2.2, hdf, hal⟩
  have hp := topologyPre_of_cold h hl hS hI (.inl ht)
  obtain rfl := h.main
  refine (hspec σ m hp).mono fun _ h' ↦ h'.imp ?_ And.left
  rintro ⟨hpc, hsp, σ', T, a, b, c, d, e, f, g, u, v, hd⟩
  exact ⟨hpc, hsp, ⟨σ', T, a, b, c, d, e, f, g, u, v⟩, hd⟩

end

#guard_axioms LibDf.of_kept
#guard_axioms LibDf.of_contracts
#guard_axioms topoInitIn_of_df

end ProverX64V3Clmul.DispKit
