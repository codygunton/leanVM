module

public import ProverX64V3Clmul.Shim.StartK.Contract
public import ProverX64V3Clmul.Shim.Start.Callees

/-!
# `RandomState::new`'s contract, as `start` uses it

`RandomStateSpec` is the only place that names this contract. `StartCallees.randomState` carries it, and only phase D uses it.
-/

namespace ProverX64V3Clmul.Shim.StartK

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Model.End
open ProverAsm.Statement.TranscriptTier (InRegions)
open ProverX64V3Clmul.Shim.Start

@[expose] public section

/-- **`RandomState::new`'s keys** (`LocalKey<Cell<(u64, u64)>>::with`) on the thread whose block of
thread-local storage is at `tb`, with `KeysPre`: any two words in RAX and RDX (the thread's keys,
drawn once and counted up); the runtime from `σ` to some `σ'`, which writes its own memory and the
statics memory `SM` there (the thread-local `KEYS`, `hrkWrites`) and gives nothing, its live
blocks unchanged, the hole left alone (`HoleKept`); the statics of `hashmap_random_keys` valid again (`RandomStatics`),
and unchanged with the state byte `1` where that byte was `1` at the call (`KeysDrawn`);
the read-only data `start` reads (`StartStatics`) kept. -/
def RandomStateSpec [Host] (rt : Runtime) (S : Nat) (SM : BitVec 64 → Prop) (tb : BitVec 64) : Prop :=
  ∀ σ, Spec (Kraken.label! ProverX64V3Clmul.Isa.RandomRandomState.entryLabel)
    (fun m ↦ m.df = false ∧ RtPre rt S σ m ∧ KeysPre SM tb σ m S)
    (fun m m' ↦ m'.df = false ∧ ∃ σ', RtPost rt S σ σ' (fun a ↦ SM a ∧ InRegions (keysRegions tb) a) m m' ∧
      NoGift σ σ' m ∧
      σ'.live = σ.live ∧ HoleKept m m' ∧ RandomStatics m'.dmem ∧
      (KeysDrawn tb m.dmem → KeysDrawn tb m'.dmem ∧ AgreeOn m.dmem m'.dmem hrkWrites) ∧ ∀ σs stk objs, StartStatics σs m.dmem stk objs →
        StartStatics σs m'.dmem stk objs)

end

end ProverX64V3Clmul.Shim.StartK
