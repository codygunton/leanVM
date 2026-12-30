module

public import ProverX64V3Clmul.Shim.StartK.RandomStateOr
public import ProverX64V3Clmul.Shim.StartK.PathMaskEntry
public import ProverAsm.Runtime.X64.LoadedFile
import ProverX64V3Clmul.Shim.StartK.PathMask
import ProverAsm.Heavy

/-!
# `RandomState::new` in memory that has the loaded file

`hashmap_random_keys` reads the 16 bytes at `.LCPI1124_0`, and the cause of a stop needs their value (`PathMaskAt`). Here it is no premise: it comes from a check on the file
and the loader's rule.

- `pathMask_of_check`: the value, from `FileLoaded` and the check `imageOk` of the one object `pathMaskImage`.
- **`randomStateFrom_loaded`**: `RandomStateFrom` with the causes of the stops, for the calls from memory that agrees with the loaded memory `d0` on what the leaf only reads.
- `randomState_call_loaded`: one such call, with the keys drawn at its return (`KeysSet`, in `RandomEnd`).

**Open**:
- `FileLoaded f d0`, the loader's rule, at the load base 0. It is a premise on the process;
- `imageOk f adr pathMaskImage`, a check on the file, and `hadr`: `adr` gives the host's addresses of the labels. For the host of a layout `layoutAddr_host` gives `hadr`. The check has
  not been run here on a linked file;
- the premises of `randomState_call` (`RandomCaller.lean`) but `PathMaskAt`, first `HrkLibc` with `Retries`.
-/

namespace ProverX64V3Clmul.Shim.StartK

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverAsm.Runtime.X64

public section

/-- **The value of the path's constant, from the file's check and the loader's rule.** -/
theorem pathMask_of_check [Kraken.Labels] {f : NativeRustc.Binary.Elf64.File} {d : DataMem} {adr : Label → Option Nat} (hL : FileLoaded f d)
    (hadr : ∀ l a, adr l = some a → (addrOf l).toNat = a) (h : imageOk f adr pathMaskImage = true) : PathMaskAt d :=
  pathMaskImage_iff.mp (fileAt_of_check hL hadr h)

variable [Host] {V : Seen} {rt : Runtime} {Q : Retries rt} {S Sh St : Nat} {e tb : BitVec 64} {SM : BitVec 64 → Prop} {f : NativeRustc.Binary.Elf64.File}
  {adr : Label → Option Nat} {d0 : DataMem}

/-- **`RandomState::new` with the causes of its stops, from the loaded file**: `randomStateFrom_cause` without a premise on the path's constant. -/
theorem randomStateFrom_loaded (hF : FileLoaded f d0) (hadr : ∀ l a, adr l = some a → (addrOf l).toNat = a) (hchk : imageOk f adr pathMaskImage = true)
    (hr : RandomPlaced) (hL : HrkLibc Q Sh e V) (htls : TlsGetAddrSpec rt St tb) (hplt : PltJmp "__tls_get_addr") (hSh : Sh + 848 ≤ S) (hSt : St + 16 ≤ S) :
    RandomStateFrom (AtEntropyCause V e) rt S SM tb d0 :=
  randomStateFrom_cause hr hL htls hplt hSh hSt (pathMask_of_check hF hadr hchk)

/-- **One such call, with the keys drawn at its return.** -/
theorem randomState_call_loaded {σ : RtState} {m : MachineData} (hF : FileLoaded f d0) (hadr : ∀ l a, adr l = some a → (addrOf l).toNat = a)
    (hchk : imageOk f adr pathMaskImage = true) (hr : RandomPlaced) (hL : HrkLibc Q Sh e V) (htls : TlsGetAddrSpec rt St tb) (hplt : PltJmp "__tls_get_addr")
    (hSh : Sh + 848 ≤ S) (hSt : St + 16 ≤ S) (hpre : RandomPre rt S SM tb σ m) (hag : AgreeOn d0 m.dmem hrkReads) :
    Eventually (step1 Host.exe) (RandomEnd (AtEntropyCause V e) rt S SM tb σ m) ⟨m, Kraken.label! ProverX64V3Clmul.Isa.RandomRandomState.entryLabel⟩ :=
  randomState_call hr hL htls hplt hSh hSt hpre ((pathMask_of_check hF hadr hchk).of_agree hag)

end

#guard_axioms pathMask_of_check
#guard_axioms randomStateFrom_loaded
#guard_axioms randomState_call_loaded

end ProverX64V3Clmul.Shim.StartK
