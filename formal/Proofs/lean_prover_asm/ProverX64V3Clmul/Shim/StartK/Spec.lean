module

public import ProverAsm.Runtime.X64.MemLibc
public import ProverX64V3Clmul.Shim.StartK.CalleesDef
public import ProverX64V3Clmul.Shim.StartK.Placed
public import ProverX64V3Clmul.Shim.StartK.Main
import ProverX64V3Clmul.Shim.StartK.EntryAll
import ProverX64V3Clmul.Shim.StartK.Err
import ProverX64V3Clmul.Shim.StartK.FGLoopG
import ProverX64V3Clmul.Shim.StartK.OfContracts
import ProverX64V3Clmul.Shim.StartK.PNew
import ProverAsm.Heavy

/-!
# `start`'s contract

- `start_spec`: `start` meets `StartSpecAlloc` (`Shim/StartK/OrStop.lean`), so `StartSpecK`, from its placed code and its callees' contracts (`StartCallees`): the four walks (`entryWalk`, `fgWalk`,
  `tailWalk`, `errWalk`) meet at their boundary cuts (`start_spec_of`).
- **`start_spec_of_contracts`**: the same from the placed code and the library's contracts on memory (`MemLibc`) at `S0`.

`StartSpecAlloc` ends in a return with the program or a status, or in a failed allocation, which is no capacity overflow. Its precondition is `StartPreK`, which holds of the state at each call.

**Open**, premises of `start_spec_of_contracts`: `RandomStateSpec`, the contract of `RandomState::new`'s keys, which no theorem gives; the placed code, the runtime's contracts,
and that `TABLES` is not at address `0`.
-/

namespace ProverX64V3Clmul.Shim.StartK

open ProverX64V3Clmul.Shim.Start
open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Model.End.Repr (shimRepr)

public section

variable [Host] {rt : Runtime} {S0 S : Nat} {tb : BitVec 64} {k : Nat} {SM : BitVec 64 → Prop}

/-- **The walks after phase E**, from the callees' contracts. -/
theorem walks_after {c : SC} (h : SHyp c) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverPinStart.code c.k) (C : StartCalleesCore c.rt c.S c.H) :
    FGWalk c ∧ TailWalk c ∧ ErrWalk c :=
  ⟨fgWalk h hp C.decodeHint C.pushRHint C.insert C.rhintVecDrop C.optRHintVecDrop C.vecRHint C.vecOp C.stringOf C.vecF192 C.extend C.pushCol C.pushElem C.f192VecVecDrop C.free,
    tailWalk h hp C, errWalk h hp C.hintsDropFits C.hintsDrop C.free C.witnessVecDrop⟩

/-- **`start`'s contract** from its callees' contracts. -/
theorem start_spec {H : Hasher} (hps : Placed ProverX64V3Clmul.Prove.LeanvmProverPinStart.code k) (hl : Kraken.label! startLabel = Host.addrOf k)
    (C : StartCallees rt S H SM tb) (hS : 88 ≤ S) : StartSpecAlloc shimRepr rt (S + fsz) SM tb := by
  refine start_spec_of (H := H) hps hl ?_
  rintro c - rfl rfl rfl rfl rfl h hp hl
  exact ⟨entryWalk h hp hl C hS, walks_after h hp C.toStartCalleesCore⟩

/-- **`start`'s contract** from the placed code and the library's contracts on memory (`MemLibc`). -/
theorem start_spec_of_contracts (hps : Placed ProverX64V3Clmul.Prove.LeanvmProverPinStart.code k) (hl : Kraken.label! startLabel = Host.addrOf k) (hp : StartPlaced)
    (h : MemLibc rt S0) (hT0 : addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0) (hS : S0 + 10608 ≤ S)
    (hrk : RandomStateSpec rt S SM tb) : StartSpecAlloc shimRepr rt (S + fsz) SM tb :=
  start_spec hps hl (startCallees_of_contracts hp h hT0 hS hrk) (by omega)

end

#guard_axioms start_spec
#guard_axioms start_spec_of_contracts

end ProverX64V3Clmul.Shim.StartK
