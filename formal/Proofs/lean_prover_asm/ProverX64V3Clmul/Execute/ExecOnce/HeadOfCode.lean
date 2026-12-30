module

public import ProverX64V3Clmul.Execute.ExecOnce.Head
public import ProverX64V3Clmul.Execute.ErrNew.OfCode
import ProverAsm.Runtime.X64.Fmt.Spec
import ProverX64V3Clmul.Execute.FormatOf
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64), to `Plan::new`'s dispatch, from the placed code of its two callees

The theorems of `Fmt0`, `Err0` and `Head` that take the contract of `format_inner` (`TwiceFormatSpec`) or of
`ExecError::new` (`ExecErrorNewAllocSpec`), with these contracts proved from the placed code and the C library's
contracts (`LibSpecs`):

- `twiceFormat_of_code`: the contract of the `format!` call;
- `cmp_step_of_code`, `errNew_step_of_code`, `err_run_of_code`, `head_run_of_code`.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Runtime.X64.Fmt (FmtPlaced)
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)
open ProverAsm.Model.Execute (RHint)
open ProverAsm.Statement (AtAllocFailure)

public section

variable [Host] {k ke S0 : Nat} {c : Call} {nc : Nat} {hs : List (Nat × List RHint)} {ctrl : BitVec 64} {N : Nat}

/-- **The `format!` call of `execute_once` meets its contract**, with 432 bytes of stack more than the C library's
functions take. -/
theorem twiceFormat_of_code {rt : Runtime} {S : Nat} (hf : FmtPlaced) (hc : LibSpecs rt S0) (hS : S0 + 432 ≤ S) :
    TwiceFormatSpec rt S :=
  twiceFormatSpec_of_inner (ProverAsm.Runtime.X64.Fmt.formatInner_spec (S := S0 + 432) hf hc.malloc hc.realloc
    hc.memcpy (by omega) (by omega)) hS

/-- `cmp_step`, from the placed functions of `format_inner`. -/
theorem cmp_step_of_code (hp : Placed code k) (he : Entry c) (hf : FmtPlaced) (hc : LibSpecs c.rt S0)
    (hS : S0 + 432 ≤ c.S) {g : Nat → BitVec 64} {st : MachineState} (hA : AtC k c cmp (PC c) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ g', AtC k c ok (POk c) g' st') ∨
      (∃ g', AtC k c headI (PI c) g' st' ∧ (g' 23).toNat = (g 23).toNat + 1) ∨
      (∃ g', AtC k c headJ (PJ c) g' st' ∧ g' 23 = g 23 ∧ (g' 26).toNat = (g 26).toNat + 48) ∨
      (∃ g', AtC k c fmt (PF c) g' st') ∨ c.GivenTwice ∧ AtAllocFailure st') st :=
  cmp_step hp he (twiceFormat_of_code hf hc hS) hA

/-- `errNew_step`, from the placed code of `ExecError::new`. -/
theorem errNew_step_of_code (hp : Placed code k) (he : Entry c)
    (hpe : Placed ProverX64V3Clmul.Execute.ExecErrorNew.code ke) (hf : FmtPlaced) (hc : LibSpecs c.rt S0)
    (hS : S0 + 576 ≤ c.S) {g : Nat → BitVec 64} {st : MachineState} (hA : AtC k c errNew (PE c) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ g', AtC k c errRet (PR c) g' st') ∨ AtAllocFailure st') st :=
  errNew_step hp he (ErrNew.execErrorNew_of_code hpe hf hc hS) hA

/-- `err_run`, from the placed code of `ExecError::new`. -/
theorem err_run_of_code (hp : Placed code k) (he : Entry c)
    (hpe : Placed ProverX64V3Clmul.Execute.ExecErrorNew.code ke) (hf : FmtPlaced) (hc : LibSpecs c.rt S0)
    (hS : S0 + 576 ≤ c.S) {g : Nat → BitVec 64} {st : MachineState} (hA : AtC k c errNew (PE c) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ EarlyErr c st' ∨ HeadStop c st') st :=
  err_run hp he (ErrNew.execErrorNew_of_code hpe hf hc hS) hA

/-- **From the entry to `Plan::new`'s dispatch** (`head_run`), from the placed code of `ExecError::new` and
`format_inner` and the C library's contracts. -/
theorem head_run_of_code (hp : Placed code k) (he : Entry c) (he1 : Entry1 c nc hs.length)
    (he2 : Entry2 c nc hs ctrl N) (hidx : TlsIdx c) (hbcmp : BcmpSpec c.S) (hdk : DfKept)
    (hpe : Placed ProverX64V3Clmul.Execute.ExecErrorNew.code ke) (hf : FmtPlaced) (hc : LibSpecs c.rt S0)
    (hS : S0 + 576 ≤ c.S) {tb : BitVec 64} (htls : TlsGetAddrSpec c.rt c.S tb) (hplt : PltJmp "__tls_get_addr") :
    Eventually (step1 Host.exe) (fun st ↦ (∃ g, AtC k c tlsC (PTls c nc hs ctrl N tb) g st) ∨ EarlyErr c st ∨
      HeadStop c st) ⟨c.m0, Host.addrOf k⟩ :=
  head_run hp he he1 he2 hidx hbcmp hdk (twiceFormat_of_code hf hc (by omega))
    (ErrNew.execErrorNew_of_code hpe hf hc hS) (hc.calloc.up (by omega)) (hc.malloc.up (by omega)) htls hplt

end

#guard_axioms cmp_step_of_code
#guard_axioms errNew_step_of_code
#guard_axioms err_run_of_code
#guard_axioms head_run_of_code

end ProverX64V3Clmul.Execute.ExecOnce
