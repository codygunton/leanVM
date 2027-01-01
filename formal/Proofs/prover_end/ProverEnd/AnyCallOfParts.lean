module

public import ProverAsm.Contract.Prove.RuntimeParts
public import ProverEnd.AnyCallRefused

/-!
# One call of Prove, from the parts of the runtime's contracts

**`prove_any_call_of_parts`**: `prove_any_call_closed_refused` with `RuntimeParts` for `RuntimeContracts`. The contracts of `Once::call` and of the two setups are no premise here:
they come from the placed code (`RuntimeParts.contracts`). What takes their place, and what stays assumed, is listed there. The other premises and the conclusion are those of `prove_any_call_closed_refused`.
-/

namespace ProverEnd

open NativeRustcX64
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced RuntimeParts)
open ProverAsm.Runtime.Spawn (Attrs PthreadKeys)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverX64V3Clmul.Execute ProverX64V3Clmul.Execute.ExecOnce
open ProverAsm.Runtime.Hrk
open ProverX64V3Clmul.Shim.StartK (StartRefusedOn)

-- a witness in the imports has a concrete `Host`; this theorem is for every host
set_option linter.concreteInstances false

public section

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb : BitVec 64} {off Sl Sc Sp Sw lib cd k ks ke : Nat} {At : Attrs} {K : PthreadKeys}
  {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr}

/-- **`prove_any_call_closed_refused` from the parts of the runtime's contracts**: no premise is a contract of `Once::call`, of a setup of the pool, of `start` or of the random keys.
The caller follows the x86-64 System V calling convention: RSP ≡ 8 mod 16 at the entry, DF clear (`hrule`). -/
theorem prove_any_call_of_parts {V : Hrk.Seen} {Q : Hrk.Retries b.rt} {eno : BitVec 64}
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke)
    -- The linked file, and the executor's read-only objects at the entry.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    (hT0 : addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0)
    -- The library and the stacks. `hbcmp`: `bcmp` returns with the direction flag clear; the two setups do so by the proof. `hge`: `DBG_PROF` is not set.
    (P : RuntimeParts b.rt Sl Sc Sp Sw lib tb off At K) (hbcmp : BcmpSpecDf Sl) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    -- The random bytes: the contracts of the five functions that ask for them, in the place of a contract of `start`. They allow a refusal.
    (hL : HrkLibc Q b.rt.budget eno V)
    -- The 16 bytes of the constant `.LCPI1124_0` at the entry. A checked and loaded file has them (`pathMask_of_loaded`, `pathMask_of_check`). `hT0`: `TABLES` is not at address 0.
    (hmask : PathMaskAt b.m0.dmem)
    (hS : max (b.rt.budget + 128448) (2 * b.rt.budget + 9936) ≤ b.S) (hSw : b.rt.budget + 51888 ≤ Sw)
    (hrule : CallRule b.m0)
    -- The state at the call, with the input. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb (tb + addrOf workerIdDtpoffLabel) off M t) (hMx : ∀ q, M q → ¬ ProverAsm.Statement.TranscriptTier.InRegions execOnly.readOnly q) (hv : ProverAsm.Statement.ValidInput x) (hrate : x.rho < 2 ^ 32) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, ProverX64V3Clmul.DispKit.Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧
      (CallEndClosed Unit b tb off cd (b.rt.budget + 5896) k ks ke M t x (⟨b.m0, Host.addrOf b.k⟩ :: l) ∨ ∃ q, StartRefusedOn b V eno (⟨b.m0, Host.addrOf b.k⟩ :: l) q)) ⟨b.m0, Host.addrOf b.k⟩ :=
  prove_any_call_closed_refused hl hm hp hcd hpl hks hke L E hlk hxo hT0 (P.contracts hl) (P.libDf hl hbcmp) hge hL hmask hS hSw hrule I hMx hv hrate

end

#guard_axioms prove_any_call_of_parts

end ProverEnd
