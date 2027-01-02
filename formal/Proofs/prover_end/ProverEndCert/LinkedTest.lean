import ProverEnd.AnyCallOnLinked
import ProverAsm.P02Cert.Lists

/-!
# One call of Prove on the host of the linked test file

**`prove_any_call_linked_test`**: `prove_any_call_closed_refused_on_linked` for the linked test file of P.02 (`wave0.elf`) with the C library at the loader's addresses. No premise speaks of the code or of the linked file any more, but that the bytes are
the file's (`hb`) and that the recorded addresses of the imports are as `LibAddrs` says (`h`). The premises that stay are in the statement: the process, the call, the library's contracts, the stacks and the input.

It is not in the default build: it needs the certificate `ProverAsm.P02Cert`, which `lean_prover_asm/scripts/p02cert/build.sh` generates from the file.
-/

namespace ProverEnd

open Cert Wave.L
open NativeRustcX64 NativeRustcX64.BinaryBridge LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverAsm.Runtime.X64 ProverAsm.Statement.Commit.X64 ProverAsm.P02CertSrc
open NativeRustc.ElfWitness (FlatSec)
open ProverX64V3Clmul.Execute ProverX64V3Clmul.Execute.ExecOnce
open ProverX64V3Clmul.DispKit (Steps)
open ProverX64V3Clmul.Shim.StartK (StartRefusedOn)

-- the host is the one of the linked test file
set_option linter.concreteInstances false

/-- **One call of Prove with any valid input, in a process that loaded the linked test file.**
The caller follows the x86-64 System V calling convention: RSP ≡ 8 mod 16 at the entry, DF clear (`_hrule`). -/
theorem prove_any_call_linked_test {bs : ByteArray} (hb : bs = ProverAsm.Runtime.X64.img S.C.t S.C.n) {E : List (Kraken.Label × Option Nat)} {lib : List (FlatSec Instr ConstExpr)}
    (h : LibAddrs imports proveImageAll.weak E lib) {Lb Rf tp} :
    letI : Host := mkX64HostExt (specOf fs ts) (layOf fs ts) (Xs ++ lib) (library h).choose Lb Rf tp
    ∃ kp cd k ks ke, RunPlaces kp cd k ks ke ∧ ∀ {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw : Nat} {M : BitVec 64 → Prop}
      {t : Option ProverX64V3Clmul.Hints.GPowHdr} {V : Seen} {Q : Retries b.rt} {eno : BitVec 64}
      (_hk : b.k = kp) (_hld : BytesLoaded bs b.m0.dmem) (_hrule : CallRule b.m0)
      (_P : ProcessAt proveImageAll execOnly b.σ₀ tb off (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0) (_C : CallRest b x R tb cell off M t)
      (_hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q)
      (_hRC : RuntimeContracts b.rt b.rt.budget Sw tb cell off) (_hdk : ProverX64V3Clmul.DispKit.LibDf b.rt b.rt.budget tb off) (_hge : GetenvDbgProfSpec b.rt b.rt.budget) (_hL : HrkLibc Q b.rt.budget eno V)
      (_hS : max (b.rt.budget + 128448) (2 * b.rt.budget + 9936) ≤ b.S) (_hSw : b.rt.budget + 51888 ≤ Sw)
      (_hv : ProverAsm.Statement.ValidInput x) (_hrate : x.rho < 2 ^ 32),
      Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧
        (CallEndClosed Unit b tb off cd (b.rt.budget + 5896) k ks ke M t x (⟨b.m0, Host.addrOf b.k⟩ :: l) ∨ ∃ q, StartRefusedOn b V eno (⟨b.m0, Host.addrOf b.k⟩ :: l) q)) ⟨b.m0, Host.addrOf b.k⟩ :=
  prove_any_call_closed_refused_on_linked (linked_file hb) _ (keeps_address h)

#guard_axioms prove_any_call_linked_test

end ProverEnd
