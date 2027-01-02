module

public import ProverEnd.AnyCallRefusedOnLoaded
public import ProverAsm.P02CertSrc.LinkedFile
public import ProverAsm.P02CertSrc.LibPart
import ProverAsm.P02CertSrc.ListsOfFile
import ProverAsm.Runtime.X64.ProverLayout

/-!
# One call of Prove in a process that loaded the linked file, from the certificate of the file

The theorems on a loaded file (`AnyCallRefusedOnLoaded.lean`) take `proverFileOk`, which compares the code of each function with the file by `verifyX64Elf`. The linked test file has 67 places for which that check has no rule. Its certificate has one
(`LinkedFileFacts`, `ProverAsm/P02CertSrc`). Here the certificate stands in the place of `proverFileOk`, on the host of the file's layout with the C library's sections `lib` at the loader's addresses.

- **`callOnFile_of_linked`**: `CallOnFile`, the premises of a call on the code, the linked file and the state;
- **`prove_any_call_closed_refused_on_linked`**: one call with any valid input.

**The certificate meets the premises on the code and on the linked file**: `ListPlaced`, `MorePlaced`, the places of the functions, `BuildRunLink`, `LayoutSecs`, `ExecLink`, the address of `TABLES`, the read-only objects and the path's constant.

**Premises that stay:**
- the process: the loader's rule at load base 0 (`BytesLoaded`), `ProcessAt`;
- the call: `CallRest`, `CallRule`, that it starts at Prove's place, and a valid input with a rate below `2 ^ 32`;
- the C library: `RuntimeContracts`, which has `drain` and the two setups too, `LibDf`, `GetenvDbgProfSpec`, `HrkLibc`; and the two bounds on the stacks;
- `hX` and `hkeep`, on the layout with the library: `ProverAsm.P02Cert` shows them for the linked test file, from the loader's addresses of the imports (`LibAddrs`).

**Limits.** The model's host has the pinned pair of instructions at the 67 places where the linker put one of its own. No theorem says that a whole run with the file's bytes is the model's run.
-/

namespace ProverEnd

open NativeRustcX64 NativeRustcX64.BinaryBridge LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverAsm.Runtime.X64 ProverAsm.Statement.Commit.X64 ProverAsm.P02CertSrc
open NativeRustc.ElfWitness (FlatSec)
open ProverX64V3Clmul.Execute ProverX64V3Clmul.Execute.ExecOnce
open ProverX64V3Clmul.DispKit (Steps)
open ProverX64V3Clmul.Shim.StartK (StartRefusedOn)

-- a witness in the imports has a concrete `Host`; these theorems are for every layout
set_option linter.concreteInstances false

public section

variable {bs : ByteArray} {fs : List FnAt} {ts : List TabAt} {Xs lib : List (FlatSec Instr ConstExpr)} {n top : Nat}

/-- **Each call in a process that loaded the linked file**: what `CallOnFile` asks of the code and of the file comes from the certificate `F`. -/
theorem callOnFile_of_linked {Lb Rf tp} (F : LinkedFileFacts bs fs ts Xs n top) (hX : (layOf fs ts).structuralOkExt (specOf fs ts) (Xs ++ lib) = true)
    (hkeep : ∀ l a, layoutAddr (specOf fs ts) (layOf fs ts) Xs l = some a → layoutAddr (specOf fs ts) (layOf fs ts) (Xs ++ lib) l = some a) :
    letI : Host := mkX64HostExt (specOf fs ts) (layOf fs ts) (Xs ++ lib) hX Lb Rf tp
    ∀ {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off : Nat} {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr}
      (_hld : BytesLoaded bs b.m0.dmem) (_P : ProcessAt proveImageAll execOnly b.σ₀ tb off (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
      (_C : CallRest b x R tb cell off M t) (_hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q), CallOnFile b x R tb cell off M t := by
  let : Host := mkX64HostExt (specOf fs ts) (layOf fs ts) (Xs ++ lib) hX Lb Rf tp
  intro b x R tb cell off M t hld P C hMx
  obtain ⟨f1, m1, f2, m2⟩ := F.images_at (fun l a h ↦ layoutAddr_host hX l a (hkeep l a h)) hld
  obtain ⟨h1, h2⟩ := objects_of_process m2 P
  obtain ⟨hl, hm, G, sp, sq, sv, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ := proverLayout_facts hX F.layout_lib
  exact ⟨hl, hm, buildRunLink_of_facts G, ⟨_, _, sp, sq, sv, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩, execLink_of_facts G, execOnlyAt_of_facts G f2 h1 fun r hr c hc ↦ h2 r hr c (prove_sub_all.cells tb hc), G.tables,
    C.legal (callImage_of_process G.link f1 m1 P), hMx⟩

/-- **One call of Prove with any valid input, in a process that loaded the linked file**, first or later: an end of `CallEndClosed`, or a refusal of random bytes at a state of the run. The module's text lists the premises that stay.
The caller follows the x86-64 System V calling convention: RSP ≡ 8 mod 16 at the entry, DF clear (`_hrule`). -/
theorem prove_any_call_closed_refused_on_linked {Lb Rf tp}
    -- The certificate of the file, and the layout with the C library.
    (F : LinkedFileFacts bs fs ts Xs n top) (hX : (layOf fs ts).structuralOkExt (specOf fs ts) (Xs ++ lib) = true)
    (hkeep : ∀ l a, layoutAddr (specOf fs ts) (layOf fs ts) Xs l = some a → layoutAddr (specOf fs ts) (layOf fs ts) (Xs ++ lib) l = some a) :
    letI : Host := mkX64HostExt (specOf fs ts) (layOf fs ts) (Xs ++ lib) hX Lb Rf tp
    ∃ kp cd k ks ke, RunPlaces kp cd k ks ke ∧ ∀ {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw : Nat} {M : BitVec 64 → Prop}
      {t : Option ProverX64V3Clmul.Hints.GPowHdr}
      {V : Seen} {Q : Retries b.rt} {eno : BitVec 64}
      -- The call starts at Prove's place.
      (_hk : b.k = kp)
      -- The loader's rule.
      (_hld : BytesLoaded bs b.m0.dmem)
      (_hrule : CallRule b.m0)
      -- The process and the call. `hMx`: the memory of an earlier call.
      (_P : ProcessAt proveImageAll execOnly b.σ₀ tb off (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0) (_C : CallRest b x R tb cell off M t)
      (_hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q)
      -- The library's contracts and the stacks. `hL`: the five functions that ask for random bytes. They may refuse.
      (_hRC : RuntimeContracts b.rt b.rt.budget Sw tb cell off) (_hdk : ProverX64V3Clmul.DispKit.LibDf b.rt b.rt.budget tb off) (_hge : GetenvDbgProfSpec b.rt b.rt.budget) (_hL : HrkLibc Q b.rt.budget eno V)
      (_hS : max (b.rt.budget + 128448) (2 * b.rt.budget + 9936) ≤ b.S) (_hSw : b.rt.budget + 51888 ≤ Sw)
      -- The input.
      (_hv : ProverAsm.Statement.ValidInput x) (_hrate : x.rho < 2 ^ 32),
      Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧
        (CallEndClosed Unit b tb off cd (b.rt.budget + 5896) k ks ke M t x (⟨b.m0, Host.addrOf b.k⟩ :: l) ∨ ∃ q, StartRefusedOn b V eno (⟨b.m0, Host.addrOf b.k⟩ :: l) q)) ⟨b.m0, Host.addrOf b.k⟩ := by
  let : Host := mkX64HostExt (specOf fs ts) (layOf fs ts) (Xs ++ lib) hX Lb Rf tp
  obtain ⟨kp, cd, k, ks, ke, hW⟩ := runPlaces (F.lists_lib hX).1
  refine ⟨kp, cd, k, ks, ke, hW, ?_⟩
  intro b x R tb cell off Sw M t V Q eno hk hld hrule P C hMx hRC hdk hge hL hS hSw hv hrate
  exact prove_any_call_closed_refused_of_call (hk ▸ hW) hrule (callOnFile_of_linked F hX hkeep hld P C hMx) (F.pathMask (fun l a h ↦ layoutAddr_host hX l a (hkeep l a h)) hld) hRC hdk hge hL hS hSw hv hrate

end

#guard_axioms callOnFile_of_linked
#guard_axioms prove_any_call_closed_refused_on_linked

end ProverEnd
