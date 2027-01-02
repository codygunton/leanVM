module

public import ProverEnd.PathMaskOnFile
public import ProverEnd.AnyCallRefused

/-!
# One call of Prove, for any valid input, in a process that loaded a checked file, where the system may refuse random bytes

`prove_any_call_refused` and `prove_any_call_closed_refused` (`AnyCallRefused.lean`) with the premises of `RefusedOnLoaded.lean`, but for the input: it is valid and its rate is below `2 ^ 32`. No premise says that the statement's executor halts,
and none is a contract of `start` or of `RandomState::new`.

The call comes to an end of `CallEnd` or `CallEndClosed`, or to one of the two stops of `hashmap_random_keys` (`StartRefusedOn`, with the two cases of `EntropyArm`). The list is one of some run of the machine to this stop, through a call of `start` and a
refused request in it. A given execution there may have come another way.

- **`prove_any_call_closed_refused_on_loaded`**, **`prove_any_call_closed_refused_on_loaded_first`**: for a call in a process that loaded a checked file, first or later, and for the first one;
- `prove_any_call_refused_on_loaded`, `prove_any_call_refused_on_loaded_first`: the same with `CallEnd`, which has two open ends for a fault;
- `prove_any_call_refused_of_call`, `prove_any_call_closed_refused_of_call`: for a call as one premise (`CallOnFile`).

**Open**: as in `RefusedOnLoaded.lean`, first `HrkLibc` with `Retries`.
-/

namespace ProverEnd

open NativeRustcX64 NativeRustcX64.BinaryBridge LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverAsm.Runtime.X64 ProverAsm.Statement.Commit.X64
open NativeRustc.ElfWitness (FlatSec)
open ProverX64V3Clmul.Execute ProverX64V3Clmul.Execute.ExecOnce
open ProverX64V3Clmul.DispKit (Steps)
open ProverX64V3Clmul.Shim.StartK (StartRefusedOn)

-- a witness in the imports has a concrete `Host`; these theorems are for every host and for every layout
set_option linter.concreteInstances false

public section

section
variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw cd k ks ke : Nat}
  {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {V : Seen} {Q : Retries b.rt} {eno : BitVec 64}

/-- **`prove_any_call_refused` for a call on a file.**
The caller follows the x86-64 System V calling convention: RSP ≡ 8 mod 16 at the entry, DF clear (`hrule`). -/
theorem prove_any_call_refused_of_call (W : RunPlaces b.k cd k ks ke) (hrule : CallRule b.m0) (F : CallOnFile b x R tb cell off M t) (hmask : PathMaskAt b.m0.dmem)
    (hRC : RuntimeContracts b.rt b.rt.budget Sw tb cell off) (hdk : ProverX64V3Clmul.DispKit.LibDf b.rt b.rt.budget tb off) (hge : GetenvDbgProfSpec b.rt b.rt.budget) (hL : HrkLibc Q b.rt.budget eno V)
    (hS : max (b.rt.budget + 128448) (2 * b.rt.budget + 9936) ≤ b.S) (hSw : b.rt.budget + 51888 ≤ Sw)
    (hv : ProverAsm.Statement.ValidInput x) (hrate : x.rho < 2 ^ 32) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧
      (CallEnd Unit b tb off cd (b.rt.budget + 5896) k ks ke M t x (⟨b.m0, Host.addrOf b.k⟩ :: l) ∨ ∃ q, StartRefusedOn b V eno (⟨b.m0, Host.addrOf b.k⟩ :: l) q)) ⟨b.m0, Host.addrOf b.k⟩ := by
  obtain ⟨_, _, _, _, _, E⟩ := F.secs
  exact prove_any_call_refused (hl := F.list) (hm := F.more) (hp := W.prove) (hcd := W.execution) (hpl := W.once) (hks := W.segments) (hke := W.walk) (L := F.link) (E := E) (hlk := F.exec) (hxo := F.objects) (hT0 := F.tables)
    (hmask := hmask) (hRC := hRC) (hdk := hdk) (hge := hge) (hL := hL) (hS := hS) (hSw := hSw) (_hrule := hrule) (I := F.legal) (hMx := F.apart) (hv := hv) (hrate := hrate)

/-- **`prove_any_call_closed_refused` for a call on a file.**
The caller follows the x86-64 System V calling convention: RSP ≡ 8 mod 16 at the entry, DF clear (`hrule`). -/
theorem prove_any_call_closed_refused_of_call (W : RunPlaces b.k cd k ks ke) (hrule : CallRule b.m0) (F : CallOnFile b x R tb cell off M t) (hmask : PathMaskAt b.m0.dmem)
    (hRC : RuntimeContracts b.rt b.rt.budget Sw tb cell off) (hdk : ProverX64V3Clmul.DispKit.LibDf b.rt b.rt.budget tb off) (hge : GetenvDbgProfSpec b.rt b.rt.budget) (hL : HrkLibc Q b.rt.budget eno V)
    (hS : max (b.rt.budget + 128448) (2 * b.rt.budget + 9936) ≤ b.S) (hSw : b.rt.budget + 51888 ≤ Sw)
    (hv : ProverAsm.Statement.ValidInput x) (hrate : x.rho < 2 ^ 32) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧
      (CallEndClosed Unit b tb off cd (b.rt.budget + 5896) k ks ke M t x (⟨b.m0, Host.addrOf b.k⟩ :: l) ∨ ∃ q, StartRefusedOn b V eno (⟨b.m0, Host.addrOf b.k⟩ :: l) q)) ⟨b.m0, Host.addrOf b.k⟩ := by
  obtain ⟨_, _, _, _, _, E⟩ := F.secs
  exact prove_any_call_closed_refused (hl := F.list) (hm := F.more) (hp := W.prove) (hcd := W.execution) (hpl := W.once) (hks := W.segments) (hke := W.walk) (L := F.link) (E := E) (hlk := F.exec) (hxo := F.objects) (hT0 := F.tables)
    (hmask := hmask) (hRC := hRC) (hdk := hdk) (hge := hge) (hL := hL) (hS := hS) (hSw := hSw) (_hrule := hrule) (I := F.legal) (hMx := F.apart) (hv := hv) (hrate := hrate)

end

/-- **One call of Prove with any valid input, in a process that loaded a checked file**, first or later: an end of `CallEnd`, or a refusal of random bytes at a state of the run.
The caller follows the x86-64 System V calling convention: RSP ≡ 8 mod 16 at the entry, DF clear (`_hrule`). -/
theorem prove_any_call_refused_on_loaded {spec : X64ElfSpec} {lay : X64ElfLayout} {X : List (FlatSec Instr ConstExpr)} {bs : ByteArray}
    -- Checks on the layout and the file. `hmask`: the value of the path's constant.
    (hX : lay.structuralOkExt spec X = true) {Lb Rf tp} (hok : proverFileOk spec lay X bs = true) (hmask : pathMaskFileOk spec lay X bs = true) :
    letI : Host := mkX64HostExt spec lay X hX Lb Rf tp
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
        (CallEnd Unit b tb off cd (b.rt.budget + 5896) k ks ke M t x (⟨b.m0, Host.addrOf b.k⟩ :: l) ∨ ∃ q, StartRefusedOn b V eno (⟨b.m0, Host.addrOf b.k⟩ :: l) q)) ⟨b.m0, Host.addrOf b.k⟩ := by
  let : Host := mkX64HostExt spec lay X hX Lb Rf tp
  obtain ⟨kp, cd, k, ks, ke, hW⟩ := runPlaces (listPlaced_of_file hX hok)
  refine ⟨kp, cd, k, ks, ke, hW, ?_⟩
  intro b x R tb cell off Sw M t V Q eno hk hld hrule P C hMx hRC hdk hge hL hS hSw hv hrate
  exact prove_any_call_refused_of_call (hk ▸ hW) hrule (callOnFile_of_loaded hX hok hld P C hMx) (pathMask_of_file hX hmask hld) hRC hdk hge hL hS hSw hv hrate

/-- **The first call of Prove in a process that loaded a checked file, with any valid input.**
The caller follows the x86-64 System V calling convention: RSP ≡ 8 mod 16 at the entry, DF clear (`_hrule`). -/
theorem prove_any_call_refused_on_loaded_first {spec : X64ElfSpec} {lay : X64ElfLayout} {X : List (FlatSec Instr ConstExpr)} {bs : ByteArray}
    -- Checks on the layout and the file. `hmask`: the value of the path's constant.
    (hX : lay.structuralOkExt spec X = true) {Lb Rf tp} (hok : proverFileOk spec lay X bs = true) (hmask : pathMaskFileOk spec lay X bs = true) :
    letI : Host := mkX64HostExt spec lay X hX Lb Rf tp
    ∃ kp cd k ks ke, RunPlaces kp cd k ks ke ∧ ∀ {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb : BitVec 64} {off Sw : Nat}
      {V : Seen} {Q : Retries b.rt} {eno : BitVec 64}
      -- The call starts at Prove's place.
      (_hk : b.k = kp)
      -- The loader's rule.
      (_hld : BytesLoaded bs b.m0.dmem)
      -- The process at its first call, and the call.
      (_P : ProcessAt proveImageAll execOnly b.σ₀ tb off (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0) (_hF : FirstState proveImageAll tb b.m0.dmem)
      (_hrule : CallRule b.m0)
      (_hP : ProcessStart b.σ₀ tb off b.m0.dmem) (_I : ProveInput b x R)
      -- The library's contracts and the stacks. `hL`: the five functions that ask for random bytes. They may refuse.
      (_hRC : RuntimeContracts b.rt b.rt.budget Sw tb (tb + addrOf workerIdDtpoffLabel) off) (_hdk : ProverX64V3Clmul.DispKit.LibDf b.rt b.rt.budget tb off) (_hge : GetenvDbgProfSpec b.rt b.rt.budget) (_hL : HrkLibc Q b.rt.budget eno V)
      (_hS : max (b.rt.budget + 128448) (2 * b.rt.budget + 9936) ≤ b.S) (_hSw : b.rt.budget + 51888 ≤ Sw)
      -- The input.
      (_hv : ProverAsm.Statement.ValidInput x) (_hrate : x.rho < 2 ^ 32),
      Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧
        (CallEnd Unit b tb off cd (b.rt.budget + 5896) k ks ke (OwnThread tb (tb + addrOf workerIdDtpoffLabel) off) none x (⟨b.m0, Host.addrOf b.k⟩ :: l) ∨ ∃ q, StartRefusedOn b V eno (⟨b.m0, Host.addrOf b.k⟩ :: l) q)) ⟨b.m0, Host.addrOf b.k⟩ := by
  let : Host := mkX64HostExt spec lay X hX Lb Rf tp
  obtain ⟨kp, cd, k, ks, ke, hW⟩ := runPlaces (listPlaced_of_file hX hok)
  refine ⟨kp, cd, k, ks, ke, hW, ?_⟩
  intro b x R tb off Sw V Q eno hk hld P hF hrule hP I hRC hdk hge hL hS hSw hv hrate
  exact prove_any_call_refused_of_call (hk ▸ hW) hrule (callOnFile_first hX hok (hk ▸ hW.prove) hld P hF hP I) (pathMask_of_file hX hmask hld) hRC hdk hge hL hS hSw hv hrate

/-- **`prove_any_call_refused_on_loaded` with no open end** (`CallEndClosed`).
The caller follows the x86-64 System V calling convention: RSP ≡ 8 mod 16 at the entry, DF clear (`_hrule`). -/
theorem prove_any_call_closed_refused_on_loaded {spec : X64ElfSpec} {lay : X64ElfLayout} {X : List (FlatSec Instr ConstExpr)} {bs : ByteArray}
    -- Checks on the layout and the file. `hmask`: the value of the path's constant.
    (hX : lay.structuralOkExt spec X = true) {Lb Rf tp} (hok : proverFileOk spec lay X bs = true) (hmask : pathMaskFileOk spec lay X bs = true) :
    letI : Host := mkX64HostExt spec lay X hX Lb Rf tp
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
  let : Host := mkX64HostExt spec lay X hX Lb Rf tp
  obtain ⟨kp, cd, k, ks, ke, hW⟩ := runPlaces (listPlaced_of_file hX hok)
  refine ⟨kp, cd, k, ks, ke, hW, ?_⟩
  intro b x R tb cell off Sw M t V Q eno hk hld hrule P C hMx hRC hdk hge hL hS hSw hv hrate
  exact prove_any_call_closed_refused_of_call (hk ▸ hW) hrule (callOnFile_of_loaded hX hok hld P C hMx) (pathMask_of_file hX hmask hld) hRC hdk hge hL hS hSw hv hrate

/-- **`prove_any_call_refused_on_loaded_first` with no open end** (`CallEndClosed`).
The caller follows the x86-64 System V calling convention: RSP ≡ 8 mod 16 at the entry, DF clear (`_hrule`). -/
theorem prove_any_call_closed_refused_on_loaded_first {spec : X64ElfSpec} {lay : X64ElfLayout} {X : List (FlatSec Instr ConstExpr)} {bs : ByteArray}
    -- Checks on the layout and the file. `hmask`: the value of the path's constant.
    (hX : lay.structuralOkExt spec X = true) {Lb Rf tp} (hok : proverFileOk spec lay X bs = true) (hmask : pathMaskFileOk spec lay X bs = true) :
    letI : Host := mkX64HostExt spec lay X hX Lb Rf tp
    ∃ kp cd k ks ke, RunPlaces kp cd k ks ke ∧ ∀ {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb : BitVec 64} {off Sw : Nat}
      {V : Seen} {Q : Retries b.rt} {eno : BitVec 64}
      -- The call starts at Prove's place.
      (_hk : b.k = kp)
      -- The loader's rule.
      (_hld : BytesLoaded bs b.m0.dmem)
      -- The process at its first call, and the call.
      (_P : ProcessAt proveImageAll execOnly b.σ₀ tb off (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0) (_hF : FirstState proveImageAll tb b.m0.dmem)
      (_hrule : CallRule b.m0)
      (_hP : ProcessStart b.σ₀ tb off b.m0.dmem) (_I : ProveInput b x R)
      -- The library's contracts and the stacks. `hL`: the five functions that ask for random bytes. They may refuse.
      (_hRC : RuntimeContracts b.rt b.rt.budget Sw tb (tb + addrOf workerIdDtpoffLabel) off) (_hdk : ProverX64V3Clmul.DispKit.LibDf b.rt b.rt.budget tb off) (_hge : GetenvDbgProfSpec b.rt b.rt.budget) (_hL : HrkLibc Q b.rt.budget eno V)
      (_hS : max (b.rt.budget + 128448) (2 * b.rt.budget + 9936) ≤ b.S) (_hSw : b.rt.budget + 51888 ≤ Sw)
      -- The input.
      (_hv : ProverAsm.Statement.ValidInput x) (_hrate : x.rho < 2 ^ 32),
      Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧
        (CallEndClosed Unit b tb off cd (b.rt.budget + 5896) k ks ke (OwnThread tb (tb + addrOf workerIdDtpoffLabel) off) none x (⟨b.m0, Host.addrOf b.k⟩ :: l) ∨ ∃ q, StartRefusedOn b V eno (⟨b.m0, Host.addrOf b.k⟩ :: l) q)) ⟨b.m0, Host.addrOf b.k⟩ := by
  let : Host := mkX64HostExt spec lay X hX Lb Rf tp
  obtain ⟨kp, cd, k, ks, ke, hW⟩ := runPlaces (listPlaced_of_file hX hok)
  refine ⟨kp, cd, k, ks, ke, hW, ?_⟩
  intro b x R tb off Sw V Q eno hk hld P hF hrule hP I hRC hdk hge hL hS hSw hv hrate
  exact prove_any_call_closed_refused_of_call (hk ▸ hW) hrule (callOnFile_first hX hok (hk ▸ hW.prove) hld P hF hP I) (pathMask_of_file hX hmask hld) hRC hdk hge hL hS hSw hv hrate

end

#guard_axioms prove_any_call_refused_of_call
#guard_axioms prove_any_call_refused_on_loaded
#guard_axioms prove_any_call_refused_on_loaded_first
#guard_axioms prove_any_call_closed_refused_of_call
#guard_axioms prove_any_call_closed_refused_on_loaded
#guard_axioms prove_any_call_closed_refused_on_loaded_first

end ProverEnd
