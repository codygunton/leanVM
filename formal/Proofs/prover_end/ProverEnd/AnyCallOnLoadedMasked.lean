module

public import ProverEnd.AnyCallOnBlock

/-!
# One call of Prove, for any valid input, in a process that loaded a checked file: the random keys for memory with the path's constant

The theorems of `AnyCallOnLoaded.lean` and `AnyCallOnBlock.lean` ask `RandomStateSpec`, the keys from every memory that its precondition allows. From memory without the 16 bytes at
`.LCPI1124_0` the pinned code panics (`RandomStateFalse.not_randomStateSpec`), so no host meets it. Each theorem here, with `_masked`, has the same conclusion and asks the keys only of
memory with those bytes (`RandomStateMasked`). `start`'s contract is asked at Prove's one call (`startEnds_masked`), where the bytes come from Prove's image in memory.
-/

namespace ProverEnd

open NativeRustcX64 NativeRustcX64.BinaryBridge LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Runtime ProverAsm.Runtime.X64 ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced)
open ProverAsm.Model.End (EntryTypes)
open ProverAsm.Model.Orch (Callees)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverX64V3Clmul.Execute ProverX64V3Clmul.Execute.ExecOnce
open ProverX64V3Clmul.DispKit (Steps)
open ProverX64V3Clmul.Shim.StartK (RandomStateMasked startWrites)

-- a witness in the imports has a concrete `Host`; these theorems are for every host and for every layout
set_option linter.concreteInstances false

public section

section
variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw cd k ks ke : Nat}
  {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr}

/-- **`prove_any_call_of_call` with the random keys for memory with the path's constant.** -/
theorem prove_any_call_of_call_masked (W : RunPlaces b.k cd k ks ke) (F : CallOnFile b x R tb cell off M t)
    (hRC : RuntimeContracts b.rt b.rt.budget Sw tb cell off) (hdk : DfKept) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (hS : max (b.rt.budget + 128448) (2 * b.rt.budget + 9936) ≤ b.S) (hSw : b.rt.budget + 51888 ≤ Sw)
    (hrk : RandomStateMasked b.rt (b.S - ProverX64V3Clmul.Shim.StartK.fsz) (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    (hv : ProverAsm.Statement.ValidInput x) (hrate : x.rho < 2 ^ 32) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧
      CallEnd Unit b tb off cd (b.rt.budget + 5896) k ks ke M t x (⟨b.m0, Host.addrOf b.k⟩ :: l)) ⟨b.m0, Host.addrOf b.k⟩ := by
  obtain ⟨_, _, _, _, _, E⟩ := F.secs
  exact prove_any_call_masked F.list F.more W.prove W.execution W.once W.segments W.walk F.link E F.exec F.objects F.tables hRC hdk hge hrk hS hSw F.legal F.apart hv hrate

/-- **`prove_any_call_closed_of_call` with the random keys for memory with the path's constant.** -/
theorem prove_any_call_closed_of_call_masked (W : RunPlaces b.k cd k ks ke) (F : CallOnFile b x R tb cell off M t)
    (hRC : RuntimeContracts b.rt b.rt.budget Sw tb cell off) (hdk : DfKept) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (hS : max (b.rt.budget + 128448) (2 * b.rt.budget + 9936) ≤ b.S) (hSw : b.rt.budget + 51888 ≤ Sw)
    (hrk : RandomStateMasked b.rt (b.S - ProverX64V3Clmul.Shim.StartK.fsz) (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    (hv : ProverAsm.Statement.ValidInput x) (hrate : x.rho < 2 ^ 32) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧
      CallEndClosed Unit b tb off cd (b.rt.budget + 5896) k ks ke M t x (⟨b.m0, Host.addrOf b.k⟩ :: l)) ⟨b.m0, Host.addrOf b.k⟩ := by
  obtain ⟨_, _, _, _, _, E⟩ := F.secs
  exact prove_any_call_closed_masked F.list F.more W.prove W.execution W.once W.segments W.walk F.link E F.exec F.objects F.tables hRC hdk hge hrk hS hSw F.legal F.apart hv hrate

end

/-- **`prove_any_call_on_loaded` with the random keys for memory with the path's constant.** -/
theorem prove_any_call_on_loaded_masked {spec : X64ElfSpec} {lay : X64ElfLayout} {X : List (FlatSec Instr ConstExpr)} {bs : ByteArray}
    -- Checks on the layout and the file.
    (hX : lay.structuralOkExt spec X = true) (hok : proverFileOk spec lay X bs = true) :
    letI : Host := mkX64HostExt spec lay X hX
    ∃ kp cd k ks ke, RunPlaces kp cd k ks ke ∧ ∀ {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw : Nat} {M : BitVec 64 → Prop}
      {t : Option ProverX64V3Clmul.Hints.GPowHdr}
      -- The call starts at Prove's place.
      (_hk : b.k = kp)
      -- The loader's rule.
      (_hld : BytesLoaded bs b.m0.dmem)
      -- The process and the call. `hMx`: the memory of an earlier call.
      (_P : ProcessAt proveImageAll execOnly b.σ₀ tb off (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0) (_C : CallRest b x R tb cell off M t)
      (_hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q)
      -- The library's contracts and the stacks.
      (_hRC : RuntimeContracts b.rt b.rt.budget Sw tb cell off) (_hdk : DfKept) (_hge : GetenvDbgProfSpec b.rt b.rt.budget)
      (_hS : max (b.rt.budget + 128448) (2 * b.rt.budget + 9936) ≤ b.S) (_hSw : b.rt.budget + 51888 ≤ Sw)
      -- The random keys, for memory with the path's constant.
      (_hrk : RandomStateMasked b.rt (b.S - ProverX64V3Clmul.Shim.StartK.fsz) (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
      -- The input.
      (_hv : ProverAsm.Statement.ValidInput x) (_hrate : x.rho < 2 ^ 32),
      Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧
        CallEnd Unit b tb off cd (b.rt.budget + 5896) k ks ke M t x (⟨b.m0, Host.addrOf b.k⟩ :: l)) ⟨b.m0, Host.addrOf b.k⟩ := by
  let : Host := mkX64HostExt spec lay X hX
  obtain ⟨kp, cd, k, ks, ke, hW⟩ := runPlaces (listPlaced_of_file hX hok)
  refine ⟨kp, cd, k, ks, ke, hW, ?_⟩
  intro b x R tb cell off Sw M t hk hld P C hMx hRC hdk hge hS hSw hrk hv hrate
  exact prove_any_call_of_call_masked (hk ▸ hW) (callOnFile_of_loaded hX hok hld P C hMx) hRC hdk hge hS hSw hrk hv hrate

/-- **`prove_any_call_on_loaded_first` with the random keys for memory with the path's constant.** -/
theorem prove_any_call_on_loaded_first_masked {spec : X64ElfSpec} {lay : X64ElfLayout} {X : List (FlatSec Instr ConstExpr)} {bs : ByteArray}
    -- Checks on the layout and the file.
    (hX : lay.structuralOkExt spec X = true) (hok : proverFileOk spec lay X bs = true) :
    letI : Host := mkX64HostExt spec lay X hX
    ∃ kp cd k ks ke, RunPlaces kp cd k ks ke ∧ ∀ {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb : BitVec 64} {off Sw : Nat}
      -- The call starts at Prove's place.
      (_hk : b.k = kp)
      -- The loader's rule.
      (_hld : BytesLoaded bs b.m0.dmem)
      -- The process at its first call, and the call.
      (_P : ProcessAt proveImageAll execOnly b.σ₀ tb off (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0) (_hF : FirstState proveImageAll tb b.m0.dmem)
      (_hP : ProcessStart b.σ₀ tb off b.m0.dmem) (_I : ProveInput b x R)
      -- The library's contracts and the stacks.
      (_hRC : RuntimeContracts b.rt b.rt.budget Sw tb (tb + addrOf workerIdDtpoffLabel) off) (_hdk : DfKept) (_hge : GetenvDbgProfSpec b.rt b.rt.budget)
      (_hS : max (b.rt.budget + 128448) (2 * b.rt.budget + 9936) ≤ b.S) (_hSw : b.rt.budget + 51888 ≤ Sw)
      -- The random keys, for memory with the path's constant.
      (_hrk : RandomStateMasked b.rt (b.S - ProverX64V3Clmul.Shim.StartK.fsz) (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
      -- The input.
      (_hv : ProverAsm.Statement.ValidInput x) (_hrate : x.rho < 2 ^ 32),
      Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧
        CallEnd Unit b tb off cd (b.rt.budget + 5896) k ks ke (OwnThread tb (tb + addrOf workerIdDtpoffLabel) off) none x (⟨b.m0, Host.addrOf b.k⟩ :: l)) ⟨b.m0, Host.addrOf b.k⟩ := by
  let : Host := mkX64HostExt spec lay X hX
  obtain ⟨kp, cd, k, ks, ke, hW⟩ := runPlaces (listPlaced_of_file hX hok)
  refine ⟨kp, cd, k, ks, ke, hW, ?_⟩
  intro b x R tb off Sw hk hld P hF hP I hRC hdk hge hS hSw hrk hv hrate
  exact prove_any_call_of_call_masked (hk ▸ hW) (callOnFile_first hX hok (hk ▸ hW.prove) hld P hF hP I) hRC hdk hge hS hSw hrk hv hrate

/-- **`prove_any_call_closed_on_loaded` with the random keys for memory with the path's constant.** -/
theorem prove_any_call_closed_on_loaded_masked {spec : X64ElfSpec} {lay : X64ElfLayout} {X : List (FlatSec Instr ConstExpr)} {bs : ByteArray}
    -- Checks on the layout and the file.
    (hX : lay.structuralOkExt spec X = true) (hok : proverFileOk spec lay X bs = true) :
    letI : Host := mkX64HostExt spec lay X hX
    ∃ kp cd k ks ke, RunPlaces kp cd k ks ke ∧ ∀ {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb cell : BitVec 64} {off Sw : Nat} {M : BitVec 64 → Prop}
      {t : Option ProverX64V3Clmul.Hints.GPowHdr}
      -- The call starts at Prove's place.
      (_hk : b.k = kp)
      -- The loader's rule.
      (_hld : BytesLoaded bs b.m0.dmem)
      -- The process and the call. `hMx`: the memory of an earlier call.
      (_P : ProcessAt proveImageAll execOnly b.σ₀ tb off (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0) (_C : CallRest b x R tb cell off M t)
      (_hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q)
      -- The library's contracts and the stacks.
      (_hRC : RuntimeContracts b.rt b.rt.budget Sw tb cell off) (_hdk : DfKept) (_hge : GetenvDbgProfSpec b.rt b.rt.budget)
      (_hS : max (b.rt.budget + 128448) (2 * b.rt.budget + 9936) ≤ b.S) (_hSw : b.rt.budget + 51888 ≤ Sw)
      -- The random keys, for memory with the path's constant.
      (_hrk : RandomStateMasked b.rt (b.S - ProverX64V3Clmul.Shim.StartK.fsz) (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
      -- The input.
      (_hv : ProverAsm.Statement.ValidInput x) (_hrate : x.rho < 2 ^ 32),
      Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧
        CallEndClosed Unit b tb off cd (b.rt.budget + 5896) k ks ke M t x (⟨b.m0, Host.addrOf b.k⟩ :: l)) ⟨b.m0, Host.addrOf b.k⟩ := by
  let : Host := mkX64HostExt spec lay X hX
  obtain ⟨kp, cd, k, ks, ke, hW⟩ := runPlaces (listPlaced_of_file hX hok)
  refine ⟨kp, cd, k, ks, ke, hW, ?_⟩
  intro b x R tb cell off Sw M t hk hld P C hMx hRC hdk hge hS hSw hrk hv hrate
  exact prove_any_call_closed_of_call_masked (hk ▸ hW) (callOnFile_of_loaded hX hok hld P C hMx) hRC hdk hge hS hSw hrk hv hrate

/-- **`prove_any_call_closed_on_loaded_first` with the random keys for memory with the path's constant.** -/
theorem prove_any_call_closed_on_loaded_first_masked {spec : X64ElfSpec} {lay : X64ElfLayout} {X : List (FlatSec Instr ConstExpr)} {bs : ByteArray}
    -- Checks on the layout and the file.
    (hX : lay.structuralOkExt spec X = true) (hok : proverFileOk spec lay X bs = true) :
    letI : Host := mkX64HostExt spec lay X hX
    ∃ kp cd k ks ke, RunPlaces kp cd k ks ke ∧ ∀ {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb : BitVec 64} {off Sw : Nat}
      -- The call starts at Prove's place.
      (_hk : b.k = kp)
      -- The loader's rule.
      (_hld : BytesLoaded bs b.m0.dmem)
      -- The process at its first call, and the call.
      (_P : ProcessAt proveImageAll execOnly b.σ₀ tb off (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0) (_hF : FirstState proveImageAll tb b.m0.dmem)
      (_hP : ProcessStart b.σ₀ tb off b.m0.dmem) (_I : ProveInput b x R)
      -- The library's contracts and the stacks.
      (_hRC : RuntimeContracts b.rt b.rt.budget Sw tb (tb + addrOf workerIdDtpoffLabel) off) (_hdk : DfKept) (_hge : GetenvDbgProfSpec b.rt b.rt.budget)
      (_hS : max (b.rt.budget + 128448) (2 * b.rt.budget + 9936) ≤ b.S) (_hSw : b.rt.budget + 51888 ≤ Sw)
      -- The random keys, for memory with the path's constant.
      (_hrk : RandomStateMasked b.rt (b.S - ProverX64V3Clmul.Shim.StartK.fsz) (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
      -- The input.
      (_hv : ProverAsm.Statement.ValidInput x) (_hrate : x.rho < 2 ^ 32),
      Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧
        CallEndClosed Unit b tb off cd (b.rt.budget + 5896) k ks ke (OwnThread tb (tb + addrOf workerIdDtpoffLabel) off) none x (⟨b.m0, Host.addrOf b.k⟩ :: l)) ⟨b.m0, Host.addrOf b.k⟩ := by
  let : Host := mkX64HostExt spec lay X hX
  obtain ⟨kp, cd, k, ks, ke, hW⟩ := runPlaces (listPlaced_of_file hX hok)
  refine ⟨kp, cd, k, ks, ke, hW, ?_⟩
  intro b x R tb off Sw hk hld P hF hP I hRC hdk hge hS hSw hrk hv hrate
  exact prove_any_call_closed_of_call_masked (hk ▸ hW) (callOnFile_first hX hok (hk ▸ hW.prove) hld P hF hP I) hRC hdk hge hS hSw hrk hv hrate

/-- **`prove_any_call_closed_on_block` with the random keys for memory with the path's constant.** -/
theorem prove_any_call_closed_on_block_masked {spec : X64ElfSpec} {lay : X64ElfLayout} {X : List (FlatSec Instr ConstExpr)} {bs : ByteArray}
    {kt size top off : Nat}
    -- Checks on the layout and the file.
    (hX : lay.structuralOkExt spec X = true) (hok : proverFileOk spec lay X bs = true)
    (hfst : proverFirstOk spec lay X bs kt size top = true) (hoff : layoutAddr spec lay X scratchDtpoffLabel = some off) :
    letI : Host := mkX64HostExt spec lay X hX
    ∃ kp cd k ks ke, RunPlaces kp cd k ks ke ∧ ∀ {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop} {tb blk cell : BitVec 64} {Sw : Nat} {M : BitVec 64 → Prop}
      {t : Option ProverX64V3Clmul.Hints.GPowHdr}
      -- The call starts at Prove's place.
      (_hk : b.k = kp)
      -- The loader's rule.
      (_hld : BytesLoaded bs b.m0.dmem)
      -- The process and the call. `hMx`: the memory of an earlier call.
      (_hB : BlockAt blk size top) (_htb : tb = blk + BitVec.ofNat 64 kt)
      (_P : ProcessHeld proveImageAll execOnly b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0) (_C : CallRest b x R tb cell off M t)
      (_hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q)
      -- The library's contracts and the stacks.
      (_hRC : RuntimeContracts b.rt b.rt.budget Sw tb cell off) (_hdk : DfKept) (_hge : GetenvDbgProfSpec b.rt b.rt.budget)
      (_hS : max (b.rt.budget + 128448) (2 * b.rt.budget + 9936) ≤ b.S) (_hSw : b.rt.budget + 51888 ≤ Sw)
      -- The random keys, for memory with the path's constant.
      (_hrk : RandomStateMasked b.rt (b.S - ProverX64V3Clmul.Shim.StartK.fsz) (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
      -- The input.
      (_hv : ProverAsm.Statement.ValidInput x) (_hrate : x.rho < 2 ^ 32),
      Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧
        CallEndClosed Unit b tb off cd (b.rt.budget + 5896) k ks ke M t x (⟨b.m0, Host.addrOf b.k⟩ :: l)) ⟨b.m0, Host.addrOf b.k⟩ := by
  let : Host := mkX64HostExt spec lay X hX
  obtain ⟨kp, cd, k, ks, ke, hW, H⟩ := prove_any_call_closed_on_loaded_masked hX hok
  refine ⟨kp, cd, k, ks, ke, hW, ?_⟩
  intro b x R tb blk cell Sw M t hk hld hB htb P C hMx hRC hdk hge hS hSw hrk hv hrate
  subst htb
  exact H hk hld (processAt_any hX hfst hoff hB hld P) C hMx hRC hdk hge hS hSw hrk hv hrate

end

#guard_axioms prove_any_call_of_call_masked
#guard_axioms prove_any_call_closed_of_call_masked
#guard_axioms prove_any_call_on_loaded_masked
#guard_axioms prove_any_call_on_loaded_first_masked
#guard_axioms prove_any_call_closed_on_loaded_masked
#guard_axioms prove_any_call_closed_on_loaded_first_masked
#guard_axioms prove_any_call_closed_on_block_masked

end ProverEnd
