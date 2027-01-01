module

public import ProverX64V3Clmul.Runtime.DispKit.LibDf
public import ProverEnd.AnyCallOnLoaded
public import ProverAsm.Runtime.X64.LoadedAny

/-!
# One call of Prove in a process that loaded a checked file: the places from the file

`prove_any_call_closed_on_block` is `prove_any_call_closed_on_loaded` with less left to the process. The places of the thread-locals and the
`tls_index` words come from the checks on the file (`proverFirstOk`) and from the place of the thread's block (`BlockAt`), at a first and at a later
call. `ProcessHeld` is what stays: the slots, that the statics and the thread-locals are data memory, and that no object is the runtime's, the
heap's or the call's.
-/

namespace ProverEnd

open ProverX64V3Clmul.DispKit (LibDf)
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

public section

/-- **`prove_any_call_closed_on_loaded` with the places from the file**: `ProcessAt` is not a premise.
Limit: the contract of the random keys (`RandomStateMasked`) is a premise. It excludes a refused request for random bytes; coverage of a real process is not established.
`LibDf` stands for `DfKept`: only `bcmp` and the two setups return with the direction flag clear. An assumption on the process.
The caller follows the x86-64 System V calling convention: RSP ≡ 8 mod 16 at the entry, DF clear (`_hrule`). -/
theorem prove_any_call_closed_on_block_libDf {spec : X64ElfSpec} {lay : X64ElfLayout} {X : List (FlatSec Instr ConstExpr)} {bs : ByteArray}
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
      (_hrule : CallRule b.m0)
      (_P : ProcessHeld proveImageAll execOnly b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0) (_C : CallRest b x R tb cell off M t)
      (_hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q)
      -- The library's contracts and the stacks.
      (_hRC : RuntimeContracts b.rt b.rt.budget Sw tb cell off) (_hdk : LibDf b.rt b.rt.budget tb off) (_hge : GetenvDbgProfSpec b.rt b.rt.budget)
      (_hS : max (b.rt.budget + 128448) (2 * b.rt.budget + 9936) ≤ b.S) (_hSw : b.rt.budget + 51888 ≤ Sw)
      -- The random keys, for memory with the path's constant.
      (_hrk : RandomStateMasked b.rt (b.S - ProverX64V3Clmul.Shim.StartK.fsz) (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
      -- The input.
      (_hv : ProverAsm.Statement.ValidInput x) (_hrate : x.rho < 2 ^ 32),
      Eventually (step1 Host.exe) (fun st ↦ ∃ l, Steps ⟨b.m0, Host.addrOf b.k⟩ l st ∧
        CallEndClosed Unit b tb off cd (b.rt.budget + 5896) k ks ke M t x (⟨b.m0, Host.addrOf b.k⟩ :: l)) ⟨b.m0, Host.addrOf b.k⟩ := by
  let : Host := mkX64HostExt spec lay X hX
  obtain ⟨kp, cd, k, ks, ke, hW, H⟩ := prove_any_call_closed_on_loaded_libDf hX hok
  refine ⟨kp, cd, k, ks, ke, hW, ?_⟩
  intro b x R tb blk cell Sw M t hk hld hB htb hrule P C hMx hRC hdk hge hS hSw hrk hv hrate
  subst htb
  exact H hk hld hrule (processAt_any hX hfst hoff hB hld P) C hMx hRC hdk hge hS hSw hrk hv hrate

/-- `prove_any_call_closed_on_block_libDf`, on a host where every step keeps the direction flag.
The caller follows the x86-64 System V calling convention: RSP ≡ 8 mod 16 at the entry, DF clear (`_hrule`). -/
theorem prove_any_call_closed_on_block {spec : X64ElfSpec} {lay : X64ElfLayout} {X : List (FlatSec Instr ConstExpr)} {bs : ByteArray}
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
      (_hrule : CallRule b.m0)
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
  obtain ⟨kp, cd, k, ks, ke, hW, H⟩ := prove_any_call_closed_on_block_libDf hX hok hfst hoff
  refine ⟨kp, cd, k, ks, ke, hW, ?_⟩
  intro b x R tb blk cell Sw M t hk hld hB htb hrule P C hMx hRC hdk hge hS hSw hrk hv hrate
  exact H hk hld hB htb hrule P C hMx hRC (.of_contracts hdk hRC) hge hS hSw hrk hv hrate

end

#guard_axioms prove_any_call_closed_on_block_libDf
#guard_axioms prove_any_call_closed_on_block

end ProverEnd
