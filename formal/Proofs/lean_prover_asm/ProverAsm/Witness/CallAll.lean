module

public import ProverAsm.Witness.CallPremises
public import ProverAsm.Witness.CallJoin
public import ProverX64V3Clmul.Execute.ExecOnce.ProveStacks
public import ProverX64V3Clmul.Execute.ExecOnce.ProvePackets
import ProverAsm.Heavy

/-!
# All premises of the published run at a warm call, together

`Premises`: the premises of `prove_published_refused_cause`, but for the facts on the replay, which the executor's run
gives. `Premises.published`: main's `prove_published` takes them, with the contract of `start` in the place of `keys` and
`mask`. `all_premises`: they hold together on the host of all pinned functions, from

- a state with `StateSide`, and
- `GetrandomSyscallSpec`, the contract of `syscall` for the random keys.

**What this shows, and what it does not.** The premises do not exclude each other at one modeled state, for a warm call.
The library is a witness's, not glibc. The contract of `POOL`'s setup is empty for this runtime, `TOPOLOGY`'s setup
stops on this host when it is fresh, and `drain` is run by one thread. So nothing here speaks of a cold run. No theorem
here says that the call returns.
-/

namespace ProverAsm.Witness.CallAll

open NativeRustcX64 NativeRustc.ElfWitness ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced)
open ProverAsm.Runtime.LibcWitness (wrt againE seenE bumpW)
open ProverAsm.Statement.Commit.X64 (InRegions)
open ProverAsm.Witness.EntryProve ProverAsm.Witness.CallJoin
open ProverX64V3Clmul.Execute ProverX64V3Clmul.Execute.ExecOnce

public section

-- other modules have instances of `Labels` too
attribute [local instance high] instLabelsOfHost

/-- **The premises of `prove_published_refused_cause`** at the entry `b` with the input `x`. -/
structure Premises [Host] (b : ProverX64V3Clmul.Shim.Ctx) (x : ProverAsm.Statement.Input) (R M : BitVec 64 → Prop)
    (t : Option ProverX64V3Clmul.Hints.GPowHdr) (tb cell e : BitVec 64) (off cd S Sc Sw : Nat) (Q : Retries b.rt)
    (V : Seen) : Prop where
  list : ListPlaced
  more : MorePlaced
  prove : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k
  execution : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd
  link : BuildRunLink
  secs : ∃ szs secs p q v, LayoutSecs szs secs p q v
  exec : ExecLink
  objects : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0
  tables : addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel ≠ 0
  library : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb cell off
  getenv : GetenvDbgProfSpec b.rt b.rt.budget
  keys : HrkLibc Q b.rt.budget e V
  stack1 : b.rt.budget + 6128 ≤ Sc
  stack2 : Sc + SegRun.workerFrame ≤ Sw
  stack3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame
  legal : LegalCall b x R tb cell off M t
  kept : ∀ q, M q → ¬ InRegions execOnly.readOnly q
  mask : PathMaskAt b.m0.dmem
  valid : ProverAsm.Statement.ValidInput x
  rate : 1 ≤ x.rho ∧ x.rho ≤ 4
  halts : ∃ ex, LeanVM.Prover.Exec.execute x.prog x.input x.adv = .ok ex

/-- **The published run from these premises**, with the contract of `start` and the facts on the replay. -/
theorem Premises.published [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R M : BitVec 64 → Prop}
    {t : Option ProverX64V3Clmul.Hints.GPowHdr} {tb cell e : BitVec 64} {off cd S Sc Sw : Nat} {Q : Retries b.rt}
    {V : Seen} (P : Premises b x R M t tb cell e off cd S Sc Sw Q V) {Block : Type}
    {C₀ : ProverAsm.Model.Orch.Callees (ProverAsm.Model.End.EntryTypes ProverAsm.Contract.Prove.RunTrace Block)}
    (hstart : ProverX64V3Clmul.Shim.StartK.StartSpecAlloc ProverAsm.Model.End.Repr.shimRepr b.rt b.S
      (ProverAsm.Statement.TranscriptTier.InRegions (ProverX64V3Clmul.Shim.StartK.startWrites tb)) tb)
    {ex : LeanVM.Semantics.Execution x.prog} (hex : LeanVM.Prover.Exec.execute x.prog x.input x.adv = .ok ex)
    (Rp : ProverAsm.Model.End.ReplayFacts x.prog x.input ex)
    (hparts : ProverAsm.Contract.Prove.ReplayParts x.prog x.input x.adv ex Rp.steps) :
    Eventually (step1 Host.exe) (PublishedEnd C₀ b tb cell off cd S (callMem tb M t) x Rp) ⟨b.m0, Host.addrOf b.k⟩ := by
  obtain ⟨_, _, _, _, _, E⟩ := P.secs
  exact prove_published P.list P.more P.prove P.execution P.link E P.exec P.objects P.library P.getenv P.stack1 P.stack2
    P.stack3 P.legal P.kept P.valid P.rate hstart hex Rp hparts

attribute [local instance] Place.All.host

/-- **All premises hold together**, from a state with `StateSide` and `syscall`'s contract for the random keys. -/
theorem all_premises {b : ProverX64V3Clmul.Shim.Ctx} {R M : BitVec 64 → Prop}
    {t : Option ProverX64V3Clmul.Hints.GPowHdr} (h : StateSide b R M t (PlaceCells.startOf Place.All.cellsAt))
    (hs : GetrandomSyscallSpec (againE (pooled (wrt 1088))) 1088 bumpW seenE.syscall) :
    ∃ cd S Sc Sw, ∃ Q : Retries b.rt, Premises b EntryLoaded.wInput R M t tbP (tbP + addrOf workerIdDtpoffLabel) bumpW
      (PlaceCells.startOf Place.All.cellsAt scratchDtpoffLabel) cd S Sc Sw Q seenE := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have C := CallPremises.code_side
  obtain ⟨v, r, x⟩ := CallPremises.input_side
  obtain ⟨cd, hcd⟩ := C.execution
  obtain ⟨k, m0, rt, Sb, σ, buf, cap⟩ := b
  obtain rfl : rt = pooled (wrt 1088) := h2
  have B := proveLibrary_of_stacks (Sw := 1088 + 51888) (C.runtime (1088 + 51888)
    (PlaceCells.startOf Place.All.cellsAt scratchDtpoffLabel)) C.df h3 (Nat.le_refl _)
  obtain ⟨Sc, B, s1, s2, s3⟩ := B
  exact ⟨cd, _, Sc, 1088 + 51888, againE _, C.list, C.more, h1, hcd, C.link, C.secs, C.exec, h5, C.tables, B, C.getenv,
    CallCode.host_keys 1088 1088 hs, s1, s2, s3, h4, h6, h7, v, r, x⟩

end

#guard_axioms Premises.published
#guard_axioms all_premises

end ProverAsm.Witness.CallAll
