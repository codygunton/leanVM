import ProverAsm.Layout.X64.Build.FirstPowersTarget
import ProverAsm.Layout.X64.Build.S2Run
import ProverAsm.Layout.X64.Build.D2.Site
import ProverAsm.Layout.X64.Build.S3.Fail
import ProverX64V3Clmul.Execute.SegRun.Top.FinCalls
import ProverAsm.Heavy

/-!
# C7.03: the carve and the pad tail, 339 to 1552

- `CarveAndPad`: the pad tail's dispatch (D2), from S2's end at 1038 to 1552; `D2.d2_run` proves it.
- `AllocatedWindows`: S2 and D2 together, from the powers' return at 339 to 1552, or a failed allocation; `s2_run` then `D2.d2_run`.
-/

namespace Deployment.C7.Target

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Contract.Layout ProverAsm.Layout.X64.Build
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
local notation "code" => ProverX64V3Clmul.Prove.CpuProveExecution.code

/-- C7.03, the pad tail's dispatch (D2) of `witness::split_stack`, from S2's end at 1038
to the post-padding cut 1552. From `BuildPre` at 118, a state at `c1038` with S2's
facts (`AtB … c1038 (PE …)`: the carve's windows and `placed`, `q`'s rest at ghosts
182/183, the runtime along the fragment `PastAt`) reaches `c1552` with `splitStack`'s
buffers and windows, `q`'s rest zeroed (`D2.EndAt`: `PSk`). The host places the split-stack
closure and the build's other callees, under the runtime's contracts (`BuildCalls`:
`memset`'s, `drain`'s on the machine), with the build's stack. No stop. -/
def CarveAndPad [Host] (rt : Runtime) (S Sw : Nat) (pool wp cell tb : BitVec 64) : Prop :=
  ∀ k, Placed code k → ∀ σ T sc a m₀,
    BuildCalls rt Sw tb cell sc.off → BuildStack rt S →
    BuildPre rt S σ T pool wp cell tb sc proveBuildLoc a m₀ →
    ∀ g st, AtB k σ T sc a (tb + addrOf inTaskDtpoffLabel) m₀ c1038
        (PE rt S σ T pool wp cell sc a k tb (tb + addrOf inTaskDtpoffLabel) m₀) g st →
      Eventually (step1 Host.exe)
        (fun st2 => D2.EndAt none rt S σ T pool wp cell sc a k tb m₀ st2) st

/-- C7.03, the allocation/cut supplier: from the powers' return at 339 (`split_stack`'s
start) to the post-padding cut 1552, S2 and D2 together. The state at 339 is the one
the build's front leaves (`AtB … c339 (PF …)`: the start's ghosts, the runtime along the
fragment, `g_powers`' buffer holding the powers, `Done`). At 1552:
`D2.EndAt` (`splitStack`'s buffers and windows on `bufs0` of the rounded allocation
`committedLen`, `q`'s rest zeroed), or a failed `Vec` allocation (`FailStop`): with the
arguments' facts that refute the build's panics (`StopFacts`), that is the one stop from 118 to 1856.
The host places the build's callees under the runtime's contracts (`BuildCalls`). -/
def AllocatedWindows [Host] (rt : Runtime) (S Sw : Nat) (pool wp cell tb : BitVec 64) : Prop :=
  ∀ k, Placed code k → ∀ σ T sc a m₀,
    BuildCalls rt Sw tb cell sc.off → BuildStack rt S → StopFacts a →
    BuildPre rt S σ T pool wp cell tb sc proveBuildLoc a m₀ →
    ∀ g st, AtB k σ T sc a (tb + addrOf inTaskDtpoffLabel) m₀ c339
        (PF rt S σ T pool wp cell sc a k tb (tb + addrOf inTaskDtpoffLabel) m₀) g st →
      Eventually (step1 Host.exe)
        (fun st2 => D2.EndAt none rt S σ T pool wp cell sc a k tb m₀ st2 ∨ FailStop st2) st

theorem CarveAndPad_holds [Host] (rt : Runtime) (S Sw : Nat) (pool wp cell tb : BitVec 64) :
    CarveAndPad rt S Sw pool wp cell tb := by
  intro k hp σ T sc a m₀ B BS h g st hA
  obtain ⟨kt, kj, kR, kL, kn, kc, km, kr, kf, kb, kl, hcb, -⟩ :=
    (ProverAsm.Contract.Prove.PlacedCode.runCode B.code.list B.code.more hp).build
  obtain ⟨_, _, _, _, hms, -⟩ := B.contracts.1
  have hw := B.worker
  have hs := BS.drain
  have e2 : drainFrame = 128 := rfl
  exact D2.d2_run hp.but hcb.padTail (BuildPre.held h).1 (Sr := rt.budget) (by omega) hms
    (B.drain (rt.budget + 48) (by omega) (by omega)) (by omega) (by omega) hA

#guard_axioms CarveAndPad_holds

theorem AllocatedWindows_holds [Host] (rt : Runtime) (S Sw : Nat) (pool wp cell tb : BitVec 64) :
    AllocatedWindows rt S Sw pool wp cell tb := by
  intro k hp σ T sc a m₀ B BS hf h g st hA
  obtain ⟨kt, kj, kR, kL, kn, kc, km, kr, kf, kb, kl, hcb, hc⟩ :=
    (ProverAsm.Contract.Prove.PlacedCode.runCode B.code.list B.code.more hp).build
  obtain ⟨_, _, _, _, hms, _, hmal, hcal, hre, hpos, hfree, _, htls, hplt, -⟩ := B.contracts.1
  have hw := B.worker
  have hs := BS.drain
  have hl := BS.lanes
  have e2 : drainFrame = 128 := rfl
  have e3 : ProverAsm.Statement.Keccak.linearStack = 40984 := rfl
  have := StopOk.failStop hf
  obtain ⟨Sl, hSl⟩ : ∃ Sl, Sl = max rt.budget (max 744 ProverAsm.Statement.Keccak.linearStack) := ⟨_, rfl⟩
  have h1 : rt.budget ≤ Sl := by omega
  refine (s2_run (Stp := FailStop) (Sr := Sl + 1400) (Ss := 13696) hp.but (BuildPre.held h).1 (by omega)
    (by omega) (hmal.up (by omega))
    (B.rustAlloc.up (by omega)) (hfree.up (by omega))
    (.of_placed hc.reserve hc.grow (hmal.up h1) (hre.up h1) (by omega)) (.of_placed hc.sort (Nat.le_refl _)) hA).bind
    fun _ hx ↦ ?_
  rcases hx with ⟨_, hB⟩ | hx
  · exact (D2.d2_run hp.but hcb.padTail (BuildPre.held h).1 (Sr := rt.budget) (by omega) hms
      (B.drain (rt.budget + 48) (by omega) (by omega)) (by omega) (by omega) hB).mono fun _ hy ↦ .inl hy
  · exact .done _ (.inr hx)

#guard_axioms AllocatedWindows_holds

end Deployment.C7.Target
