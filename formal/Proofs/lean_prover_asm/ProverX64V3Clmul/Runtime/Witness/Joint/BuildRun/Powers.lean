import ProverX64V3Clmul.Runtime.Witness.Joint.BuildRun.Ready
import ProverAsm.Layout.X64.Build.FirstPowersTarget

/-!
# C7.02: the start at 118 holds, and `FirstPowers` applies there

`c702_ready`: on the model host `host2`, where the library is code, at the state of `build_premises_run` (a ready pool of two threads, the second worker in the runtime's state) every premise of `FirstPowers` holds
together: the placed code, `BuildCalls`, `BuildStack`, the stops' bounds, `StopFacts`, and `StartAt118` on its ready route. The theorem is applied there: the run from 118 reaches 339, or a failed allocation.

`StartAt118` asks the frame's regions and the route's clause. The frame's `FragmentFrame` is that of `BuildPre` for fewer regions (`fragmentFrame_sub`).
-/

namespace ProverX64V3Clmul.Runtime.Witness.BuildRun

open NativeRustcX64 ProverAsm.Runtime LeanVM.Prover LeanVM.Semantics LeanVM.Extraction
open ProverAsm.Runtime.LibcWitness (wrt)
open ProverAsm.Contract.Layout ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Layout.X64.Build
open Deployment.C7.Target (BuildCalls BuildStack StartAt118 FirstPowers_holds At339)

/-- **`FragmentFrame` for fewer regions.** -/
theorem fragmentFrame_sub [Kraken.Labels] {σ : RtState} {pool wp cell : BitVec 64} {T : Nat} {sc : Scratches} {S size : Nat} {rs rs' : List (BitVec 64 × Nat)} {m : MachineData}
    {ro : List (BitVec 64 × Nat)} (h : FragmentFrame σ pool wp cell T sc S size rs m ro) (hs : ∀ r ∈ rs', r ∈ rs) : FragmentFrame σ pool wp cell T sc S size rs' m ro := by
  obtain ⟨h1, h2, h3, h4, ⟨s1, s2, s3, s4, s5, s6⟩, h6, h7, h8⟩ := h
  have hs' : ∀ r ∈ (rspOf m - BitVec.ofNat 64 8, size + 8) :: rs', r ∈ (rspOf m - BitVec.ofNat 64 8, size + 8) :: rs := fun r hr =>
    (List.mem_cons.mp hr).elim (fun e => e ▸ List.mem_cons_self) fun hr => List.mem_cons_of_mem _ (hs r hr)
  refine ⟨h1, h2, h3, h4, ⟨s1, s2, s3, fun q hq => ?_, fun hT q hq => ?_, s6⟩, h6, h7, h8⟩
  · obtain ⟨a, b, c, d⟩ := s4 q hq
    refine ⟨a, b, c, fun ⟨r, hr, hin⟩ => d ⟨r, ?_, hin⟩⟩
    exact (List.mem_append.mp hr).elim (List.mem_append_left _) fun hr => List.mem_append_right _ (hs' r hr)
  · obtain ⟨a, b, c, d, e⟩ := s5 hT q hq
    exact ⟨a, b, c, d, fun r hr hin => e r (hs' r hr) hin⟩

section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {T : Nat} {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m : MachineData}

/-- **`StartAt118`, ready route**, from `BuildPre`. -/
theorem startAt118_of_pre (I : Image) (line : BitVec 64 × Nat) (n : Nat) (h : BuildPre rt S σ T pool wp cell tb sc proveBuildLoc a m) :
    StartAt118 I rt S T pool wp cell tb sc line σ a n m := by
  have h' := h
  obtain ⟨hdf, h16, hF, hrt, hp, hlive, h1, h2, h3, hAt, -⟩ := h
  refine ⟨hAt, hlive, hdf, h16, hrt, fragmentFrame_sub hF fun r hr => ?_, .inl h'⟩
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hr)))))

end

section
variable [Host] {rt : Runtime} {S off n : Nat} {σ : RtState} {tb : BitVec 64} {line : BitVec 64 × Nat} {prog : LeanIsaProgram} {κ : Nat} {img : MemoryImage κ} {steps : Array Step} {a : BuildArgs}
  {m : MachineData}

/-- **`StartAt118`, cold route**, from `ColdBuildPre`: the pool's scratch is the process's, one thread, no pool. -/
theorem startAt118_of_cold (C : ColdBuildPre rt S σ tb off line prog img steps a n m) :
    StartAt118 proveImage rt S 1 0#64 0#64 (tb + addrOf workerIdDtpoffLabel) tb (coldScratch tb off line) line σ a n m := by
  have bp := C.toWarmStartAt.buildPre
  obtain ⟨-, -, hF, -⟩ := bp
  refine ⟨C.args.toAt C.lanes, C.liveIn, C.df, C.align, C.runtime, fragmentFrame_sub hF fun r hr => ?_, .inr ⟨C.cold, rfl, prog, κ, img, steps, C⟩⟩
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hr)))))

end

open ProverAsm.Witness.ColdLib ProverAsm.Witness.CallLabels ProverAsm.Witness.PlaceCells ProverAsm.Witness.SeqHost
open ProverAsm.Witness.Place ProverAsm.Witness.Place.All
open ProverAsm.Witness.ColdLib (host2)

section

attribute [local instance high] host2
attribute [local instance high] instLabelsOfHost

/-- **C7.02 on the ready route**: all premises of `FirstPowers` hold at the state of `build_premises_run`, a ready pool of two threads, and the run from 118 reaches 339, or stops. -/
theorem c702_ready : ∃ (rt : Runtime) (S Sw Si : Nat) (pool wp cell tb : BitVec 64) (k : Nat) (σ : RtState) (T : Nat) (sc : Scratches) (a : BuildArgs) (n : Nat) (m : MachineData),
    2 ≤ T ∧ Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k ∧ BuildCalls rt Sw tb cell sc.off ∧ BuildStack rt S ∧ rt.budget + 8 ≤ Si ∧ Si + 8 ≤ S ∧ StopFacts a ∧
      StartAt118 proveImage rt S T pool wp cell tb sc (0, 0) σ a n m ∧
      Eventually (step1 Host.exe) (fun st ↦ (st.pc = Host.addrOf (k + 339) ∧
          At339 proveImage rt T pool wp cell tb sc (0, 0) σ a n (fun m m' ↦ a.At proveBuildLoc m m'.dmem) m st.data) ∨
        ProverAsm.Runtime.FailStop st ∨ (ColdAt proveImage rt σ tb sc.off (0, 0) m ∧ ColdEndStop rt Si tb sc.off ⟨m, Host.addrOf (k + 118)⟩ st)) ⟨m, Host.addrOf (k + 118)⟩ := by
  obtain ⟨rt, S, Sw, pool, wp, cell, tb, k, σ, T, sc, a, m, hT, hk, hc, hs, hf, -, -, -, hb⟩ := build_premises_run
  have e : drainFrame = 128 := rfl
  have h1 : rt.budget + 8 + 8 ≤ S := by have := hs.drain; omega
  have hst := startAt118_of_pre (I := proveImage) (line := (0, 0)) (n := 2) hb
  exact ⟨rt, S, Sw, rt.budget + 8, pool, wp, cell, tb, k, σ, T, sc, a, 2, m, hT, hk, hc, hs, Nat.le_refl _, h1, hf, hst,
    FirstPowers_holds proveImage rt S Sw (rt.budget + 8) T pool wp cell tb sc (0, 0) k hk hc hs (Nat.le_refl _) h1 σ a hf 2 m hst⟩

/-- **C7.02 on the cold route**: all premises of `FirstPowers` hold at the state of `cold_stops_premises` (`TOPOLOGY` counts two threads, no pool), and the run from 118 reaches 339, or stops. -/
theorem c702_cold : ∃ (rt : Runtime) (S Sw Si : Nat) (cell tb : BitVec 64) (off k : Nat) (σ : RtState) (line : BitVec 64 × Nat) (a : BuildArgs) (n : Nat) (m : MachineData),
    2 ≤ n ∧ Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k ∧ BuildCalls rt Sw tb cell off ∧ BuildStack rt S ∧ rt.budget + 8 ≤ Si ∧ Si + 8 ≤ S ∧ StopFacts a ∧
      StartAt118 proveImage rt S 1 0#64 0#64 cell tb (coldScratch tb off line) line σ a n m ∧
      Eventually (step1 Host.exe) (fun st ↦ (st.pc = Host.addrOf (k + 339) ∧
          At339 proveImage rt 1 0#64 0#64 cell tb (coldScratch tb off line) line σ a n (fun m m' ↦ a.At proveBuildLoc m m'.dmem) m st.data) ∨
        ProverAsm.Runtime.FailStop st ∨ (ColdAt proveImage rt σ tb off line m ∧ ColdEndStop rt Si tb off ⟨m, Host.addrOf (k + 118)⟩ st)) ⟨m, Host.addrOf (k + 118)⟩ := by
  obtain ⟨rt, S, Sw, Si, tb, cell, off, k, σ, line, a, n, m, hn, hk, hc, hs, h1, h2, hf, C⟩ := Cold.cold_stops_premises
  have hcell : cell = tb + addrOf workerIdDtpoffLabel := hc.contracts.1.2.1
  subst hcell
  have hst := startAt118_of_cold C
  exact ⟨rt, S, Sw, Si, _, tb, off, k, σ, line, a, n, m, hn, hk, hc, hs, h1, h2, hf, hst,
    FirstPowers_holds proveImage rt S Sw Si 1 0#64 0#64 _ tb (coldScratch tb off line) line k hk hc hs h1 h2 σ a hf n m hst⟩

end

#guard_axioms c702_ready
#guard_axioms c702_cold

end ProverX64V3Clmul.Runtime.Witness.BuildRun
