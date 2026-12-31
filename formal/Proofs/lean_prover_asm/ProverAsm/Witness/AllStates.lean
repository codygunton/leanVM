module

public import ProverAsm.Witness.StopConditions
public import ProverAsm.Runtime.LibcWitness.Pinned.GetenvCode
public import ProverAsm.Runtime.X64.Hrk.Bounds
public import ProverX64V3Clmul.Execute.ExecOnce.PoolOnCall
import ProverAsm.Runtime.LibcWitness.Pinned.Drain
import ProverAsm.Runtime.LibcWitness.Threads.Refuse
import ProverAsm.Runtime.X64.PoolInit.Library
import ProverAsm.Runtime.X64.Topology.All
import ProverAsm.Witness.PlacedLists
import ProverAsm.Heavy

/-!
# The premises on all states hold together (x86-64)

A theorem on a call of Prove takes two kinds of premises. Some speak of the state at the call. The others speak of all states: the placed code, the contracts of the library and of the two setups, and what `SetupConditions` asks beside the runs. **`library_premises`**: those of the second kind
that `Frozen.P06.seed_at_prove` takes hold together on the host `hostS`, for one runtime and one budget. So no two of them contradict each other. `SetupParts` has the narrow ends `StartRefused` of a new thread's start, and `RuntimeContracts` the wide ones: there each stop is at a stop entry.

**What this does not show**:

- `SetupSystem` for the runs from Prove's entry, the other part of `SetupConditions`. It is shown from the entry of each setup only (`StopConditions`), for runs that stop at their first allocation. From Prove's entry with a full heap it needs that `start` returns an error, and that Prove then returns, before a setup is called;
- that a state at Prove's entry meets the premises of the first kind with this budget. `ColdRandom.cold_entry` has such a state on another host with a smaller budget, where the stack is `130160` bytes. Here `RuntimeContracts` and `SetupParts` have `2400` bytes, and the call then needs `130848`;
- anything of a real process or of a real C library. No thread is made, a new thread's start routine is a stand-in that is refused, and the report of a refused start is a stand-in that goes to `abort`.
-/

namespace ProverAsm.Witness.StopRun

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.LibcWitness ProverAsm.Runtime.LibcWitness.Threads
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced)
open ProverAsm.Runtime.Spawn ProverAsm.Runtime.X64.PoolInit
open ProverAsm.Runtime.Hrk (HrkCalls)
open ProverAsm.Statement.Build.X64 (gPowTablesLabel)
open ProverAsm.Witness.EntryProve (tbP)
open ProverAsm.Witness.StopLib (hostS)
open ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.Execute.ExecOnce (ExecLink)

public section

attribute [local instance high] instLabelsOfHost

/-- **The premises that speak of no state**, for the runtime `rt`, the thread's block `tb`, the place `off` of its scratch and the place `kl` of the closure that makes the threads. -/
structure LibraryPremises [Host] (rt : Runtime) (Sw : Nat) (tb : BitVec 64) (off kl : Nat) (e : BitVec 64) (V : Hrk.Seen) : Prop where
  list : ListPlaced
  more : MorePlaced
  link : BuildRunLink
  exec : ExecLink
  tables : addrOf gPowTablesLabel ≠ 0
  contracts : RuntimeContracts rt rt.budget Sw tb (tb + addrOf workerIdDtpoffLabel) off
  worker : rt.budget + 51888 ≤ Sw
  df : DfKept
  getenv : GetenvDbgProfSpec rt rt.budget
  random : HrkCalls rt rt.budget e V
  parts : SetupParts rt tb off kl StartRefused

/-- **A start routine that is refused at once ends at a stop entry too**, where the report of the refusal goes to `abort`. -/
theorem start_aborts [Host] {rt : Runtime} {K : PthreadKeys} {S Sw off k kr : Nat} (hp : NativeRustcX64.Placed StopLib.startCode k) (hr : NativeRustcX64.Placed StopLib.reportCode kr) :
    WorkerStartSpec AtStop rt K S Sw off := by
  have run : ∀ {tb : BitVec 64} {H : Hand Nat} {I : OneThread Nat → OneThread Nat → Prop} {End : OneThread Nat → Prop} {c : OneThread Nat},
      c.st.pc = Kraken.label! threadStartLabel → ThreadRun AtStop rt K tb H I End c := by
    intro tb H I End c hpc
    refine .step _ (fun _ ↦ False) ⟨⟨fun _ ↦ False, fun _ ↦ False⟩, fun _ h ↦ h.elim id id |>.elim, fun _ h ↦ h.elim, fun _ h ↦ h.elim, ?_⟩
      fun _ h ↦ h.elim
    have hx : exec StopLib.startCode (init []) = some (init [], .jump stderrFmtLabel) := rfl
    have hy : exec StopLib.reportCode (init []) = some (init [], .jump "abort") := rfl
    exact Eventually.of_imp (fun s P hs ↦ .inl (.inl (step1Acc_iff.mp hs)))
      (exec_atIn (Rd := fun _ ↦ False) (Wr := fun _ ↦ False) (env := Env.ofMachine c.st.data []) hp.1 hx (Env.wf_nil _).toWFRo
        (fun r b n h ↦ by simp [Env.ofMachine] at h) (fun _ h ↦ nomatch h) (hpc.trans (hp.label (j := 0) rfl)) (match_nil _)
        fun st _ hpc ↦ exec_atIn (Rd := fun _ ↦ False) (Wr := fun _ ↦ False) (env := Env.ofMachine st.data []) hr.1 hy (Env.wf_nil _).toWFRo
          (fun r b n h ↦ by simp [Env.ofMachine] at h) (fun _ h ↦ nomatch h) (Eq.trans hpc (hr.label (j := 0) rfl)) (match_nil _)
          fun st _ hpc ↦ .done _ (.inl ⟨"abort", by decide +kernel, hpc⟩))
  exact fun _ _ _ _ _ _ _ _ _ ↦ ⟨run rfl, run rfl⟩

attribute [local instance high] hostS

/-- **The code and the library of both setups are on the host**, for each budget from `2400` bytes on that a thread's stack can hold. -/
theorem parts_budget {B kl : Nat} (hl : LoopPlaced kl) (h1 : 2400 ≤ B) (h2 : B ≤ 2096688) (off : Nat) : SetupParts (wrt B) tbP off kl StartRefused :=
  let ⟨Sp, S0, k0, k1, St, lib, h⟩ := StopLib.poolLibrary_kl (B := B) hl (by omega) h2
  ⟨StopLib.setupCodeS, topology_ne, ⟨_, _, 0, bumpW, setupLibcS B 0, h1⟩, ⟨Sp, S0, k0, k1, St, lib, refAttrs, noKeys, h off⟩⟩

/-- **The runtime's contracts hold on the host**, with the pinned setups of `TOPOLOGY` and of `POOL`. -/
theorem contractsS {B Sw kl : Nat} (hl : LoopPlaced kl) (h1 : 2400 ≤ B) (hw : B ≤ Sw) (hs : StackLeft (wrt B) 416 Sw 0) (off : Nat) : RuntimeContracts (wrt B) B Sw tbP (tbP + addrOf workerIdDtpoffLabel) off := by
  obtain ⟨_, hlib⟩ := StopLib.libc_in
  obtain ⟨_, hmc⟩ := StopLib.memcpy_in
  obtain ⟨_, hms⟩ := StopLib.memset_in
  obtain ⟨_, hge⟩ := StopLib.getenv_in
  obtain ⟨_, hst⟩ := StopLib.start_in
  obtain ⟨_, hre⟩ := StopLib.report_in
  obtain ⟨_, hid⟩ := StopLib.ids_in
  obtain ⟨_, hdi⟩ := StopLib.drop_in
  obtain ⟨_, hon⟩ := StopLib.setupCodeS.once
  obtain ⟨_, hdr⟩ := StopLib.placedS (f := Place.Pool1.fParallelDrain) (StopLib.inPool1 _ (by simp [Place.Pool1.fns]))
  obtain ⟨_, a1⟩ := StopLib.attrInit_in
  obtain ⟨_, a2⟩ := StopLib.attrStack_in
  obtain ⟨_, a3⟩ := StopLib.attrDestroy_in
  obtain ⟨_, a5⟩ := StopLib.sysconf_in
  obtain ⟨_, a6⟩ := StopLib.dlsym_in
  obtain ⟨_, a7⟩ := StopLib.minStack_in
  obtain ⟨_, a8⟩ := StopLib.create_in
  have C := cContracts (B := B) (S := 16) hlib Place.All.lib_flags hmc hms
  have hlc : SpawnLibc (wrt B) refAttrs 416 := spawnLibc_threads a1 a2 a3 a5 a6 a7
  have H : SpawnExternal (wrt B) 416 16 off refAttrs noKeys Sw 0 AtStop := ⟨hlc, create_refuses a8, getenv_unset hge _, hs, start_aborts hst hre⟩
  exact runtimeContracts_of_library ⟨StopLib.placedS (f := Place.Pool1.fParallelPoolClosure0) (StopLib.inPool1 _ (by simp [Place.Pool1.fns])), ⟨_, hon⟩, hl⟩
    ⟨C.memcpy, C.memmove, C.memset, C.bcmp, C.malloc, C.calloc, C.realloc, C.memalign, C.free, C.futexWake, C.tls, C.plt, C.log10, C.cxa⟩ (by decide) (by decide) (by omega)
    ⟨Nat.le_refl _, StopLib.currentS B, fun _ ↦ trivial⟩ rfl (Topo.topology_init_ends StopLib.setupCodeS (setupLibcS B 0) h1 topology_ne).init.spec
    (fun _ _ _ ↦ drain_code hlib Place.All.lib_flags hmc hms hon hdr StopLib.topology_wrapS) hw H
    ⟨ids_stop hid, fun _ _ _ _ _ _ _ h hs ↦ ⟨refused_twice hl.closure hdi hlc.attrDestroy h hs, create_fails hl.closure hdi h⟩⟩

/-- **The premises that speak of no state hold together**, for each place `off` of the scratch, with no premise left. What this does not show is in the module's text. -/
theorem library_premises : ∃ kl, ∀ off, ∃ V, LibraryPremises (wrt 2400) 54288 tbP off kl bumpW V := by
  obtain ⟨kl, hl⟩ := StopLib.loopS
  obtain ⟨V, hV⟩ := (setupLibcS 2400 2400).keys
  obtain ⟨_, hge⟩ := StopLib.getenv_in
  exact ⟨kl, fun off ↦ ⟨V, {
    list := PlacedLists.list_of fun _ h ↦ StopLib.placedS h
    more := PlacedLists.more_of fun _ h ↦ StopLib.placedS h
    link := CallHost.build_run_link StopLib.hostFactsS StopLib.windowsS
    exec := CallHost.exec_link StopLib.windowsS
    tables := CallHost.tables_pos StopLib.windowsS
    contracts := contractsS hl (by decide) (by decide) ⟨by decide, by unfold threadStack; decide⟩ off
    worker := by decide
    df := StopLib.dfKeptS
    getenv := getenv_anyHost hge _ _
    random := hV.calls
    parts := parts_budget hl (by decide) (by decide) off }⟩⟩

end

#guard_axioms library_premises

end ProverAsm.Witness.StopRun
