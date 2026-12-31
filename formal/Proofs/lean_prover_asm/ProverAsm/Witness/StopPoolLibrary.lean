module

public import ProverAsm.Runtime.LibcWitness.Threads.Cold
public import ProverAsm.Witness.EntryProve
public import ProverAsm.Witness.PoolLibrary
public import ProverAsm.Witness.StopLib
import ProverAsm.Runtime.LibcWitness.AnyHost
import ProverAsm.Runtime.LibcWitness.Threads.Refuse
import ProverAsm.Witness.StopLibFacts
import ProverAsm.Heavy

/-!
# What `POOL`'s setup takes of its code and of the library, on the host with the smallest kernel (x86-64)

`poolLibrary_kl` and `poolLibrary`: on `StopLib.hostS`, `PoolLibrary` holds with the narrow set `StartRefused` of ends of a worker's start, for each budget `B` from `1312` to `2096688` bytes.

The upper bound is part of the premises: a new thread has `2 MiB` of stack, and `StackLeft` asks that a job's stack, of at least `B` bytes, and `464` more fit in it.

**What it shows**: these premises do not contradict each other, nor the placed code. **What it does not show**: `pthread_create` makes no thread here, and the routine that a thread would start with is a stand-in, which goes to the report of a refused thread key at once. So nothing is shown of the pinned `thread_start`, nor of a start that succeeds.
-/

namespace ProverAsm.Witness.StopLib

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg NativeRustc.ElfWitness
open ProverAsm.Runtime ProverAsm.Runtime.LibcWitness ProverAsm.Runtime.LibcWitness.Threads
open ProverAsm.Runtime.Spawn ProverAsm.Runtime.X64.PoolInit
open ProverAsm.Witness.ColdCall ProverAsm.Witness.EntryProve ProverAsm.Witness.SeqHost ProverAsm.Witness.LibHost

public section

attribute [local instance high] instLabelsOfHost

/-- **A start routine that is refused at once** meets `WorkerStartSpec` with the ends `StartRefused`. -/
theorem start_refused [Host] {rt : Runtime} {K : PthreadKeys} {S Sw off k : Nat} (hp : NativeRustcX64.Placed startCode k) :
    WorkerStartSpec StartRefused rt K S Sw off := by
  have run : ∀ {tb : BitVec 64} {H : Hand Nat} {I : OneThread Nat → OneThread Nat → Prop} {End : OneThread Nat → Prop} {c : OneThread Nat},
      c.st.pc = Kraken.label! threadStartLabel → ThreadRun StartRefused rt K tb H I End c := by
    intro tb H I End c hpc
    refine .step _ (fun _ ↦ False) ⟨⟨fun _ ↦ False, fun _ ↦ False⟩, fun _ h ↦ h.elim id id |>.elim, fun _ h ↦ h.elim, fun _ h ↦ h.elim, ?_⟩
      fun _ h ↦ h.elim
    have hx : exec startCode (init []) = some (init [], .jump stderrFmtLabel) := rfl
    exact Eventually.of_imp (fun s P hs ↦ .inl (.inl (step1Acc_iff.mp hs)))
      (exec_atIn (Rd := fun _ ↦ False) (Wr := fun _ ↦ False) (env := Env.ofMachine c.st.data []) hp.1 hx (Env.wf_nil _).toWFRo
        (fun r b n h ↦ by simp [Env.ofMachine] at h) (fun _ h ↦ nomatch h) (hpc.trans (hp.label (j := 0) rfl)) (match_nil _)
        fun st _ hpc ↦ .done _ (.inl (.inr hpc)))
  exact fun _ _ _ _ _ _ _ _ _ ↦ ⟨run rfl, run rfl⟩

attribute [local instance high] hostS

/-- **The code of the setup's closure is on the host**, with all that it calls. -/
theorem loopS : ∃ kl, LoopPlaced kl := by
  obtain ⟨kl, h⟩ := placedS (f := Place.Pool1.fParallelPoolClosure02) (inPool1 _ (by simp [Place.Pool1.fns])) (by decide +kernel)
  exact ⟨kl, h,
    ⟨placedS (f := Place.Runtime1.fThreadNew) (inRuntime1 _ (by simp [Place.Runtime1.fns])) (by decide +kernel),
      placedS (f := Place.Runtime1.fCStringFromVec) (inRuntime1 _ (by simp [Place.Runtime1.fns])) (by decide +kernel),
      placedS (f := Place.Isa1.fRawVecInnerFinishGrow) (inIsa1 _ (by simp [Place.Isa1.fns])) (by decide +kernel),
      placedS (f := Place.Runtime1.fRegister) (inRuntime1 _ (by simp [Place.Runtime1.fns])) (by decide +kernel),
      placedS (f := Place.Runtime1.fSpawnHooksDrop) (inRuntime1 _ (by simp [Place.Runtime1.fns])) (by decide +kernel)⟩,
    fmtS, placedS (f := Place.Runtime1.fGetenv0) (inRuntime1 _ (by simp [Place.Runtime1.fns])) (by decide +kernel)⟩

/-- `POOL` is not at the address `0`. -/
theorem poolS_ne : addrOf poolLabel ≠ 0 := by
  rw [show addrOf poolLabel = _ from lib_data _ _ _ labelsS (by decide +kernel)]
  decide +kernel

/-- **What the setup takes of the C library's functions about threads**, with each start refused. -/
theorem spawnS {B Sp S0 Sw lib : Nat} (hs : StackLeft (wrt B) Sp Sw lib) (off : Nat) :
    SpawnExternal (wrt B) Sp S0 off refAttrs noKeys Sw lib StartRefused := by
  obtain ⟨_, a1⟩ := threads_in (F := attrInitCode) (infix_left (infix_left (self_infix _)))
  obtain ⟨_, a2⟩ := threads_in (F := attrStackCode) (infix_left (infix_right (self_infix _)))
  obtain ⟨_, a3⟩ := threads_in (F := attrDestroyCode) (infix_right (infix_left (infix_left (self_infix _))))
  obtain ⟨_, a5⟩ := threads_in (F := sysconfCode) (infix_right (infix_right (infix_left (infix_left (self_infix _)))))
  obtain ⟨_, a6⟩ := threads_in (F := dlsymCode) (infix_right (infix_right (infix_left (infix_right (self_infix _)))))
  obtain ⟨_, a7⟩ := threads_in (F := minStackCode) (infix_right (infix_right (infix_right (infix_left (self_infix _)))))
  obtain ⟨_, a8⟩ := threads_in (F := createCode) (infix_right (infix_right (infix_right (infix_right (self_infix _)))))
  obtain ⟨_, hge⟩ := getenv_in
  obtain ⟨_, hst⟩ := start_in
  exact ⟨spawnLibc_threads a1 a2 a3 a5 a6 a7, create_refuses a8, getenv_unset hge _, hs, start_refused hst⟩

/-- **The premises on `POOL`'s setup hold together on `hostS`**, for each place `kl` of the closure's code and all stacks that fit: `S0` for a call of the library, `Sp` for the closure's callees, `Sw` for a job. -/
theorem poolLibrary_stacks {B Sp S0 Sw lib kl : Nat} (hl : LoopPlaced kl) (h1 : S0 + 400 ≤ Sp) (h2 : 416 ≤ Sp) (h3 : initStack Sp ≤ B)
    (hs : StackLeft (wrt B) Sp Sw lib) : ∃ k0 k1, ∀ off, PoolLibrary (wrt B) Sp S0 k0 k1 kl Sw lib tbP off refAttrs noKeys StartRefused := by
  obtain ⟨_, hlib⟩ := libc_in
  obtain ⟨_, hmc⟩ := memcpy_in
  obtain ⟨_, hms⟩ := memset_in
  obtain ⟨k0, e0⟩ := placedS (f := Place.Pool1.fParallelPoolClosure0) (inPool1 _ (by simp [Place.Pool1.fns])) (by decide +kernel)
  obtain ⟨k1, e1⟩ := placedS (f := Place.Isa1.fOnceCall) (inIsa1 _ (by simp [Place.Isa1.fns])) (by decide +kernel)
  have C := cContracts (B := B) (S := S0) hlib Place.All.lib_flags hmc hms
  have D := cContracts (B := B) (S := Sp) hlib Place.All.lib_flags hmc hms
  exact ⟨k0, k1, fun off ↦ ⟨h3, e0, e1, hl, poolS_ne, spawnS hs off, h1, h2, C.malloc, C.realloc, D.memalign, C.memcpy, C.cxa, D.tls, C.plt⟩⟩

/-- **For each budget `B` that a thread's stack can hold**, and each place `kl` of the closure's code. -/
theorem poolLibrary_kl {B kl : Nat} (hl : LoopPlaced kl) (h1 : 1312 ≤ B) (h2 : B ≤ 2096688) :
    ∃ Sp S0 k0 k1 St lib, ∀ off, PoolLibrary (wrt B) Sp S0 k0 k1 kl St lib tbP off refAttrs noKeys StartRefused :=
  let ⟨k0, k1, h⟩ := poolLibrary_stacks (B := B) (Sp := 416) (S0 := 16) (Sw := B) (lib := 0) hl (by decide) (by decide)
    (by show 416 + 736 + onceFrame + 48 ≤ B; have : onceFrame = 112 := rfl; omega)
    ⟨Nat.le_refl _, by unfold threadStack; omega⟩
  ⟨416, 16, k0, k1, B, 0, h⟩

/-- **The premises on `POOL`'s setup hold together on `hostS`**, with no premise but the bounds of the budget. -/
theorem poolLibrary {B : Nat} (h1 : 1312 ≤ B) (h2 : B ≤ 2096688) :
    ∃ Sp S0 k0 k1 kl St lib, ∀ off, PoolLibrary (wrt B) Sp S0 k0 k1 kl St lib tbP off refAttrs noKeys StartRefused :=
  let ⟨kl, hl⟩ := loopS
  let ⟨Sp, S0, k0, k1, St, lib, h⟩ := poolLibrary_kl hl h1 h2
  ⟨Sp, S0, k0, k1, kl, St, lib, h⟩

end

#guard_axioms start_refused
#guard_axioms poolLibrary_kl
#guard_axioms poolLibrary

end ProverAsm.Witness.StopLib
