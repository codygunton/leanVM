module

public import ProverAsm.Runtime.LibcWitness.AnyHost
public import ProverAsm.Runtime.LibcWitness.Pinned.Entropy
public import ProverAsm.Runtime.LibcWitness.Threads.Code
public import ProverAsm.Runtime.X64.Topology.All
public import ProverAsm.Runtime.X64.CallRule
import ProverX64V3Clmul.Trace.Append.Seg
import ProverAsm.Heavy
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# The smallest kernel for `TOPOLOGY`'s setup (x86-64)

`SetupLibc` is what `TOPOLOGY`'s setup takes of the C library and the kernel. **`setupLibc_of`**: a model library meets it, with the functions of the kernel here:

- `sched_getaffinity`, `lseek64`, `close`, `fstat64`, `stat64`, `statx` and `read` return `0` and write nothing;
- `open64` returns `3` for each path, so each file is there and is empty.

**This is for a witness only.** It shows that the contracts hold together. It is no model of the C library, of Linux, or of a file.
-/

namespace ProverAsm.Runtime.LibcWitness

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Mem ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverAsm.Runtime.Topo
open Kraken.X64.Parser

@[expose] public section

def zeroB : List Directive := ⸨prog|
  movl $0, %eax ⸩

/-- **A function that returns `0`.** -/
def zeroCode (l : Label) : List Directive := (.label l :: zeroB) ++ gv1

/-- `open64(path, flags, mode)`: it returns `3`. -/
def openAnyCode : List Directive := (.label "open64" :: op3) ++ gv1

/-- The functions of the kernel that return `0`. -/
def zeroLabels : List Label := ["sched_getaffinity", "lseek64", "close", "fstat64", "stat64", "statx", "read"]

/-- Nothing is said of what the functions for the random keys do. -/
def seenAny : Seen := ⟨fun _ _ ↦ True, fun _ _ ↦ True, fun _ _ ↦ True, fun _ _ ↦ True⟩

/-- **The code of the kernel's functions.** -/
structure KernelPlaced [Host] (N : Names) : Prop where
  zero : ∀ l ∈ zeroLabels, ∃ k, NativeRustcX64.Placed (zeroCode l) k
  opens : ∃ k, NativeRustcX64.Placed openAnyCode k
  random : ∃ k, NativeRustcX64.Placed getrandomCode k
  errno : ∃ k, NativeRustcX64.Placed errnoCode k
  sysconf : ∃ k, NativeRustcX64.Placed Threads.sysconfCode k
  libc : ∃ k, NativeRustcX64.Placed (libcOf N) k

def sc0 : List Directive := ⸨prog|
sysconf:
  movl $4096, %eax ⸩

end

public section

set_option Elab.async false

sym_block e_zeroB := exec zeroB (init [])
sym_block e_sc0 := exec sc0 (init [])

section
variable [Host] {rt : Runtime} {k S : Nat} {σ : RtState} {m m' : MachineData}

/-- A contract by which each call returns, as one for each execution. -/
theorem onRuns_of {l : Label} {P : MachineData → Prop} {Q : MachineData → MachineData → Prop} (h : Spec (Kraken.label! l) P Q) : CallSpec OnRuns l P Q :=
  fun m hm _ ht hb ↦ (h m hm).callThen ht hb fun _ h ↦ ⟨h.1, h.2.1⟩

/-- **A call of a function that returns `0`.** -/
theorem zero_run (hdf : DfKept) {l : Label} (hp : NativeRustcX64.Placed (zeroCode l) k) (h : CallPre rt S σ m) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧ st'.data.dmem = m.dmem ∧ Saved m st'.data ∧ reg st'.data .rax = 0#64 ∧ st'.data.df = false) ⟨m, Kraken.label! l⟩ :=
  fn_run (b := .label l :: zeroB) hdf hp rfl (show exec zeroB (init []) = _ from e_zeroB) rfl rfl rfl (by decide) h

/-- A run that keeps the memory and the callee-saved registers meets the return of a call that std does not repeat. -/
theorem once_ok (h : CallPre rt S σ m) {G : BitVec 64 → Prop} (hd : m'.dmem = m.dmem) (hs : Saved m m') (hf : m'.df = false) : ProverAsm.Runtime.Topo.OncePost rt S σ G m m' :=
  ⟨⟨σ, rtPost_same h.1 hs hd _, fun _ hp ↦ .inl hp, rfl, holeKept_of_eq hd⟩, hf⟩

/-- `open64` returns `3`. -/
theorem openAny_run (hdf : DfKept) (hp : NativeRustcX64.Placed openAnyCode k) (h : CallPre rt S σ m) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧ st'.data.dmem = m.dmem ∧ Saved m st'.data ∧ reg st'.data .rax = 3#64 ∧ st'.data.df = false) ⟨m, Kraken.label! "open64"⟩ :=
  fn_run (b := .label "open64" :: op3) hdf hp rfl (show exec op3 (init []) = _ from e_op3) rfl rfl rfl (by decide) h

omit [Host] in
private theorem three_ne {x : BitVec 64} (h : x = 3#64) : x.setWidth 32 ≠ -1#32 := by
  rw [h]
  decide

/-- **`TopoLibc`** from the kernel's functions beside `read`, and the contract of the system call `statx`. -/
theorem topoLibc_parts (hdf : DfKept) (hp : ∀ l ∈ zeroLabels, l ≠ "read" → ∃ k, NativeRustcX64.Placed (zeroCode l) k) (hs : ∃ k, NativeRustcX64.Placed Threads.sysconfCode k) {S : Nat} {e : BitVec 64} (hx : StatxSyscallSpec rt S e) : TopoLibc rt S e := by
  have z : ∀ {l : Label}, l ∈ zeroLabels ∧ l ≠ "read" → ∀ {σ : RtState} {m : MachineData}, CallPre rt S σ m → Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧ st'.data.dmem = m.dmem ∧
      Saved m st'.data ∧ reg st'.data .rax = 0#64 ∧ st'.data.df = false) ⟨m, Kraken.label! l⟩ := fun hl _ _ h ↦ by
    obtain ⟨_, hz⟩ := hp _ hl.1 hl.2
    exact zero_run hdf hz h
  obtain ⟨_, hs⟩ := hs
  exact {
    affinity := fun σ ↦ onRuns_of fun m h ↦ (z (by simp [zeroLabels]) h.1).mono fun _ ⟨h1, h2, h3, h4, _, h6⟩ ↦ ⟨h1, h2, once_ok h.1 h3 h4 h6⟩
    sysconf := fun σ ↦ onRuns_of fun m h ↦ (fn_run (b := sc0) hdf hs rfl e_sc0 rfl rfl rfl (by decide) h.1).mono fun _ ⟨h1, h2, h3, h4, _, h6⟩ ↦ ⟨h1, h2, once_ok h.1 h3 h4 h6⟩
    lseek64 := fun σ ↦ onRuns_of fun m h ↦ (z (by simp [zeroLabels]) h).mono fun _ ⟨h1, h2, h3, h4, _, h6⟩ ↦ ⟨h1, h2, once_ok h h3 h4 h6⟩
    close := fun σ ↦ onRuns_of fun m h ↦ (z (by simp [zeroLabels]) h).mono fun _ ⟨h1, h2, h3, h4, _, h6⟩ ↦ ⟨h1, h2, once_ok h h3 h4 h6⟩
    fstat64 := fun σ ↦ onRuns_of fun m h ↦ (z (by simp [zeroLabels]) h.1).mono fun _ ⟨h1, h2, h3, h4, _, h6⟩ ↦ ⟨h1, h2, once_ok h.1 h3 h4 h6⟩
    stat64 := fun σ ↦ onRuns_of fun m h ↦ (z (by simp [zeroLabels]) h.1).mono fun _ ⟨h1, h2, h3, h4, _, h6⟩ ↦ ⟨h1, h2, once_ok h.1 h3 h4 h6⟩
    statx := fun σ ↦ onRuns_of fun m h ↦ (z (by simp [zeroLabels]) h.2.1).mono fun _ ⟨h1, h2, h3, h4, _, h6⟩ ↦ ⟨h1, h2, once_ok h.2.1 h3 h4 h6, fun hm ↦ h3 ▸ hm⟩
    statxSys := hx }

/-- **`TopoLibc`** for the kernel's functions. -/
theorem topoLibc_of (hdf : DfKept) {N : Names} (hp : KernelPlaced N) (S : Nat) (e : BitVec 64) : TopoLibc rt S e := by
  obtain ⟨_, hl⟩ := hp.libc
  have hy : NativeRustcX64.Placed syscallCode _ := ProverX64V3Clmul.Trace.Append.Placed.infix hl (in_libc (i := 16) (b := sysc) rfl) (by simp [syscallCode])
  exact topoLibc_parts hdf (fun _ hl _ ↦ hp.zero _ hl) hp.sysconf fun σ ↦ onRuns_of fun m h ↦ (fn_run (b := sy0) hdf hy rfl e_sy0 rfl rfl rfl (by decide) h.1).mono fun _ ⟨h1, h2, h3, h4, _, h6⟩ ↦ ⟨h1, h2, once_ok h.1 h3 h4 h6, fun hm ↦ h3 ▸ hm⟩

omit [Host] in
private theorem zero_ne {x : BitVec 64} (h : x = 0#64) : x ≠ -1#64 := by
  rw [h]
  decide

/-- **The calls for random bytes**, with the kernel's functions of this file: each returns. -/
theorem kernelCalls_of (hdf : DfKept) {N : Names} {B : Nat} (hp : KernelPlaced N) (ho : OwnsBump (wrt B)) (S : Nat) : HrkCalls (wrt B) S bumpW seenAny := by
  obtain ⟨_, hr⟩ := hp.zero "read" (by simp [zeroLabels])
  obtain ⟨_, hop⟩ := hp.opens
  obtain ⟨_, hg⟩ := hp.random
  obtain ⟨_, he⟩ := hp.errno
  obtain ⟨_, hl⟩ := hp.libc
  have hy : NativeRustcX64.Placed syscallCode _ := ProverX64V3Clmul.Trace.Append.Placed.infix hl (in_libc (i := 16) (b := sysc) rfl) (by simp [syscallCode])
  have herr := errno_spec (rt := wrt B) hdf he ho S
  exact HrkLibc.calls (R := againE (wrt B)) ⟨herr, fun σ m h ↦ (getrandom_spec hdf hg S bumpW σ m h).mono fun _ ⟨h1, h2, h3, h4, _⟩ ↦ ⟨h1, h2, h3, h4, trivial⟩,
    fun σ m h ↦ (syscall_spec hdf hy S bumpW σ m h).mono fun _ ⟨h1, h2, h3, h4, _⟩ ↦ ⟨h1, h2, h3, h4, trivial⟩,
    fun σ m h ↦ (zero_run hdf hr h.1).mono fun _ ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, io_ok h.1 h3 h4 h6 fun h ↦ zero_ne h5 h.1, .inr (by rw [h5]; exact Nat.zero_le _), trivial⟩,
    fun σ m h ↦ (openAny_run hdf hop h.1).mono fun _ ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, io_ok h.1 h3 h4 h6 fun h ↦ three_ne h5 h.1, trivial⟩⟩

/-- **The C library and the kernel of `TOPOLOGY`'s setup**, with the kernel's functions of this file. -/
theorem setupLibc_of (hdf : DfKept) {N : Names} {B S : Nat} {tb : BitVec 64} (hp : KernelPlaced N) (ho : OwnsBump (wrt B)) (C : CContracts (wrt B) S tb) : SetupLibc (wrt B) S tb bumpW := by
  obtain ⟨_, hr⟩ := hp.zero "read" (by simp [zeroLabels])
  obtain ⟨_, hop⟩ := hp.opens
  obtain ⟨_, he⟩ := hp.errno
  have herr := errno_spec (rt := wrt B) hdf he ho S
  have io : ∀ {σ : RtState} {G : BitVec 64 → Prop} {ag : MachineData → Prop} {m m' : MachineData}, IoPost (againE (wrt B)) S σ G ag m m' → IoPostWith (wrt B) (fun _ _ _ _ ↦ True) S σ G ag m m' := fun h ↦
    IoPostWith.mono (U := (againE (wrt B)).Lowers) (fun _ _ _ _ _ ↦ trivial) h
  exact {
    hrk := ⟨herr, fun σ ↦ onRuns_of fun m h ↦ (zero_run hdf hr h.1).mono fun _ ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, io (io_ok h.1 h3 h4 h6 fun h ↦ zero_ne h5 h.1), .inr (by rw [h5]; exact Nat.zero_le _)⟩,
      fun σ ↦ onRuns_of fun m h ↦ (openAny_run hdf hop h.1).mono fun _ ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, io (io_ok h.1 h3 h4 h6 fun h ↦ three_ne h5 h.1)⟩⟩
    keys := ⟨seenAny, fun _ ht hb ↦ (kernelCalls_of hdf hp ho S).on ht hb⟩
    libc := topoLibc_of hdf hp S bumpW
    malloc := C.malloc
    realloc := C.realloc
    memalign := C.memalign
    free := C.free
    memcpy := C.memcpy
    memset := C.memset
    bcmp := .of_kept hdf C.bcmp
    tls := C.tls
    plt := C.plt }

end

end

#guard_axioms kernelCalls_of
#guard_axioms setupLibc_of

end ProverAsm.Runtime.LibcWitness
