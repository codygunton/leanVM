module

public import ProverX64V3Clmul.Runtime.SetupRoom
public import ProverAsm.Runtime.X64.StopsExact
public import ProverX64V3Clmul.Runtime.BodyOff
import ProverAsm.Heavy
public meta import ProverX64V3Clmul.Runtime.BodyOff
public meta import Bridge.ProverX64V3Clmul.Code.Pool.ParallelPoolClosure02

/-!
# `POOL`'s setup ends at its return, at a failed allocation, at a refused thread or at `abort`, and at no other stop entry (x86-64)

The trusted contract `PoolInitSpec` lets the setup stop at each of the 42 entries of `stopEntries`. `poolInitIn_room` names its ends. Here:

- **`ProcessorsFew s0`**: in no state of a possible run from `s0` does `TOPOLOGY` hold `2 ^ 56` threads or more. It gives `FewThreads`;
- **`AttrsTaken s0`**: in no possible run from `s0` does the C library refuse to make or to destroy a thread's attributes, or refuse a stack size with another error than `EINVAL`;
- **`PoolSetupEnd`**: a failed allocation, a refused thread with the refused call, an end of a new thread's own start, in `W`, or no memory for a destructor's record;
- **`poolSetup_ends`**: with the two premises and `IdsLeft`, the setup on the possible runs from `s0` returns or is at a `PoolSetupEnd`;
- **`KnownEnd.stop`**: an end of the setup that is at a stop entry is a failed allocation or the C library's `abort`. **`poolSetup_off`**: so it is at none of the other entries that are not in `allocFailureEntries`, and at `raw_vec::handle_error` RDI is
  not `0`: no capacity overflow. This holds without the three premises, where `W` is at no stop entry but `abort`, and the function for used up thread ids at none.

A refused thread is an end where the closure has seen the refusal, before it prints a message and aborts.

**Open**: `ProcessorsFew`, `IdsLeft` and `AttrsTaken`, which are premises on the system, and the premises of `poolInitIn_room`, among them that a new thread's start meets its contract (`SpawnExternal.worker`).
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Spawn ProverAsm.Runtime.X64.PoolInit
open ProverAsm.Statement (allocFailureEntries)
open ProverX64V3Clmul.Runtime (AllocAbort)

@[expose] public section

variable [Host]

/-- **The system reports fewer than `2 ^ 56` processors**: in no state of a possible run from `s0` does `TOPOLOGY` hold `2 ^ 56` threads or more. -/
def ProcessorsFew (s0 : MachineState) : Prop := ∀ st T, Runs Host.exe s0 st → TopologyAt T st.data.dmem → T < 2 ^ 56

/-- **In no possible run from `s0` does the C library refuse a thread's attributes**: `pthread_attr_init` and `pthread_attr_destroy` return `0`, and `pthread_attr_setstacksize` returns `0` or `EINVAL`. -/
def AttrsTaken (s0 : MachineState) : Prop :=
  ∀ e st, ¬ RunGave s0 (· ≠ 0#32) "pthread_attr_init" e st ∧ ¬ RunGave s0 (fun v ↦ v ≠ 0#32 ∧ v ≠ 22#32) "pthread_attr_setstacksize" e st ∧
    ¬ RunGave s0 (· ≠ 0#32) "pthread_attr_destroy" e st

/-- **The ends of `POOL`'s setup that are no return**, on the possible runs from `s0`: a failed allocation; a refused thread, with the call that the C library refused; an end of a new thread's own start, in `W`; or no memory for a destructor's record (`DtorEnd`). -/
def PoolSetupEnd (k : Nat) (W : MachineState → Prop) (s0 st : MachineState) : Prop := AllocAbort st ∨ ThreadRefused k s0 st ∨ W st ∨ DtorEnd s0 st

end

public section

variable [Host] {k : Nat} {s0 st : MachineState} {W : MachineState → Prop}

/-- The array of the pool's threads fits in the address space. -/
theorem ProcessorsFew.setup (h : ProcessorsFew s0) : FewThreads s0 :=
  fewThreads_of_le fun m T hr ht ↦ (h ⟨m, _⟩ T hr ht).le.trans (Nat.pow_le_pow_right (by decide) (by decide))

theorem AttrsTaken.off (h : AttrsTaken s0) : ¬ AttrRefused k s0 st := by
  rintro (⟨-, h'⟩ | ⟨-, h'⟩ | ⟨-, h'⟩)
  · exact (h _ st).1 h'
  · exact (h _ st).2.1 h'
  · exact (h _ st).2.2 h'

theorem RoomEnd.setup (ha : AttrsTaken s0) (h : RoomEnd k W s0 st) : PoolSetupEnd k W s0 st :=
  h.imp_right (.imp_right fun h ↦ h.resolve_left ha.off)

theorem PoolSetupEnd.known (h : PoolSetupEnd k W s0 st) : KnownEnd k W s0 st := h.imp_right (.imp_right fun h ↦ .inr (.inr h))

variable {rt : Runtime} {tb : BitVec 64} {off Sc S0 k0 k1 : Nat} {A : Attrs} {K : PthreadKeys} {Sw lib : Nat}

/-- **`POOL`'s setup on the possible runs from `s0` returns, or it is at a failed allocation, at a refused thread, at an end of a new thread's start, or at `abort` for want of memory for a destructor's record.** `hfew`, `hids`, `hattr`: the system reports fewer than
`2 ^ 56` processors, std's thread ids are not used up, and the C library takes a thread's attributes. The other premises are those of `poolInitIn_known`. -/
theorem poolSetup_ends (hfew : ProcessorsFew s0) (hids : IdsLeft s0) (hattr : AttrsTaken s0) (hb : initStack Sc ≤ rt.budget)
    (hp0 : NativeRustcX64.Placed ProverX64V3Clmul.Pool.ParallelPoolClosure0.code k0)
    (hp1 : NativeRustcX64.Placed ProverX64V3Clmul.Isa.OnceCall.code k1) (hp : LoopPlaced k) (hP : addrOf poolLabel ≠ 0) (H : SpawnExternal rt Sc S0 off A K Sw lib W)
    (hS : S0 + 400 ≤ Sc) (hS' : 416 ≤ Sc) (hmal : MallocSpec rt S0) (hre : ReallocSpec rt S0) (hpos : PosixMemalignSpec rt Sc) (hmc : MemcpySpec rt S0) (hcxa : CxaThreadAtexitSpec rt S0)
    (htls : TlsGetAddrSpec rt Sc tb) (hplt : PltJmp "__tls_get_addr") : PoolInitIn (OrUnmet (PoolSetupEnd k W s0) s0) rt rt.budget tb off := fun σ T m hm ↦
  (poolInitIn_room hfew.setup hids hb hp0 hp1 hp hP H hS hS' hmal hre hpos hmc hcxa htls hplt σ T m hm).mono fun _ h ↦ h.imp_right (.imp_left (·.setup hattr))

/-! ## The other stop entries -/

omit [Host] in
private theorem closure_noStops : noStops ProverX64V3Clmul.Pool.ParallelPoolClosure02.code = true := by heavy_decide

omit [Host] in
private theorem closure_sites : ∀ j ∈ [646, 657, 675, 694, 700], siteOk ProverX64V3Clmul.Pool.ParallelPoolClosure02.code j = true := by heavy_decide

/-- **The places where the closure has seen a refusal are at no stop entry.** -/
theorem site_off (hs : LabelsAlone stopLabels) (hp : LoopPlaced k) {j : Nat} (hj : j ∈ [646, 657, 675, 694, 700]) {l : Label} (hl : l ∈ stopEntries) : Host.addrOf (k + j) ≠ Kraken.label! l :=
  let ⟨p, _, _, h1, h2, h3⟩ := site_in (closure_sites j hj) hp.closure
  off_stops hs closure_noStops (Nat.le_refl _) hp.closure ⟨p, h1, h2, h3⟩ l (List.mem_append_left _ hl)

/-- **An end of the setup that is at a stop entry is a failed allocation, or the C library's `abort`.** `hs`: no other label is at the address of a stop entry. `hid`, `hW`: the function that std calls for used up thread ids is at no stop entry, and an end of a new thread's
start is at none but `abort` (`StartRefused`). -/
theorem KnownEnd.stop (hs : LabelsAlone stopLabels) (hp : LoopPlaced k) (hid : ∀ l ∈ stopEntries, Kraken.label! idExhaustedLabel ≠ Kraken.label! l) (hW : ∀ st, W st → AtStop st → LibAbort st)
    (h : KnownEnd k W s0 st) (hst : AtStop st) : AllocAbort st ∨ LibAbort st := by
  obtain ⟨l, hl, e⟩ := hst
  rcases h with h | h | h | h | h | ⟨_, -, -, -, h⟩
  · exact .inl h
  · rcases h with ⟨h, -⟩ | ⟨h, -⟩
    · exact absurd (h.symm.trans e) (site_off hs hp (by simp) hl)
    · exact absurd (h.symm.trans e) (site_off hs hp (by simp) hl)
  · rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · exact absurd (h.symm.trans e) (site_off hs hp (by simp) hl)
    · exact absurd (h.symm.trans e) (site_off hs hp (by simp) hl)
    · exact absurd (h.symm.trans e) (site_off hs hp (by simp) hl)
  · exact absurd (h.1.symm.trans e) (hid l hl)
  · exact .inr (hW st h ⟨l, hl, e⟩)
  · exact .inr h.1

/-- **The setup ends at no other stop entry**: an end is at none of the entries that are no failed allocation and not the C library's `abort`, such as a panic's, `capacity_overflow` or `resume_unwind`; and where it is at `raw_vec::handle_error`, RDI is not `0`.
`hi`: the 42 stop entries have different addresses (`stops_injAll_of_layout`). -/
theorem poolSetup_off (hi : ProverAsm.Runtime.X64.StopsInjAll) (hs : LabelsAlone stopLabels) (hp : LoopPlaced k) (hid : ∀ l ∈ stopEntries, Kraken.label! idExhaustedLabel ≠ Kraken.label! l)
    (hW : ∀ st, W st → AtStop st → LibAbort st) (h : KnownEnd k W s0 st) :
    (∀ l ∈ stopEntries, l ∉ allocFailureEntries → l ≠ "abort" → st.pc ≠ Kraken.label! l) ∧ (st.pc = Kraken.label! rawVecHandleErrorLabel → reg st.data .rdi ≠ 0) := by
  have key (hst : AtStop st) : ProverAsm.Runtime.X64.AllocExact st ∨ LibAbort st :=
    (h.stop hs hp hid hW hst).imp_left (ProverAsm.Runtime.X64.allocAbort_exact fun s hs _ l hl _ ↦ hi s hs l hl)
  have ha : ("abort" : Label) ∈ stopEntries := by decide +kernel
  have hr : rawVecHandleErrorLabel ∈ stopEntries := by decide +kernel
  exact ⟨fun l hl hn hne e ↦ (key ⟨l, hl, e⟩).elim (fun h ↦ h.all hi l hl hn e) fun h ↦ hne (hi _ ha l hl (e.symm.trans h)),
    fun e h0 ↦ (key ⟨_, hr, e⟩).elim (fun h ↦ h.overflow ⟨e, h0⟩) fun h ↦ absurd (hi _ ha _ hr (e.symm.trans h)) (by decide +kernel)⟩

end

end ProverX64V3Clmul.DispKit

#guard_axioms ProverX64V3Clmul.DispKit.poolSetup_ends
#guard_axioms ProverX64V3Clmul.DispKit.KnownEnd.stop
#guard_axioms ProverX64V3Clmul.DispKit.poolSetup_off
