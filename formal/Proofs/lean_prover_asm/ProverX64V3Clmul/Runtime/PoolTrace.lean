module

public import ProverX64V3Clmul.Runtime.CallGate
public import ProverX64V3Clmul.Runtime.SetupRoom
import ProverAsm.Heavy

/-!
# `POOL`'s setup in one given execution, each refusal after its refused call (x86-64)

`KnownEnd` (`RefusalCause.lean`) speaks of possible runs: a possible run to the stop makes the call. Here one modeled execution `t` is given, and the call stands in this execution.

- **`ThreadRefusedAt k t p n`**: at the place `n` of `t` the setup's closure reports that no thread was made (`675`), or that the rounded stack size was refused (`700`). Before `n`, and from `p` on, `t` calls `pthread_create`, or `pthread_attr_setstacksize` the second time, and
  then that call returns an error: places `p ≤ i < j < n` (`CallAt`);
- **`AttrRefusedAt`**: the same for std's assertions on `pthread_attr_init` (`646`), on the first `pthread_attr_setstacksize` (`657`) and on `pthread_attr_destroy` (`694`);
- `DtorEndAt`: at the place `n` the C library had no memory for a destructor's record, at a call that `t` makes from `p` on. It is not said that the call stands before `n`;
- `KnownEndAt`, `RoomEndAt`: all ends of the setup, with and without the used up thread ids;
- `ThreadRefusedAt.not_other`, `CallAt.not_after`: controls. Another execution at the same stop with no such call does not meet this, and a call after the stop does not count;
- **`poolInit_along`**: from each place `p` of `t` where `POOL`'s setup is entered with its precondition, `t` comes to a place where the setup has returned, or to one of `KnownEndAt`. **`poolInit_along_room`**: with ids left, to one of `RoomEndAt`.

The places begin at the setup's own call. That `t` comes from Prove's entry to a call of the setup with the precondition is not said here. For a failed allocation, for used up ids and for an end of a new thread's start (`W`) only the state is said. Not said: which error a code is,
why the system refused, or that no later call from the same place succeeded.

**Open**: the premises of `poolInitIn_known`. The bound on the threads is asked at the place `p` only, and the ids at the places of `t` from `p` on.
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Spawn ProverAsm.Runtime.X64.PoolInit
open ProverX64V3Clmul.Runtime (AllocAbort)

@[expose] public section

variable [Host]

/-- **At the place `n` of `t` no thread was made, because the C library refused it before**, from the place `p` on. `k`: the setup's closure. -/
def ThreadRefusedAt (k : Nat) (t : Nat → MachineState) (p n : Nat) : Prop :=
  ((t n).pc = Host.addrOf (k + 675) ∧ CallAt t p n "pthread_create" (Host.addrOf (k + 491)) RaxErr) ∨
    ((t n).pc = Host.addrOf (k + 700) ∧ CallAt t p n "pthread_attr_setstacksize" (Host.addrOf (k + 482)) RaxErr)

/-- **At the place `n` of `t` an assertion of std on the new thread's attributes failed, because the C library's call before it did not return `0`**, from the place `p` on. -/
def AttrRefusedAt (k : Nat) (t : Nat → MachineState) (p n : Nat) : Prop :=
  ((t n).pc = Host.addrOf (k + 646) ∧ CallAt t p n "pthread_attr_init" (Host.addrOf (k + 443)) RaxErr) ∨
    ((t n).pc = Host.addrOf (k + 657) ∧ CallAt t p n "pthread_attr_setstacksize" (Host.addrOf (k + 469)) (fun m ↦ RaxErr m ∧ (reg m .rax).setWidth 32 ≠ 22#32)) ∨
    ((t n).pc = Host.addrOf (k + 694) ∧ CallAt t p n "pthread_attr_destroy" (Host.addrOf (k + 496)) RaxErr)

/-- **At the place `n` of `t` the C library had no memory to record a destructor**, at a call that `t` makes at a place from `p` on. It is not said that this place is before `n`: a possible run goes from it to `n`. -/
def DtorEndAt (t : Nat → MachineState) (p n : Nat) : Prop :=
  ∃ i, p ≤ i ∧ (t i).pc = Kraken.label! "__cxa_thread_atexit_impl" ∧ reg (t i).data .rdx = addrOf dsoHandleWordLabel ∧ DtorNoMemory (t i).data (t n)

/-- **The setup's ends at the place `n` of `t`**, for a setup that is entered at `p`; an end of a new thread's start is in `W`. -/
def KnownEndAt (k : Nat) (W : MachineState → Prop) (t : Nat → MachineState) (p n : Nat) : Prop :=
  AllocAbort (t n) ∨ ThreadRefusedAt k t p n ∨ AttrRefusedAt k t p n ∨ IdsUsedUp k (t n) ∨ W (t n) ∨ DtorEndAt t p n

/-- **`KnownEndAt` without the used up ids.** -/
def RoomEndAt (k : Nat) (W : MachineState → Prop) (t : Nat → MachineState) (p n : Nat) : Prop :=
  AllocAbort (t n) ∨ ThreadRefusedAt k t p n ∨ AttrRefusedAt k t p n ∨ W (t n) ∨ DtorEndAt t p n

/-- **At the place `n` of `t`, `POOL`'s setup that is entered at `p` has returned**, as its contract says. -/
def PoolInitDone (rt : Runtime) (S off : Nat) (σ : RtState) (T : Nat) (t : Nat → MachineState) (p n : Nat) : Prop :=
  (t n).pc = retOf (t p).data ∧ rspOf (t n).data = rspOf (t p).data + 8#64 ∧ (∃ σ' q wp, PoolInitPost rt S off σ T (t p).data (t n).data σ' q wp) ∧ (t n).data.df = false

/-- There is an instruction at `a`. -/
def instrAt (F : List Directive) (a : Nat) : Bool := match F[a]? with
  | some (.instr _) => true
  | _ => false

end

public section

variable [Host] {k : Nat} {t : Nat → MachineState} {p n : Nat} {W : MachineState → Prop}

/-- The address of an instruction is not that of a later directive. -/
theorem addrOf_later {F : List Directive} {a b : Nat} (hp : NativeRustcX64.Placed F k) (ha : instrAt F a = true) (h : a < b) : Host.addrOf (k + b) ≠ Host.addrOf (k + a) := fun e ↦ by
  unfold instrAt at ha
  split at ha
  swap
  · cases ha
  next i hi =>
  obtain ⟨hl, hi⟩ := List.getElem?_eq_some_iff.1 hi
  have hi' : Host.prog[k + a]? = some (.instr i) := hi ▸ List.isInfixAt_iff_getElem?.1 hp.1 a hl
  have hz := Sym.instr_size_pos hi'
  have hc : Host.exe.program[k + a]? = some {directive := .instr i, size := Host.layout.size (k + a)} := by rw [Host.exe_getElem?, hi']; rfl
  have h1 := Host.sizeBefore_eq_of_addrOf_eq e.symm
  have h2 := Host.exe.sizeBefore_mono (Nat.le_succ (k + a))
  have h3 := Host.exe.sizeBefore_mono (show k + a + 1 ≤ k + b by omega)
  have h4 : Host.exe.sizeBefore (k + a + 1) = Host.exe.sizeBefore (k + a) := by simp only [Nat.succ_eq_add_one] at h2 h3; omega
  grind

/-- An end of the setup where ids are left. -/
theorem KnownEndAt.room (h : KnownEndAt k W t p n) (hids : ¬ WordAt (t n).data.dmem (addrOf threadIdCounterLabel) 8 18446744073709551615) : RoomEndAt k W t p n :=
  h.imp_right (.imp_right (.imp_right fun h ↦ h.resolve_left fun h ↦ hids h.2.2))

/-- **Control: the call must stand in the execution itself.** Two executions `t` and `t'` come to the same stop, and `t'` has no call of `pthread_create`: it does not meet `ThreadRefusedAt`, whatever `t` has. -/
theorem ThreadRefusedAt.not_other {p' n' : Nat} {t' : Nat → MachineState} (hs : t n = t' n') (hpc : (t n).pc = Host.addrOf (k + 675)) (hne : Host.addrOf (k + 675) ≠ Host.addrOf (k + 700))
    (hno : ∀ i, (t' i).pc ≠ Kraken.label! "pthread_create") : (t' n').pc = Host.addrOf (k + 675) ∧ ¬ ThreadRefusedAt k t' p' n' := by
  refine ⟨hs ▸ hpc, fun h' ↦ ?_⟩
  rcases h' with ⟨-, i, j, -, -, -, h1, -⟩ | ⟨h1, -⟩
  · exact hno i h1
  · exact hne ((hs ▸ hpc : (t' n').pc = _).symm.trans h1)

/-- **Control**: a call that is not between `p` and the stop does not count. -/
theorem CallAt.not_after (hno : ∀ i, p ≤ i → i < n → (t i).pc ≠ Kraken.label! "pthread_create") {e : Int64} {C : MachineData → Prop} : ¬ CallAt t p n "pthread_create" e C :=
  fun ⟨i, _, h1, h2, h3, h4, _⟩ ↦ hno i h1 (Nat.lt_trans h2 h3) h4

variable {rt : Runtime} {tb : BitVec 64} {off Sc S0 k0 k1 T : Nat} {σ : RtState} {A : Attrs} {K : PthreadKeys} {Sw lib : Nat}

/-- **`POOL`'s setup in the execution `t`, from its entry at the place `p`**: `t` comes to a place `n ≥ p` where the setup has returned, or to one of its ends; a refusal has the call that was refused at places `p ≤ i < j < n` of `t`. -/
theorem poolInit_along (ht : Trace t) (hbase : (t 0).data.fsBase = Host.tp) (hpc : (t p).pc = Kraken.label! poolInitLabel) (hpre : PoolInitPre rt rt.budget σ T tb off (t p).data) (hT : T < threadCap)
    (hb : initStack Sc ≤ rt.budget) (hp0 : NativeRustcX64.Placed ProverX64V3Clmul.Pool.ParallelPoolClosure0.code k0)
    (hp1 : NativeRustcX64.Placed ProverX64V3Clmul.Isa.OnceCall.code k1) (hp : LoopPlaced k) (hP : addrOf poolLabel ≠ 0) (H : SpawnExternal rt Sc S0 off A K Sw lib W)
    (hS : S0 + 400 ≤ Sc) (hS' : 416 ≤ Sc) (hmal : MallocSpec rt S0) (hre : ReallocSpec rt S0) (hpos : PosixMemalignSpec rt Sc) (hmc : MemcpySpec rt S0) (hcxa : CxaThreadAtexitSpec rt S0)
    (htls : TlsGetAddrSpec rt Sc tb) (hplt : PltJmp "__tls_get_addr") : ∃ n, p ≤ n ∧ (PoolInitDone rt rt.budget off σ T t p n ∨ KnownEndAt k W t p n) := by
  have hm := hpre.down hb
  obtain rfl : σ.tls 0 = tb := hm.2.1
  have hA : ∀ st, AllocAbort st → Later t p (fun n ↦ PoolInitDone rt rt.budget off σ T t p n ∨ KnownEndAt k W t p n) st := fun st h i _ e ↦ ⟨i, Nat.le_refl _, .inr (.inl (e ▸ h))⟩
  have hs : (⟨(t p).data, Kraken.label! poolInitLabel⟩ : MachineState) = t p := by rw [← hpc]
  suffices h : Later t p (fun n ↦ PoolInitDone rt rt.budget off σ T t p n ∨ KnownEndAt k W t p n) ⟨(t p).data, Kraken.label! poolInitLabel⟩ by
    rw [hs] at h
    exact h.place
  refine later_of_eventually ht hbase ?_
  refine poolInit_then hp0 hp.closure (onceCallThen_of_placed hp1) (hmal.up (S' := Sc) (by omega)) hpos htls hplt
    { alloc := fun st h ↦ hA st (allocAbort_of_stop h), empty := fun h ↦ absurd h hP, cap := fun h ↦ absurd h (Nat.not_le.mpr hT) } (fun hT2 ↦ ?_) σ _ hm
    fun st ⟨h1, h2, h3, h4⟩ ↦ .done _ fun i _ e ↦ ⟨i, Nat.le_refl _, .inl (by subst e; exact ⟨h1, h2, PoolInitPost.up hb hpre h3, h4⟩)⟩
  exact spawnTurn_then hp H (fun st h ↦ hA st (allocAbort_of_stop h)) (fun st h i _ e ↦ ⟨i, Nat.le_refl _, .inr (.inr (.inr (.inr (.inr (.inl (e ▸ h))))))⟩)
    (fun c h1 h2 ↦ by
      by_cases hc : ∃ i, p ≤ i ∧ t i = c
      · obtain ⟨i, hi, rfl⟩ := hc
        exact .inl fun st hd j _ e ↦ ⟨j, Nat.le_refl _, .inr (.inr (.inr (.inr (.inr (.inr ⟨i, hi, h1, h2, e ▸ hd⟩)))))⟩
      · exact .inr fun i hi e ↦ absurd ⟨i, hi, e⟩ hc)
    (fun st h _ _ _ ↦ .done _ fun i _ e ↦ ⟨i, Nat.le_refl _, .inr (.inr (.inr (.inr (.inl (e ▸ h)))))⟩)
    (fun _ _ _ _ _ _ _ _ _ ↦
      { init := gate_of_trace ht hbase (fun st h ↦ h.1 ▸ addrOf_later hp.closure (by decide +kernel) (by decide)) fun _ _ h h' ↦ .inr (.inr (.inr (.inl (.inl ⟨h.1, h'⟩))))
        size := gate_of_trace ht hbase (fun st h ↦ h.1 ▸ addrOf_later hp.closure (by decide +kernel) (by decide)) fun _ _ h h' ↦ .inr (.inr (.inr (.inl (.inr (.inl ⟨h.1, h'⟩)))))
        destroy := gate_of_trace ht hbase (fun st h ↦ h.1 ▸ addrOf_later hp.closure (by decide +kernel) (by decide)) fun _ _ h h' ↦ .inr (.inr (.inr (.inl (.inr (.inr ⟨h.1, h'⟩)))))
        again := gate_of_trace ht hbase (fun st ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ ↦ h ▸ addrOf_later hp.closure (by decide +kernel) (by decide)) fun _ _ ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ h' ↦ .inr (.inr (.inl (.inr ⟨h, h'⟩)))
        gate := gate_of_trace ht hbase (fun st ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ ↦ h ▸ addrOf_later hp.closure (by decide +kernel) (by decide)) fun _ _ ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ h' ↦ .inr (.inr (.inl (.inl ⟨h, h'⟩))) })
    hS hS' hmal hre hmc hcxa (hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hT2).1

/-- **The same where no place of `t` from `p` on has the counter of the thread ids at its last value.** -/
theorem poolInit_along_room (ht : Trace t) (hbase : (t 0).data.fsBase = Host.tp) (hpc : (t p).pc = Kraken.label! poolInitLabel) (hpre : PoolInitPre rt rt.budget σ T tb off (t p).data) (hT : T < threadCap)
    (hids : ∀ n, p ≤ n → ¬ WordAt (t n).data.dmem (addrOf threadIdCounterLabel) 8 18446744073709551615)
    (hb : initStack Sc ≤ rt.budget) (hp0 : NativeRustcX64.Placed ProverX64V3Clmul.Pool.ParallelPoolClosure0.code k0)
    (hp1 : NativeRustcX64.Placed ProverX64V3Clmul.Isa.OnceCall.code k1) (hp : LoopPlaced k) (hP : addrOf poolLabel ≠ 0) (H : SpawnExternal rt Sc S0 off A K Sw lib W)
    (hS : S0 + 400 ≤ Sc) (hS' : 416 ≤ Sc) (hmal : MallocSpec rt S0) (hre : ReallocSpec rt S0) (hpos : PosixMemalignSpec rt Sc) (hmc : MemcpySpec rt S0) (hcxa : CxaThreadAtexitSpec rt S0)
    (htls : TlsGetAddrSpec rt Sc tb) (hplt : PltJmp "__tls_get_addr") : ∃ n, p ≤ n ∧ (PoolInitDone rt rt.budget off σ T t p n ∨ RoomEndAt k W t p n) := by
  obtain ⟨n, h1, h2⟩ := poolInit_along ht hbase hpc hpre hT hb hp0 hp1 hp hP H hS hS' hmal hre hpos hmc hcxa htls hplt
  exact ⟨n, h1, h2.imp_right fun h ↦ h.room (hids n h1)⟩

end

end ProverX64V3Clmul.DispKit

#guard_axioms ProverX64V3Clmul.DispKit.poolInit_along
#guard_axioms ProverX64V3Clmul.DispKit.poolInit_along_room
