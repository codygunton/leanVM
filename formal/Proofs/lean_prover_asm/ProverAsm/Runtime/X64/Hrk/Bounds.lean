module

public import ProverAsm.Runtime.X64.Hrk.Contract
public import ProverX64V3Clmul.Runtime.CallThen
import ProverAsm.Heavy

/-!
# The five functions of the random bytes, call by call

`HrkLibc` asks of a library that its state bounds the results which std answers by the same call again (`Retries`). A correct library that gives `EINTR` twice with nothing else changed has no such bound (`no_retries_of_repeat`).

- `HrkCallsWith U`: each single call returns, with its count in the bound, `errno` and the memory as in `HrkLibc`. Of a result that asks again it says only what `U` says of the library's state before and after the call;
- **`HrkCallsOn t`**: the contracts for one given execution. A call of the four functions that ask the system has its postcondition IF it returns; so a call that blocks breaks no premise. `HrkCallsWith.on`: the contracts below give it;
- **`HrkCalls`**: each call returns, with nothing for `U`. So it has no word on how often a library may ask again. `HrkLibc.calls`: `HrkLibc` gives it;
- `Asks e l m'`: the result `m'` of a call of `l` is one that std answers by the same call again.

**Open**: in `HrkCalls`, that each single call returns; `read` and `open64` may block. In both, `__errno_location` returns.
-/

namespace ProverAsm.Runtime.Hrk

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

/-- **The result `m` of a call of `l` asks for the same call again**: `-1` with `EINTR`, and for `getrandom` also a count of `0`. -/
def Asks (e : BitVec 64) (l : Label) (m : MachineData) : Prop :=
  ((l = "getrandom" ∨ l = "syscall") ∧ (FailedIntr e m ∨ reg m .rax = 0)) ∨ (l = "read" ∧ FailedIntr e m) ∨ (l = "open64" ∧ (reg m .rax).setWidth 32 = -1#32 ∧ Interrupted m.dmem e)

/-- A relation of the library's state and memory before a call and after it. -/
abbrev AskRel := RtState → DataMem → RtState → DataMem → Prop

/-- A result that asks again lowers the bound of `R`. -/
def Retries.Lowers {rt : Runtime} (R : Retries rt) : AskRel := fun σ d σ' d' ↦ ∀ n, R.Left σ d n → ∃ n' < n, R.Left σ' d' n'

/-- `IoPost` with `U` in the place of the bound. -/
def IoPostWith [Kraken.Labels] (rt : Runtime) (U : AskRel) (S : Nat) (σ : RtState) (G : BitVec 64 → Prop) (again : MachineData → Prop) (m m' : MachineData) : Prop :=
  (∃ σ', RtPost rt S σ σ' G m m' ∧ NoGift σ σ' m ∧ σ'.live = σ.live ∧ HoleKept m m' ∧ (again m' → U σ m.dmem σ' m'.dmem)) ∧ m'.df = false

/-- What a contract says of the state `st` at a call and of a property of its return. -/
abbrev CallRel := MachineState → (MachineState → Prop) → Prop

/-- The call returns so, on every branch. -/
abbrev Comes [Host] : CallRel := fun st P ↦ Eventually (step1 Host.exe) P st

/-- **A contract of the function `l`**, with `Cm` for what is said of a call: `Spec` where `Cm` is `Comes`. -/
def CallSpec [Host] (Cm : CallRel) (l : Label) (P : MachineData → Prop) (Q : MachineData → MachineData → Prop) : Prop :=
  ∀ m, P m → Cm ⟨m, Kraken.label! l⟩ fun r ↦ r.pc = retOf m ∧ rspOf r.data = rspOf m + 8#64 ∧ Q m r.data

/-- **The five functions, call by call**, with `U` of each result that asks again, and with `Cm` for what is said of a call of the four that ask the system. -/
structure HrkCallsWith [Host] (rt : Runtime) (Cm : CallRel) (U : AskRel) (S : Nat) (e : BitVec 64) (V : Seen) : Prop where
  errno : ErrnoLocationSpec rt S e
  getrandom : ∀ σ, CallSpec Cm "getrandom"
    (fun m ↦ Linked m "getrandom" ∧ CallPre rt S σ m ∧ LenOk (reg m .rsi) ∧ FlagsOk (reg m .rdx) ∧ CallerBytes σ S m (reg m .rdi) (reg m .rsi).toNat)
    (fun m m' ↦ IoPostWith rt U S σ (InRange (reg m .rdi) (reg m .rsi).toNat) (fun m' ↦ FailedIntr e m' ∨ reg m' .rax = 0) m m' ∧ CountOk (reg m .rsi).toNat m' ∧ V.getrandom m m')
  syscall : ∀ σ, CallSpec Cm "syscall"
    (fun m ↦ CallPre rt S σ m ∧ (reg m .rdi).toNat = 318 ∧ LenOk (reg m .rdx) ∧ FlagsOk (reg m .rcx) ∧ CallerBytes σ S m (reg m .rsi) (reg m .rdx).toNat)
    (fun m m' ↦ IoPostWith rt U S σ (InRange (reg m .rsi) (reg m .rdx).toNat) (fun m' ↦ FailedIntr e m' ∨ reg m' .rax = 0) m m' ∧ CountOk (reg m .rdx).toNat m' ∧ V.syscall m m')
  read : ∀ σ, CallSpec Cm "read"
    (fun m ↦ CallPre rt S σ m ∧ LenOk (reg m .rdx) ∧ CallerBytes σ S m (reg m .rsi) (reg m .rdx).toNat)
    (fun m m' ↦ IoPostWith rt U S σ (InRange (reg m .rsi) (reg m .rdx).toNat) (FailedIntr e) m m' ∧ CountOk (reg m .rdx).toNat m' ∧ V.read m m')
  open64 : ∀ σ, CallSpec Cm "open64"
    (fun m ↦ CallPre rt S σ m ∧ CallerBytes σ S m (reg m .rdi) 13 ∧ BytesAt m.dmem (reg m .rdi) urandomPath ∧ reg m .rsi = 524288#64 ∧ reg m .rdx = 438#64)
    (fun m m' ↦ IoPostWith rt U S σ (fun _ ↦ False) (fun m' ↦ (reg m' .rax).setWidth 32 = -1#32 ∧ Interrupted m'.dmem e) m m' ∧ V.open64 m m')

/-- **The five functions, call by call**: each call returns, and nothing is said of how often a result may ask again. -/
abbrev HrkCalls [Host] (rt : Runtime) (S : Nat) (e : BitVec 64) (V : Seen) : Prop := HrkCallsWith rt Comes (fun _ _ _ _ ↦ True) S e V

/-- **The five functions in the execution `t`**: each call of the four that ask the system has the postcondition if it returns (`CallThen`). Nothing is said of whether it returns, nor of how often a result may ask again. `__errno_location` returns. -/
abbrev HrkCallsOn [Host] (t : Nat → MachineState) (rt : Runtime) (S : Nat) (e : BitVec 64) (V : Seen) : Prop := HrkCallsWith rt (ProverX64V3Clmul.DispKit.CallThen t) (fun _ _ _ _ ↦ True) S e V

end

public section

variable [Host] {rt : Runtime} {R : Retries rt} {U U' : AskRel} {S : Nat} {e : BitVec 64} {V : Seen}

theorem HrkLibc.lowers (h : HrkLibc R S e V) : HrkCallsWith rt Comes R.Lowers S e V := ⟨h.errno, h.getrandom, h.syscall, h.read, h.open64⟩

omit [Host] in
theorem IoPostWith.mono [Kraken.Labels] {σ : RtState} {G : BitVec 64 → Prop} {again : MachineData → Prop} {m m' : MachineData} (hU : ∀ σ d σ' d', U σ d σ' d' → U' σ d σ' d') (h : IoPostWith rt U S σ G again m m') :
    IoPostWith rt U' S σ G again m m' :=
  let ⟨⟨σ', h1, h2, h3, h4, h5⟩, h6⟩ := h; ⟨⟨σ', h1, h2, h3, h4, fun ha ↦ hU _ _ _ _ (h5 ha)⟩, h6⟩

theorem HrkCallsWith.mono (hU : ∀ σ d σ' d', U σ d σ' d' → U' σ d σ' d') (h : HrkCallsWith rt Comes U S e V) : HrkCallsWith rt Comes U' S e V where
  errno := h.errno
  getrandom σ m hm := (h.getrandom σ m hm).mono fun _ h ↦ ⟨h.1, h.2.1, h.2.2.1.mono hU, h.2.2.2⟩
  syscall σ m hm := (h.syscall σ m hm).mono fun _ h ↦ ⟨h.1, h.2.1, h.2.2.1.mono hU, h.2.2.2⟩
  read σ m hm := (h.read σ m hm).mono fun _ h ↦ ⟨h.1, h.2.1, h.2.2.1.mono hU, h.2.2.2⟩
  open64 σ m hm := (h.open64 σ m hm).mono fun _ h ↦ ⟨h.1, h.2.1, h.2.2.1.mono hU, h.2.2.2⟩

/-- `HrkLibc` gives the contracts with no bound. -/
theorem HrkLibc.calls (h : HrkLibc R S e V) : HrkCalls rt S e V := h.lowers.mono fun _ _ _ _ _ ↦ trivial

/-- **Contracts by which each call returns give those for a given execution.** -/
theorem HrkCallsWith.on {t : Nat → MachineState} (ht : ProverX64V3Clmul.DispKit.Trace t) (h : HrkCallsWith rt Comes U S e V) : HrkCallsWith rt (ProverX64V3Clmul.DispKit.CallThen t) U S e V where
  errno := h.errno
  getrandom σ m hm := (h.getrandom σ m hm).callThen ht fun _ h ↦ ⟨h.1, h.2.1⟩
  syscall σ m hm := (h.syscall σ m hm).callThen ht fun _ h ↦ ⟨h.1, h.2.1⟩
  read σ m hm := (h.read σ m hm).callThen ht fun _ h ↦ ⟨h.1, h.2.1⟩
  open64 σ m hm := (h.open64 σ m hm).callThen ht fun _ h ↦ ⟨h.1, h.2.1⟩

/-- A contract at a state that is at the function's entry. -/
theorem CallSpec.apply {Cm : CallRel} {l : Label} {P : MachineData → Prop} {Q : MachineData → MachineData → Prop} {st : MachineState} (h : CallSpec Cm l P Q) (hpc : st.pc = Kraken.label! l) (hP : P st.data) :
    Cm st fun r ↦ r.pc = retOf st.data ∧ rspOf r.data = rspOf st.data + 8#64 ∧ Q st.data r.data := by
  obtain ⟨m, _⟩ := st
  obtain rfl : _ = _ := hpc
  exact h m hP

omit [Host] in
/-- **No `Retries` allows one repeated result in the same state**: a result that asks again and leaves the library's state and its own memory as they were. A second `EINTR` in a row is one. -/
theorem no_retries_of_repeat {σ : RtState} {d d' : DataMem} (hi : rt.Inv σ d) (same : ∀ p, σ.own p → d'.get? p = d.get? p) (R : Retries rt) : ¬ R.Lowers σ d σ d' := fun h ↦ by
  have key : ∀ n, ¬ R.Left σ d n := fun n ↦ by
    induction n using Nat.strongRecOn with
    | ind n ih => exact fun hn ↦ let ⟨n', h1, h2⟩ := h n hn; ih n' h1 (R.frame _ _ _ _ h2 fun p hp ↦ (same p hp).symm)
  exact (R.total σ d hi).elim key

end

#guard_axioms HrkLibc.calls
#guard_axioms HrkCallsWith.on
#guard_axioms no_retries_of_repeat

end ProverAsm.Runtime.Hrk
