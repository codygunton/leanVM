module

public import ProverAsm.Runtime.X64.PoolInit.RefusedState
public import ProverAsm.Runtime.X64.PoolInit.CallGave
public import ProverAsm.Runtime.X64.Eprint.PoolSiteWalks

/-!
# What the closure of `POOL`'s setup does after a refused thread: contracts and named ends (x86-64)

- `RefusedEnd k e s0 st`: the ends of this stretch, each with its call: `process::abort` after the message; `panic_fmt` in `__eprint`, after a
  `write` for `stderr` that failed; std's assertion on `pthread_attr_destroy`, after such a call that returned a code other than `0`; and
  the place before the message where std's thread ids are used up.
- `RefusedHyps`: what the proof takes.

The three drop functions that the closure calls here meet their contracts (`refusedDrops`, `DropInit.lean`).

**The message is a hypothesis that the pinned code does not meet as it is stated** (`MessageEnds`): `io::Error`'s `Display` jumps through the word
`OS_FUNCTIONS`, and `PrintAt` leaves that word free. So `RefusedHyps` says nothing of the real code yet.
-/

namespace ProverAsm.Runtime.X64.PoolInit

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Topo ProverAsm.Runtime.Eprint
open ProverAsm.Runtime.Spawn
open ProverX64V3Clmul.DispKit (Runs)

@[expose] public section

/-! ## The labels -/

/-- `drop_glue::<Box<ThreadInit>>`, `Arc::<Packet<()>>::drop_slow` and `Arc::<thread::Inner>::drop_slow`. -/
def dropInitLabel : Label :=
  "_RINvNtCskADBYZwJmSU_4core3ptr9drop_glueINtNtCsgFX3jaOk65H_5alloc5boxed3BoxNtNtNtCs8ZKwes1zzDd_3std6thread9lifecycle10ThreadInitEEB1g_"
def dropPacketLabel : Label :=
  "_RNvMsn_NtCsgFX3jaOk65H_5alloc4syncINtB5_3ArcINtNtNtCs8ZKwes1zzDd_3std6thread9lifecycle6PacketuEE9drop_slowCsbEINLP2WzYj_8parallel"
def dropThreadLabel : Label :=
  "_RNvMsn_NtCsgFX3jaOk65H_5alloc4syncINtB5_3ArcNtNtNtCs8ZKwes1zzDd_3std6thread6thread5InnerNtNtBM_5alloc6SystemE9drop_slowBM_"
/-- `drop_glue` of the new thread's closure. -/
def dropClosureLabel : Label :=
  "_RINvNtCskADBYZwJmSU_4core3ptr9drop_glueNCINvNtNtCs8ZKwes1zzDd_3std6thread9lifecycle15spawn_uncheckedNCNCNvCsbEINLP2WzYj_8parallel4pool0s_0uEs_0EB1G_"
/-- `core::panicking::assert_failed` for two `c_int`s. -/
def assertFailedLabel : Label := "_RINvNtCskADBYZwJmSU_4core9panicking13assert_failedllECs8ZKwes1zzDd_3std"
/-- std's constant error for a stack size that is refused twice. -/
def sizeErrorLabel : Label := ".Lanon.d74135bdccc798679365a46b1d65ca28.233"

/-! ## The ends -/

/-- **A possible run from `s0` to `st` makes the call of `pthread_attr_destroy` that returns to directive `j`**, and the code that it returns is
not `0`. -/
def DestroyRefused [Host] (k j : Nat) (s0 st : MachineState) : Prop :=
  ∃ c, Runs Host.exe s0 c ∧ GaveFrom (· ≠ 0#32) "pthread_attr_destroy" (Host.addrOf (k + j)) c st

/-- **The ends of the closure at `k` after a refused thread**, on a run from `s0`: `process::abort`; `panic_fmt`, called by `__eprint` after a
failed `write` for the descriptor `2`; `assert_failed`, called by directive `698` or `747` after `pthread_attr_destroy` returned a code other
than `0`; or directive `721`, before the message, with std's counter of the thread ids at `2 ^ 64 - 1`. `e`: the address of the thread's
`errno`. -/
def RefusedEnd [Host] (k : Nat) (e : BitVec 64) (s0 st : MachineState) : Prop :=
  st.pc = Kraken.label! PoolSite.processAbortLabel ∨
    (∃ m1, AtStderrCause e ⟨m1, Kraken.label! ProverX64V3Clmul.Runtime.StdioEprint.entryLabel⟩ st) ∨
    (st.pc = Kraken.label! assertFailedLabel ∧
      ((retOf st.data = Host.addrOf (k + 699) ∧ DestroyRefused k 687 s0 st) ∨
        (retOf st.data = Host.addrOf (k + 748) ∧ DestroyRefused k 703 s0 st))) ∨
    (st.pc = Host.addrOf (k + 721) ∧ WordAt st.data.dmem (addrOf threadIdCounterLabel) 8 18446744073709551615)

/-- **An `io::Error` as the closure makes it here**: an operating system's code, or std's constant for a refused stack size. -/
def RefusedError [Kraken.Labels] (r : BitVec 64) : Prop := (∃ x : BitVec 64, r = x <<< 32 ||| 2#64) ∨ r = addrOf sizeErrorLabel

/-- **At directive `721`**, where the message begins, with all dropped and the error in R14. -/
def PrintAt [Host] (k : Nat) (rt : Runtime) (Sc : Nat) (σ : RtState) (c P tb : BitVec 64) (m : MachineData) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 721) ∧ rspOf st.data = fb m + 8#64 ∧ RefusedError (reg st.data .r14) ∧
    ∃ σ1 R, Refused rt Sc σ c P tb m σ1 [] R st.data

/-! ## The drop functions -/

/-- **The packet** at `pk` with `n` references, the weak count `1`, no scope and no result. -/
def PacketLeft (d : DataMem) (pk : BitVec 64) (n : Nat) : Prop :=
  WordAt d pk 8 n ∧ WordAt d (pk + 8#64) 8 1 ∧ WordAt d (pk + 16#64) 8 0 ∧ WordAt d (pk + 24#64) 8 0

/-- **The `Thread`** at `t` with `n` references, the weak count `1` and its name, `l` bytes at `nm`. -/
def ThreadLeft (d : DataMem) (t nm : BitVec 64) (l n : Nat) : Prop :=
  WordAt d t 8 n ∧ WordAt d (t + 8#64) 8 1 ∧ WordAt d (t + 24#64) 8 nm.toNat ∧ WordAt d (t + 32#64) 8 l

/-- **The words of the closure's vtable that its drop reads**: the closure's `drop_glue`, which is not at the address `0`, and its size. The
code does not call a drop function whose address is `0`. -/
def VtableWords [Kraken.Labels] (d : DataMem) : Prop :=
  WordAt d (addrOf threadVtableLabel) 8 (addrOf dropClosureLabel).toNat ∧ WordAt d (addrOf threadVtableLabel + 8#64) 8 64 ∧
    addrOf dropClosureLabel ≠ 0

/-- **`drop_glue::<Box<ThreadInit>>`** of the start block at RDI: it frees the block and the closure, and drops one reference to the packet and
one to the `Thread`, so one of each is left. It reads the closure's vtable, which is the caller's data memory and in none of the blocks. -/
def DropInitSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ p t s f pk nm i l, Spec (Kraken.label! dropInitLabel)
    (fun m ↦ CallOk rt S σ (turnBlks s f pk t [(nm, l)]) m ∧ reg m .rdi = s ∧ Given m.dmem p t s f pk nm i l ∧
      VtableWords m.dmem ∧ Hrk.CallerBytes σ S m (addrOf threadVtableLabel) 32 ∧
      ∀ q, InRange (addrOf threadVtableLabel) 32 q → ¬ InBlks (turnBlks s f pk t [(nm, l)]) q)
    (fun m m' ↦ (∃ σ', Eff rt S σ σ' NoG (turnBlks s f pk t [(nm, l)]) [(pk, 48), (t, 48), (nm, l)] m m') ∧
      PacketLeft m'.dmem pk 1 ∧ ThreadLeft m'.dmem t nm l 1)

/-- **`Arc::<Packet<()>>::drop_slow`** of the packet at RDI, whose last reference is gone: it frees the packet. -/
def DropPacketSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ pk, Spec (Kraken.label! dropPacketLabel) (fun m ↦ CallOk rt S σ [(pk, 48)] m ∧ reg m .rdi = pk ∧ PacketLeft m.dmem pk 0)
    (fun m m' ↦ ∃ σ', Eff rt S σ σ' NoG [(pk, 48)] [] m m')

/-- **`Arc::<thread::Inner>::drop_slow`** of the `Thread` at RDI, whose last reference is gone: it frees the name and the `Thread`. -/
def DropThreadSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ t nm l, Spec (Kraken.label! dropThreadLabel)
    (fun m ↦ CallOk rt S σ [(t, 48), (nm, l)] m ∧ reg m .rdi = t ∧ ThreadLeft m.dmem t nm l 0)
    (fun m m' ↦ ∃ σ', Eff rt S σ σ' NoG [(t, 48), (nm, l)] [] m m')

/-- **The three drop functions of this stretch** meet their contracts. -/
structure RefusedDrops [Host] (rt : Runtime) (S : Nat) : Prop where
  init : DropInitSpec rt S
  packet : DropPacketSpec rt S
  thread : DropThreadSpec rt S

/-! ## The hypotheses -/

/-- **Not met by the pinned code**, as `PrintAt` leaves the word `OS_FUNCTIONS` free. The message and the abort from directive `721`: the ends are those of `RefusedEnd` but the assertion. -/
def MessageEnds [Host] (k : Nat) (rt : Runtime) (Sc : Nat) (σ : RtState) (c P tb e : BitVec 64) (m : MachineData) : Prop :=
  ∀ st, PrintAt k rt Sc σ c P tb m st → Eventually (step1 Host.exe) (RefusedEnd k e st) st

/-- **What this stretch takes**, for one entry `m` of the closure. -/
structure RefusedHyps [Host] (k : Nat) (rt : Runtime) (Sc : Nat) (σ : RtState) (c P tb : BitVec 64) (T : Nat) (m : MachineData) (A : Attrs)
    (e : BitVec 64) : Prop where
  placed : NativeRustcX64.Placed ProverX64V3Clmul.Pool.ParallelPoolClosure02.code k
  pre : ClosurePre rt Sc σ c P T m
  ready : OsReady Sc σ m
  slot : SlotRead Sc σ c P tb m "pthread_attr_destroy"
  destroy : AttrDestroySpec rt A Sc
  drops : RefusedDrops rt Sc
  vtable : (ReadOnly Sc σ c P tb m (addrOf threadVtableLabel, 32) ∧
    ∀ q, InRange (addrOf threadVtableLabel) 32 q → ¬ InRange (addrOf hrkOsFunctions) 8 q) ∧ VtableWords m.dmem
  message : MessageEnds k rt Sc σ c P tb e m

end

public section

variable [Host] {k : Nat} {e : BitVec 64} {s0 s1 st : MachineState}

theorem DestroyRefused.from {j : Nat} (hr : Runs Host.exe s0 s1) (h : DestroyRefused k j s1 st) : DestroyRefused k j s0 st :=
  let ⟨c, h1, h2⟩ := h; ⟨c, hr.trans h1, h2⟩

theorem DestroyRefused.later {j : Nat} {st' : MachineState} (h : DestroyRefused k j s0 st) (hr : Runs Host.exe st st') :
    DestroyRefused k j s0 st' :=
  let ⟨c, h1, h2, h3, r, h4, h5, h6⟩ := h; ⟨c, h1, h2, h3, r, h4, h5, h6.trans hr⟩

/-- An end of a run from a later state. -/
theorem RefusedEnd.from (hr : Runs Host.exe s0 s1) (h : RefusedEnd k e s1 st) : RefusedEnd k e s0 st := by
  rcases h with h | h | ⟨h, h'⟩ | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl ⟨h, h'.imp (fun h ↦ ⟨h.1, h.2.from hr⟩) fun h ↦ ⟨h.1, h.2.from hr⟩⟩))
  · exact .inr (.inr (.inr h))

/-- **They are at stop entries**, but for the used up thread ids. -/
theorem RefusedEnd.stop (h : RefusedEnd k e s0 st) :
    AtStop st ∨ WordAt st.data.dmem (addrOf threadIdCounterLabel) 8 18446744073709551615 := by
  rcases h with h | h | h | h
  · exact .inl ⟨PoolSite.processAbortLabel, by simp [stopEntries, PoolSite.processAbortLabel], h⟩
  · obtain ⟨_, ⟨_, _, h, _⟩, _⟩ := h
    exact .inl ⟨Hrk.panicFmtLabel, by simp [stopEntries, Hrk.panicFmtLabel], h⟩
  · exact .inl ⟨assertFailedLabel, by simp [stopEntries, assertFailedLabel], h.1⟩
  · exact .inr h.2

end

#guard_axioms RefusedEnd.stop

end ProverAsm.Runtime.X64.PoolInit
