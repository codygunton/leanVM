module

public import ProverAsm.Runtime.X64.PoolInit.RefusedState
public import ProverAsm.Runtime.X64.PoolInit.CallGave

/-!
# What the closure of `POOL`'s setup does after a refused thread: contracts and named ends (x86-64)

- `RefusedEnd k e s0 st`: the ends of this stretch, each with its call: `process::abort` after the message; `panic_fmt` in `__eprint`, after a
  `write` for `stderr` that failed; std's assertion on `pthread_attr_destroy`, after such a call that returned a code other than `0`; and
  `__eprint`'s entry where std's thread ids are used up.
- `refusedMessage`: the message, with the bytes that its formatting reads.
- `RefusedHyps`: what the proof takes.

**Open**, premises on pinned code: `DropInitSpec`, `DropPacketSpec` and `DropThreadSpec`, the three drop functions that the closure calls here.
The code of the first and the last is not among the ingested functions.
-/

namespace ProverAsm.Runtime.X64.PoolInit

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Topo ProverAsm.Runtime.Eprint
open ProverAsm.Runtime.Spawn ProverAsm.Runtime.Hrk
open NativeRustcX64.Sym (addr_add)
open ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.DispKit (Runs BackFrom)

@[expose] public section

/-! ## The labels -/

/-- `drop_glue::<Box<ThreadInit>>`, `Arc::<Packet<()>>::drop_slow` and `Arc::<thread::Inner>::drop_slow`. -/
def dropInitLabel : Label :=
  "_RINvNtCskADBYZwJmSU_4core3ptr9drop_glueINtNtCsgFX3jaOk65H_5alloc5boxed3BoxNtNtNtCs8ZKwes1zzDd_3std6thread9lifecycle10ThreadInitEEB1g_"
def dropPacketLabel : Label :=
  "_RNvMsn_NtCsgFX3jaOk65H_5alloc4syncINtB5_3ArcINtNtNtCs8ZKwes1zzDd_3std6thread9lifecycle6PacketuEE9drop_slowCsbEINLP2WzYj_8parallel"
def dropThreadLabel : Label :=
  "_RNvMsn_NtCsgFX3jaOk65H_5alloc4syncINtB5_3ArcNtNtNtCs8ZKwes1zzDd_3std6thread6thread5InnerNtNtBM_5alloc6SystemE9drop_slowBM_"
/-- `core::panicking::assert_failed` for two `c_int`s, and `std::process::abort`. -/
def assertFailedLabel : Label := "_RINvNtCskADBYZwJmSU_4core9panicking13assert_failedllECs8ZKwes1zzDd_3std"
def abortLabel : Label := "_RNvNtCs8ZKwes1zzDd_3std7process5abort"
/-- The template of the message, and the two functions that format its arguments: the thread's number and the error. -/
def refusedTemplateLabel : Label := ".Lanon.607ba1a7bd7acfc380732952602b524f.24"
def numberFmtLabel : Label := "_RNvXsd_NtNtNtCskADBYZwJmSU_4core3fmt3num3impyNtB9_7Display3fmt"
def errorFmtLabel : Label := "_RNvXs3_NtNtCskADBYZwJmSU_4core2io5errorNtB5_5ErrorNtNtB9_3fmt7Display3fmt"
/-- std's constant error for a stack size that is refused twice. -/
def sizeErrorLabel : Label := ".Lanon.d74135bdccc798679365a46b1d65ca28.233"

/-! ## The ends -/

/-- **A possible run from `s0` to `st` makes the call of `pthread_attr_destroy` that returns to directive `j`**, and the code that it returns is
not `0`. -/
def DestroyRefused [Host] (k j : Nat) (s0 st : MachineState) : Prop :=
  ∃ c, Runs Host.exe s0 c ∧ GaveFrom (· ≠ 0#32) "pthread_attr_destroy" (Host.addrOf (k + j)) c st

/-- **The ends of the closure at `k` after a refused thread**, on a run from `s0`: `process::abort`, called by directive `733`; `panic_fmt`,
called by `__eprint` after a failed `write` for the descriptor `2`; `assert_failed`, called by directive `698` or `747` after
`pthread_attr_destroy` returned a code other than `0`; or the call of `__eprint` by directive `732` with std's counter of the thread ids at
`2 ^ 64 - 1`. `e`: the address of the thread's `errno`. -/
def RefusedEnd [Host] (k : Nat) (e : BitVec 64) (s0 st : MachineState) : Prop :=
  (st.pc = Kraken.label! abortLabel ∧ retOf st.data = Host.addrOf (k + 734)) ∨ AtStderrCause e s0 st ∨
    (st.pc = Kraken.label! assertFailedLabel ∧
      ((retOf st.data = Host.addrOf (k + 699) ∧ DestroyRefused k 687 s0 st) ∨
        (retOf st.data = Host.addrOf (k + 748) ∧ DestroyRefused k 703 s0 st))) ∨
    (st.pc = Kraken.label! ProverX64V3Clmul.Runtime.StdioEprint.entryLabel ∧ retOf st.data = Host.addrOf (k + 733) ∧
      WordAt st.data.dmem (addrOf threadIdCounterLabel) 8 18446744073709551615)

/-! ## The message -/

/-- **An `io::Error` as the closure makes it here**: an operating system's code, or std's constant for a refused stack size. -/
def RefusedError [Kraken.Labels] (r : BitVec 64) : Prop := (∃ x : BitVec 64, r = x <<< 32 ||| 2#64) ∨ r = addrOf sizeErrorLabel

/-- **The message with the error `r`**, from the closure's frame at `b`: its two arguments are the thread's number, at `48`, and the error, at
`56`. Its formatting reads them, the argument table at `248`, and bytes in `C`, which are as in `d0`. -/
def refusedMessage [Kraken.Labels] (C : BitVec 64 → Prop) (d0 : DataMem) (b r : BitVec 64) : Message where
  tpl := addrOf refusedTemplateLabel
  args := b + BitVec.ofNat 64 248
  foot q := C q ∨ InRange (b + BitVec.ofNat 64 48) 16 q ∨ InRange (b + BitVec.ofNat 64 248) 32 q
  Is d := (∀ q, C q → d.get? q = d0.get? q) ∧ (∃ v, WordAt d (b + BitVec.ofNat 64 48) 8 v) ∧ WordAt d (b + BitVec.ofNat 64 56) 8 r.toNat ∧
    WordAt d (b + BitVec.ofNat 64 248) 8 (b + BitVec.ofNat 64 48).toNat ∧ WordAt d (b + BitVec.ofNat 64 256) 8 (addrOf numberFmtLabel).toNat ∧
    WordAt d (b + BitVec.ofNat 64 264) 8 (b + BitVec.ofNat 64 56).toNat ∧ WordAt d (b + BitVec.ofNat 64 272) 8 (addrOf errorFmtLabel).toNat
  frame d d' h he := by
    obtain ⟨h0, ⟨v, h1⟩, h2, h3, h4, h5, h6⟩ := h
    have ha : ∀ {o v : Nat}, o + 8 ≤ 16 → WordAt d (b + BitVec.ofNat 64 48 + BitVec.ofNat 64 o) 8 v →
        WordAt d' (b + BitVec.ofNat 64 48 + BitVec.ofNat 64 o) 8 v := fun ho hw ↦
      word_blk (n := 16) ho (by decide) (fun q hq ↦ he q (.inr (.inl hq))) hw
    have hb : ∀ {o v : Nat}, o + 8 ≤ 32 → WordAt d (b + BitVec.ofNat 64 248 + BitVec.ofNat 64 o) 8 v →
        WordAt d' (b + BitVec.ofNat 64 248 + BitVec.ofNat 64 o) 8 v := fun ho hw ↦
      word_blk (n := 32) ho (by decide) (fun q hq ↦ he q (.inr (.inr hq))) hw
    refine ⟨fun q hq ↦ (he q (.inl hq)).trans (h0 q hq), ⟨v, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
    · have := ha (o := 0) (by decide) (by rw [BitVec.add_zero]; exact h1)
      rwa [BitVec.add_zero] at this
    · have := ha (o := 8) (by decide) (by rw [addr_add]; exact h2)
      rwa [addr_add] at this
    · have := hb (o := 0) (by decide) (by rw [BitVec.add_zero]; exact h3)
      rwa [BitVec.add_zero] at this
    · have := hb (o := 8) (by decide) (by rw [addr_add]; exact h4)
      rwa [addr_add] at this
    · have := hb (o := 16) (by decide) (by rw [addr_add]; exact h5)
      rwa [addr_add] at this
    · have := hb (o := 24) (by decide) (by rw [addr_add]; exact h6)
      rwa [addr_add] at this

/-! ## The drop functions -/

/-- **The packet** at `pk` with `n` references, the weak count `1`, no scope and no result. -/
def PacketLeft (d : DataMem) (pk : BitVec 64) (n : Nat) : Prop :=
  WordAt d pk 8 n ∧ WordAt d (pk + 8#64) 8 1 ∧ WordAt d (pk + 16#64) 8 0 ∧ WordAt d (pk + 24#64) 8 0

/-- **The `Thread`** at `t` with `n` references, the weak count `1` and its name, `l` bytes at `nm`. -/
def ThreadLeft (d : DataMem) (t nm : BitVec 64) (l n : Nat) : Prop :=
  WordAt d t 8 n ∧ WordAt d (t + 8#64) 8 1 ∧ WordAt d (t + 24#64) 8 nm.toNat ∧ WordAt d (t + 32#64) 8 l

/-- **`drop_glue::<Box<ThreadInit>>`** of the start block at RDI: it frees the block and the closure, and drops one reference to the packet and
one to the `Thread`, so one of each is left. -/
def DropInitSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ p t s f pk nm i l, Spec (Kraken.label! dropInitLabel)
    (fun m ↦ CallOk rt S σ (turnBlks s f pk t [(nm, l)]) m ∧ reg m .rdi = s ∧ Given m.dmem p t s f pk nm i l)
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

/-- **`__eprint` for the message of this stretch**: it returns, or it is at its stop after a failed `write`. `C` and `d0`: the constants that the
formatting reads. -/
def EprintEnds [Host] (rt : Runtime) (S : Nat) (tb e : BitVec 64) (C : BitVec 64 → Prop) (d0 : DataMem) : Prop :=
  ∀ b r σ m, RefusedError r → EprintPre rt S σ tb (refusedMessage C d0 b r) m → Eventually (step1 Host.exe)
    (fun st ↦ (BackFrom m st ∧ EprintPost rt S σ tb m st.data) ∨
      AtStderrCause e ⟨m, Kraken.label! ProverX64V3Clmul.Runtime.StdioEprint.entryLabel⟩ st)
    ⟨m, Kraken.label! ProverX64V3Clmul.Runtime.StdioEprint.entryLabel⟩

/-- **Constants** at the closure's entry `m`: bytes that neither the setup nor `__eprint` writes, as in `d0`. -/
def ConstAt [Kraken.Labels] (Sc : Nat) (σ : RtState) (c P tb : BitVec 64) (m : MachineData) (C : BitVec 64 → Prop) (d0 : DataMem) : Prop :=
  ∀ q, C q → (m.dmem.get? q).isSome ∧ ¬ VT Sc σ c P tb m q ∧ ¬ scratchRet m (Sc + 736) q ∧ ¬ InRegions (eprintStatics tb) q ∧
    m.dmem.get? q = d0.get? q

/-- **What this stretch takes**, for one entry `m` of the closure. -/
structure RefusedHyps [Host] (k : Nat) (rt : Runtime) (Sc : Nat) (σ : RtState) (c P tb : BitVec 64) (T : Nat) (m : MachineData) (A : Attrs)
    (e : BitVec 64) (C : BitVec 64 → Prop) (d0 : DataMem) : Prop where
  placed : NativeRustcX64.Placed ProverX64V3Clmul.Pool.ParallelPoolClosure02.code k
  pre : ClosurePre rt Sc σ c P T m
  ready : EprintReady Sc σ c P tb m
  const : ConstAt Sc σ c P tb m C d0
  slot : SlotRead Sc σ c P tb m "pthread_attr_destroy"
  destroy : AttrDestroySpec rt A Sc
  drops : RefusedDrops rt Sc
  eprint : EprintEnds rt Sc tb e C d0

end

public section

variable [Host] {k : Nat} {e : BitVec 64} {s0 s1 st : MachineState}

theorem DestroyRefused.from {j : Nat} (hr : Runs Host.exe s0 s1) (h : DestroyRefused k j s1 st) : DestroyRefused k j s0 st :=
  let ⟨c, h1, h2⟩ := h; ⟨c, hr.trans h1, h2⟩

/-- An end of a run from a later state. -/
theorem RefusedEnd.from (hr : Runs Host.exe s0 s1) (h : RefusedEnd k e s1 st) : RefusedEnd k e s0 st := by
  rcases h with h | ⟨h, c, r, ⟨h1, h2⟩, h3⟩ | ⟨h, h'⟩ | h
  · exact .inl h
  · exact .inr (.inl ⟨h, c, r, ⟨hr.trans h1, h2⟩, h3⟩)
  · exact .inr (.inr (.inl ⟨h, h'.imp (fun h ↦ ⟨h.1, h.2.from hr⟩) fun h ↦ ⟨h.1, h.2.from hr⟩⟩))
  · exact .inr (.inr (.inr h))

/-- **They are at stop entries**, but for the used up thread ids. -/
theorem RefusedEnd.stop (h : RefusedEnd k e s0 st) :
    AtStop st ∨ WordAt st.data.dmem (addrOf threadIdCounterLabel) 8 18446744073709551615 := by
  rcases h with h | h | h | h
  · exact .inl ⟨abortLabel, by simp [stopEntries, abortLabel], h.1⟩
  · obtain ⟨⟨_, _, h, _⟩, _⟩ := h
    exact .inl ⟨panicFmtLabel, by simp [stopEntries, panicFmtLabel], h⟩
  · exact .inl ⟨assertFailedLabel, by simp [stopEntries, assertFailedLabel], h.1⟩
  · exact .inr h.2.2

end

#guard_axioms RefusedEnd.stop

end ProverAsm.Runtime.X64.PoolInit
