import ProverX64V3Clmul.Runtime.Threads.BetweenRun
import ProverX64V3Clmul.Runtime.Threads.Start.LibCall

/-!
# The converter's kit: a library call as one step of thread 0's stretch

Each C function thread 0 calls between two dispatches is one `StepMine` step, from the call's contract in the thread
model. The thread model already has the contract's step (`StepAt`) for each: `Start.stepAt_lib` (a call by
`LibCallAt`: `log10`, `__cxa_thread_atexit_impl`, ...), `Start.stepAt_libF` (the allocator's entries),
`Start.stepAt_free`, `Start.stepAt_errno`, `Start.stepAt_tls`, `Site.stepAt_mem` (`memcpy`, `memmove`, `memset`,
`bcmp`). `StepMine` asks one thing more of a library call: its post at the CALL'S OWN END, with the blocks held after
it (`heldStep`). `stepMine_of_stepAt` gives it from the step's post at an end within the rely, once the post does not
look at the bytes outside `MineE` (what every post of a sequential proof of thread 0 is) and takes the held blocks
`heldStep` leaves. It asks two facts more of each step, for the pool's window (F', R'): a call gives the library no
byte of `IdleW` it did not own (the contract's ends, `hF`), and the step reads no byte of `IdleW` but of `E` (an
instruction's read spans within `MineE`; a call's read set `Call.rd`).

- `keeps_lib`: the rely ignores what a library state that owns none of its bytes changes (`StepAt`'s rely clause);
- `stepMine_of_stepAt`: any step's `StepAt`, with F' and R', as a `StepMine` step;
- `stepMine_tls`: `__tls_get_addr`, by `TlsCalls`, its post read at the call's own end.
-/

namespace ProverAsm.Threads.ConvKit

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64
open ProverAsm.Threads.Lift (StepAt EndIn Keeps)

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}

omit [Host] in
/-- The rely `Keeps M` ignores what a library state that owns no byte of `M` may change. -/
theorem keeps_lib {M : BitVec 64 → Prop} {g' : G} {d₁ d₂ d₃ : DataMem} (hg : NoOwn Call M g') (h : Keeps M d₁ d₂)
    (h3 : ∀ q, ¬ Call.own g' q → d₃.get? q = d₂.get? q) : Keeps M d₁ d₃ :=
  fun q hq ↦ (h3 q (hg q hq)).trans (h q hq)

/-- **A step as a step of thread 0's stretch**: its `StepAt` within the rely `MineE`; at a call, its post at an end `m₁`
of the call within the rely, carried to the real end `st` (which agrees with `m₁` on `MineE` and in its registers)
with the blocks `heldStep` leaves (`hP`), and the call's ends giving the library no byte of `IdleW` (`hF`, F'); its
reads (`hrd`, `hrdl`, R'). -/
theorem stepMine_of_stepAt {tb : BitVec 64} {L : PoolLayout} {E : BitVec 64 → Prop} {H : List (BitVec 64 × Nat)}
    {s : MachineState} {P : MachineState → List (BitVec 64 × Nat) → Prop}
    (h : StepAt lib Call Spawn tb (IdleW L) (Keeps (MineE L E H)) (NoOwn Call (MineE L E H)) s fun s' ↦ P s' H)
    (hP : ∀ (st : MachineState) (m₁ : MachineData), P ⟨m₁, st.pc⟩ H → Keeps (MineE L E H) m₁.dmem st.data.dmem →
      st.data = { m₁ with dmem := st.data.dmem } → P st (heldStep glibcAlloc s.pc s.data st.data H))
    (hF : ∀ g d, NoOwn Call (MineE L E H) g → Keeps (MineE L E H) s.data.dmem d → ∀ Q : G → MachineState → Prop,
      Call.call tb g (view s d) Q →
        Call.call tb g (view s d) fun g' st ↦ Q g' st ∧ ∀ q, IdleW L q → ¬ Call.own g q → ¬ Call.own g' q)
    (hrd : ¬ lib s.pc → stepS Host.exe s fun _ rs _ ↦ ∀ sp ∈ rs, ∀ a ∈ addrs sp, MineE L E H a)
    (hrdl : lib s.pc → ∀ g d, NoOwn Call (MineE L E H) g → Keeps (MineE L E H) s.data.dmem d →
      ∀ q, Call.rd tb g (view s d) q → IdleW L q → E q) :
    StepMine lib Call Spawn tb L E H s P := by
  refine ⟨h, fun hl g d hg hd Q hQ ↦ ?_, hrd, hrdl⟩
  rcases h with ⟨hnl, -⟩ | ⟨-, -, hlib⟩
  · exact absurd hl hnl
  obtain ⟨-, -, -, -, -, -, hc⟩ := hlib g d hg hd
  refine Call.mono _ _ _ _ _ (fun g' st ⟨hq, hf⟩ ↦ hq hf) (hF g d hg hd _ (hc (fun g' st ↦
    (∀ q, IdleW L q → ¬ Call.own g q → ¬ Call.own g' q) → Q g' st) fun g' st hmono ⟨m₁, hp, hR, he⟩ hk hf ↦
      hQ g' st hmono hf hk (hP st m₁ hp hR he)))

/-- **`__tls_get_addr` as one step of thread 0's stretch** (`StepMine`), by `TlsCalls`: entered as `TlsPre` asks on
every view the rely allows (`hpre`), writing its stack and thread 0's `errno` word (`hW0`, within the listed `Wr`, none
of the idle pool's bytes), and each return meets `P` with the held blocks unchanged (`__tls_get_addr` is no allocator
entry: `hheld`). Its post is read at the call's own end directly (`TlsCalls`' contract is an `iff`), with no
condition on `P`; its ends keep the library's state, so it gives the library nothing (F'); its read set is off the
idle bytes but `E` (`hrdl`, R'). -/
theorem stepMine_tls {rt : Runtime} {off tb : BitVec 64} {L : PoolLayout} {E : BitVec 64 → Prop}
    {H : List (BitVec 64 × Nat)} {Wr : BitVec 64 → Prop} {wl : List (BitVec 64)} {s : MachineState}
    {P : MachineState → List (BitVec 64 × Nat) → Prop} (hT : TlsCalls rt Call off)
    (hl : lib s.pc) (hsys : s.pc ≠ Kraken.label! "syscall") (hpc : s.pc = Kraken.label! "__tls_get_addr")
    (hsp : ∀ g d g' st' o, NoOwn Call (MineE L E H) g → Keeps (MineE L E H) s.data.dmem d →
      ¬ Spawn tb g (view s d) g' st' o)
    (hpre : ∀ g d, NoOwn Call (MineE L E H) g → Keeps (MineE L E H) s.data.dmem d →
      TlsPre rt (Call.ok g) (Call.own g) (view s d).data)
    (hW0 : ∀ q, libWr rt (fun _ ↦ InRange (tb + off) 4) s.data q → Wr q)
    (hwl : ∀ q, Wr q → q ∈ wl) (hF : ∀ q, IdleW L q → ¬ Wr q)
    (hM : ∀ g, NoOwn Call (MineE L E H) g → ∀ q, Wr q → ¬ Call.own g q)
    (hheld : ∀ m', heldStep glibcAlloc s.pc s.data m' H = H)
    (hP : ∀ g d st', NoOwn Call (MineE L E H) g → Keeps (MineE L E H) s.data.dmem d → RetOf (fun m m' ↦
      reg m' .rax = tb + BitVec.ofNat 64 (wordOf m.dmem (reg m .rdi + 8#64) 8) ∧
      SameOutside m.dmem m'.dmem (fun q ↦ libWr rt (fun _ ↦ InRange (tb + off) 4) m q ∨ Call.own g q) ∧
      SavedOff (Call.own g) m m' ∧ HoleKept m m' ∧ m'.df = false) (view s d).data st' → P st' H)
    (hrdl : ∀ g d, NoOwn Call (MineE L E H) g → Keeps (MineE L E H) s.data.dmem d →
      ∀ q, Call.rd tb g (view s d) q → IdleW L q → E q) :
    StepMine lib Call Spawn tb L E H s P := by
  refine ⟨Start.stepAt_tls (Lg := NoOwn Call (MineE L E H)) hT hl hsys hpc hsp hpre hW0 hwl hF hM
    (fun g d st' hg hd hr ↦ hP g d st' hg hd hr) (fun _ _ _ ↦ rfl) (fun _ _ _ _ hg h h3 ↦ keeps_lib hg h h3),
    fun _ g d hg hd Q hQ ↦ ?_, fun hnl ↦ absurd hl hnl, fun _ ↦ hrdl⟩
  obtain ⟨-, -, hiff⟩ := hT tb g (view s d) hpc
  refine (hiff Q).2 ⟨hpc, hpre g d hg hd, fun st' hr ↦ ?_⟩
  refine hQ g st' (fun _ _ h ↦ h) (fun _ _ h ↦ h) (fun q hq ↦ hr.2.2.2.1 q ?_) ?_
  · rintro (hw | ho)
    · exact hF q hq.1 (hW0 q hw)
    · exact hq.2.1 ho
  · rw [hheld]
    exact hP g d st' hg hd hr

end

end ProverAsm.Threads.ConvKit
