import ProverX64V3Clmul.Runtime.Threads.BetweenRun
import ProverX64V3Clmul.Runtime.Threads.Start.LibCall
import ProverX64V3Clmul.Runtime.Threads.FrameRun

/-!
# The converter's pilot (a trial, not for landing): a library call and a leaf walk as `StepMine` steps

- `stepMine_tls`: `__tls_get_addr` as ONE `StepMine` step, from the library's contract in the thread model
  (`TlsCalls`: `LibCalls`' `rd`, `wr`, `own`), by `Start.stepAt_tls` and the call's post at its own end. Once per C
  function.
- `deep_call_acc`: `transform`'s walk to `__tls_get_addr` (`Transform.deep_call`, row 5) with each step accessing only
  the bytes of the small memory it is proved on, from its landed statement (`deep_call_frame`, `FrameStep.acc`); no walk
  touched.
-/

namespace ProverAsm.Threads.Pilot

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

/-- **`__tls_get_addr` as one step of thread 0's stretch** (`StepMine`), by `TlsCalls`: entered as `TlsPre` asks on
every view the rely allows (`hpre`), writing its stack and thread 0's `errno` word (`hW0`, within the listed `Wr`, none
of the idle pool's bytes), and each return meets `P` with the held blocks unchanged (`__tls_get_addr` is no allocator
entry: `hheld`). -/
theorem stepMine_tls {rt : Runtime} {off tb : BitVec 64} {L : PoolLayout} {H : List (BitVec 64 × Nat)}
    {Wr : BitVec 64 → Prop} {wl : List (BitVec 64)} {s : MachineState}
    {P : MachineState → List (BitVec 64 × Nat) → Prop} (hT : TlsCalls rt Call off)
    (hl : lib s.pc) (hsys : s.pc ≠ Kraken.label! "syscall") (hpc : s.pc = Kraken.label! "__tls_get_addr")
    (hsp : ∀ g d g' st' o, NoOwn Call (Mine L H) g → Keeps (Mine L H) s.data.dmem d →
      ¬ Spawn tb g (view s d) g' st' o)
    (hpre : ∀ g d, NoOwn Call (Mine L H) g → Keeps (Mine L H) s.data.dmem d →
      TlsPre rt (Call.ok g) (Call.own g) (view s d).data)
    (hW0 : ∀ q, libWr rt (fun _ ↦ InRange (tb + off) 4) s.data q → Wr q)
    (hwl : ∀ q, Wr q → q ∈ wl) (hF : ∀ q, IdleW L q → ¬ Wr q)
    (hM : ∀ g, NoOwn Call (Mine L H) g → ∀ q, Wr q → ¬ Call.own g q)
    (hheld : ∀ m', heldStep glibcAlloc s.pc s.data m' H = H)
    (hP : ∀ g d st', NoOwn Call (Mine L H) g → Keeps (Mine L H) s.data.dmem d → RetOf (fun m m' ↦
      reg m' .rax = tb + BitVec.ofNat 64 (wordOf m.dmem (reg m .rdi + 8#64) 8) ∧
      SameOutside m.dmem m'.dmem (fun q ↦ libWr rt (fun _ ↦ InRange (tb + off) 4) m q ∨ Call.own g q) ∧
      SavedOff (Call.own g) m m' ∧ HoleKept m m' ∧ m'.df = false) (view s d).data st' → P st' H) :
    StepMine lib Call Spawn tb L H s P := by
  refine ⟨Start.stepAt_tls (Lg := NoOwn Call (Mine L H)) hT hl hsys hpc hsp hpre hW0 hwl hF hM
    (fun g d st' hg hd hr ↦ hP g d st' hg hd hr) (fun _ _ _ ↦ rfl) (fun _ _ _ _ hg h h3 ↦ keeps_lib hg h h3),
    fun _ g d hg hd Q hQ ↦ ?_⟩
  obtain ⟨-, -, hiff⟩ := hT tb g (view s d) hpc
  refine (hiff Q).2 ⟨hpc, hpre g d hg hd, fun st' hr ↦ ?_⟩
  refine hQ g st' (fun _ _ h ↦ h) (fun q hq ↦ hr.2.2.2.1 q ?_) ?_
  · rintro (hw | ho)
    · exact hF q hq.1 (hW0 q hw)
    · exact hq.2.1 ho
  · rw [hheld]
    exact hP g d st' hg hd hr

end

section
variable [Host]
open NativeRustc ProverAsm.Threads.FrameRun ProverX64V3Clmul.Ntt ProverX64V3Clmul.Ntt.Transform ProverAsm.Statement
  ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

/-- The bytes mapped in `d`. -/
def Dom (d : DataMem) (q : BitVec 64) : Prop := d.get? q ≠ none

/-- **Row 5 by the frame, each step confined**: `transform`'s walk from 1021 to the call of `__tls_get_addr`, from
every memory `d₀` under the real one on which the frame is the walk's environment, reads and writes only `d₀`'s bytes,
and ends as `deep_call` says, of a sub-memory with `d₀`'s domain. -/
theorem deep_call_acc {k : Nat} (hk : Placed AdditiveNttF64Transform.code k) {m : MachineData} {B : BitVec 64}
    {d₀ : DataMem} (hsub : MemSub d₀ m.dmem) (hwf : (dcEnv k B { m with dmem := d₀ }).WFRo)
    (hsp : rspOf m = B + 8#64) (hdi : reg m .rdi = addrOf inTaskTlsIndexLabel) :
    Eventually (Sym.step1Acc (Dom d₀) (Dom d₀) Host.exe) (OnSmall d₀ fun st' ↦
      st'.pc = Kraken.label! "__tls_get_addr@PLT" ∧
      retOf st'.data = Host.addrOf (k + 1022) ∧ rspOf st'.data = B ∧
      reg st'.data .rdi = addrOf inTaskTlsIndexLabel ∧ reg st'.data .rbp = reg m .rbp ∧
      reg st'.data .r14 = reg m .r14 ∧ st'.data.df = m.df ∧ Kept d₀ st'.data.dmem ∧
      SameOutside d₀ st'.data.dmem (InRange B 8)) ⟨m, Host.addrOf (k + 1021)⟩ :=
  (deep_call_frame hk (M := Dom d₀) (fun _ h ↦ h) hsub hwf hsp hdi).frameAcc

end

end ProverAsm.Threads.Pilot
