import ProverX64V3Clmul.Runtime.Threads.Inv.SeamBridge

/-!
# The sequential drain run against the real window, through `R` (SEAM-RELATION §5; statement only)

The plan owner's choice: keep today's `DrainSpecMachine` with DRAIN-FIRST, and prove its role from the window. The one
new obligation (`SeqRel`, stated here, not proved): the SEQUENTIAL run from the chain's state `o` at a site's opening
(`step1 Host.exe`, thread 0 alone: `drain` runs every claim itself) and the REAL window from the real opening `oᵣ`
end in related states, when `o` and `oᵣ` are related.

**The relation `Rel Hid Rg (sᵣ, s)`** (SEAM-RELATION §1): the same pc, DF and FS base; the registers in `Rg` the same;
the memory the same, the mapping included, off the hidden set `Hid`; on `Hid`, `s` is unmapped or holds ANY value.

**The hidden set, a function of the moment** (`HidOpen`, `HidEnd`, of the run's state at that moment):
- the bytes an idle or starting worker writes (`WorkerW`: the other workers' entries of the array, their records,
  thread-locals, `errno` words and stacks, the statics the idle pool writes), and the library's bytes at that moment
  (`Call.own (r.s n).lib`);
- the pool's counts: the counter (`p + 128`), `Pool::entry` and `exited`. At an end they differ: the sequential run
  joins no worker (`Waited p 0`), the real one `j` of them (`Waited p j`); between two dispatches the entry word is
  closed in both, at different values;
- at an end only: `drain`'s scratch stack (the sequential run puts the claims' frames there, the real one on the
  workers' stacks) and the runtime's bytes the scratches may grow into (`ScratchFree`, as the contract's `Free`).

**NOT hidden** (the reader's three cases):
- **the generation** (`p + 0`): thread 0 is its only writer in both runs (idle workers only load it, W2); at `o` the
  two agree (not hidden), and the opening's `lock incq` moves both from `v` to `v + 1`. So thread 0's generation loads
  read the same value in both runs, and a LATER opening (the next generation) starts from equal words again;
- **the array's pointer and length** (`p + 576`, 16 bytes): written once in the pool's setup, read by all;
- the rest of thread 0's bytes (`Mine`), the image, the job's inputs and outputs.

**The wake loop and its futex waits.** The wake loop reads the workers' entries (parked flag, `Once` word, handle) and
the parker words: all hidden. The sequential run reads the chain's values, the real one the workers'; the loop may
wake other workers, or none. A futex wake is a system call with no memory effect in the sequential step
(`FutexWakePre`, `NoEffectPost`), and its stores (the parker words, `xchg`) are to hidden bytes. So the two runs may
take different paths inside the site between `o` and `drain`'s call, and differ in caller-saved registers and flags,
but reach `drain`'s call with the same callee-saved registers and RSP (`QuietOpen.last`). The idle entry word is read
by no step of thread 0 between two dispatches (`ReadsOffAt` allows it; the sites store it, at the opening only).

**At the end** `Rg` is RSP and the callee-saved registers (`RgEnd`): the caller-saved registers and the flags may
differ (which tasks thread 0's `drain` took, what `exited` it read). At the next opening `Rg` is all registers again:
the stretch from `out` must write each caller-saved register before it reads it (gap G-reg, below).
-/

namespace ProverAsm.Threads.Inv.Seq

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64 ProverX64V3Clmul.Pool
open ProverAsm.Threads.Pool ProverAsm.Threads.Site ProverAsm.Threads.Inv ProverAsm.Threads.Inv.Seam

/-! ## The relation -/

/-- **`s` stands for `sᵣ`**: the same pc, DF and FS base, the registers of `Rg` the same, the memory the same off
`Hid` (mapping included); on `Hid`, anything. -/
structure Rel (Hid : BitVec 64 → Prop) (Rg : Reg64 → Prop) (sᵣ s : MachineState) : Prop where
  pc : s.pc = sᵣ.pc
  df : s.data.df = sᵣ.data.df
  fs : s.data.fsBase = sᵣ.data.fsBase
  regs : ∀ r, Rg r → reg s.data r = reg sᵣ.data r
  mem : ∀ q, ¬ Hid q → s.data.dmem.get? q = sᵣ.data.dmem.get? q

/-- The registers kept at an end: RSP and the callee-saved ones. -/
def RgEnd (r : Reg64) : Prop := r = .rsp ∨ calleeSaved r = true

/-! ## Today's contract at the chain's state `o` (the premises of `DrainSpecMachine`, unchanged) -/

section
variable [Host]

/-- **`DrainSpecMachine`'s premises** for one instance at the chain's state `o` with sequential view `m`, as in the
trusted text (Machine.lean), bundled. -/
structure TodayAt (rt : Runtime) (S : Nat) (cell : BitVec 64) (off T : Nat) (job : Job) (c : Nat) (σ : RtState)
    (tbs : Nat → BitVec 64) (lines : Nat → BitVec 64 × Nat) (Post : Ghost → DataMem → Prop) (slot : BitVec 64 → Prop)
    (out : Int64) (priv : BitVec 64 → Prop) (J I : MachineState → Prop) (stop : Prop → MachineState → Prop)
    (μ : MachineState → Nat) (wp : BitVec 64) (o : MachineState) (m : MachineData) : Prop where
  pre : DrainPre S T job cell c 0 m
  cellEq : cell = tbs 0 + addrOf workerIdDtpoffLabel
  rtAt : RtAt rt σ m.dmem
  tls : TlsScratch σ T tbs off lines m.dmem
  cells : CellsGot T tbs off
  ret : ∀ p, scratchRet m (S + drainFrame) p → OffRt σ T tbs off lines p
  there : PoolThere S T tbs off cell σ lines job wp m
  room : CounterRoom T job.tasks c
  entry : WordAt m.dmem (reg m .rdi + BitVec.ofNat 64 poolEntry) 8 0
  exited : WordAt m.dmem (reg m .rdi + BitVec.ofNat 64 poolExited) 8 0
  qopen : QuietOpen Host.exe rt S T wp σ slot priv o m J μ
  qwait : QuietWait Host.exe (reg m .rdi) slot m J out I
  stops : ∀ short, StopsOk (stop short)
  safe : ∀ (short : Prop) stk mem, Placed S T stk σ m mem →
    let D : Disp := ⟨rt, S, T, tbs, off, job, cell, σ, lines, c, m, stk, mem, fun w ↦ tbs w + addrOf workerIdDtpoffLabel,
      WorkerIdsOk S T tbs off cell σ lines m, slot, priv, stop short⟩
    D.SlotsOk ∧ ∃ (X : Type) (Inv : X → Conf → Prop) (fp : X → Conf → Nat → Foot),
      @Safe (Host.because short) D (fun γ M ↦ ∀ j < entryClosed, ∀ d, EndMem S T stk m j M d →
        ∀ σ' d', Late rt T wp tbs γ.rt d σ' d' → Post { γ with rt := σ' } d') X Inv fp

/-- **The wait is over at `out`** (DRAIN-FIRST's `Over`). -/
def Over (m : MachineData) (out : Int64) (I : MachineState → Prop) (st : MachineState) : Prop :=
  st.pc = out ∧ I st ∧ ∃ j < entryClosed, Waited (reg m .rdi) j st.data.dmem

/-- **`t` is the sequential run's FIRST end from `o`**: reached by machine steps (`StepTo`) through states where the
wait is not over and no claim stopped, and there the wait is over. -/
def FirstOver (m : MachineData) (out : Int64) (I : MachineState → Prop) (stop : Prop → MachineState → Prop)
    (o t : MachineState) : Prop :=
  Relation.ReflTransGen (fun a b ↦ ¬ Over m out I a ∧ ¬ DrainStop stop a ∧
    ProverX64V3Clmul.DispKit.StepTo Host.exe a b) o t ∧ Over m out I t

end

/-! ## The hidden sets and the obligation -/

section
variable [Host] (lib : Int64 → Prop) {G : Type} (Call : LibCalls G)
  (Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop)

/-- **Hidden at a real opening** (the moment `k` of `r`): the bytes idle or starting workers write, the library's
bytes at `k`, and the pool's counts (counter, entry, `exited`). Not the generation, nor `p + 576`. -/
def HidOpen (L : PoolLayout) (r : Run (arch lib Call Spawn)) (k : Nat) (q : BitVec 64) : Prop :=
  WorkerW L q ∨ Call.own (r.s k).lib q ∨ Counts L.p q ∨ InRange (L.p + 128#64) 8 q

/-- **Hidden at a window's end** (the moment `n`): `HidOpen` at `n`, and `drain`'s scratch stack and the bytes the
scratches may grow into (`ScratchFree`), of the call's sequential view `m`. -/
def HidEnd (L : PoolLayout) (r : Run (arch lib Call Spawn)) (n S : Nat) (σ : RtState) (tbs : Nat → BitVec 64)
    (off : Nat) (lines : Nat → BitVec 64 × Nat) (m : MachineData) (q : BitVec 64) : Prop :=
  HidOpen lib Call Spawn L r n q ∨ scratch m (S + drainFrame) q ∨ ScratchFree σ L.T tbs off lines m.dmem q

/-- **The one new obligation (§5), OWED.** For a real site `w` (the window holds there), a real run `r` from it that
passes thread 0 at the real opening `oᵣ` at `k` and ends the window at `n` (`PassesAt`, `EndAt`), and the chain's
state `o` at the same opening, related to `oᵣ` (all registers, `HidOpen` at `k`), with today's premises at `o`:

- `arrive`: if the real end is thread 0's first arrival at `out`, the sequential run from `o` reaches its FIRST end
  `t` (`FirstOver`), and `t` stands for the real `tᵣ` (`Rel` at `HidEnd` at `n`, `RgEnd`);
- `stop`: if the real end is a thread at a stop, that state is one the claims may reach (the real state itself: a
  stop ends the process, the chain does not continue from it);
- `next`: from related ends, thread 0's next opening in the real run (moment `k₂`, state `o₂ᵣ`) and the chain's
  sequential stretch to the same opening (`o₂`, same pc) are related again, at all registers and `HidOpen` at `k₂`:
  a LATER opening, a new generation, starts as this one did. Its premises: `Disc` after `out` (thread 0 writes no
  hidden byte and reads no byte an idle worker writes) and G-reg (each register outside `RgEnd` written before read
  on the stretch). -/
structure SeqRel (Real : SeamSite (G := G) → Prop) : Prop where
  arrive : ∀ (w : SeamSite (G := G)) (r : Run (arch lib Call Spawn)) (oᵣ tᵣ : MachineState) (k n : Nat)
    (rt : Runtime) (S : Nat) (cell : BitVec 64) (off c : Nat) (job : Job) (σ : RtState) (tbs : Nat → BitVec 64)
    (lines : Nat → BitVec 64 × Nat) (Post : Ghost → DataMem → Prop) (slot priv : BitVec 64 → Prop)
    (J I : MachineState → Prop) (stop : Prop → MachineState → Prop) (μ : MachineState → Nat) (wp : BitVec 64)
    (o : MachineState) (m : MachineData),
    PassesAt lib Call Spawn Real w r oᵣ k n → Rel (HidOpen lib Call Spawn w.L r k) (fun _ ↦ True) oᵣ o →
    TodayAt rt S cell off w.L.T job c σ tbs lines Post slot w.out priv J I stop μ wp o m →
    (∃ t', (r.s n).thr 0 = some t' ∧ t'.st.pc = w.out ∧ tᵣ = view t'.st ((r.s n).view (arch lib Call Spawn) 0)) →
    ∃ t, FirstOver m w.out I stop o t ∧
      Rel (HidEnd lib Call Spawn w.L r n S σ tbs off lines m) RgEnd tᵣ t
  stop : ∀ (w : SeamSite (G := G)) (r : Run (arch lib Call Spawn)) (oᵣ : MachineState) (k n : Nat)
    (rt : Runtime) (S : Nat) (cell : BitVec 64) (off c : Nat) (job : Job) (σ : RtState) (tbs : Nat → BitVec 64)
    (lines : Nat → BitVec 64 × Nat) (Post : Ghost → DataMem → Prop) (slot priv : BitVec 64 → Prop)
    (J I : MachineState → Prop) (stop : Prop → MachineState → Prop) (μ : MachineState → Nat) (wp : BitVec 64)
    (o : MachineState) (m : MachineData),
    PassesAt lib Call Spawn Real w r oᵣ k n → Rel (HidOpen lib Call Spawn w.L r k) (fun _ ↦ True) oᵣ o →
    TodayAt rt S cell off w.L.T job c σ tbs lines Post slot w.out priv J I stop μ wp o m →
    ∀ i t', (r.s n).thr i = some t' → EndStop lib t'.st ∨ PanicStop lib t'.st → DrainStop stop t'.st
  next : ∀ (w : SeamSite (G := G)) (r : Run (arch lib Call Spawn)) (n k₂ S : Nat) (σ : RtState)
    (tbs : Nat → BitVec 64) (off : Nat) (lines : Nat → BitVec 64 × Nat) (m : MachineData) (tᵣ t o₂ᵣ o₂ : MachineState),
    Real w → Rel (HidEnd lib Call Spawn w.L r n S σ tbs off lines m) RgEnd tᵣ t →
    Disc lib Call Spawn r w.L n k₂ →
    (∃ t₂, (r.s k₂).thr 0 = some t₂ ∧ view t₂.st ((r.s k₂).view (arch lib Call Spawn) 0) = o₂ᵣ) →
    Relation.ReflTransGen (ProverX64V3Clmul.DispKit.StepTo Host.exe) t o₂ → o₂.pc = o₂ᵣ.pc →
    Rel (HidOpen lib Call Spawn w.L r k₂) (fun _ ↦ True) o₂ᵣ o₂

end

end ProverAsm.Threads.Inv.Seq
