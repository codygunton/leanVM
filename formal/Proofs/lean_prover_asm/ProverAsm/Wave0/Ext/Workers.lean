import ProverAsm.Wave0.Ext.Table

/-!
# The pool's workers: two forms of the statement (a held proposal, untrusted)

A dispatch runs claims on other threads. The process of `Step.lean` has all threads, so no second object is needed:
`DispatchTotal` says of ITS admitted executions, from the main thread's entry of `drain`, what `LibTotal` says of a library
call. `total_withDispatch` is the connection: with it `deployed` applies to a table that has the dispatch. The
direction is form A: the final claim PROVES `DispatchTotal`. Form B assumes it, as a premise of the development only. It
is proved in neither.
-/

namespace Wave0.External

open NativeRustcX64
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.X64 Wave0.Host

/-! ## Common: the promise of a dispatch -/

section
variable [_root_.Host]

/-- **`JobSpecIn` over the worker's own step**: a claim's code calls the C library too. The step is not a parameter: it is
`stepX` with the thread pointer `tbs c.worker` and the `errno` `es c.worker` of the worker that runs the claim, and with the
one end that a claim may have beside a return and a stop, a failed registration in it. -/
def JobSpecX (rt : Runtime) (S0 : Nat) (es : Nat → BitVec 64) (S T : Nat) (tbs : Nat → BitVec 64)
    (off : Nat) (job : Job) (cell : BitVec 64) (Inv : DataMem → Prop) (J : BitVec 64 → Prop)
    (Ready : Claim → DataMem → Prop) (eff : Claim → DataMem → DataMem) (Same : DataMem → DataMem → Prop)
    (H : DataMem → List (BitVec 64 × Nat)) (Fresh : BitVec 64 → Prop) : Prop :=
  CellsGot T tbs off → ∀ c, ClaimOf T job.tasks c → ∀ σ lines m,
    (JobPre rt S T tbs off job cell Inv J Ready H c σ lines m ∧ ∀ p, RtMem σ T lines m.dmem p → Fresh p) →
    Eventually (stepX (RuntimeTable rt S0 (es c.worker)) (tbs c.worker) AtRegisterFailure)
      (fun st => (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ ∃ σ' lines',
      ClaimPost S eff Same σ σ' T lines lines' c m st.data ∧ RtStep rt T tbs off σ lines σ' lines' m st.data ∧
      JobHeap σ' T tbs off lines' H st.data.dmem ∧ HeapOld H σ T lines lines' m st.data) ∨ AtStop st) ⟨m, job.entry⟩

/-- **`t` can come from `s`** in the model: by steps, each to a state that every claim about the step has. (A step can have
more than one next state: a return of a call is any that its promise allows.) -/
inductive Comes (E : Table) (tb : BitVec 64) (H : Halt → Prop) : MachineState → MachineState → Prop
  | here (s) : Comes E tb H s s
  | step (s s' t) (h1 : ∃ P, stepX E tb H s P) (h2 : ∀ P, stepX E tb H s P → P s') (h3 : Comes E tb H s' t) :
      Comes E tb H s t

/-- **A failed registration in one of this dispatch's own claims**: `m` is the state at the entry of
`__cxa_thread_atexit_impl`, and a claim of the job from `c0` on comes there in the run of its worker, from a start that the
job's contract admits. No other invocation is meant. -/
def ClaimRegisterFails (rt : Runtime) (S0 : Nat) (es : Nat → BitVec 64) (S T : Nat) (tbs : Nat → BitVec 64) (off : Nat)
    (job : Job) (cell : BitVec 64) (Inv : DataMem → Prop) (J : BitVec 64 → Prop) (Ready : Claim → DataMem → Prop)
    (H : DataMem → List (BitVec 64 × Nat)) (Fresh : BitVec 64 → Prop) (c0 : Nat) (h : Halt) : Prop :=
  ∃ k m, h = .registerOom m ∧ ClaimOf T job.tasks k ∧ c0 ≤ k.start ∧ ∃ σ lines m0,
    (JobPre rt S T tbs off job cell Inv J Ready H k σ lines m0 ∧ ∀ p, RtMem σ T lines m0.dmem p → Fresh p) ∧
    Comes (RuntimeTable rt S0 (es k.worker)) (tbs k.worker) AtRegisterFailure ⟨m0, job.entry⟩
      ⟨m, Kraken.label! "__cxa_thread_atexit_impl"⟩

/-- **The promise of a race-free dispatch**: `DrainSpecRaceFree`, word for word, with the job's contract over
each worker's own step (`JobSpecX`). The
workers' effects are in its postcondition: the claims' effects, in some order up to `Same`, the runtime's step, the
scratch lines and the pool's counter. The promise for linearizable jobs (`DrainSpecLinearizable`) is written in the same
way from that definition; it is not in this file. -/
inductive DispatchTable (rt : Runtime) (S0 : Nat) (es : Nat → BitVec 64) (S : Nat) (cell : BitVec 64) (off : Nat) : Table
  | raceFree (T : Nat) (job : Job) (c w0 : Nat) (eff : Claim → DataMem → DataMem) (Same : DataMem → DataMem → Prop)
      (B : DataMem → BitVec 64 → Prop) (P : BitVec 64 → Prop) (W R : Claim → BitVec 64 → Prop) (A : BitVec 64 → Prop)
      (Inv : DataMem → Prop) (J : BitVec 64 → Prop) (Ready : Claim → DataMem → Prop) (Free : BitVec 64 → Prop)
      (σ : RtState) (tbs : Nat → BitVec 64) (lines : Nat → BitVec 64 × Nat) (H : DataMem → List (BitVec 64 × Nat))
      (Fresh : BitVec 64 → Prop) (h1 : UpToBlocks eff Same B P)
      (h2 : JobSpecX rt S0 es S T tbs off job cell Inv J Ready eff Same H Fresh) (h3 : HeapReads J H)
      (h4 : Confined eff W R cell) (h5 : InvFrame Inv W) (h6 : ReadyFrame Ready W) (h7 : InvSame Same Inv)
      (h8 : ReadySame Same Ready) (h9 : FreeFrame eff Inv Ready Free) (h10 : RaceFree W R A) (h11 : AtomicWords A)
      (h12 : CommuteUpTo Same eff) (h13 : CellsGot T tbs off) :
      DispatchTable rt S0 es S cell off drainLabel
        { pre := fun m => DrainPre S T job cell c w0 m ∧ Inv m.dmem ∧ AllReady T job c Ready m.dmem ∧
            HeapPre (S + drainFrame) σ T tbs off lines H m ∧ RtAt rt σ m.dmem ∧ TlsScratch σ T tbs off lines m.dmem ∧
            (∀ p, J p ∨ scratchRet m (S + drainFrame) p → OffRt σ T tbs off lines p) ∧
            (∀ p, scratchRet m (S + drainFrame) p → ¬ J p) ∧ ∀ p, RtMem σ T lines m.dmem p → Fresh p
          post := DrainPost S T job c eff Same Free rt σ tbs off lines H
            (KeepsLiveJob rt S T tbs off job cell Inv J Ready eff Same H)
          halts := fun _ h => (∃ st, h = .atStop st ∧ AtStop st) ∨
            ClaimRegisterFails rt S0 es S T tbs off job cell Inv J Ready H Fresh c h
          rd := fun _ _ => True
          wr := fun _ _ => True }

/-- **A dispatch has ends that the end statement does not permit**: the stop entries of `DrainSpec`. -/
theorem dispatch_stops {rt : Runtime} {S0 : Nat} {es : Nat → BitVec 64} {S : Nat} {cell : BitVec 64} {off : Nat}
    {l : Label} {c : Promise} (h : DispatchTable rt S0 es S cell off l c) (m : MachineData) :
    ¬ ∀ h, c.halts m h → AtRegisterFailure h := by
  intro hh
  cases h
  obtain ⟨_, e⟩ := hh (.atStop ⟨m, Kraken.label! "abort"⟩) (.inl ⟨_, rfl, "abort", by decide, rfl⟩)
  cases e

/-- **So no run of an entry (`RunsTo`) can take a dispatch by this promise**: at `drain`'s entry the step with the ends
`AtRegisterFailure` is stuck, whatever it is to reach. An end statement needs a promise of the dispatch with no stop, or
with a narrower one that it permits. -/
theorem dispatch_stuck {E : Table} {pc : Int64} (h0 : ∃ c, AtEntry E pc c) {rt : Runtime} {S0 : Nat}
    {es : Nat → BitVec 64} {S : Nat} {cell : BitVec 64} {off : Nat}
    (h : ∀ c, AtEntry E pc c → DispatchTable rt S0 es S cell off drainLabel c) {tb : BitVec 64} {m : MachineData}
    {P : MachineState → Prop} : ¬ stepX E tb AtRegisterFailure ⟨m, pc⟩ P := by
  obtain ⟨c0, h0⟩ := h0
  rintro (⟨hn, -⟩ | ⟨c, hc, -, -, hh⟩ | ⟨-, hn, -⟩)
  · exact hn c0 h0
  · exact dispatch_stops (h c hc) m hh
  · exact hn c0 h0

end

/-! ## Common: the dispatch as executions of the process -/

/-- `drain`'s own binding: the image itself, at the function's offset `a`. The loader binds nothing here. -/
def drainAt (run : LoadedRun) (a : Nat) : Binding := ⟨drainLabel, run.image, a⟩

/-- The bindings with `drain`'s. -/
def withDrain (run : LoadedRun) (a : Nat) : LoadedRun := { run with bindings := drainAt run a :: run.bindings }

/-- **A dispatch keeps its promise in EVERY admitted execution of the process.** `CallTotal` of `drain`'s binding: from
every `Good` state (the workers hold no claim) whose view is at `drain`'s entry and is admitted, each execution of all
threads together, fair and with the other conditions of `Admitted`, comes to the main thread's return with the promise's
postcondition and the workers without a claim again, or to a permitted stop. What the workers did is in the view, as far as
the postcondition states it. -/
def DispatchTotal (Y : System) (Good : Y.State → Prop) (run : LoadedRun) (a : Nat) (E : Table) : Prop :=
  ∀ c, E drainLabel c → CallTotal Y Good (withDrain run a) (drainAt run a) c

/-- **How it enters the transfer**: the library's premise and the dispatch's give `LibTotal` of the joined table, which is
what `deployed` asks. The two tables have no name in common, and the loader binds no `drain`. -/
theorem total_withDispatch {Y : System} {Good : Y.State → Prop} {run : LoadedRun} {a : Nat} {E D : Table}
    (hL : LibTotal Y Good run E) (hD : DispatchTotal Y Good run a D) (hE : ∀ c, ¬ E drainLabel c)
    (hDn : ∀ l c, D l c → l = drainLabel) (hb : ∀ b ∈ run.bindings, b.sym ≠ drainLabel) :
    LibTotal Y Good (withDrain run a) fun l c => E l c ∨ D l c := by
  intro b hm c hc
  rcases List.mem_cons.mp hm with rfl | hm
  · exact hc.elim (fun h => absurd h (hE c)) (hD c)
  · refine hc.elim (fun hc p hg hpc hpre ρ α hA h0 => ?_) fun h => absurd (hDn _ _ h) (hb b hm)
    obtain ⟨n, h | ⟨h, h1, h2⟩⟩ := hL b hm c hc p hg hpc hpre ρ α hA h0
    · exact ⟨n, .inl h⟩
    · refine ⟨n, .inr ⟨h, h1, ?_⟩⟩
      cases h with
      | atStop st => exact h2
      | registerOom m =>
        obtain ⟨b', hb', h2⟩ := h2
        exact ⟨b', List.mem_cons_of_mem _ hb', h2⟩

/-- The two tables of this proposal meet its conditions. -/
theorem tables_apart [_root_.Host] {rt : Runtime} {S0 S : Nat} {es : Nat → BitVec 64} {e cell : BitVec 64} {off : Nat} :
    (∀ c, ¬ RuntimeTable rt S0 e drainLabel c) ∧ ∀ l c, DispatchTable rt S0 es S cell off l c → l = drainLabel := by
  refine ⟨fun c h => ?_, fun l c h => by cases h; rfl⟩
  have : ∀ {l c}, RuntimeTable rt S0 e l c → l ∈ runtimeSyms := fun h => by cases h <;> decide
  exact absurd (this h) (by decide)

end Wave0.External
