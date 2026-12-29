import ProverAsm.Wave0.Ext.Workers

/-!
# An allocation that fails in a claim: two options (a held proposal, untrusted; NOT chosen)

A claim can run on a worker. If its allocation fails there, Rust's handler ends the process from that worker. The end
statement permits the main thread's stop at an allocation failure (`AtAllocFailure`), and `Halt.atStop` speaks of the main
thread only. So this end has no form today. Option 1 gives it one. Option 2 takes it away by a premise. Each is a decision
for the user.
-/

namespace Wave0.External.Options

open NativeRustcX64
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.X64 Wave0.Host

/-! ## Option 1: the allocation stop -/

/-- `Halt` with one more end. `allocStop l m`: a thread of the process came to the entry `l` with the state `m`, and this
invocation ended the process. -/
inductive Halt
  | registerOom (m : MachineData)
  | atStop (st : MachineState)
  | allocStop (l : Label) (m : MachineData)

/-- `Cause` with the same end, seen in the process. -/
inductive Cause
  | registerOom (o : Dso) (a : Nat) (m : MachineData)
  | allocStop (l : Label) (m : MachineData)
  | other

/-- What `System.Shows` says of it: the process is gone, for this cause, in this invocation. -/
def ShowsAllocStop (exit : Option Cause) (l : Label) (m : MachineData) : Prop := exit = some (.allocStop l m)

/-- **The end that the end statement would permit in addition**: the four entries of `AtAllocFailure`, no other stop, on any
thread that runs a claim. -/
def AtClaimAllocFailure (h : Halt) : Prop := ∃ l ∈ allocFailureEntries, ∃ m, h = .allocStop l m

section
variable [_root_.Host]

/-- **What the dispatch's promise allows of it**: a claim of this dispatch comes to that entry in the run of its worker.
This would stand in the place of `AtStop` in the promise and in a claim's contract. -/
def ClaimAllocFails (rt : Runtime) (S0 : Nat) (es : Nat → BitVec 64) (S T : Nat) (tbs : Nat → BitVec 64) (off : Nat)
    (job : Job) (cell : BitVec 64) (Inv : DataMem → Prop) (J : BitVec 64 → Prop) (Ready : Claim → DataMem → Prop)
    (H : DataMem → List (BitVec 64 × Nat)) (Fresh : BitVec 64 → Prop) (c0 : Nat) (h : Halt) : Prop :=
  ∃ k, ∃ l ∈ allocFailureEntries, ∃ m, h = .allocStop l m ∧ ClaimOf T job.tasks k ∧ c0 ≤ k.start ∧ ∃ σ lines m0,
    (JobPre rt S T tbs off job cell Inv J Ready H k σ lines m0 ∧ ∀ p, RtMem σ T lines m0.dmem p → Fresh p) ∧
    Comes (RuntimeTable rt S0 (es k.worker)) (tbs k.worker) AtRegisterFailure ⟨m0, job.entry⟩ ⟨m, Kraken.label! l⟩

theorem claimAllocFails_only {rt : Runtime} {S0 : Nat} {es : Nat → BitVec 64} {S T : Nat} {tbs : Nat → BitVec 64}
    {off : Nat} {job : Job} {cell : BitVec 64} {Inv : DataMem → Prop} {J : BitVec 64 → Prop}
    {Ready : Claim → DataMem → Prop} {H : DataMem → List (BitVec 64 × Nat)} {Fresh : BitVec 64 → Prop} {c0 : Nat}
    {h : Halt} (hh : ClaimAllocFails rt S0 es S T tbs off job cell Inv J Ready H Fresh c0 h) : AtClaimAllocFailure h := by
  obtain ⟨_, l, hl, m, e, -⟩ := hh
  exact ⟨l, hl, m, e⟩

end

/-! ## Option 2: memory suffices -/

/-- The call of the allocator `l` gave memory: a pointer that is not null, or the status 0 of `posix_memalign`. -/
def Gave (l : Label) (m' : MachineData) : Prop :=
  if l = "posix_memalign" then (reg m' .rax).setWidth 32 = 0 else reg m' .rax ≠ 0

/-- The four allocators. -/
def allocators : List Label := ["malloc", "calloc", "realloc", "posix_memalign"]

/-- The table with allocators that always give memory: a claim would be proved over it, without the stop. -/
def Supplied (E : Table) : Table := fun l c => ∃ c', E l c' ∧
  c = { c' with post := fun m m' => c'.post m m' ∧ (l ∈ allocators → Gave l m') }

/-- **The premise.** `starved p`: before the state `p`, a call of one of the four allocators, made in a claim, on any
thread, returned without memory, or a claim's registration failed. It says that this never happens in the call of the entry. -/
def MemorySuffices (Y : System) (Good : Y.State → Prop) (starved : Y.State → Prop) : Prop :=
  ∀ p, Good p → ∀ ρ α, Y.Admitted ρ α → ρ 0 = p → ∀ n, ¬ starved (ρ n)

end Wave0.External.Options
