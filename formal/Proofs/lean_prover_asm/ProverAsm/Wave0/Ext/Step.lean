import ProverAsm.Wave0.Host
import ProverAsm.Wave0.TlsPair
import Elf.X64.Sym.Access

/-!
# One step for the image, its external calls and its relaxed thread-local accesses (a held proposal, untrusted)

`stepX` is one step of the model: a relaxed thread-local access, an external call taken as a promise, or an instruction of
the image. `System` is the deployed side: the process with all its threads, by single transitions. `Admitted` states the
schedules. `deployed`: a run of `stepX` holds of EVERY admitted execution of the process. So a call that never ends under
one admitted schedule breaks a premise (`LibTotal`), and is not left out of sight.

The model is to be at the loaded addresses (`Loaded.lean`). Then the relation of model and process is equality of what the
model represents: `view p` is the model's state. It says nothing of what a model state does not have: the FS register, the
control words of the floating point units, the kernel's state, the other threads.
-/

namespace Wave0.External

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.X64 Wave0.Host

/-! ## The model's step -/

/-- **The ends of a run that are no return of a call.** `registerOom m`: the invocation of `__cxa_thread_atexit_impl` that
was entered at `m` ended the process, because its own allocation failed. `atStop st`: the main thread is at a
stop entry of the image, in `st`. -/
inductive Halt
  | registerOom (m : MachineData)
  | atStop (st : MachineState)

/-- One promise about an external function: called in a state with `pre`, it returns by the ABI in a state with `post`, or
the run ends in one of `halts`. Of the caller's and the runtime's memory it reads only the bytes `rd` and writes only `wr`.
What it reads of its own object's code and constants is not in `rd`. -/
structure Promise where
  pre : MachineData → Prop
  post : MachineData → MachineData → Prop
  halts : MachineData → Halt → Prop
  rd : MachineData → BitVec 64 → Prop
  wr : MachineData → BitVec 64 → Prop

/-- The return of a call entered at `m`: at its return address, RSP 8 above, in a state with `post`. -/
def Promise.Returns (c : Promise) (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ c.post m st.data

/-- The promises of each external name: a family, one for each ghost state, stack budget and mode. -/
abbrev Table := Label → Promise → Prop

/-- `pc` is the resolved address of a name with the promise `c`. -/
def AtEntry [Kraken.Labels] (E : Table) (pc : Int64) (c : Promise) : Prop :=
  ∃ l, E l c ∧ Kraken.Labels.label? l = some pc

/-- **A relaxed access is at `pc`**, and `next` is behind it: the place of a pinned pair in a checked function. -/
def Site [_root_.Host] (pc next : Int64) : Prop :=
  ∃ k ld, PinnedTlsPair k ld ∧ pc = _root_.Host.addrOf k ∧ next = _root_.Host.addrOf (k + 2)

/-- The state after a relaxed access: RAX is the thread pointer `tb`, nothing else changes. -/
def afterSite (tb : BitVec 64) (next : Int64) (m : MachineData) : MachineState :=
  ⟨{ m with regs := m.regs.set64 .rax tb }, next⟩

/-- **The step**, for a claim that allows the ends `H`. At a relaxed access the word at the thread pointer must hold the
thread pointer. At an external entry only a promise counts: every return that it allows must reach `P`, and every other end
that it allows must be one of `H`. Elsewhere it is `step1`. -/
def stepX [_root_.Host] (E : Table) (tb : BitVec 64) (H : Halt → Prop) (s : MachineState) (P : MachineState → Prop) : Prop :=
  ((∀ c, ¬ AtEntry E s.pc c) ∧ ∃ next, Site s.pc next ∧ WordAt s.data.dmem tb 8 tb.toNat ∧ P (afterSite tb next s.data)) ∨
  (∃ c, AtEntry E s.pc c ∧ c.pre s.data ∧ (∀ st, c.Returns s.data st → P st) ∧ ∀ h, c.halts s.data h → H h) ∨
  ((∀ next, ¬ Site s.pc next) ∧ (∀ c, ¬ AtEntry E s.pc c) ∧ step1 _root_.Host.exe s P)

/-- **The step with its accesses in given bytes**: as `stepX`, reading only `Rd` and writing only `Wr`. -/
def stepXA [_root_.Host] (E : Table) (tb : BitVec 64) (H : Halt → Prop) (Rd Wr : BitVec 64 → Prop) (s : MachineState)
    (P : MachineState → Prop) : Prop :=
  ((∀ c, ¬ AtEntry E s.pc c) ∧ (∀ q, InRange tb 8 q → Rd q) ∧
    ∃ next, Site s.pc next ∧ WordAt s.data.dmem tb 8 tb.toNat ∧ P (afterSite tb next s.data)) ∨
  (∃ c, AtEntry E s.pc c ∧ c.pre s.data ∧ (∀ q, c.rd s.data q → Rd q) ∧ (∀ q, c.wr s.data q → Wr q) ∧
    (∀ st, c.Returns s.data st → P st) ∧ ∀ h, c.halts s.data h → H h) ∨
  ((∀ next, ¬ Site s.pc next) ∧ (∀ c, ¬ AtEntry E s.pc c) ∧ step1Acc Rd Wr _root_.Host.exe s P)

theorem stepX_of_stepXA [_root_.Host] {E : Table} {tb : BitVec 64} {H : Halt → Prop} {Rd Wr : BitVec 64 → Prop}
    (s : MachineState) (P : MachineState → Prop) : stepXA E tb H Rd Wr s P → stepX E tb H s P := by
  rintro (⟨h1, -, h2⟩ | ⟨c, h1, h2, -, -, h3⟩ | ⟨h1, h2, h3⟩)
  · exact .inl ⟨h1, h2⟩
  · exact .inr (.inl ⟨c, h1, h2, h3⟩)
  · exact .inr (.inr ⟨h1, h2, Kraken.Effects.AllAcc.all h3⟩)

/-- **No miracle in the table**: each admitted call has an end that its promise allows. Without this an entry whose
promise allows nothing would make every claim true. -/
def NoMiracle [Kraken.Labels] (E : Table) : Prop :=
  ∀ l c m, E l c → c.pre m → (∃ st, c.Returns m st) ∨ ∃ h, c.halts m h

/-! ## The deployed process -/

/-- **Who makes a transition.**

- `thread i`: the thread `i` (`0` is the main thread) executes its next instruction, or is in a system call that it made.
  What a thread does to itself is its own step: a signal that it raises, with the signal's effect, and the end of the
  process by `exit` or `abort`.
- `drain i`: the oldest store in the store buffer of the thread `i` goes to memory. It is the processor's step, so it does
  not wait for the thread and is not the thread's next instruction.
- `kernel i`: the kernel ends a wait of the thread `i`.
- `async`: a signal from outside arrives: from another process, a timer or a terminal. -/
inductive Actor
  | thread (i : Nat)
  | drain (i : Nat)
  | kernel (i : Nat)
  | async

/-- Why the process is gone. `registerOom o a m`: the function at the offset `a` of the object `o`, in the invocation that
was entered at `m`, ended the process after its own allocation of a list entry gave null. `m` has the registers, so also
the stack and with it the thread. `other`: any other cause. -/
inductive Cause
  | registerOom (o : Dso) (a : Nat) (m : MachineData)
  | other

/-- **The process with all its threads, by single transitions**, at the loaded addresses. Nothing in Lean defines it: it
stands for the processor, the library's code and the kernel.

- `step p a q`: the actor `a` takes the process from `p` to `q`.
- `view p`: what the main thread is in, as a model state: its registers, flags and the memory that IT sees, with the stores
  of its own that are still in its buffer. So a drain of its own buffer does not change it. The stacks and thread-locals of
  the other threads are left out: the model has no memory there.
- `exit p`: the process is gone, and why.
- `alive p i`: the thread `i` exists: it was made and has not ended.
- `waits p i`: the thread `i` is in a call of the C library and waits for a lock of the C library (its allocator's arenas
  and lists, its loader's lock), and nothing else. A wait for a worker's claim, for the pool or for a lock of the image is
  NOT meant: that a worker ends its claim is no assumption on schedules, but a part of the dispatch's premise
  (`Workers.lean`). -/
structure System where
  State : Type
  step : State → Actor → State → Prop
  view : State → MachineState
  exit : State → Option Cause
  alive : State → Nat → Prop
  waits : State → Nat → Prop

/-- **The admitted executions**: `ρ` is the states and `α` who moved (`none`: nobody can move any more). These are all the
assumptions on schedules, and every premise below is for every execution that meets them.

- `exec`: it is an execution, and it stops only where nothing but a signal from outside can go on;
- `fair`: a thread, a store buffer or the kernel that can go on from some point on for ever does go on;
- `noAsync`: no signal from outside arrives. A signal that a thread raises itself is that thread's step, so `abort` can end
  an admitted execution;
- `locks`: **each waiter of a C library lock gets it in the end**, while the process lives. `fair` does not give this: the
  lock can be free again and again, and another thread can take it each time. The C library's locks are not first come,
  first served, so this is an assumption on the schedule, for every thread that exists. -/
structure System.Admitted (Y : System) (ρ : Nat → Y.State) (α : Nat → Option Actor) : Prop where
  exec : ∀ n, (∃ a, α n = some a ∧ Y.step (ρ n) a (ρ (n + 1))) ∨
    (α n = none ∧ ρ (n + 1) = ρ n ∧ ∀ a q, a ≠ .async → ¬ Y.step (ρ n) a q)
  fair : ∀ a, a ≠ .async → ∀ n, (∀ m, n ≤ m → ∃ q, Y.step (ρ m) a q) → ∃ m, n ≤ m ∧ α m = some a
  noAsync : ∀ n, α n ≠ some .async
  locks : ∀ i n, Y.alive (ρ n) i → Y.waits (ρ n) i → ∃ m, n ≤ m ∧ (¬ Y.waits (ρ m) i ∨ Y.exit (ρ m) ≠ none)

/-- The rest of an admitted execution is one. -/
theorem System.Admitted.drop {Y : System} {ρ : Nat → Y.State} {α : Nat → Option Actor} (h : Y.Admitted ρ α) (k : Nat) :
    Y.Admitted (fun n => ρ (k + n)) fun n => α (k + n) where
  exec n := h.exec (k + n)
  fair a ha n hn := by
    obtain ⟨m, hm, e⟩ := h.fair a ha (k + n) fun m hm => by
      have := hn (m - k) (by omega)
      rwa [show k + (m - k) = m by omega] at this
    exact ⟨m - k, by omega, by rwa [show k + (m - k) = m by omega]⟩
  noAsync n := h.noAsync (k + n)
  locks i n ha hn := by
    obtain ⟨m, hm, e⟩ := h.locks i (k + n) ha hn
    exact ⟨m - k, by omega, by rwa [show k + (m - k) = m by omega]⟩

/-- **`R` is sure from `p`**: there is an admitted execution, and every one comes to a time at which `R` holds. The first
half keeps the second from being empty. -/
def System.Sure (Y : System) (p : Y.State) (R : (Nat → Y.State) → Nat → Prop) : Prop :=
  (∃ ρ α, Y.Admitted ρ α ∧ ρ 0 = p) ∧ ∀ ρ α, Y.Admitted ρ α → ρ 0 = p → ∃ n, R ρ n

/-- The process shows the end `h`. An end by `registerOom m` counts only with its own cause, at the target that the loader
bound to `__cxa_thread_atexit_impl`, and in the invocation entered at `m`. -/
def System.Shows (Y : System) (run : LoadedRun) (h : Halt) (p : Y.State) : Prop :=
  match h with
  | .registerOom m => ∃ b ∈ run.bindings, b.sym = "__cxa_thread_atexit_impl" ∧
      Y.exit p = some (.registerOom b.provider b.target m)
  | .atStop st => Y.exit p = none ∧ Y.view p = st

/-! ## The premises

`Good p`: the process runs, the main thread is not inside a call, no other thread is at work for it, and what the model
does not represent is as it must be: the code is the image's, and the FS register holds the thread pointer. It is a
parameter, with the premises that say how it is kept. -/

section
variable [_root_.Host] (Y : System) (Good : Y.State → Prop) (run : LoadedRun) (E : Table) (tb : BitVec 64)

/-- **The bindings**, for the table's names: each has one, and its label is the target's actual address. -/
structure Bound : Prop where
  some : ∀ l c, E l c → ∃ b ∈ run.bindings, b.sym = l
  addr : ∀ b ∈ run.bindings, (∃ c, E b.sym c) →
    Kraken.Labels.label? b.sym = Option.some (Int64.ofNat (b.provider.base + b.target))

/-- **Between calls the others are quiet**: a transition of another thread, of the kernel or of a store buffer, the main
thread's own too, changes nothing that the main thread sees. -/
def Quiet : Prop :=
  ∀ p a q, Good p → a ≠ .thread 0 → a ≠ .async → Y.step p a q → Good q ∧ Y.view q = Y.view p

/-- **The image's instructions**: where the model takes a step of the image's code, the main thread can move, and each move
is one that the model covers. The model is at the loaded addresses, so this is the faithfulness of Kraken's semantics, and
that the bytes in memory at each address are the checked file's. -/
def ImageRuns : Prop :=
  ∀ p P, Good p → (∀ next, ¬ Site (Y.view p).pc next) → (∀ c, ¬ AtEntry E (Y.view p).pc c) →
    step1 _root_.Host.exe (Y.view p) P →
      (∃ q, Y.step p (.thread 0) q) ∧ ∀ q, Y.step p (.thread 0) q → Good q ∧ P (Y.view q)

/-- **The relaxed accesses**: the main thread can move, with the instruction's effect (`RelaxedTlsStep`). -/
def SitesRun : Prop :=
  ∀ p next, Good p → Site (Y.view p).pc next → (∀ c, ¬ AtEntry E (Y.view p).pc c) →
    WordAt (Y.view p).data.dmem tb 8 tb.toNat →
      (∃ q, Y.step p (.thread 0) q) ∧ ∀ q, Y.step p (.thread 0) q → Good q ∧ RelaxedTlsStep tb (Y.view p) (Y.view q)

/-- **A call is total**: from every state in which the promise `c` admits a call through the binding `b`, EVERY admitted
execution comes to an end that `c` allows, a return to a `Good` state or a permitted halt. An execution that waits or loops
for ever has no such end, so it makes this false. -/
def CallTotal (b : Binding) (c : Promise) : Prop :=
  ∀ p, Good p → (Y.view p).pc = Int64.ofNat (b.provider.base + b.target) → c.pre (Y.view p).data →
    ∀ ρ α, Y.Admitted ρ α → ρ 0 = p → ∃ n, (Good (ρ n) ∧ c.Returns (Y.view p).data (Y.view (ρ n))) ∨
      ∃ h, c.halts (Y.view p).data h ∧ Y.Shows run h (ρ n)

/-- **The library is total**: every admitted call of a bound function. -/
def LibTotal : Prop := ∀ b ∈ run.bindings, ∀ c, E b.sym c → CallTotal Y Good run b c

/-- **An admitted execution exists from each `Good` state.** `deployed` takes it, so its claim is never empty. -/
def SomeRun : Prop := ∀ p, Good p → ∃ ρ α, Y.Admitted ρ α ∧ ρ 0 = p

/-- **What an execution `ρ` comes to at the time `n`**: a `Good` state whose view is in `P`; or a permitted halt in `H` of
ONE call that `ρ` itself made: at a time `k` the main thread was at the entry of a name with the promise `c`, in a state that
`c` admits, and the halt is one that `c` allows for that invocation. -/
def Reached (H : Halt → Prop) (P : MachineState → Prop) (ρ : Nat → Y.State) (n : Nat) : Prop :=
  (Good (ρ n) ∧ P (Y.view (ρ n))) ∨ ∃ k c h, k ≤ n ∧ Good (ρ k) ∧ AtEntry E (Y.view (ρ k)).pc c ∧
    c.pre (Y.view (ρ k)).data ∧ c.halts (Y.view (ρ k)).data h ∧ H h ∧ Y.Shows run h (ρ n)

end

/-! ## The transfer -/

section
variable [_root_.Host] {Y : System} {Good : Y.State → Prop} {run : LoadedRun} {E : Table} {tb : BitVec 64}

omit [_root_.Host] in
/-- **The main thread gets its move**: if it can move as long as nobody changes its view, and each move gives `R`, then
every admitted execution comes to `R`. -/
theorem main_moves (hQ : Quiet Y Good) {p : Y.State} (hp : Good p) {R : Y.State → Prop}
    (hm : ∀ q, Good q → Y.view q = Y.view p → (∃ q', Y.step q (.thread 0) q') ∧ ∀ q', Y.step q (.thread 0) q' → R q')
    {ρ : Nat → Y.State} {α : Nat → Option Actor} (hA : Y.Admitted ρ α) (h0 : ρ 0 = p) : ∃ n, R (ρ n) := by
  refine Classical.byContradiction fun hno => ?_
  have key : ∀ n, Good (ρ n) ∧ Y.view (ρ n) = Y.view p := by
    intro n
    induction n with
    | zero => rw [h0]; exact ⟨hp, rfl⟩
    | succ n ih =>
      rcases hA.exec n with ⟨a, ha, hs⟩ | ⟨-, e, -⟩
      · by_cases h1 : a = .thread 0
        · subst h1
          exact absurd ⟨n + 1, (hm _ ih.1 ih.2).2 _ hs⟩ hno
        · have h := hQ _ _ _ ih.1 h1 (fun h => hA.noAsync n (h ▸ ha)) hs
          exact ⟨h.1, h.2.trans ih.2⟩
      · rw [e]; exact ih
  obtain ⟨n, -, ha⟩ := hA.fair (.thread 0) (fun h => by cases h) 0 fun m _ => (hm _ (key m).1 (key m).2).1
  rcases hA.exec n with ⟨a, ha', hs⟩ | ⟨ha', -⟩
  · obtain rfl := Option.some.inj (ha.symm.trans ha')
    exact hno ⟨n + 1, (hm _ (key n).1 (key n).2).2 _ hs⟩
  · rw [ha] at ha'; cases ha'

/-- A run of the model holds of every admitted execution of the process. -/
theorem every_run (hB : Bound run E) (hQ : Quiet Y Good) (hI : ImageRuns Y Good E) (hT : SitesRun Y Good E tb)
    (hlen : ∀ pc next, Site pc next → next = pc + 12) (hL : LibTotal Y Good run E) {H : Halt → Prop}
    {P : MachineState → Prop} {s : MachineState} (h : Eventually (stepX E tb H) P s) :
    ∀ p, Good p → Y.view p = s → ∀ ρ α, Y.Admitted ρ α → ρ 0 = p → ∃ n, Reached Y Good run E H P ρ n := by
  induction h with
  | done s h => exact fun p hp e ρ α _ h0 => ⟨0, .inl ⟨h0 ▸ hp, by rw [h0, e]; exact h⟩⟩
  | step s mid hs _ ih =>
    intro p hp e ρ α hA h0
    subst e
    have go : (∃ n, Good (ρ n) ∧ mid (Y.view (ρ n))) → ∃ n, Reached Y Good run E H P ρ n := by
      rintro ⟨n, h1, h2⟩
      obtain ⟨j, hj | ⟨k, c, h, hk, hj⟩⟩ := ih _ h2 _ h1 rfl _ _ (hA.drop n) rfl
      · exact ⟨n + j, .inl hj⟩
      · exact ⟨n + j, .inr ⟨n + k, c, h, Nat.add_le_add_left hk n, hj⟩⟩
    rcases hs with ⟨hn, next, hsite, hw, hm⟩ | ⟨c, ⟨l, hE, hl⟩, hpre, hret, hhalt⟩ | ⟨hns, hn, h1⟩
    · refine go (main_moves (R := fun q => Good q ∧ mid (Y.view q)) hQ hp (fun q hq e => ?_) hA h0)
      obtain ⟨h1, h2⟩ := hT q next hq (e ▸ hsite) (e ▸ hn) (e ▸ hw)
      refine ⟨h1, fun q' hq' => ⟨(h2 q' hq').1, ?_⟩⟩
      obtain ⟨-, hpc, hd⟩ := (h2 q' hq').2
      have : Y.view q' = afterSite tb next (Y.view p).data := by
        rw [hlen _ _ hsite, ← e]
        generalize Y.view q' = x at hpc hd ⊢
        obtain ⟨d, pc⟩ := x
        simp only at hpc hd
        rw [hpc, hd]
        rfl
      rw [this]
      exact hm
    · obtain ⟨b, hb, rfl⟩ := hB.some l c hE
      have hpc := Option.some.inj (hl.symm.trans (hB.addr b hb ⟨c, hE⟩))
      obtain ⟨n, ⟨h1, h2⟩ | ⟨h, h1, h2⟩⟩ := hL b hb c hE p hp hpc hpre ρ α hA h0
      · exact go ⟨n, h1, hret _ h2⟩
      · refine ⟨n, .inr ⟨0, c, h, Nat.zero_le _, ?_⟩⟩
        rw [h0]
        exact ⟨hp, ⟨b.sym, hE, hl⟩, hpre, h1, hhalt h h1, h2⟩
    · refine go (main_moves (R := fun q => Good q ∧ mid (Y.view q)) hQ hp (fun q hq e => ?_) hA h0)
      exact hI q mid hq (e ▸ hns) (e ▸ hn) (e ▸ h1)

/-- **The transfer**: from a `Good` state of the process that the model state `s` stands for, there is an admitted
execution, and every one comes to where the run of the model comes. -/
theorem deployed (hB : Bound run E) (hQ : Quiet Y Good) (hI : ImageRuns Y Good E) (hT : SitesRun Y Good E tb)
    (hlen : ∀ pc next, Site pc next → next = pc + 12) (hL : LibTotal Y Good run E) (hR : SomeRun Y Good)
    {H : Halt → Prop} {P : MachineState → Prop} {s : MachineState} (h : Eventually (stepX E tb H) P s) {p : Y.State}
    (hp : Good p) (e : Y.view p = s) : Y.Sure p (Reached Y Good run E H P) :=
  ⟨hR p hp, every_run hB hQ hI hT hlen hL h p hp e⟩

/-! ## The premises do not contradict each other -/

/-- One return can meet every promise that admits a call, for each address and state. -/
def Joint (E : Table) : Prop :=
  ∀ pc m, (∃ c, AtEntry E pc c ∧ c.pre m) → ∃ st, ∀ c, AtEntry E pc c → c.pre m → c.Returns m st

omit [_root_.Host] in
theorem all_outcome {e : Effects} : (∃ P, e.All P) → ∃ st, ∀ P, e.All P → P st := by
  induction e with
  | done a => exact fun _ => ⟨a, fun _ h => h⟩
  | @undefined _ _ cont ih =>
    rintro ⟨P, h⟩
    obtain ⟨st, h'⟩ := ih (Kraken.NondetSupportingType.from_hash 0) ⟨P, h _⟩
    exact ⟨st, fun P h => h' P (h _)⟩
  | require_read_access _ _ ih | require_write_access _ _ ih | require_exec_access _ _ ih => exact fun h => ih () h
  | _ => exact fun ⟨_, h⟩ => h.elim

/-- **Some system meets all premises together**, for a table with `Joint`: one thread, and calls that return at once. It is
a model, no evidence for the deployed process. -/
theorem premises_satisfiable (hB : Bound run E) (hJ : Joint E) :
    ∃ (Y : System) (Good : Y.State → Prop), (∀ s, ∃ p, Good p ∧ Y.view p = s) ∧ Quiet Y Good ∧ ImageRuns Y Good E ∧
      SitesRun Y Good E tb ∧ LibTotal Y Good run E ∧ SomeRun Y Good := by
  let R : MachineState → MachineState → Prop := fun p q =>
    ((∃ c, AtEntry E p.pc c) ∧ (∃ c, AtEntry E p.pc c ∧ c.pre p.data) ∧
      ∀ c, AtEntry E p.pc c → c.pre p.data → c.Returns p.data q) ∨
    ((∀ c, ¬ AtEntry E p.pc c) ∧ (∃ next, Site p.pc next) ∧ WordAt p.data.dmem tb 8 tb.toNat ∧ RelaxedTlsStep tb p q) ∨
    ((∀ c, ¬ AtEntry E p.pc c) ∧ (∀ next, ¬ Site p.pc next) ∧ ∀ P, step1 _root_.Host.exe p P → P q)
  let Y : System := ⟨MachineState, fun p a q => a = .thread 0 ∧ R p q, id, fun _ => none, fun _ i => i = 0, fun _ _ => False⟩
  have hQ : Quiet Y fun _ => True := fun p a q _ h1 _ h => absurd h.1 h1
  refine ⟨Y, fun _ => True, fun s => ⟨s, trivial, rfl⟩, hQ, ?_, ?_, ?_, ?_⟩
  · intro p P _ hns hn h
    obtain ⟨st, hst⟩ := all_outcome ⟨P, h⟩
    refine ⟨⟨st, rfl, .inr (.inr ⟨hn, hns, hst⟩)⟩, ?_⟩
    rintro q ⟨-, ⟨⟨c, hc⟩, -⟩ | ⟨-, ⟨next, hs⟩, -⟩ | ⟨-, -, h'⟩⟩
    · exact absurd hc (hn c)
    · exact absurd hs (hns next)
    · exact ⟨trivial, h' P h⟩
  · intro p next _ hs hn hw
    refine ⟨⟨⟨{ p.data with regs := p.data.regs.set64 .rax tb }, p.pc + 12⟩, rfl,
      .inr (.inl ⟨hn, ⟨next, hs⟩, hw, hw, rfl, rfl⟩)⟩, ?_⟩
    rintro q ⟨-, ⟨⟨c, hc⟩, -⟩ | ⟨-, -, -, h⟩ | ⟨-, h, -⟩⟩
    · exact absurd hc (hn c)
    · exact ⟨trivial, h⟩
    · exact absurd hs (h next)
  · intro b hb c hc p _ hpc hpre ρ α hA h0
    have hat : AtEntry E (Y.view p).pc c := ⟨b.sym, hc, by rw [hB.addr b hb ⟨c, hc⟩, hpc]⟩
    have hm : ∀ q, True → Y.view q = Y.view p → (∃ q', Y.step q (.thread 0) q') ∧
        ∀ q', Y.step q (.thread 0) q' → c.Returns (Y.view p).data q' := by
      intro q _ e
      obtain rfl : q = p := e
      obtain ⟨st, hst⟩ := hJ _ _ ⟨c, hat, hpre⟩
      refine ⟨⟨st, rfl, .inl ⟨⟨c, hat⟩, ⟨c, hat, hpre⟩, hst⟩⟩, ?_⟩
      rintro q' ⟨-, ⟨-, -, h⟩ | ⟨h, -⟩ | ⟨h, -⟩⟩
      · exact h c hat hpre
      · exact absurd hat (h c)
      · exact absurd hat (h c)
    obtain ⟨n, hn⟩ := main_moves (R := fun q => c.Returns (Y.view p).data q) hQ (p := p) trivial hm hA h0
    exact ⟨n, .inl ⟨trivial, hn⟩⟩
  · intro p _
    classical
    let next : MachineState → MachineState := fun p => if h : ∃ q, R p q then h.choose else p
    let ρ : Nat → MachineState := fun n => Nat.rec p (fun _ q => next q) n
    refine ⟨ρ, fun n => if ∃ q, R (ρ n) q then some (.thread 0) else none, ⟨fun n => ?_, fun a ha n hn => ?_, fun n => ?_,
      fun _ _ _ h => h.elim⟩, rfl⟩
    · by_cases h : ∃ q, R (ρ n) q
      · refine .inl ⟨.thread 0, by simp [h], rfl, ?_⟩
        show R (ρ n) (next (ρ n))
        simp only [next, h, ↓reduceDIte]
        exact h.choose_spec
      · refine .inr ⟨by simp [h], ?_, fun a q _ hq => h ⟨q, hq.2⟩⟩
        show next (ρ n) = ρ n
        simp only [next, h, ↓reduceDIte]
    · obtain ⟨q, rfl, hq⟩ := hn n (Nat.le_refl _)
      exact ⟨n, Nat.le_refl _, by simp [show ∃ q, R (ρ n) q from ⟨q, hq⟩]⟩
    · split <;> simp

end

end Wave0.External
