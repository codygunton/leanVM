import ProverX64V3Clmul.Shim.ExecuteJoin.ClosedText
import ProverX64V3Clmul.Shim.P08.ExitHost
import ProverX64V3Clmul.Execute.ExecOnce.AnyCall
import ProverX64V3Clmul.Execute.ExecOnce.FaultNoBuild
import ProverAsm.Runtime.X64.BuildStage
import ProverAsm.Contract.Prove.LayoutStage
import ProverAsm.Witness.X64.Tramp.Run.Stops
import ProverAsm.Heavy

/-!
# Each execution of `leanvm_prover_prove`: the words for its texts (x86-64)

A text on each execution of Prove speaks of one execution `r` and of its places, as `start` can ask the system for random bytes for ever, which is no state of the machine.

- `RunToExit`: `r` is an execution of the call from its entry, on a library that does not come to the call's return address before it returns;
- `Next`: from a place of `r` the next cut, or an end, inside the call. `Next.trans` joins two of them; `next_of_eventually` gives one from a run at the host with data at the return address;
- `FrontEnd`: the named ends up to the end of the build (2656).

`front_refused`: an execution that asks for no memory in vain, does not start the build and enters none of five functions has no such end. So a text with these ends says something of it.
-/

namespace ProverAsm.Statement.EachRun

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Closed (NoMemory AtHandler NotLeft Inside Stays Silent AskedAgain RandomRequest CountEnd anyAnswer)
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Runtime.Hrk (EntropyAt HrkCallsWith)
open ProverX64V3Clmul.Execute ProverX64V3Clmul.Execute.ExecOnce
open ProverX64V3Clmul.DispKit (BackFrom CallOff Trace)
open Frozen.P08 (exitHost)

section
variable [Host]

/-- The host with data at the return address of the call. -/
@[reducible] noncomputable def exitOf (b : ProverX64V3Clmul.Shim.Ctx) : Host := exitHost [retOf b.m0]

/-- **`r` is an execution of the call from its entry**, which goes on as long as the machine can step. `Sw`, `S`: the stacks of a worker and of `execute_once`'s callees; `tb`, `off`: the thread's block of thread-local storage and the
place of `SCRATCH` in it; `e`: the address of `errno`.

- `base`: the FS base is the run's; `back`: the return address is no entry of the C library;
- `outside`: the return address is not in the prover's own code;
- `library`, `profile`, `random`: no function of the C library, and no dispatch, comes to the return address of the call before it returns: their contracts hold at the host with data there. `random`: what the five functions for random
  bytes do if they return; not that they return, nor that they succeed. -/
structure RunToExit (b : ProverX64V3Clmul.Shim.Ctx) (Sw S : Nat) (tb : BitVec 64) (off : Nat) (e : BitVec 64) (r : Nat → MachineState) : Prop where
  trace : Trace r
  base : b.m0.fsBase = Host.tp
  start : r 0 = ⟨b.m0, Host.addrOf b.k⟩
  back : ¬ Host.library.entry (retOf b.m0)
  outside : ∀ f ∈ ProverAsm.Statement.X64.proverFunctions ++ ProverAsm.Statement.X64.proverFunctionsMain, ∀ k, Placed f.2 k → ∀ i < f.2.length, retOf b.m0 ≠ Host.addrOf (k + i)
  library : @ProveLibraryDf (exitOf b) b.rt b.S Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off
  profile : @GetenvDbgProfSpec (exitOf b) b.rt b.rt.budget
  random : @HrkCallsWith (exitOf b) b.rt (CallOff (· ∈ [retOf b.m0]) r) (fun _ _ _ _ ↦ True) b.rt.budget e anyAnswer

/-- **From its place `i` the execution comes to the cut `Cut`, or to an end `E`, and has not left the call before.** -/
def Next (r : Nat → MachineState) (E : Nat → Prop) (i : Nat) (Cut : Nat → Prop) : Prop := ∃ j, i ≤ j ∧ NotLeft r j ∧ (E j ∨ Cut j)

/-- **The ends of `r` before the end of the build**, at its place `j`:

- `memory`: inside `start` or `execute_with`, `r` asked for memory, got none, and is at a handler for it;
- `task`: inside a dispatch of `execute_with`, `r` is at such a handler. The request can be another thread's, and `r` is the states of one thread; that each such handler has a failed request as its cause is the open piece `CauseOfExecute`;
- `layout`: a named stop of `layout_of` (at `kl`), for the run from the state of `r` at its call. The failed request is one of a possible run to the same state, as for the build. One of `layout_of`'s own 18 requests is named; for one inside a callee only the callee is;
- `build`: a named stop of the build, for the run from the state of `r` at its start (118);
- `processors`, `threads`: inside a setup of the thread pool, which never returns. Only in a call that found no pool;
- `refused`, `silent`, `again`: a request for random bytes failed, has no answer, or is asked again for ever;
- `status`: Prove returned with status 4, after a request for memory of `r` got none. -/
inductive FrontEnd (b : ProverX64V3Clmul.Shim.Ctx) (cd ka kR kl : Nat) (e : BitVec 64) (r : Nat → MachineState) (j : Nat) : Prop
  | memory {f : Label} {i : Nat} (call : f ∈ [ProverX64V3Clmul.Shim.startLabel, executeWithLabel]) (inside : Inside r f i j) (none : NoMemory r i j) (at_ : AtHandler (r j))
  | task {i d : Nat} (inside : Inside r executeWithLabel i j) (order : i ≤ d) (dispatch : Inside r drainLabel d j) (at_ : AtHandler (r j))
  | layout {i : Nat} (order : i ≤ j) (call : (r i).pc = Kraken.label! ProverAsm.Contract.Bus.Callees.layoutOfLabel) (stop : StageStop (layoutStage kl) (r i) (r j))
  | build {i : Nat} (order : i ≤ j) (start : (r i).pc = Host.addrOf (cd + 118)) (stop : StageStop (buildStage (ProverAsm.Witness.X64.Tramp.Run.runCalls kR) cd ka) (r i) (r j))
  | processors {i : Nat} (first : PoolUninit b.m0.dmem) (inside : Inside r topologyInitLabel i j) (never : Stays r i) (at_ : CountEnd e r i j)
  | threads {i : Nat} (first : PoolUninit b.m0.dmem) (inside : Inside r poolInitLabel i j) (never : Stays r i) (at_ : PoolInitEnd (r i) (r j)) (asked : AtAllocFailure (r j) → AtHandler (r j) ∧ NoMemory r i j)
  | refused {i : Nat} (order : i ≤ j) (at_ : EntropyAt r i anyAnswer e (r i).data j)
  | silent {i : Nat} {l : Label} (request : RandomRequest r i j l) (no : Silent r j)
  | again {i : Nat} {l : Label} (request : RandomRequest r i j l) (no : AskedAgain e r j l) (never : ∀ b, NotLeft r b)
  | status (back : BackFrom b.m0 (r j)) (four : ProverAsm.Statement.status (r j).data = 4) (none : NoMemory r 0 j)

variable {b : ProverX64V3Clmul.Shim.Ctx} {cd ka kR kl : Nat} {e : BitVec 64} {r : Nat → MachineState} {E E' C C' : Nat → Prop} {i j : Nat}

omit [Host] in
/-- **From a cut on**: the next cut from each place of the first one. -/
theorem Next.trans (h : Next r E i C) (hC : ∀ j, i ≤ j → NotLeft r j → C j → Next r E j C') : Next r E i C' := by
  obtain ⟨j, h1, h2, h3 | h3⟩ := h
  · exact ⟨j, h1, h2, .inl h3⟩
  · obtain ⟨k, h4, h5⟩ := hC j h1 h2 h3
    exact ⟨k, Nat.le_trans h1 h4, h5⟩

omit [Host] in
/-- Weaker ends and a weaker cut, which may use that the execution has not left the call. -/
theorem Next.imp (h : Next r E i C) (hE : ∀ j, i ≤ j → NotLeft r j → E j → E' j) (hC : ∀ j, i ≤ j → NotLeft r j → C j → C' j) : Next r E' i C' :=
  let ⟨j, h1, h2, h3⟩ := h
  ⟨j, h1, h2, h3.imp (hE j h1 h2) (hC j h1 h2)⟩

/-- **A run at the host with data at the call's return address is one inside the call**: from a place `i` of `r` inside the call, `r` comes to what each such run comes to, and has not left the call before. -/
theorem next_of_eventually {P : MachineState → Prop} (ht : Trace r) (hbase : (r 0).data.fsBase = Host.tp) (hoff : ¬ Host.library.entry (retOf (r 0).data)) (hi : NotLeft r i) (h : Eventually (step1 (@Host.exe (exitHost [retOf (r 0).data]))) P (r i)) : Next r E i fun j ↦ P (r j) := by
  obtain ⟨j, h1, h2, h3⟩ := ProverX64V3Clmul.Execute.ExecOnce.off_along_trace ht hbase (eventually_unmask h) rfl
  refine ⟨j, h1, fun l hl hb ↦ ?_, .inr h2⟩
  rcases Nat.lt_or_ge l i with h4 | h4
  · exact hi l h4 hb
  · refine (h3 l h4 hl).elim (fun h ↦ hoff (hb ▸ h)) fun g ↦ g fun k _ e _ ↦ ?_
    show Host.addrOf k ∈ [retOf (r 0).data]
    rw [e, hb]
    exact List.mem_singleton_self _

theorem noMemory_from {i j : Nat} (h : NoMemory r i j) : NoMemory r 0 j := let ⟨a, b, _, h⟩ := h; ⟨a, b, Nat.zero_le a, h⟩

/-- **No end of the front**: the execution asks for no memory in vain, does not start the build, and enters none of the functions inside which an end can stand. -/
theorem front_refused (start : ∀ i, (r i).pc ≠ Host.addrOf (cd + 118)) (mem : ∀ j, ¬ NoMemory r 0 j)
    (off : ∀ i, ∀ f ∈ [ProverAsm.Contract.Bus.Callees.layoutOfLabel, drainLabel, topologyInitLabel, poolInitLabel, ProverAsm.Runtime.Hrk.hashmapRandomKeysLabel], (r i).pc ≠ Kraken.label! f) : ¬ FrontEnd b cd ka kR kl e r j := fun hE ↦ by
  have D : ∀ i, (r i).pc ≠ Kraken.label! ProverAsm.Runtime.Hrk.hashmapRandomKeysLabel := fun i ↦ off i _ (by simp)
  cases hE with
  | memory _ _ none _ => exact mem j (noMemory_from none)
  | task _ _ h _ => exact off _ _ (by simp) h.2.1
  | layout _ h _ => exact off _ _ (by simp) h
  | build _ h _ => exact start _ h
  | processors _ h _ _ => exact off _ _ (by simp) h.2.1
  | threads _ h _ _ _ => exact off _ _ (by simp) h.2.1
  | refused _ at_ => exact D _ (by cases at_ with | fatal _ _ e | device _ _ e => rw [e])
  | silent h _ => obtain ⟨_, _, -, -, -, h2, -⟩ := h; exact D _ h2
  | again h _ _ => obtain ⟨_, _, -, -, -, h2, -⟩ := h; exact D _ h2
  | status _ _ none => exact mem j none

end

#guard_axioms next_of_eventually
#guard_axioms front_refused

end ProverAsm.Statement.EachRun
