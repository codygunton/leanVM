module

public import Bridge.ProverX64V3Clmul.Code.Transcript.ProverStateGrind
public import ProverAsm.Runtime.LibcWitness.Threads.Spec
public import ProverAsm.Runtime.X64.PoolInit.TurnPool
public import ProverAsm.Witness.StopLib
public import ProverAsm.Witness.WarmProve
public meta import NativeRustcX64
public meta import ProverAsm.Runtime.LibcWitness.Threads.Spec
public meta import ProverAsm.Runtime.X64.PoolInit.TurnTailWalks
import ProverAsm.Contract.Prove.ColdPool
import ProverAsm.Contract.Prove.LayoutWarm
import ProverAsm.Runtime.X64.MaskedCall
import ProverAsm.Runtime.X64.PoolInit.Kit
import ProverAsm.Runtime.X64.OnceCall
import ProverAsm.Runtime.X64.PoolInit.Named
import ProverAsm.Runtime.X64.PoolInit.SpecOf
import ProverAsm.Runtime.X64.PoolInit.TurnCreate
import ProverAsm.Runtime.X64.PoolInit.TurnImage
import ProverAsm.Runtime.X64.Spawn.Getenv
import ProverAsm.Witness.AbortChain
import ProverAsm.Witness.ColdFill
import ProverAsm.Witness.ColdPoolEntry
import ProverAsm.Witness.StopLibFacts
import ProverAsm.Witness.StopPoolLibrary
import ProverX64V3Clmul.Runtime.SetupStopIn
import ProverAsm.Heavy

/-!
# Two examples for the ends of `POOL`'s setup (x86-64)

`PoolInitSpec` says that the setup returns with the pool ready, or comes to an end of `PoolInitEnd`. On the host `hostS`, whose `pthread_create` returns `11` (`EAGAIN`) and makes no thread:

- **`ready_return_no_end`**: the state after the call of the setup in the pinned `grind`, with the pool ready, is no end, for each start `s0`. So the ends are no free exit: at this return only the first case of `PoolInitSpec` can hold;
- **`refused_create_ends`**: from the entry at a first call with two threads detected, the setup does not return. It comes to the end `thread` by the refused `pthread_create`, or to an end that the contracts used here leave open (`LeftOpen`);
- `create_call_ends`: from the call of `pthread_create` itself, the run comes to the end `thread`, with nothing left open.

**What `refused_create_ends` does not show**: that the run from the entry gets to `pthread_create`. The contracts allow `malloc` to return null and each function on the attributes to return an error number, and they do not bound the counter of
the thread ids. By reading, the code of this library does neither of the first two here. The proof uses its contracts only.
-/

namespace ProverAsm.Witness.PoolEnds

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Runtime.LibcWitness ProverAsm.Runtime.LibcWitness.Threads
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Runtime.Spawn ProverAsm.Runtime.X64.PoolInit
open ProverAsm.Statement.Commit.X64
open ProverAsm.Witness.Abort (label_next at_index)
open ProverAsm.Witness.ColdFill (mC σC coldC linkC topology_at)
open ProverAsm.Witness.EntryProve (HostFacts tbP)
open ProverAsm.Witness.StopLib (hostS)
open ProverX64V3Clmul.DispKit (Runs eventually_runsBy)

@[expose] public section

/-- The code of the closure that makes the threads. -/
abbrev closureCode : List Directive := ProverX64V3Clmul.Pool.ParallelPoolClosure02.code

/-- The code of `ProverState::grind`, which calls the setup at directive `316`. -/
abbrev grindCode : List Directive := ProverX64V3Clmul.Transcript.ProverStateGrind.code

/-- The closure's state after `pthread_create` returned `11`. -/
def refusedS : SState := init [] [(.rax, .lit 11)]

/-- **The end that a refused `pthread_create` gives**: the closure at `k` is where no thread was made, and the run from `s0` made the call, which returned an error number. -/
def CreateRefused [Host] (k : Nat) (s0 st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 675) ∧ Answered s0 "pthread_create" (Host.addrOf (k + 491)) (· ≠ 0#32) st

/-- **The ends that the contracts leave open**, for the closure at `k`: a failed allocation; `pthread_attr_setstacksize` refused twice; a failed assertion on one of the three functions on the attributes; no thread id left; and no memory for a destructor's record. -/
def LeftOpen [Host] (k : Nat) (s0 st : MachineState) : Prop :=
  AllocStop st ∨
    (st.pc = Host.addrOf (k + 700) ∧ Answered s0 "pthread_attr_setstacksize" (Host.addrOf (k + 482)) (· ≠ 0#32) st) ∨
    (st.pc = Host.addrOf (k + 646) ∧ Answered s0 "pthread_attr_init" (Host.addrOf (k + 443)) (· ≠ 0#32) st) ∨
    (st.pc = Host.addrOf (k + 657) ∧ Answered s0 "pthread_attr_setstacksize" (Host.addrOf (k + 469)) (fun v ↦ v ≠ 0#32 ∧ v ≠ 22#32) st) ∨
    (st.pc = Host.addrOf (k + 694) ∧ Answered s0 "pthread_attr_destroy" (Host.addrOf (k + 496)) (· ≠ 0#32) st) ∨
    IdsUsedUp k st ∨ DtorEnd s0 st

/-- **The runtime `rt` in a process that has no worker**: its invariant also says that no worker `1` exists. -/
def noPool (rt : Runtime) : Runtime where
  budget := rt.budget
  current := rt.current
  pre := rt.pre
  Inv σ d := rt.Inv σ d ∧ σ.tls 1 = 0
  inv_frame σ d d' h he := ⟨rt.inv_frame σ d d' h.1 he, h.2⟩
  inv_rec σ d h := rt.inv_rec σ d h.1
  inv_tls σ σ' d h h' := rt.inv_tls σ σ' d h.1 h'.1

/-- An instruction, or a gap of 16 bytes. -/
def hasCode : Option Directive → Bool
  | some (.instr _) => true
  | some (.nops 16) => true
  | _ => false

/-- A label with code right after it, at directive `j`. -/
def labelAt (G : List Directive) (j : Nat) : Bool :=
  (match G[j]? with | some (.label _) => true | _ => false) && hasCode G[j + 1]?

sym_walk wError := run createCode [] [] 0 retS
sym_walk wRefused := run ProverX64V3Clmul.Pool.ParallelPoolClosure02.code ProverX64V3Clmul.Pool.ParallelPoolClosure02.jumpTargets [675] 491 refusedS

end

public section

/-! ## A return is no end -/

section Return

variable [Host] {F G : List Directive} {k b i j : Nat}

theorem size_of_code (hG : Placed G b) (h : hasCode G[j]? = true) : j < G.length ∧ 0 < Host.layout.size (b + j) := by
  unfold hasCode at h
  split at h
  · next h' => exact ⟨(List.getElem?_eq_some_iff.1 h').1, Sym.instr_size_pos (at_index hG h')⟩
  · next h' =>
    refine ⟨(List.getElem?_eq_some_iff.1 h').1, ?_⟩
    simp only [Kraken.Layout.size, at_index hG h']
    decide
  · cases h

/-- **Code of one placed function is not at a label inside another one.** -/
theorem off_label (hF : Placed F k) (hG : Placed G b) (ha : apart F G = true) (hi : hasCode F[i]? = true) (hj : labelAt G j = true) :
    Host.addrOf (k + i) ≠ Host.addrOf (b + j) := by
  unfold labelAt at hj
  rw [Bool.and_eq_true] at hj
  obtain ⟨h1, h2⟩ := hj
  split at h1
  · next l h' =>
    rw [← hG.label h', label_next hG h']
    exact fun e ↦ off_of_apart hF hG ha (size_of_code hG h2).1 i (size_of_code hF hi).1 (addr_unique (size_of_code hF hi).2 (size_of_code hG h2).2 e)
  · cases h1

/-- The same for the other function's entry label. -/
theorem off_start {l : Label} (hF : Placed F k) (hG : Placed G b) (ha : apart F G = true) (hi : hasCode F[i]? = true) (hj : labelAt G 0 = true)
    (hl : G[0]? = some (.label l)) : Host.addrOf (k + i) ≠ Kraken.label! l := by
  rw [hG.label (j := 0) hl]
  exact off_label hF hG ha hi hj

end Return

attribute [local instance high] instLabelsOfHost
attribute [local instance high] hostS

/-- **The return of the setup in the pinned `grind` is no end**, on `hostS`, for each start `s0`. RSI is not the address of one of the two messages on keys: std's function that prints a message has no code on this host, so its address is not known. -/
theorem grind_return_no_end {k : Nat} (hp : Placed grindCode k) {s0 st : MachineState} (hpc : st.pc = Host.addrOf (k + 317))
    (hm : reg st.data .rsi ≠ addrOf noKeysMessageLabel ∧ reg st.data .rsi ≠ addrOf zeroKeyMessageLabel) : ¬ PoolInitEnd s0 st := by
  have hi : hasCode grindCode[317]? = true := by decide +kernel
  have hc : apart grindCode closureCode = true := by decide +kernel
  have at_ : ∀ {b j : Nat}, Placed closureCode b → labelAt closureCode j = true → st.pc ≠ Host.addrOf (b + j) := fun hG hj e ↦
    off_label hp hG hc hi hj (hpc.symm.trans e)
  have noAbort : ¬ LibAbort st := fun h ↦ by
    obtain ⟨_, hG⟩ := StopLib.abort_in
    exact off_start hp hG (by decide +kernel) hi (by decide +kernel) rfl (hpc.symm.trans h)
  rintro (h | ⟨code, h⟩ | ⟨code, h⟩ | ⟨code, h⟩ | ⟨-, -, h⟩ | ⟨-, -, -, h⟩ | ⟨h, -, -⟩)
  · rcases h with h | ⟨h, -⟩
    · obtain ⟨_, hG⟩ := StopLib.placedS (f := Place.Isa1.fAllocHandleAllocError) (StopLib.inIsa1 _ (by simp [Place.Isa1.fns]))
      exact off_start hp hG (by decide +kernel) hi (by decide +kernel) rfl (hpc.symm.trans h)
    · obtain ⟨_, hG⟩ := StopLib.placedS (f := Place.Isa1.fRawVecHandleError) (StopLib.inIsa1 _ (by simp [Place.Isa1.fns]))
      exact off_start hp hG (by decide +kernel) hi (by decide +kernel) rfl (hpc.symm.trans h)
  · rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> exact at_ code (by decide +kernel) h
  · rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> exact at_ code (by decide +kernel) h
  · obtain ⟨_, hG⟩ := StopLib.ids_in
    exact off_start hp hG (by decide +kernel) hi (by decide +kernel) rfl (hpc.symm.trans h)
  · rcases h with h | ⟨-, h⟩ | h
    · obtain ⟨_, hG⟩ := StopLib.report_in
      exact off_start hp hG (by decide +kernel) hi (by decide +kernel) rfl (hpc.symm.trans h)
    · exact h.elim hm.1 hm.2
    · exact noAbort h
  · exact noAbort h.1
  · obtain ⟨_, hG⟩ := StopLib.placedS (f := Place.Isa1.fRawVecCapacityOverflow) (StopLib.inIsa1 _ (by simp [Place.Isa1.fns]))
    exact off_start hp hG (by decide +kernel) hi (by decide +kernel) rfl (hpc.symm.trans h)

theorem messages_ne : (0 : BitVec 64) ≠ addrOf noKeysMessageLabel ∧ (0 : BitVec 64) ≠ addrOf zeroKeyMessageLabel := by
  rw [show addrOf noKeysMessageLabel = _ from LibHost.lib_data _ _ _ StopLib.labelsS (by decide +kernel),
    show addrOf zeroKeyMessageLabel = _ from LibHost.lib_data _ _ _ StopLib.labelsS (by decide +kernel)]
  decide +kernel

/-- **`PoolInitEnd` is false at an ordinary return of the setup**: the pinned `grind` is at `k` on `hostS`, its directive `316` calls the setup, and the state `st` is at the return address of this call with a pool of two threads ready for a
dispatch. `st` is no end of the setup, for each start `s0`. -/
theorem ready_return_no_end : ∃ (k : Nat) (σ : RtState) (p wp cell : BitVec 64) (sc : Scratches) (st : MachineState), Placed grindCode k ∧
    grindCode[316]? = some (.instr (.regular .W64 .W64 (.call (.rel (.sub (.label poolInitLabel) .after_current_instruction))))) ∧
    st.pc = Host.addrOf (k + 317) ∧ PoolReady σ 2 p wp cell sc st.data.dmem ∧ ∀ s0, ¬ PoolInitEnd s0 st := by
  obtain ⟨_⟩ := WarmProve.end_exists
  obtain ⟨k, hp⟩ := StopLib.placedS (f := Place.Transcript1.fProverStateGrind) (by
    unfold Place.All.functions
    simp only [List.mem_append]
    have : Place.Transcript1.fProverStateGrind ∈ Place.Transcript1.fns := by simp [Place.Transcript1.fns]
    tauto)
  have hF : HostFacts Place.All.slotOf (PlaceCells.startOf Place.All.cellsAt) := StopLib.hostFactsS
  have hT : WarmProve.ThreadFacts (PlaceCells.startOf Place.All.cellsAt) :=
    ⟨fun l hl ↦ ⟨StopLib.cellsS (Place.Entry.warm_in.1 l hl).1, (Place.Entry.warm_in.1 l hl).2⟩, Place.Entry.warm_in.2⟩
  let m0 : MachineData := WarmProve.mW Place.All.slotOf (PlaceCells.startOf Place.All.cellsAt)
  let m : MachineData := { m0 with regs := m0.regs.set64 .rsi 0, dmem := WarmProve.dW Place.All.slotOf (PlaceCells.startOf Place.All.cellsAt) }
  have hr : reg m .rsi = 0 := rfl
  exact ⟨k, _, _, _, _, _, ⟨m, Host.addrOf (k + 317)⟩, hp, rfl, rfl, WarmProve.pool_ready hF hT, fun s0 ↦
    grind_return_no_end hp rfl (by rw [hr]; exact messages_ne)⟩

/-! ## A refused `pthread_create` -/

section Refused

variable {H : Host} {rt : Runtime} {Sc S0 S k kc : Nat} {σ : RtState} {c P tb p wp : BitVec 64} {off T : Nat} {m : MachineData} {E : MachineState → Prop} {s0 st : MachineState}

/-- Each of these ends is one of the setup's. -/
theorem CreateRefused.named (h : CreateRefused k s0 st) (hp : Placed closureCode k) : PoolInitEnd s0 st := .thread hp (.inl h)

theorem LeftOpen.named (h : LeftOpen k s0 st) (hp : Placed closureCode k) : PoolInitEnd s0 st := by
  rcases h with h | h | h | h | h | h | ⟨_, h1, h2, h3, h⟩
  · exact .alloc h
  · exact .thread hp (.inr h)
  · exact .attr hp (.inl h)
  · exact .attr hp (.inr (.inl h))
  · exact .attr hp (.inr (.inr h))
  · exact .ids hp h.1 h.2.1 h.2.2
  · exact .dtor h1 h2 h3 h

/-- **From the call of `pthread_create`**, on a host that has the library's one: the run comes to the end `thread`, and the call that was refused is that one. -/
theorem create_call_ends (hp : Placed closureCode k) (hc : Placed createCode kc) (hpre : LibPre rt S σ m) (hret : retOf m = Host.addrOf (k + 491)) :
    Eventually (step1 Host.exe) (fun st ↦ CreateRefused k ⟨m, Kraken.label! "pthread_create"⟩ st) ⟨m, Kraken.label! "pthread_create"⟩ := by
  have h1 : Eventually (step1 Host.exe) (fun r ↦ r.pc = retOf m ∧ rspOf r.data = rspOf m + 8#64 ∧ reg r.data .rax = 11#64) ⟨m, Kraken.label! "pthread_create"⟩ := by
    rw [show Kraken.label! "pthread_create" = Host.addrOf (kc + 0) from hc.label (j := 0) rfl]
    exact (const_run hc wError rfl rfl rfl rfl hpre (G := fun _ ↦ False) (fun _ h ↦ h.elim) fun _ _ _ _ h ↦ h).mono fun _ ⟨a, b, _, _, e⟩ ↦ ⟨a, b, e⟩
  refine (eventually_runsBy (R := fun _ ↦ False) (fun _ h ↦ h.elim) h1).bind fun r ⟨⟨a, b, e⟩, r1⟩ ↦ ?_
  have h2 : Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + 675)) r := by
    let env : Env := Env.ofMachine r.data []
    have hwf : env.WFRo := (Env.wf_of (env := env) trivial .nil).toWFRo
    refine (walk_df hp wRefused hwf (by
      intro lf hlf
      obtain rfl := List.mem_singleton.mp hlf
      trivial) (a.trans hret) (match_ofMachine trivial ⟨e, trivial⟩ trivial trivial trivial)).mono fun st ⟨lf, hlf, hh, _⟩ ↦ ?_
    obtain rfl := List.mem_singleton.mp hlf
    exact hh.2.2
  exact (eventually_runsBy (R := fun _ ↦ False) (fun _ h ↦ h.elim) h2).mono fun st ⟨h3, r2⟩ ↦
    ⟨h3, _, r, ⟨.refl _, rfl, hret⟩, reaches_of_runs r1, a.trans hret, b, by rw [e]; decide, reaches_of_runs r2⟩

/-- **`pthread_create`'s call in a turn is refused**, and the turn is as it was. -/
theorem create_refused (hc : Placed createCode kc) (h : ClosurePre rt Sc σ c P T m) (hs : SpawnReady Sc σ c P tb m) : CreateCall k rt Sc σ c P tb off T m p wp refAttrs E := by
  intro i tbs t s f pk nm e l n σ1 R st _ _ a
  have hent := (a.at_.turn.entry (take := []) h hs a.rsp).1
  have hfo := a.at_.turn.frame_out h a.rsp (o := 32) (n := 8) (by decide) (by decide) (by decide)
  have hrun := const_run hc wError rfl rfl rfl rfl (m := st.data) hent (G := InRange (fb m + BitVec.ofNat 64 32) 8) (fun q hq ↦ by
    obtain ⟨j, hj, rfl⟩ := exists_of_inRange hq
    exact (hfo.1.2.2 j hj).1) hfo.2
  rw [← show Kraken.label! "pthread_create" = Host.addrOf (kc + 0) from hc.label (j := 0) rfl, ← a.pc] at hrun
  refine hrun.mono fun st' ⟨h1, h2, h3, _, h4⟩ ↦ ?_
  obtain ⟨R', a', hv', hsv, hat⟩ := a.at_.call32 h hs a.vals a.rsp (once_eff h3.1 h3.2.1 h3.2.2.1 h3.2.2.2.1 h3.2.2.2.2)
  exact .inr ⟨h1.trans a.ret, by rw [h2, a.rsp], (hsv .r15 rfl).trans a.r15, refAttrs.init_frame _ _ _ (refAttrs.init_of_size _ _ _ a.size) hat,
    .inr ⟨by rw [h4]; decide, σ1, R', a', hv'⟩⟩

/-- **One turn of the thread loop on the runs from `s0`**: it goes on with one thread more, or it comes to one of these ends. -/
theorem refused_turn (hp : LoopPlaced k) (hc : Placed createCode kc) (hlibc : SpawnLibc rt refAttrs Sc) (hge : X64.EnvLookup.Closure.GetenvUnsetSpec minStackKey rt S0)
    (hS : S0 + 400 ≤ Sc) (hS' : 416 ≤ Sc) (hmal : MallocSpec rt S0) (hre : ReallocSpec rt S0) (hmc : MemcpySpec rt S0) (hcxa : CxaThreadAtexitSpec rt S0)
    (hln : CxaThreadAtexitLinked) (h : ClosurePre rt Sc σ c P T m) (hs : SpawnReady Sc σ c P tb m) :
    SpawnTurnAt rt Sc off k tb (fun st ↦ (CreateRefused k s0 st ∨ LeftOpen k s0 st) ∨ ¬ Runs Host.exe s0 st) σ c P T m p wp := by
  intro i h1 h2 σ1 tbs st hpc hi
  have hf := spawnFns hp.spawn hp.fmt hS hS' hmal hre hmc hcxa
  obtain ⟨g, hg⟩ := hp.getenv
  refine spawnTurn_of_at (A := refAttrs) (E := fun st' ↦ (st'.pc = Host.addrOf (k + 123) ∧ ∃ σ2 tbs', SpawnInv rt Sc σ c P tb off T m p wp (i + 1) σ2 tbs' st'.data) ∨
      ((CreateRefused k s0 st' ∨ LeftOpen k s0 st') ∨ ¬ Runs Host.exe s0 st'))
    { placed := hp.closure, ids := fun _ h _ _ _ ↦ .done _ (.inr (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))))), alloc := fun _ h ↦ .inr (.inl (.inr (.inl h)))
      dtor := fun c h1 h2 ↦ (Classical.em (Runs Host.exe s0 c)).imp (fun hr _ h ↦ .inr (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨c, reaches_of_runs hr, h1, h2, h⟩))))))))) fun h ↦ .inr (.inr h)
      stack := by omega, format := hf.name, getenv := getenv0_unset hg hge (by omega), new := hf.new, reg := hf.register
      drop := hf.drop, malloc := hmal.up (by omega), libc := hlibc, cxa := hln }
    h hs ⟨create_refused hc h hs, turnGates_of_known (fun _ h ↦ .inr h) ?_ ⟨?_, ?_⟩⟩ i h1 h2 σ1 tbs st hpc hi fun _ h ↦ .done _ (.inl h)
  · intro _ _ _ hpc _ hc
    rcases hc with ⟨rfl, hc⟩ | ⟨rfl, hc⟩ | ⟨rfl, hc⟩
    · exact .done _ (.inl (.inr (.inr (.inr (.inl ⟨hpc, answered_of hc⟩)))))
    · exact .done _ (.inl (.inr (.inr (.inr (.inr (.inl ⟨hpc, answered_of hc⟩))))))
    · exact .done _ (.inl (.inr (.inr (.inr (.inr (.inr (.inl ⟨hpc, answered_of hc⟩)))))))
  · exact fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ h _ _ _ _ hc ↦ .done _ (.inl (.inr (.inr (.inl ⟨h, answered_of hc⟩))))
  · exact fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ h _ _ _ _ hc ↦ .done _ (.inl (.inl ⟨h, answered_of hc⟩))

end Refused

/-! ## The library's contracts with no worker -/

section NoPool

variable {H : Host} {rt : Runtime} {S : Nat} {σ σ' : RtState} {G Rel : BitVec 64 → Prop} {m m' : MachineData} {tb : BitVec 64}

theorem pre_of (h : RtPre (noPool rt) S σ m) : RtPre rt S σ m ∧ σ.tls 1 = 0 := ⟨⟨h.1, h.2.1.1, h.2.2⟩, h.2.1.2⟩

/-- **The return of a call**: the threads are the same. -/
theorem post_noPool (h : RtPostRel rt S σ σ' G Rel m m') (ht : σ.tls 1 = 0) : RtPostRel (noPool rt) S σ σ' G Rel m m' :=
  let ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  ⟨h1, ⟨h2, by rw [h7.1]; exact ht⟩, h3, h4, h5, h6, h7⟩

theorem allocated_noPool {p : BitVec 64} {n : Nat} {al : BitVec 64 → Prop} {why : Prop} (h : Allocated rt S σ σ' m m' p n al why) (ht : σ.tls 1 = 0) :
    Allocated (noPool rt) S σ σ' m m' p n al why := ⟨post_noPool h.1 ht, h.2⟩

theorem malloc_noPool (h : MallocSpec rt S) : MallocSpec (noPool rt) S := fun σ m ⟨hp, h1⟩ ↦
  have ⟨hp, ht⟩ := pre_of hp
  (h σ m ⟨hp, h1⟩).mono fun _ ⟨e1, e2, ⟨σ', ha⟩, e3⟩ ↦ ⟨e1, e2, ⟨σ', allocated_noPool ha ht⟩, e3⟩

theorem realloc_noPool (h : ReallocSpec rt S) : ReallocSpec (noPool rt) S := fun σ n0 m ⟨hp, h1⟩ ↦
  have ⟨hp, ht⟩ := pre_of hp
  (h σ n0 m ⟨hp, h1⟩).mono fun _ ⟨e1, e2, ⟨σ', ha, hk⟩, e3⟩ ↦
    ⟨e1, e2, ⟨σ', ha.imp (fun ⟨a1, a2, a3⟩ ↦ ⟨a1, post_noPool a2 ht, a3⟩) fun ⟨a1, a2, a3⟩ ↦ ⟨a1, post_noPool a2 ht, a3⟩, hk⟩, e3⟩

theorem memalign_noPool (h : PosixMemalignSpec rt S) : PosixMemalignSpec (noPool rt) S := fun σ m ⟨⟨hp, h1⟩, h2⟩ ↦
  have ⟨hp, ht⟩ := pre_of hp
  (h σ m ⟨⟨hp, h1⟩, h2⟩).mono fun _ ⟨e1, e2, ⟨σ', ha, hk⟩, e3⟩ ↦
    ⟨e1, e2, ⟨σ', ha.imp (fun ⟨a1, q, a2, a3⟩ ↦ ⟨a1, q, post_noPool a2 ht, a3⟩) fun ⟨a1, a2, a3⟩ ↦ ⟨a1, post_noPool a2 ht, a3⟩, hk⟩, e3⟩

theorem tls_noPool (h : TlsGetAddrSpec rt S tb) : TlsGetAddrSpec (noPool rt) S tb := fun σ m ⟨hp, h1⟩ ↦
  have ⟨hp, ht⟩ := pre_of hp
  (h σ m ⟨hp, h1⟩).mono fun _ ⟨e1, e2, ⟨σ', ha, hk⟩, e3⟩ ↦ ⟨e1, e2, ⟨σ', post_noPool ha ht, hk⟩, e3⟩

theorem cxa_noPool (h : CxaThreadAtexitSpec rt S) : CxaThreadAtexitSpec (noPool rt) S := fun σ m hp h1 h2 ↦
  have ⟨hp, ht⟩ := pre_of hp
  (h σ m hp h1 h2).mono fun _ ↦ .imp_left fun ⟨e1, e2, ⟨σ', ha, hk⟩, e3⟩ ↦ ⟨e1, e2, ⟨σ', post_noPool ha ht, hk⟩, e3⟩

end NoPool

/-- **Where `pthread_create` returns `11`, the setup does not return**: `m` is the entry of `POOL`'s setup at a first call with two threads detected (`PoolInitPre`), on `hostS`. The run comes to the end `thread` by the refused `pthread_create`
(`CreateRefused`), or to one of the ends that the contracts leave open (`LeftOpen`): a failed allocation, an error of a function on the attributes, no thread id left, or no memory for a destructor's record. Each of them is an end of `PoolInitEnd`. The ends `start` and `capacity`
are not among them. -/
theorem refused_create_ends : ∃ (σ : RtState) (off : Nat) (m : MachineData) (k : Nat), PoolInitPre (wrt 1312) 1312 σ 2 tbP off m ∧ Placed closureCode k ∧
    Eventually (step1 Host.exe) (fun st ↦ (CreateRefused k ⟨m, Kraken.label! poolInitLabel⟩ st ∨ LeftOpen k ⟨m, Kraken.label! poolInitLabel⟩ st) ∧
      PoolInitEnd ⟨m, Kraken.label! poolInitLabel⟩ st) ⟨m, Kraken.label! poolInitLabel⟩ := by
  have hF : HostFacts Place.All.slotOf (PlaceCells.startOf Place.All.cellsAt) := StopLib.hostFactsS
  have hpre := poolPre_of_cold (coldC (B := 1312) hF) ((linkC hF).of_sub prove_sub_all) (ColdCall.setupStackC hF (S := 1312) (by decide)) setup_sub_prove
    (topology_at hF) (by decide)
  obtain ⟨k, hp⟩ := StopLib.loopS
  refine ⟨_, _, _, k, hpre, hp.closure, ?_⟩
  obtain ⟨_, hlib⟩ := StopLib.libc_in
  obtain ⟨_, hmc⟩ := StopLib.memcpy_in
  obtain ⟨_, hms⟩ := StopLib.memset_in
  obtain ⟨_, hcr⟩ := StopLib.create_in
  obtain ⟨_, e0⟩ := StopLib.placedS (f := Place.Pool1.fParallelPoolClosure0) (StopLib.inPool1 _ (by simp [Place.Pool1.fns]))
  obtain ⟨_, e1⟩ := StopLib.placedS (f := Place.Isa1.fOnceCall) (StopLib.inIsa1 _ (by simp [Place.Isa1.fns]))
  obtain ⟨_, a1⟩ := StopLib.attrInit_in
  obtain ⟨_, a2⟩ := StopLib.attrStack_in
  obtain ⟨_, a3⟩ := StopLib.attrDestroy_in
  obtain ⟨_, a5⟩ := StopLib.sysconf_in
  obtain ⟨_, a6⟩ := StopLib.dlsym_in
  obtain ⟨_, a7⟩ := StopLib.minStack_in
  obtain ⟨_, hge⟩ := StopLib.getenv_in
  have C := cContracts (B := 1312) (S := 16) hlib Place.All.lib_flags hmc hms
  have D := cContracts (B := 1312) (S := 416) hlib Place.All.lib_flags hmc hms
  have ht : ∀ i, 0 < i → σC.tls i = 0 := hpre.2.2.1
  have hpre' : InitPre (noPool (wrt 1312)) (initStack 416) σC 2 tbP (PlaceCells.startOf Place.All.cellsAt scratchDtpoffLabel) (mC Place.All.slotOf (PlaceCells.startOf Place.All.cellsAt)) :=
    ⟨⟨hpre.1.1, ⟨hpre.1.2.1, ht 1 (by decide)⟩, hpre.1.2.2⟩, hpre.2⟩
  have run := poolInit_or_at (E := fun st ↦ (CreateRefused k ⟨mC Place.All.slotOf (PlaceCells.startOf Place.All.cellsAt), Kraken.label! poolInitLabel⟩ st ∨
      LeftOpen k ⟨mC Place.All.slotOf (PlaceCells.startOf Place.All.cellsAt), Kraken.label! poolInitLabel⟩ st) ∨
      ¬ Runs Host.exe ⟨mC Place.All.slotOf (PlaceCells.startOf Place.All.cellsAt), Kraken.label! poolInitLabel⟩ st)
    e0 hp.closure (OnceWalk.onceCallOr_of_placed e1) (malloc_noPool D.malloc) (memalign_noPool D.memalign) (tls_noPool D.tls) D.plt
    { alloc := fun _ h ↦ .inl (.inr (.inl h)), empty := fun h ↦ absurd h StopLib.poolS_ne, cap := fun h ↦ absurd h (by unfold threadCap; decide) } hpre'
    fun h2 _ _ _ h hs _ _ ↦ refused_turn hp hcr (spawnLibc_threads a1 a2 a3 a5 a6 a7) (S0 := 16) (getenv_unset hge _) (by decide) (by decide) (malloc_noPool C.malloc)
      (realloc_noPool C.realloc)
      (MemcpySpec.of_inv (fun σ d h ↦ ⟨σ, d, h.1, fun _ hq ↦ ⟨hq, rfl⟩⟩) C.memcpy) (cxa_noPool C.cxa) StopLib.hostFactsS.cxa h hs
  refine (eventually_runsBy (R := fun _ ↦ False) (fun _ h ↦ h.elim) run).mono fun st ⟨h, hr⟩ ↦ ?_
  rcases h with ⟨-, -, ⟨σ', _, _, hpost, -, -, -, -, -, -, -, -, -, -, ⟨-, hw⟩, -⟩, -⟩ | h
  · exact absurd hpost.2.1.2 (hw 1 (by decide) (by decide))
  · have h := h.resolve_right fun hn ↦ hn hr
    exact ⟨h, h.elim (·.named hp.closure) (·.named hp.closure)⟩

end

#guard_axioms ready_return_no_end
#guard_axioms create_call_ends
#guard_axioms refused_create_ends

end ProverAsm.Witness.PoolEnds
