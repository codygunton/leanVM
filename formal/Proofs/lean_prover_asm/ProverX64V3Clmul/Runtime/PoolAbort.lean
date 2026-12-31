module

public import ProverX64V3Clmul.Runtime.PoolSetupEnds
public import ProverAsm.Runtime.X64.PoolInit.RefusedEntry
public import ProverAsm.Runtime.X64.PoolInit.DropInit
import ProverX64V3Clmul.Runtime.SetupNarrow
import ProverAsm.Heavy

/-!
# `POOL`'s setup, a refused thread followed to the end of the process (x86-64)

`poolSetup_ends` stops where the closure has seen that it gets no thread. Here the run goes on: the closure drops what it holds, prints a
message and calls `std::process::abort`.

- **`PoolAbortEnd`**: a failed allocation; after a refused thread `std::process::abort`, or `panic_fmt` in `__eprint` after a `write` for
  `stderr` that failed; or an end of a new thread's own start, in `W`;
- **`poolAbort_ends`**: `POOL`'s setup on the possible runs from `s0` returns or is at such an end;
- **`poolAbort_ends_placed`**: the same, with the drop functions proved (`refusedDrops`): it takes their code and `free`;
- **`PoolAbortEnd.others`**: so it is at none of the other stop entries.

**`poolAbort_ends` and `poolAbort_ends_placed` hold only for a premise that the real code does not meet**: `ErrorShown` in `MessageHyps`, on
`io::Error`'s `Display`. It leaves the word `OS_FUNCTIONS` free, through which the code jumps.

**Open**, beside the premises of `poolSetup_ends`: that premise, to be corrected and proved; and `StderrStart`, a
condition on the caller: `stderr` is free at the setup's entry.
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Spawn ProverAsm.Runtime.Eprint ProverAsm.Runtime.X64.PoolInit
open ProverAsm.Statement (allocFailureEntries)
open ProverX64V3Clmul.Runtime (AllocAbort)

@[expose] public section

variable [Host]

/-- **After a refused thread, seen at a state `s1` of a possible run from `s0`, the run is at `st`, where `C s1 st`.** -/
def AfterRefused (k : Nat) (C : MachineState → MachineState → Prop) (s0 st : MachineState) : Prop :=
  ∃ s1, ThreadRefused k s0 s1 ∧ Runs Host.exe s0 s1 ∧ Runs Host.exe s1 st ∧ C s1 st

/-- **The process ends after the message, or the message can not be written**: at `std::process::abort`; or at `panic_fmt`, called by `__eprint`
after a `write` for the descriptor `2` that failed. `e`: the address of the thread's `errno`. -/
def AbortedAt (e : BitVec 64) (st : MachineState) : Prop :=
  st.pc = Kraken.label! PoolSite.processAbortLabel ∨
    ∃ m1, AtStderrCause e ⟨m1, Kraken.label! ProverX64V3Clmul.Runtime.StdioEprint.entryLabel⟩ st

/-- **The ends of `POOL`'s setup that are no return**, on the possible runs from `s0`: a failed allocation; the end of the process after a refused
thread; or an end of a new thread's own start, in `W`. -/
def PoolAbortEnd (k : Nat) (e : BitVec 64) (W : MachineState → Prop) (s0 st : MachineState) : Prop :=
  AllocAbort st ∨ AfterRefused k (fun _ ↦ AbortedAt e) s0 st ∨ W st

/-- The same before the three premises on the system: also the refusals of a thread's attributes, and the used up thread ids. -/
def AbortKnown (k : Nat) (e : BitVec 64) (W : MachineState → Prop) (s0 st : MachineState) : Prop :=
  AllocAbort st ∨ AfterRefused k (RefusedEnd k e) s0 st ∨ AttrRefused k s0 st ∨ IdsUsedUp k st ∨ W st

end

public section

variable [Host] {k : Nat} {e : BitVec 64} {s0 st : MachineState} {W : MachineState → Prop}

/-- **With ids left and a thread's attributes taken**, the ends are those of `PoolAbortEnd`. -/
theorem AbortKnown.setup (hids : IdsLeft s0) (ha : AttrsTaken s0) (hr : Runs Host.exe s0 st) (h : AbortKnown k e W s0 st) : PoolAbortEnd k e W s0 st := by
  rcases h with h | ⟨s1, h1, h2, h3, h⟩ | h | h | h
  · exact .inl h
  · refine .inr (.inl ⟨s1, h1, h2, h3, ?_⟩)
    have hno : ∀ {j : Nat}, ¬ DestroyRefused k j s1 st := fun ⟨c, g1, g2⟩ ↦ (ha _ st).2.2 ⟨c, h2.trans g1, g2⟩
    rcases h with h | h | ⟨-, h | h⟩ | h
    · exact .inl h
    · exact .inr h
    · exact absurd h.2 hno
    · exact absurd h.2 hno
    · exact absurd h.2 (hids st hr)
  · exact absurd h ha.off
  · exact absurd h.2.2 (hids st hr)
  · exact .inr (.inr h)

variable {rt : Runtime} {tb : BitVec 64} {off Sc S0 k0 k1 : Nat} {A : Attrs} {K : PthreadKeys} {Sw lib : Nat} {cst : List (BitVec 64 × List UInt8)}

/-- **The turns of the thread loop at one entry of the closure**, a refused thread followed to a `RefusedEnd`. -/
theorem spawnTurn_abort (hp : LoopPlaced k) (H : SpawnExternal rt Sc S0 off A K Sw lib W) (hS : S0 + 400 ≤ Sc) (hS' : 416 ≤ Sc)
    (hmal : MallocSpec rt S0) (hre : ReallocSpec rt S0) (hmc : MemcpySpec S0) (hcxa : CxaThreadAtexitSpec rt S0)
    (hln : CxaThreadAtexitLinked) (hdr : RefusedDrops rt Sc) (hmsg : MessageHyps rt Sc tb e cst) {σ : RtState} {c : BitVec 64} {T : Nat} {m m1 : MachineData}
    (hE : StderrStart Sc σ tb m cst) (hk : OnceKept Sc σ c m m1) (h : ClosurePre rt Sc σ c (addrOf poolLabel) T m1)
    (hs : SpawnReady Sc σ c (addrOf poolLabel) tb m1) (p wp : BitVec 64) :
    SpawnTurnAt rt Sc off k tb (OrUnmet (AbortKnown k e W s0) s0) σ c (addrOf poolLabel) T m1 p wp := by
  have hE1 := hE.entry hk
  have HR : RefusedHyps k rt Sc σ c (addrOf poolLabel) tb T m1 A e :=
    { placed := hp.closure, pre := h, ready := osReady_of hE1 hE.slot, slot := hs.image.slots _ (by simp [poolLibcSyms])
      destroy := H.libc.attrDestroy, drops := hdr, vtable := hE.vtable_entry hk, message := message_ends hp.closure hmsg h hE1 }
  have key : ∀ {st : MachineState}, ThreadRefused k s0 st → Eventually (step1 Host.exe) (RefusedEnd k e st) st →
      Eventually (step1 Host.exe) (OrUnmet (AbortKnown k e W s0) s0) st := fun {st} h1 h2 ↦ by
    by_cases hr : Runs Host.exe s0 st
    · exact (eventually_runsBy (R := fun _ ↦ False) (fun _ h ↦ h.elim) h2).mono fun st' ⟨h3, h4⟩ ↦ .inl (.inr (.inl ⟨st, h1, hr, h4, h3⟩))
    · exact .done _ (.inr hr)
  exact spawnTurn_known_at hp H (fun _ h ↦ .inl (.inl (allocAbort_of_stop h))) (fun _ h ↦ .inl (.inr (.inr (.inr (.inr h)))))
    (fun _ h _ _ _ ↦ .done _ (.inl (.inr (.inr (.inr (.inl h)))))) (fun _ _ _ h _ hc ↦ .done _ (.inl (.inr (.inr (.inl (attrRefused_of h hc)))))) h hs
    ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 a _ hI hc ↦ key (.inr ⟨h1, runRefused_of hc⟩) (twice_refused HR h1 h2 a hI),
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 a _ hI hc ↦ key (.inl ⟨h1, runRefused_of hc⟩) (create_refused HR h1 h2 a hI)⟩ hS hS' hmal hre hmc hcxa hln

/-- **`POOL`'s setup on the possible runs from `s0` returns, or it is at a `PoolAbortEnd`**: a failed allocation, the end of the process after a
refused thread, or an end of a new thread's start. `hE`: the entry `m` has `stderr` free and the words of the message (`StderrStart`). `hdr`,
`hmsg`: the drop functions and the message. The other premises are those of `poolSetup_ends`. -/
theorem poolAbort_ends (hfew : ProcessorsFew s0) (hids : IdsLeft s0) (hattr : AttrsTaken s0) (hb : initStack Sc ≤ rt.budget)
    (hp0 : NativeRustcX64.Placed ProverX64V3Clmul.Pool.ParallelPoolClosure0.code k0)
    (hp1 : NativeRustcX64.Placed ProverX64V3Clmul.Isa.OnceCall.code k1) (hp : LoopPlaced k) (hP : addrOf poolLabel ≠ 0) (H : SpawnExternal rt Sc S0 off A K Sw lib W)
    (hS : S0 + 400 ≤ Sc) (hS' : 416 ≤ Sc) (hmal : MallocSpec rt S0) (hre : ReallocSpec rt S0) (hpos : PosixMemalignSpec rt Sc) (hmc : MemcpySpec S0) (hcxa : CxaThreadAtexitSpec rt S0)
    (htls : TlsGetAddrSpec rt Sc tb) (hplt : PltJmp "__tls_get_addr") (hdr : RefusedDrops rt Sc) (hmsg : MessageHyps rt Sc tb e cst) {σ : RtState} {T : Nat} {m : MachineData}
    (hm : PoolInitPre rt rt.budget σ T tb off m) (hE : StderrStart Sc σ tb m cst) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ (∃ σ' p wp, PoolInitPost rt rt.budget off σ T m st.data σ' p wp) ∧ st.data.df = false) ∨
      OrUnmet (PoolAbortEnd k e W s0) s0 st) ⟨m, Kraken.label! poolInitLabel⟩ := by
  by_cases hr : Runs Host.exe s0 ⟨m, Kraken.label! poolInitLabel⟩
  swap
  · exact .done _ (.inr (.inr hr))
  have hm' := hm.down hb
  have hT := hfew.setup m T hr hm'.2.2.2.2.1
  obtain rfl : σ.tls 0 = tb := hm'.2.1
  refine (poolInit_or_at (E := OrUnmet (AbortKnown k e W s0) s0) hp0 hp.closure (onceCallOr_of_placed hp1) (hmal.up (S' := Sc) (by omega)) hpos htls hplt
    { alloc := fun st h ↦ .inl (.inl (allocAbort_of_stop h)), empty := fun h ↦ absurd h hP, cap := fun h ↦ absurd h (Nat.not_le.mpr hT) } hm'
    fun hT2 c m1 g h1 h2 p wp ↦ spawnTurn_abort hp H hS hS' hmal hre hmc hcxa (hm'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hT2).1 hdr hmsg hE g h1 h2 p wp).mono fun st h ↦ ?_
  rcases h with ⟨h1, h2, h3, h4⟩ | h
  · obtain ⟨σ', p, wp, h3⟩ := PoolInitPost.up hb hm h3
    exact .inl ⟨h1, h2, ⟨σ', p, wp, h3⟩, h4⟩
  · by_cases hrs : Runs Host.exe s0 st
    · exact .inr (.inl ((h.resolve_right fun hn ↦ hn hrs).setup hids hattr hrs))
    · exact .inr (.inr hrs)

/-- **`poolAbort_ends` with the drop functions proved**: in place of their contracts it takes their code (`DropsPlaced`) and the C library's
`free`. -/
theorem poolAbort_ends_placed (hfew : ProcessorsFew s0) (hids : IdsLeft s0) (hattr : AttrsTaken s0) (hb : initStack Sc ≤ rt.budget)
    (hp0 : NativeRustcX64.Placed ProverX64V3Clmul.Pool.ParallelPoolClosure0.code k0)
    (hp1 : NativeRustcX64.Placed ProverX64V3Clmul.Isa.OnceCall.code k1) (hp : LoopPlaced k) (hP : addrOf poolLabel ≠ 0) (H : SpawnExternal rt Sc S0 off A K Sw lib W)
    (hS : S0 + 400 ≤ Sc) (hS' : 416 ≤ Sc) (hmal : MallocSpec rt S0) (hre : ReallocSpec rt S0) (hpos : PosixMemalignSpec rt Sc) (hmc : MemcpySpec S0) (hcxa : CxaThreadAtexitSpec rt S0)
    (htls : TlsGetAddrSpec rt Sc tb) (hplt : PltJmp "__tls_get_addr") (hdp : DropsPlaced) (hfr : FreeSpec rt S0) (hmsg : MessageHyps rt Sc tb e cst)
    {σ : RtState} {T : Nat} {m : MachineData}
    (hm : PoolInitPre rt rt.budget σ T tb off m) (hE : StderrStart Sc σ tb m cst) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ (∃ σ' p wp, PoolInitPost rt rt.budget off σ T m st.data σ' p wp) ∧ st.data.df = false) ∨
      OrUnmet (PoolAbortEnd k e W s0) s0 st) ⟨m, Kraken.label! poolInitLabel⟩ :=
  poolAbort_ends hfew hids hattr hb hp0 hp1 hp hP H hS hS' hmal hre hpos hmc hcxa htls hplt (refusedDrops hdp hfr (by omega) (by omega)) hmsg hm hE

/-! ## The other stop entries -/

/-- **An end at a stop entry** is a failed allocation, `std::process::abort` or `panic_fmt`, where the ends of a new thread's start are at no stop
entry. -/
theorem PoolAbortEnd.stop (hW : ∀ st, W st → ¬ AtStop st) (h : PoolAbortEnd k e W s0 st) (hst : AtStop st) :
    AllocAbort st ∨ st.pc = Kraken.label! PoolSite.processAbortLabel ∨ st.pc = Kraken.label! Hrk.panicFmtLabel := by
  rcases h with h | ⟨s1, -, -, -, h | ⟨_, ⟨_, _, h, _⟩, _⟩⟩ | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr h)
  · exact absurd hst (hW st h)

omit [Host] in
private theorem abort_stop : PoolSite.processAbortLabel ∈ stopEntries := by simp [stopEntries, PoolSite.processAbortLabel]
omit [Host] in
private theorem panic_stop : Hrk.panicFmtLabel ∈ stopEntries := by simp [stopEntries, Hrk.panicFmtLabel]
omit [Host] in
private theorem raw_stop : rawVecHandleErrorLabel ∈ stopEntries ∧ rawVecHandleErrorLabel ≠ PoolSite.processAbortLabel ∧
    rawVecHandleErrorLabel ≠ Hrk.panicFmtLabel := by decide

/-- **At no other stop entry**: an end is at none of the entries but those of a failed allocation, `std::process::abort` and `panic_fmt`, and at
`raw_vec::handle_error` RDI is not `0`. `hi`: the 42 stop entries have different addresses. -/
theorem PoolAbortEnd.others (hi : ProverAsm.Runtime.X64.StopsInjAll) (hW : ∀ st, W st → ¬ AtStop st) (h : PoolAbortEnd k e W s0 st) :
    (∀ l ∈ stopEntries, l ∉ allocFailureEntries → l ≠ PoolSite.processAbortLabel → l ≠ Hrk.panicFmtLabel → st.pc ≠ Kraken.label! l) ∧
      (st.pc = Kraken.label! rawVecHandleErrorLabel → reg st.data .rdi ≠ 0) := by
  have key : AllocAbort st → ProverAsm.Runtime.X64.AllocExact st := ProverAsm.Runtime.X64.allocAbort_exact fun s hs _ l hl _ ↦ hi s hs l hl
  refine ⟨fun l hl hn h1 h2 e' ↦ ?_, fun e' h0 ↦ ?_⟩
  · rcases h.stop hW ⟨l, hl, e'⟩ with ha | ha | ha
    · exact (key ha).all hi l hl hn e'
    · exact h1 (hi _ abort_stop l hl (e'.symm.trans ha))
    · exact h2 (hi _ panic_stop l hl (e'.symm.trans ha))
  · rcases h.stop hW ⟨_, raw_stop.1, e'⟩ with ha | ha | ha
    · exact (key ha).overflow ⟨e', h0⟩
    · exact raw_stop.2.1 (hi _ abort_stop _ raw_stop.1 (e'.symm.trans ha))
    · exact raw_stop.2.2 (hi _ panic_stop _ raw_stop.1 (e'.symm.trans ha))

end

end ProverX64V3Clmul.DispKit

#guard_axioms ProverX64V3Clmul.DispKit.poolAbort_ends
#guard_axioms ProverX64V3Clmul.DispKit.poolAbort_ends_placed
#guard_axioms ProverX64V3Clmul.DispKit.PoolAbortEnd.others
