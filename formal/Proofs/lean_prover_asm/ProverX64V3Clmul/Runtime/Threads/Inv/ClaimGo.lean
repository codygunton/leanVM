import ProverX64V3Clmul.Runtime.Threads.Start.TextOff
import ProverX64V3Clmul.Runtime.Threads.Site.MemCall
import ProverAsm.Runtime.ClaimAlloc
import ProverAsm.Runtime.LibcWitness.Confine

/-!
# The claims' sequential form for the invariant: `ClaimGo`

The old form of `SitePrem.claimsRun` (`SeqOffLib.Claims`: a run of `RunStepOff` steps to the claim's return) is false
for every claim that calls `__tls_get_addr`, the allocator or `__cxa_thread_atexit_impl`: the PLT jump lands in the
library, where `RunStepOff` has no step (`runStepOff_none`), so the run would have to end there
(`eventually_off_lib`), which its end (a return to the trampoline, or a stop label) does not allow. `SitePrem` was
hollow for most sites.

`ClaimGo` is the form that replaces it: `AllocGo`'s walk (segments of confined steps, ended by calls taken as one
step, each going on from every return its contract allows with the blocks then held), with

- the steps off the library (`ClaimStep`: an instruction at no place of the library, a call of `memcpy`, `memmove`,
  `memset`, `bcmp` or `calloc` as one step, `Once::call` as one step);
- the segment ends of `ClaimCall`: `AllocCall`'s (a cut, `__tls_get_addr`, `malloc`, `calloc`, `posix_memalign`,
  `free`, `realloc`, each with the claim's part of the callee's precondition only, no runtime state), `dtor`
  (`__cxa_thread_atexit_impl`: EAX `0` goes on, `LibAbort` stops), `atomic` (`SegEnd`'s atomic case) and the four
  `Once` cases of `SegEnd` (begin, end, done, wait), the open `Once` run being `ClaimGo`'s index.

Conversions: `claimGo_of_in` (`ClaimRunIn`, no segment end), `claimGo_of_tls` (`ClaimRunTls`'s `TlsGo`),
`claimGo_of_allocGo` (`ClaimRunAlloc`, `ClaimRunSlots`, and the rows' `AllocGo` walks). Each takes the library's
text (`TextOk`): a step of the machine at a place of the library leaves the state as it is (`step_lib_stays`), so the
walks' instruction steps can be taken off the library.
-/

namespace ProverAsm.Threads.Inv

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.Site
open ProverAsm.Threads.X64 (TextOk)

/-! ## Why the old form was hollow -/

/-- **`RunStepOff` has no step at a place of the library that is no entry of a memory call** (`__tls_get_addr`'s
body, where the PLT jump lands; `malloc`; `__cxa_thread_atexit_impl`). -/
theorem runStepOff_none [Kraken.Labels] {lib : Int64 → Prop} {exe : Executable} {rt : Runtime}
    {Rd Wr : BitVec 64 → Prop} {st : MachineState} {post : MachineState → Prop} (hl : lib st.pc)
    (h1 : st.pc ≠ Kraken.label! "memcpy") (h2 : st.pc ≠ Kraken.label! "memmove")
    (h3 : st.pc ≠ Kraken.label! "memset") (h4 : st.pc ≠ Kraken.label! "bcmp") :
    ¬ RunStepOff lib exe rt Rd Wr st post := by
  rintro (⟨hn, -⟩ | ⟨_, -, hp, -⟩ | ⟨_, -, hp, -⟩ | ⟨_, -, hp, -⟩ | ⟨_, -, hp, -⟩)
  · exact hn hl
  · exact h1 hp
  · exact h2 hp
  · exact h3 hp
  · exact h4 hp

/-- **An old-form claim run from such a place is at its end there**: its end `Q` (a return to the trampoline, or a
stop label, neither a place of the library) must hold of the library's state, so no tls, allocating or
destructor-registering claim has an old-form run. -/
theorem eventually_off_lib [Kraken.Labels] {lib : Int64 → Prop} {exe : Executable} {rt : Runtime}
    {Rd Wr : BitVec 64 → Prop} {Q : MachineState → Prop} {st : MachineState} (hl : lib st.pc)
    (h1 : st.pc ≠ Kraken.label! "memcpy") (h2 : st.pc ≠ Kraken.label! "memmove")
    (h3 : st.pc ≠ Kraken.label! "memset") (h4 : st.pc ≠ Kraken.label! "bcmp")
    (h : Eventually (RunStepOff lib exe rt Rd Wr) Q st) : Q st := by
  cases h with
  | done _ hq => exact hq
  | step _ _ hs _ => exact absurd hs (runStepOff_none hl h1 h2 h3 h4)

/-! ## The form -/

/-- **One step inside a claim's segment**, its accesses within `Rd` and `Wr`: an instruction at no place of the
library, a call of `memcpy`, `memmove`, `memset`, `bcmp` or `calloc` (`LeafCallIn`), or of `Once::call`
(`OnceCallIn`), each taken as one step. -/
def ClaimStep [Kraken.Labels] (lib : Int64 → Prop) (exe : Executable) (rt : Runtime) (Rd Wr : BitVec 64 → Prop)
    (st : MachineState) (post : MachineState → Prop) : Prop :=
  (¬ lib st.pc ∧ step1In exe Rd Wr st post) ∨ LeafCallIn rt Rd Wr st post ∨ OnceCallIn exe rt Rd Wr st post

/-- **The allocator's call at `st` came back at `st'` with none** (the cause of a stop for want of memory, lane B's
`short`): a return (RSP up by `8`, which a `pause` of `AllocCall` is not) from `malloc`, `calloc` or `realloc` with
RAX `0`, or from `posix_memalign` with a nonzero EAX. -/
def NullAt [Kraken.Labels] (st st' : MachineState) : Prop :=
  rspOf st'.data = rspOf st.data + 8#64 ∧
    ((st.pc = Kraken.label! "malloc" ∨ st.pc = Kraken.label! "calloc" ∨ st.pc = Kraken.label! "realloc") ∧
        reg st'.data .rax = 0 ∨
      st.pc = Kraken.label! "posix_memalign" ∧ (reg st'.data .rax).setWidth 32 ≠ 0)

/-- **The end of a claim's segment** at `st`, of the claim entered at `m` on the thread whose block is at `tb`, with
its bytes `R`, `W`, the blocks `bs` it holds and the open `Once` run `on`; `oR`, `oW` the bytes the other claims may
read and write, `held` the `Once` words on which another claim has a call open, `Sh` the bytes it may share. `short`
is lane B's cause ("a request of a claim of this dispatch got no memory"): a null answer gives it (`NullAt`), and the
claim stops only in `stop` (`stop short` of `ClaimGo`). Each return the end allows reaches `G` with the blocks and the
open run then:

- `alloc`: `AllocCall`'s ends (a cut, `__tls_get_addr`, `malloc`, `calloc`, `posix_memalign`, `free`, `realloc`),
  a null answer with `short`;
- `dtor`: a call of `__cxa_thread_atexit_impl` (the tail call of std's `register`), at its entry as `RtCallIn` asks
  but for the runtime's part, the DSO handle in RDX; a return with EAX `0` goes on, and its fatal end (`LibAbort`,
  the library's own request refused) is a stop, with `short`;
- `atomic`: `SegEnd`'s atomic instruction on a naturally aligned shared word;
- `onceBegin`, `onceEnd`, `onceDone`, `onceWait`: `SegEnd`'s `Once::call` cases. -/
inductive ClaimCall [Host] (rt : Runtime) (S : Nat) (tb : BitVec 64) (R W : BitVec 64 → Prop) (m : MachineData)
    (oR oW held Sh : BitVec 64 → Prop) (short : Prop) (stop : MachineState → Prop) (bs : List (BitVec 64 × Nat))
    (on : Option OnceRun) (st : MachineState)
    (G : List (BitVec 64 × Nat) → Option OnceRun → MachineState → Prop) : Prop where
  | alloc (h : AllocCall rt S tb R W m bs st fun bs' st' ↦ (NullAt st st' → short) → G bs' on st')
  | dtor {S' : Nat} (h : HeapCall rt S S' m st) (pc : st.pc = Kraken.label! "__cxa_thread_atexit_impl")
      (dso : reg st.data .rdx = addrOf dsoHandleWordLabel)
      (back : ∀ st', CallBack S S' R W m bs (fun _ ↦ False) st st' → (reg st'.data .rax).setWidth 32 = 0#32 →
        G bs on st')
      (abort : ∀ st', LibAbort st' → short → stop st')
  | atomic (a : BitVec 64 × Nat) (al : AlignedWords [a]) (sh : ∀ q, InRange a.1 a.2 q → Sh q ∧ ¬ oW q)
      (hat : AtomicAt Host.exe [a] st)
      (h : ((∀ q, InRange a.1 a.2 q → ¬ oR q ∧ (∀ x, held x → ¬ InRange x 4 q) ∧
          ∀ o, on = some o → ¬ InRange (reg o.m .rdi) 4 q) ∧ step1 Host.exe st (G bs on)) ∨
        step1In Host.exe (fun q ↦ AllocRd S R W m bs q ∨ InRange a.1 a.2 q) (AllocWr S W m bs) st (G bs on))
  | onceBegin (hon : on = none) (word : ∀ q, InRange (reg st.data .rdi) 4 q → Sh q ∧ ¬ oW q)
      (quiet : ∀ q, InRange (reg st.data .rdi) 4 q → ¬ oR q)
      (h : OnceBeginIn rt (AllocRd S R W m bs) (AllocWr S W m bs) st fun o ↦ G bs (some o))
  | onceEnd (o : OnceRun) (hon : on = some o) (word : ∀ q, InRange (reg o.m .rdi) 4 q → Sh q ∧ ¬ oW q)
      (quiet : ∀ q, InRange (reg o.m .rdi) 4 q → ¬ oR q) (al : (reg o.m .rdi).toNat % 4 = 0)
      (h : OnceEndIn (AllocRd S R W m bs) (AllocWr S W m bs) o st (G bs none))
  | onceDone (word : ∀ q, InRange (reg st.data .rdi) 4 q → Sh q ∧ ¬ oW q)
      (h : OnceDoneIn rt (AllocRd S R W m bs) (AllocWr S W m bs) st (G bs on))
  | onceWait (hon : on = none) (hh : held (reg st.data .rdi))
      (word : ∀ q, InRange (reg st.data .rdi) 4 q → Sh q ∧ ¬ oW q) (pc : st.pc = Kraken.label! onceCallLabel)
      (run : OnceRunning st.data.dmem (reg st.data .rdi))

/-- **The walk of a claim entered at `m` that holds the blocks `bs`, has the `Once` run `on` open and `k` more segment
ends before its last segment**, from `st`: its steps `ClaimStep` within `AllocRd` and `AllocWr` of `bs`, to a stop
or, with no segment end left, to `End` with no open run; before that to a `ClaimCall`, each of whose returns goes
on. It stops only in `stop short`; a null answer of the allocator gives `short`. -/
def ClaimGo [Host] (lib : Int64 → Prop) (rt : Runtime) (S : Nat) (tb : BitVec 64) (R W : BitVec 64 → Prop)
    (m : MachineData) (oR oW held Sh : BitVec 64 → Prop) (short : Prop) (stop : Prop → MachineState → Prop)
    (End : List (BitVec 64 × Nat) → MachineState → Prop) :
    Nat → List (BitVec 64 × Nat) → Option OnceRun → MachineState → Prop
  | 0, bs, on, st => Eventually (ClaimStep lib Host.exe rt.loose (AllocRd S R W m bs) (AllocWr S W m bs))
      (fun st1 ↦ stop short st1 ∨ on = none ∧ End bs st1) st
  | k + 1, bs, on, st => Eventually (ClaimStep lib Host.exe rt.loose (AllocRd S R W m bs) (AllocWr S W m bs))
      (fun st1 ↦ stop short st1 ∨ ClaimCall rt S tb R W m oR oW held Sh short (stop short) bs on st1
        fun bs' on' st' ↦ ClaimGo lib rt S tb R W m oR oW held Sh short stop End k bs' on' st') st

/-- **The claims of a job in `ClaimGo`'s form**, each entered at `m` as the trampoline enters it (`ClaimPre`, the GOT
slots as `GotSeen`, the form's own entry facts `Pre`), its walk from the job's entry with `N c` segment ends before
its last, no block held and no run open, for each `short` (lane B's `DrainStop`: the job is safe whether or not a
request of its claims can be refused). -/
def ClaimsGo [Host] (lib : Int64 → Prop) (rt : Runtime) (S T : Nat) (tbs : Nat → BitVec 64) (job : Job)
    (cell : BitVec 64) (Inv : DataMem → Prop) (J : BitVec 64 → Prop) (Pre : Claim → MachineData → Prop)
    (R W oR oW held Sh : Claim → BitVec 64 → Prop) (stop : Prop → MachineState → Prop)
    (End : Claim → MachineData → List (BitVec 64 × Nat) → MachineState → Prop) (N : Claim → Nat) : Prop :=
  ∀ short c, ClaimOf T job.tasks c → ∀ m, ClaimPre S job cell Inv J (fun _ _ ↦ True) c m → GotSeen m S → Pre c m →
    ClaimGo lib rt S (tbs c.worker) (R c) (W c) m (oR c) (oW c) (held c) (Sh c) short stop (End c m) (N c) []
      none ⟨m, job.entry⟩

/-- **A run of one claim, step by step as the machine takes it**: its states from the trampoline's entry at `m` to
its return, each reached from the one before by a claim's step or a segment end's call (with no bound on the
accesses: `⊤`), each taken as one step. -/
def ClaimTrace [Host] (lib : Int64 → Prop) (rt : Runtime) (S : Nat) (tb : BitVec 64) (job : Job)
    (cell : BitVec 64) (Inv : DataMem → Prop) (J : BitVec 64 → Prop) (c : Claim) (m : MachineData)
    (tr : List MachineState) : Prop :=
  ClaimPre S job cell Inv J (fun _ _ ↦ True) c m ∧ tr.head? = some ⟨m, job.entry⟩ ∧
    (∀ k s s', tr[k]? = some s → tr[k + 1]? = some s' →
      ∀ post, (ClaimStep lib Host.exe rt.loose (fun _ ↦ True) (fun _ ↦ True) s post ∨
        RtCallIn rt tb (fun _ ↦ True) (fun _ ↦ True) (fun _ ↦ True) s post) → post s') ∧
    (∀ k s s', tr[k]? = some s → tr[k + 1]? = some s' →
      ∀ post, (FreeIn rt (fun _ ↦ True) (fun _ ↦ True) s post ∨ ReallocIn rt (fun _ ↦ True) (fun _ ↦ True) s post) →
        ∃ fr, post fr s') ∧
    ∃ s, tr.getLast? = some s ∧ RetOf (fun _ _ ↦ True) m s

/-! ## Conversions -/

section
variable [Host] {lib : Int64 → Prop}

/-- A claim's step within `Rd`, `Wr` is one within larger sets. -/
theorem ClaimStep.mono {exe : Executable} {rt : Runtime} {Rd Wr Rd' Wr' : BitVec 64 → Prop}
    (hRd : ∀ q, Rd q → Rd' q) (hWr : ∀ q, Wr q → Wr' q) {st : MachineState} {post : MachineState → Prop}
    (h : ClaimStep lib exe rt Rd Wr st post) : ClaimStep lib exe rt Rd' Wr' st post := by
  rcases h with ⟨hl, h⟩ | h | ⟨S, σ, f, Rc, Wc, Q, hpc, hpre, hr, hw, hcl, hp⟩
  · exact .inl ⟨hl, allIn_mono hRd hWr (fun _ h ↦ h) _ h⟩
  · refine .inr (.inl ?_)
    rcases h with h | ⟨S, σ, h1, h2, h3, h4, h5, h6, h7⟩
    · refine .inl ?_
      rcases h with ⟨S, h0, h1, h2, h3, h4, h5, h6, h7⟩ | ⟨S, h0, h1, h2, h4, h5, h6, h7⟩ |
        ⟨S, h0, h1, h2, h3, h4, h5, h6, h7⟩ | ⟨S, h0, h1, h2, h4, h5, h6, h7⟩
      · exact .inl ⟨S, h0, h1, h2, h3, h4, fun q hq ↦ hRd q (h5 q hq), fun q hq ↦ hWr q (h6 q hq), h7⟩
      · exact .inr (.inl ⟨S, h0, h1, h2, h4, fun q hq ↦ hRd q (h5 q hq), fun q hq ↦ hWr q (h6 q hq), h7⟩)
      · exact .inr (.inr (.inl ⟨S, h0, h1, h2, h3, h4, fun q hq ↦ hRd q (h5 q hq), fun q hq ↦ hWr q (h6 q hq), h7⟩))
      · exact .inr (.inr (.inr ⟨S, h0, h1, h2, h4, fun q hq ↦ hRd q (h5 q hq), fun q hq ↦ hWr q (h6 q hq), h7⟩))
    · exact .inr ⟨S, σ, h1, h2, h3, h4, h5, fun q hq ↦ ⟨hRd q (h6 q hq).1, hWr q (h6 q hq).2⟩, h7⟩
  · exact .inr (.inr ⟨S, σ, f, Rc, Wc, Q, hpc, hpre, fun q hq ↦ hRd q (hr q hq), fun q hq ↦ hWr q (hw q hq), hcl, hp⟩)

/-- **A run of `RunStepIn` steps is one of claim steps**, the library's text being `TextOk`: an instruction step at a
place of the library leaves the state as it is (`step_lib_stays`), so the run goes on from there without it. -/
theorem claimSteps_of_run (hT : TextOk lib) {rt : Runtime} {Rd Wr : BitVec 64 → Prop} {Q : MachineState → Prop}
    {st : MachineState} (h : Eventually (RunStepIn Host.exe rt Rd Wr) Q st) :
    Eventually (ClaimStep lib Host.exe rt Rd Wr) Q st := by
  induction h with
  | done s hq => exact .done s hq
  | step s mid hs _ ih =>
    rcases hs with hs | hs
    · by_cases hl : lib s.pc
      · exact ih s (Start.step_lib_stays hT hl (LibcWitness.allIn_all hs))
      · exact .step s mid (.inl ⟨hl, hs⟩) ih
    · exact .step s mid (.inr (.inl (.inl hs))) ih

/-- A run within `Rd`, `Wr` to `Q` is one within larger sets to a weaker end. -/
theorem claimSteps_mono {rt : Runtime} {Rd Wr Rd' Wr' : BitVec 64 → Prop} {Q Q' : MachineState → Prop}
    (hRd : ∀ q, Rd q → Rd' q) (hWr : ∀ q, Wr q → Wr' q) (hQ : ∀ s, Q s → Q' s) {st : MachineState}
    (h : Eventually (ClaimStep lib Host.exe rt Rd Wr) Q st) : Eventually (ClaimStep lib Host.exe rt Rd' Wr') Q' st := by
  induction h with
  | done s hq => exact .done s (hQ s hq)
  | step s mid hs _ ih => exact .step s mid (ClaimStep.mono hRd hWr hs) ih

variable {rt : Runtime} {S : Nat} {tb : BitVec 64} {R W : BitVec 64 → Prop} {m : MachineData}
  {oR oW held Sh : BitVec 64 → Prop} {short : Prop} {stop : MachineState → Prop}

/-- **An `AllocGo` walk is a `ClaimGo` walk** with as many segment ends, no run open, for any `short`: it goes on
after a null answer without it. -/
theorem claimGo_of_allocGo (hT : TextOk lib) {Mid : List (BitVec 64 × Nat) → DataMem → Prop}
    {End : List (BitVec 64 × Nat) → MachineState → Prop} :
    ∀ (k : Nat) (bs : List (BitVec 64 × Nat)) (st : MachineState), AllocGo rt S tb R W m Mid stop End k bs st →
      ClaimGo lib rt S tb R W m oR oW held Sh short (fun _ ↦ stop) End k bs none st
  | 0, bs, st, h => by
    rw [AllocGo] at h
    rw [ClaimGo]
    exact claimSteps_mono (fun _ h ↦ h) (fun _ h ↦ h) (fun _ h ↦ h.imp_right fun h ↦ ⟨rfl, h.2⟩)
      (claimSteps_of_run hT h)
  | k + 1, bs, st, h => by
    rw [AllocGo] at h
    rw [ClaimGo]
    exact claimSteps_mono (fun _ h ↦ h) (fun _ h ↦ h)
      (fun _ h ↦ h.imp_right fun h ↦ .alloc (h.2.mono fun bs' st' h3 _ ↦ claimGo_of_allocGo hT k bs' st' h3.2))
      (claimSteps_of_run hT h)

/-- **`ClaimRunIn`'s walk is a `ClaimGo` walk with no segment end**, to its return. -/
theorem claimGo_of_in (hT : TextOk lib) {End : List (BitVec 64 × Nat) → MachineState → Prop} {st : MachineState}
    {Q : MachineState → Prop} (hE : ∀ bs s, Q s → End bs s)
    (h : Eventually (RunStepIn Host.exe rt.loose (fun q ↦ R q ∨ W q ∨ scratchRet m S q)
      (fun q ↦ W q ∨ scratchRet m S q)) (fun s ↦ Q s ∨ stop s) st) :
    ClaimGo lib rt S tb R W m oR oW held Sh short (fun _ ↦ stop) End 0 [] none st := by
  rw [ClaimGo]
  exact claimSteps_mono (fun q h ↦ h.imp_right (Or.imp_right .inl)) (fun q h ↦ h.imp_right .inl)
    (fun s h ↦ h.elim (fun h ↦ .inr ⟨rfl, hE [] s h⟩) .inl) (claimSteps_of_run hT h)

/-- **A `TlsGo` walk is a `ClaimGo` walk** with as many segment ends, its reads the claim's `R`, its worker's number
and the job's bytes `J` (mapped where it starts), no block held. -/
theorem claimGo_of_tls (hT : TextOk lib) {J : BitVec 64 → Prop} {End : MachineState → Prop} :
    ∀ (k : Nat) (st : MachineState), (∀ q, J q → (st.data.dmem.get? q).isSome) →
      TlsGo rt S tb R W J m stop End k st →
      ClaimGo lib rt S tb (fun q ↦ R q ∨ Num tb q ∨ J q) W m oR oW held Sh short (fun _ ↦ stop) (fun _ ↦ End) k []
        none st
  | 0, st, _, h => by
    rw [TlsGo] at h
    rw [ClaimGo]
    refine claimSteps_mono ?_ (fun q h ↦ h.imp_right .inl) (fun _ h ↦ h.imp_right
      fun h ↦ ⟨rfl, h.2⟩) (claimSteps_of_run hT h)
    rintro q (h | h | h | h)
    · exact .inl (.inl h)
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inl (.inr (.inl h))
  | k + 1, st, hJ, h => by
    rw [TlsGo] at h
    rw [ClaimGo]
    refine claimSteps_mono ?_ (fun q h ↦ h.imp_right .inl) ?_ (claimSteps_of_run hT h)
    · rintro q (h | h | h | h)
      · exact .inl (.inl h)
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · exact .inl (.inr (.inl h))
    rintro st1 (h1 | ⟨hst, S', hat, hgo⟩)
    · exact .inl h1
    refine .inr (.alloc (.tls ⟨hat.budget, hat.stack, hat.sub, hat.df⟩ hat.pc (fun q hq ↦ .inl (hat.idx q hq))
      hat.noWrap fun st' hb hrax _ ↦ ?_))
    have hmine : ∀ q, Mine S tb R W m q → AllocRd S (fun q ↦ R q ∨ Num tb q ∨ J q) W m [] q := by
      rintro q (h | h | h | h)
      · exact .inl (.inl h)
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · exact .inl (.inr (.inl h))
    have hJ1 : ∀ q, J q → (st1.data.dmem.get? q).isSome := fun q hq ↦ hst.2 q (hJ q hq)
    have hJ' : ∀ q, J q → (st'.data.dmem.get? q).isSome := fun q hq ↦
      hb.mapped q (.inl (.inr (.inr hq))) (hJ1 q hq)
    exact claimGo_of_tls hT k st' hJ' (hgo st' st'.data.dmem
      ⟨hb.pc, hb.rsp, hb.regs, hrax, hb.df, fun q hq hs ↦ hb.mem q (hmine q hq) hs id,
        fun q hq ↦ hb.mapped q (hmine q hq)⟩ (fun _ _ ↦ rfl) hJ')

end

end ProverAsm.Threads.Inv
