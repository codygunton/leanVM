import ProverX64V3Clmul.Runtime.Threads.Pool.ReplFeet
import ProverX64V3Clmul.Runtime.Threads.Pool.ReplSite
import ProverX64V3Clmul.Runtime.Threads.Pool.NextOpen
import ProverX64V3Clmul.Runtime.Threads.Pool.Openings
import ProverX64V3Clmul.Runtime.Threads.Site.StepSums
import ProverX64V3Clmul.KeccakGkr.StepSums.SiteOpen

/-!
# One window theorem for every dispatch site: its statement, and two instances (threads, step 2)

The plan owner's cut, re-cut (`drafts/live/SITE-FORM.md`): a site gives its dispatch theorem AS A FUNCTION OF THE
POOL'S STATE at its opening (`PoolAtOpen → SiteAtOpen → DispatchAt`), the function's own state at its sequential
opening (`SiteAtOpen`) and its claims; one generic theorem supplies the pool's state (`PoolAtOpen`) and derives
`site_feet`'s site-layout and phase premises (`hl`, `hctr`, `hz0`, `hwin`, `h0Q`, `hmem0`, `hW0g`, `hDP`, `hB0`, `hBc`,
`hFw` … `hWw`, `hrunK`, `hQ`, `h0o`, `hroom`, the window-start ones) from `DispatchAt.late`, `QuietOpen`/`QuietWait`
and the site's row of code. `WindowThm` is that theorem's statement, stated and not proved; `repl_window` and
`sums_window` instantiate it at two sites of different shape, with every premise that the site's landed theorems do
not give named as a premise of the instance.

Its premises, by giver:
- once for the program: `WinCode` (placed code), `WinLib` (the library, LibModel2's), `WinSetup` (POOL's layout,
  over the whole run);
- once per window: `WinStart` at the window's start `w`, given by the previous window's `WinEnd` (at the first site,
  by POOL's setup);
- once per site: its row of code `SiteRow` (`SiteRow.Ok`, one `decide`), its dispatch theorem in the site form
  (`PoolAtOpen → SiteAtOpen → DispatchAt`), its `SiteAtOpen` at its sequential opening, its claims (`SiteClaims`);
- the arrival at the opening (`Arrive`): `between_jobs` and `IdleView` (`repl_next_opening_or`'s premise), or a stop.

Its conclusion `WinEnd`: from thread 0's arrival at the opening `s₀` up to its first arrival at `out`, each step is
atomic and off the library (`AtomicAt`, `LibOffAt`: `Atomic`'s and `LibOff`'s clauses at one move); at that arrival,
unless a thread stood at a stop, `DrainEnds`' end clause, the next window's start and `KeepMine` up to the next
opening. Thread 0's code between the sites (from `w` to `s₀`) is `between_jobs`', the other threads kept off its
bytes by the previous window's `KeepMine`; no atomicity is claimed there.

The counter's room (`site_feet`'s `hroom`) is no site premise: the proof takes it from `DispatchAt.room`
(`CounterRoom`), at most one fetch past the tasks per thread and at most `5 T + 1` drains in the window
(`drains_card`'s count).

- `openVisits`, `SiteRow`, `SiteRow.Ok`: a site's row, read from its code. The directives the opening's checker visits
  (`SiteRow.visits`, the checker's own ways, `Open.ok`) are the one output with two uses: each is near an instruction
  (the opening's states off the library, `SeqOffLib.Open` as a row) and the only lock on the generation among them is
  the tail's (`OpenOnceGen`). Also the opening's tail and the wait off the library;
- `PoolAtOpen`, `SiteAtOpen`: the two halves of a site's state at its opening, the pool's (the window gives it) and the
  function's (the site gives it);
- `repl_window`: `replicate`'s site (`SourceReplicate`, opening 95); `sums_window`: `step_sums::<1>` in `open`
  (`OpenOpen`, opening 601), a site inside a long function with its own frame and five dispatches.
-/

namespace ProverAsm.Threads.Pool

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64 ProverX64V3Clmul.Pool
open ProverAsm.Threads.Site ProverAsm.Threads.DrainWalk ProverAsm.Threads.Start
open ProverAsm.Threads.Lift (IS)

/-! ## A site's row of code -/

/-- A locked instruction on `(%pR)`, the pool's base with no displacement: the generation (`lockGen` at `pR`). -/
def lockGenR (pR : Reg64) : Directive → Bool
  | .instr (.regular _ _ (.lock _ a)) => decide (a = { base := some (.reg pR), idx := none, disp := .int64 0 })
  | _ => false

/-- **The directives the opening's checker visits** from `(i, s)` within `n` steps: `Open.ok`'s ways, each directive
on them (with repeats), up to `drain`'s call or the loop's cut. -/
def openVisits (C : Open.Cert) (fin : Open.Vals) (f : List Directive) (h : Open.St) :
    Nat → Nat × Open.St → List Nat
  | 0, _ => []
  | n + 1, (i, s) =>
    if i = C.head ∧ s.ph ≠ .loop then [i]
    else i :: match Open.step C fin f i s with
      | .next l => l.flatMap (openVisits C fin f h n)
      | _ => []

/-- **A dispatch site's row**, read from its code: the function's code, the store of `0` to the entry word (`o`,
`QuietOpen`'s opening; the opening's tail starts at `o - 2`), the pool's register, the directive after `drain`'s call
(`ret`), the wait's length (`n`), the site's slots and the registers of known value at the wait (as SiteEnds'
`waitChecks`), the opening checker's certificate `C`, the slots holding the pool (`ps`) and its bound `M` (as the
site's `open_check`). -/
structure SiteRow where
  code : List Directive
  o : Nat
  pR : Reg64
  ret : Nat
  n : Nat
  offs : List Nat
  kn : List (Reg64 × Nat)
  C : Open.Cert
  ps : List Nat
  M : Nat

/-- The opening checker's state at the opening. -/
def SiteRow.start (P : SiteRow) : Open.St := Open.openSt P.pR P.ps P.C

/-- The checker's state at the wake loop's cut. -/
def SiteRow.head (P : SiteRow) : Open.St := Open.cutOf P.C P.code P.M P.o P.start

/-- The callee-saved registers at `drain`'s call. -/
def SiteRow.fin (P : SiteRow) : Open.Vals := Open.finalsOf P.C P.code P.M [] P.head

/-- **The directives the opening's checker visits**: the opening, the ways from it and from the loop's cut. -/
def SiteRow.visits (P : SiteRow) : List Nat :=
  P.o :: ((match Open.opening P.code P.o P.start with
    | some s₁ => openVisits P.C P.fin P.code P.head P.M (P.o + 1, s₁)
    | none => []) ++ openVisits P.C P.fin P.code P.head P.M (P.C.head, P.head))

/-- The directive past the wait. -/
def SiteRow.out (P : SiteRow) : Nat := P.ret + P.n

/-- The checker's states of the wait. -/
def SiteRow.table (P : SiteRow) : List (Nat × Quiet.AS) :=
  Quiet.table P.pR P.offs ((P.code.drop P.ret).take (P.n + 1)) P.n (Quiet.start P.kn)

/-- **A site's row checks**, one `decide` per site: the opening's tail at `o - 2` (`OpeningShape`); each directive the
opening's checker visits within two directives of an instruction (`SeqOffLib.Open`'s row), and no locked instruction
on the generation among them but the tail's at `o + 1` (`OpenOnceGen`'s row, `repl_lockGen` at any site); each state
of the wait within two directives of an instruction (`site0_q`'s `hIl`, `repl_wait_notLib` at any site). -/
def SiteRow.Ok (P : SiteRow) : Bool :=
  decide (OpeningShape P.code (P.o - 2) P.pR) &&
    P.visits.all (fun i ↦ instrNear P.code i &&
      (!lockGenR P.pR (P.code[i]?.getD (.label "")) || i == P.o + 1)) &&
    P.table.all fun x ↦ instrNear P.code (P.ret + x.1)

/-! ## The site's state at its opening, in two halves -/

/-- **The job's bytes apart from the dispatch's**: off `drain`'s stack, the numbers, the barred bytes and the runtime,
and the bytes its claims write (`Z`) none that the pool fixes (`SiteBytes` at any job). -/
structure JobBytes [Kraken.Labels] (J Z : BitVec 64 → Prop) (D : Disp) : Prop where
  off : ∀ q, J q → ¬ scratch D.m (D.S + drainFrame) q ∧ ¬ D.Id q ∧ ¬ D.Barred q ∧ OffRt D.σ D.T D.tbs D.off D.lines q
  fixed : ∀ q, Z q → ¬ D.Fixed q

/-- **The pool's half of a site's state at its opening** `o`, with `m` the sequential view of `drain`'s call: the
pool's and the runtime's state, which the window theorem gives (from `WinStart`, `WinSetup` and the `Late` change to
the real opening), not the site: the entry word closed and `exited` `0` at `o`, the runtime and the pool's blocks
there, the array's words, the pool not wrapping, the dispatcher's cell and the cells' GOT, and at `m` the runtime, the
scratches, `drain`'s stack off the runtime, `PoolThere`, `BarFix` and the job's bytes apart (`JobBytes`). These are
the 14 fields of the landed kits' `AtOpen` that are not the function's. -/
structure PoolAtOpen [Host] (rt : Runtime) (S T : Nat) (tbs : Nat → BitVec 64) (off : Nat) (cell : BitVec 64)
    (σ : RtState) (lines : Nat → BitVec 64 × Nat) (p wp : BitVec 64) (job : Job) (J Z : BitVec 64 → Prop)
    (o : MachineState) (m : MachineData) : Prop where
  shut : ∃ v, entryClosed ≤ v ∧ WordAt o.data.dmem (p + BitVec.ofNat 64 poolEntry) 8 v
  exited : WordAt o.data.dmem (p + BitVec.ofNat 64 poolExited) 8 0
  rtO : RtAt rt σ o.data.dmem
  live : PoolLive σ p wp T o.data.dmem
  array : WordAt o.data.dmem (p + BitVec.ofNat 64 poolWorkers) 8 wp.toNat ∧
    WordAt o.data.dmem (p + BitVec.ofNat 64 poolWorkersLen) 8 T
  poolN : NoWrap p poolBytes ∧ NoWrap wp (workerBytes * T) ∧ Apart p poolBytes wp (workerBytes * T)
  cellEq : cell = tbs 0 + addrOf workerIdDtpoffLabel
  cells : CellsGot T tbs off
  rtAt : RtAt rt σ m.dmem
  tls : TlsScratch σ T tbs off lines m.dmem
  loc : ∀ q, scratchRet m (S + drainFrame) q → OffRt σ T tbs off lines q ∧ GotApart q 1
  there : PoolThere S T tbs off cell σ lines job wp m
  bar : ∀ slot, (∀ q, ¬ slot q) → ∀ stk mem,
    BarFix (dispOf rt S T tbs off job cell σ lines 0 m slot (fun _ ↦ False) AtStop stk mem)
  bytes : ∀ slot, (∀ q, ¬ slot q) → ∀ stk mem,
    JobBytes J Z (dispOf rt S T tbs off job cell σ lines 0 m slot (fun _ ↦ False) AtStop stk mem)

/-- **The function's half of a site's state at its opening** `o` (the row's `o`), with `m` the sequential view of
`drain`'s call: what the site's sequential proof up to its opening gives. Its place, its frame `F` in RSP and room
below it, the pool `p` in the row's register, DF clear, the runtime's budget within the claims' stack, room on the
counter (`CounterRoom`), `drain`'s precondition at `m`, its stack and frame mapped, and the job's memory at `m`
(`JobAt`). These are the 12 fields of the landed kits' `AtOpen` that are the function's. -/
structure SiteAtOpen [Host] (P : SiteRow) (k : Nat) (rt : Runtime) (S T : Nat) (cell p F : BitVec 64) (job : Job)
    (JobAt : DataMem → Prop) (o : MachineState) (m : MachineData) : Prop where
  pc : o.pc = Host.addrOf (k + P.o)
  rsp : reg o.data .rsp = F
  pool : reg o.data P.pR = p
  df : o.data.df = false
  room : S + drainFrame + 8 ≤ F.toNat
  budget : rt.budget ≤ S + drainFrame
  tasks : CounterRoom T job.tasks 0
  pre : DrainPre S T job cell 0 0 m
  stk : ∀ q, InRange (F - 8#64 - BitVec.ofNat 64 (S + drainFrame)) (S + drainFrame + 8) q → (o.data.dmem.get? q).isSome
  top : ∀ q, InRange F 8 q → (o.data.dmem.get? q).isSome
  jobAt : JobAt m.dmem

/-! ## The premises -/

section
variable [Host] (lib : Int64 → Prop) {G : Type} (Call : LibCalls G)
  (Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop)

/-- **The code's premises, once**: the workers' loop and `drain` placed, the library off the program. -/
structure WinCode (k kD : Nat) : Prop where
  hp : Placed Closure0Closure1Closure12.code k
  hpD : Placed ParallelDrain.code kD
  hlibP : LibOffProg lib
  hl201 : ¬ lib (Host.addrOf (k + 201))
  hl205 : ¬ lib (Host.addrOf (k + 205))
  hst0 : LabelsAlone ProverX64V3Clmul.DispKit.stopLabels

/-- **The library's premises, once** (LibModel2's bundle): `syscall` and a spawn at the library's places, the memory
calls' contracts, `LibApart`, the library owning no live block, no byte of the image and none of the threads' own. -/
structure WinLib (rt : Runtime) (Bl : G → BitVec 64 → Nat → Prop) (Img Th : BitVec 64 → Prop) : Prop where
  hsys : lib (Kraken.label! "syscall")
  hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc
  hC0 : MemCalls rt.loose Call
  hLA : LibApart
  hlibM : ∀ pc, MemPc pc → lib pc
  hspM : ∀ tb g st g' st' o, Spawn tb g st g' st' o → ¬ MemPc st.pc
  hAC : ∀ g, Call.ok g → (∀ p n, Bl g p n → ∀ i < n, ¬ Call.own g (p + BitVec.ofNat 64 i)) ∧
    ∀ q, Img q → ¬ Call.own g q
  hTh : OwnApart Call Th

/-- **POOL's layout, once, over the whole run** (`site_feet`'s setup premises that name no site): the topology and
the pool not wrapping, the thread count, the threads beyond it absent, the words mapped, the workers' frames mapped,
each worker's refused key and parking at its layout, its `Bo` off the generation, the layout apart (`PoolApart`), the
pool a live block. -/
structure WinSetup (r : Run (arch lib Call Spawn)) (L : PoolLayout) (rt : Runtime) (k : Nat) (sp0 : Nat → BitVec 64)
    (num : Nat → Nat) (Bo K : Nat → BitVec 64 → Prop) (Kb : Nat → Nat → BitVec 64 → Prop) (box : Nat → BitVec 64)
    (Bl : G → BitVec 64 → Nat → Prop) (Img Th : BitVec 64 → Prop) : Prop where
  htn : NoWrap (addrOf topologyLabel) topoBytes
  hnw : NoWrap L.p poolBytes
  hT0 : 0 < L.T
  hT4 : 4 * L.T < 2 ^ 64
  hT32 : L.T < 2 ^ 32
  hnone : ∀ j m, L.T ≤ j → ¬ IS r j m ∧ (r.s m).buf j = []
  hT : ∀ m, Step (arch lib Call Spawn) (r.who m) (r.s m) (r.s (m + 1)) → r.who m < L.T
  hok : ∀ m, Call.ok (r.s m).lib
  hmapG : ∀ j m, 1 ≤ j → j < L.T → Mapped (Vw r j m) (L.p + BitVec.ofNat 64 0) 8
  hmapE : ∀ j m, 1 ≤ j → j < L.T → Mapped (Vw r j m) (L.p + BitVec.ofNat 64 256) 8
  hmapEm : ∀ m, Mapped (r.s m).mem (entryAt L.p) 8
  hmapXm : ∀ m, Mapped (r.s m).mem (exitedAt L.p) 8
  hmX : ∀ j m, 1 ≤ j → j < L.T → Mapped (Vw r j m) (exitedAt L.p) 8
  mapF : ∀ j m, 1 ≤ j → j < L.T → Mapped (Vw r j m) (wframe (sp0 j - 376#64)) 80
  refused : ∀ j, 1 ≤ j → j < L.T → RefusedOff k r j (OffFs L.p (sp0 j - 376#64) (Bo j))
  hpk : ∀ j, 1 ≤ j → j < L.T → ∀ n₀ t₀, (r.s n₀).thr j = some t₀ →
    ParkAt k (sp0 j - 376#64) L.p (Start.blockOf (L.tls j).1 (addrOf currentDtpoffLabel))
      (BitVec.ofNat 64 (3 * num j)) t₀.st (Vw r j n₀) →
    t₀.mode = .run ∧ t₀.tb = (L.tls j).1
  hBo : ∀ j, 1 ≤ j → j < L.T → ∀ q, ParkWr ⟨sp0 j - 376#64, L.p,
    Start.blockOf (L.tls j).1 (addrOf currentDtpoffLabel), BitVec.ofNat 64 (3 * num j), 0#64⟩ rt (L.record j) L.wp
    (L.tls j).1 L.errnoOff q → Bo j q
  xF : ∀ j, 1 ≤ j → j < L.T →
    ∀ q, XB (Start.blockOf (L.tls j).1 (addrOf currentDtpoffLabel)) (L.record j + 16#64) q →
      ¬ InRange (wframe (sp0 j - 376#64)) 80 q ∧ ¬ WordByte L.p q
  bog : ∀ j q, 1 ≤ j → j < L.T → Bo j q → ¬ GenByte L.p q
  hPA : PoolApart L L.p (fun j ↦ sp0 j - 376#64) Bo K (fun j ↦ L.record j) box
  hKb : ∀ i m q, Kb i m q → InRange (box i) 24 q
  poolLive : ∀ m q, InRange L.p poolBytes q → (∃ a n, Bl (r.s m).lib a n ∧ InRange a n q) ∨ Img q ∨ Th q

/-- **A window's start at the moment `w`** (`site_feet`'s window-start premises, none naming a site), stated on the
run re-based at `w`: buffers well formed, the entry word closed (`gs`, `CW`), the pool's invariant, each worker's
buffer naming only its frame and `Bo`, each worker's parking premises at horizon `0` (where no footprint is asked:
`ParkFeet.up`), each worker at a walked place, on the parking path, or starting (`St`), with its words. Given by the
previous window's `WinEnd`, and at the first site by POOL's setup. -/
structure WinStart (r : Run (arch lib Call Spawn)) (L : PoolLayout) (rt : Runtime) (k : Nat) (sp0 : Nat → BitVec 64)
    (num : Nat → Nat) (Bo K : Nat → BitVec 64 → Prop) (Kb : Nat → Nat → BitVec 64 → Prop) (St : Nat → Prop)
    (w : Nat) : Prop where
  h0 : BufsOk ((r.after w).s 0)
  gs : ¬ Closed (wordsAt ((r.after w).s 0).mem L.p).entry → (wordsAt ((r.after w).s 0).mem L.p).entry = 0
  P0 : PoolAt (r.after w) L.p L.T 0
  cw : CW (r.after w) L.p L.T 0
  hb0e : ∀ j, 1 ≤ j → j < L.T → BufIn (r.after w) j 0 fun q ↦ ¬ OffFs L.p (sp0 j - 376#64) (Bo j) q
  hPF0 : ∀ j, 1 ≤ j → j < L.T → ∀ Wf, ParkFeet Call k (r.after w) L rt j (num j) 0 (sp0 j) Wf
  hPS0 : ∀ j, 1 ≤ j → j < L.T → ¬ St j →
    ¬ Walked0 k (r.after w) L.p (sp0 j - 376#64) (Start.blockOf (L.tls j).1 (addrOf currentDtpoffLabel))
      (BitVec.ofNat 64 (3 * num j)) j → ParkStart0 k (r.after w) L rt j (num j) (sp0 j)
  x0w : ∀ j, 1 ≤ j → j < L.T →
    Walked0 k (r.after w) L.p (sp0 j - 376#64) (Start.blockOf (L.tls j).1 (addrOf currentDtpoffLabel))
      (BitVec.ofNat 64 (3 * num j)) j → XAtL (r.after w) L j 0
  hSt : ∀ j, St j → 1 ≤ j ∧ j < L.T
  hthr : ∀ j, St j → (((r.after w).s 0).thr j).isSome
  hS : ∀ j, St j → StartIn k (r.after w) L.p (sp0 j - 376#64) (Start.blockOf (L.tls j).1 (addrOf currentDtpoffLabel))
    (BitVec.ofNat 64 (3 * num j)) (L.record j) j (OffFs L.p (sp0 j - 376#64) (Bo j))
    fun m ↦ StartRl (K j) (L.record j) (Kb j m)
  hfK : ∀ j, St j → ∀ q, InRange (wframe (sp0 j - 376#64)) 80 q → K j q
  hlib : ∀ i m, St i → ∀ q, (StartK (K i) (L.record i) q ∨ Kb i m q) ∨ DtorsB q →
    ¬ Call.own ((r.after w).s (m + 1)).lib q
  hD : ∀ i m, St i → DtorsOnce (r.after w) i m
  hmap : ∀ i m, St i → DtorsMapped (r.after w) i m

/-- **A site's claims** (by the jobs' checks): the job's invariant from the site's memory at the call (`JobAt`), and
at each `WORKER_ID` cell off the job's bytes, the job's `Shape` and its claims' confined run (`SeqOffLib.Claims`). -/
structure SiteClaims (rt : Runtime) (S T : Nat) (job : Job) (JobAt Inv : DataMem → Prop) (J R : BitVec 64 → Prop)
    (eff : Claim → DataMem → DataMem) (W : Claim → BitVec 64 → Prop) (stop : MachineState → Prop) : Prop where
  inv : ∀ d, JobAt d → Inv d
  run : ∀ cell, (∀ q, InRange cell 8 q → ¬ J q ∧ ¬ R q) →
    Shape T job Inv J R eff W ∧ SeqOffLib.Claims lib rt S T job cell Inv J eff W (fun _ ↦ R) stop

/-- **Thread 0 at the site's opening at `s₀`**, or a thread at a stop since `w`: `between_jobs`' end (thread 0 where
the sequential opening `o` stands, its real view agreeing with `o`'s memory on its bytes `Mine L H`) and `IdleView`
of that view (`repl_next_opening_or`'s premise). -/
def Arrive (r : Run (arch lib Call Spawn)) (L : PoolLayout) (H : List (BitVec 64 × Nat)) (w s₀ : Nat) (rt : Runtime)
    (S : Nat) (tbs : Nat → BitVec 64) (slot priv : BitVec 64 → Prop) (σ σ' : RtState) (o : MachineState)
    (m : MachineData) : Prop :=
  StopBefore r w s₀ ∨ ∃ t, (r.s s₀).thr 0 = some t ∧ t.mode = .run ∧
    view t.st ((r.s s₀).view (arch lib Call Spawn) 0) = view o ((r.s s₀).view (arch lib Call Spawn) 0) ∧
    (∀ q, X64.Mine L H q → ((r.s s₀).view (arch lib Call Spawn) 0).get? q = o.data.dmem.get? q) ∧
    IdleView rt S L.T L.wp tbs slot priv L H σ σ' o m ((r.s s₀).view (arch lib Call Spawn) 0)

/-! ## The conclusion -/

/-- **`Atomic`'s clause at the move `k` of thread `i`** (`atomic_of`: all of them are `Atomic`). -/
def AtomicAt (r : Run (arch lib Call Spawn)) (i k : Nat) : Prop :=
  ∀ t, r.who k = i → Step (arch lib Call Spawn) i (r.s k) (r.s (k + 1)) → (r.s k).thr i = some t →
    ¬ OnePiece lib t.st ((r.s k).view (arch lib Call Spawn) i) →
    ∀ j ≤ k, (∀ j', j ≤ j' → j' < k → ¬ (r.who j' = i ∧ Step (arch lib Call Spawn) i (r.s j') (r.s (j' + 1)))) →
      (∀ q, Reads lib Call t.tb (r.s k).lib t.st ((r.s k).view (arch lib Call Spawn) i) q →
        ((r.s j).view (arch lib Call Spawn) i).get? q = ((r.s k).view (arch lib Call Spawn) i).get? q) ∧
      (lib t.st.pc → ∀ q, Call.wr t.tb (r.s k).lib (view t.st ((r.s k).view (arch lib Call Spawn) i)) q →
        ∀ j', j ≤ j' → j' < k → ∀ t', (r.s j').thr (r.who j') = some t' →
          Step (arch lib Call Spawn) (r.who j') (r.s j') (r.s (j' + 1)) →
          ¬ Reads lib Call t'.tb (r.s j').lib t'.st ((r.s j').view (arch lib Call Spawn) (r.who j')) q)

/-- **`LibOff`'s clause at the move `k` of thread `i`** (`libOff_of`: all of them are `LibOff`). -/
def LibOffAt (r : Run (arch lib Call Spawn)) (i k : Nat) : Prop :=
  ∀ t, r.who k = i → Step (arch lib Call Spawn) i (r.s k) (r.s (k + 1)) → (r.s k).thr i = some t →
    ¬ lib t.st.pc → stepS Host.exe (view t.st ((r.s k).view (arch lib Call Spawn) i)) fun _ rs ws ↦
      ∀ sp ∈ rs ++ ws, ∀ a ∈ addrs sp, ¬ Call.own (r.s k).lib a

theorem atomic_of {r : Run (arch lib Call Spawn)} (h : ∀ i k, AtomicAt lib Call Spawn r i k) :
    Atomic lib Call Spawn r :=
  fun i k t h1 ↦ h i k t h1

theorem libOff_of {r : Run (arch lib Call Spawn)} (h : ∀ i k, LibOffAt lib Call Spawn r i k) :
    LibOff lib Call Spawn r :=
  fun i k t h1 ↦ h i k t h1

/-- Thread 0 is not at `out` from `s₀` before `b`. -/
def NotOut (r : Run (arch lib Call Spawn)) (out : Int64) (s₀ b : Nat) : Prop :=
  ∀ m, s₀ ≤ m → m < b → ∀ t, (r.s m).thr 0 = some t → t.st.pc ≠ out

/-- **What the claims leave**: the job's bytes hold the claims' effects on the call's view, for some tiling of the
tasks. -/
def ClaimsPost (T : Nat) (job : Job) (J : BitVec 64 → Prop) (eff : Claim → DataMem → DataMem) (m : MachineData)
    (d : DataMem) : Prop :=
  ∃ cs, Tiles T 0 job.tasks cs ∧ ∀ q, J q → d.get? q = (runClaims eff cs m.dmem).get? q

/-- **What a window gives**, from its start `w` and thread 0's arrival at the opening at `s₀`: each move from `s₀` up
to thread 0's first arrival at `out` and before any stop is atomic and off the library; at that arrival `b`, unless a
thread stood at a stop since `w`, thread 0 is in `I` with the wait over and `Post` of its view (`DrainEnds`' end
clause), the next window starts at `b` (`WinStart`), and the other threads keep off thread 0's bytes up to the next
opening (`KeepMine`). From `w` to `s₀` thread 0 runs its code between the sites (`between_jobs`', the others kept off
its bytes by the previous window's `KeepMine`): no atomicity is claimed there. -/
def WinEnd (r : Run (arch lib Call Spawn)) (L : PoolLayout) (rt : Runtime) (k : Nat) (sp0 : Nat → BitVec 64)
    (num : Nat → Nat) (Bo K : Nat → BitVec 64 → Prop) (Kb : Nat → Nat → BitVec 64 → Prop)
    (H : List (BitVec 64 × Nat)) (w s₀ : Nat) (out : Int64) (I : MachineState → Prop) (Post : DataMem → Prop) :
    Prop :=
  (∀ i j, s₀ ≤ j → NotOut lib Call Spawn r out s₀ (j + 1) → ¬ StopBefore r s₀ (j + 1) →
      AtomicAt lib Call Spawn r i j ∧ LibOffAt lib Call Spawn r i j) ∧
    ∀ b, s₀ ≤ b → NotOut lib Call Spawn r out s₀ b → (∃ t, (r.s b).thr 0 = some t ∧ t.st.pc = out) →
      StopBefore r w b ∨
        ((∃ t, (r.s b).thr 0 = some t ∧ I (view t.st ((r.s b).view (arch lib Call Spawn) 0)) ∧
            (∃ j < entryClosed, Waited L.p j ((r.s b).view (arch lib Call Spawn) 0)) ∧
            Post ((r.s b).view (arch lib Call Spawn) 0)) ∧
          (∃ St', WinStart lib Call Spawn r L rt k sp0 num Bo K Kb St' b) ∧
          ∀ k', b ≤ k' → (∀ j, b ≤ j → j ≤ k' → ¬ Opens L (r.s j)) → ¬ StopBefore r b (k' + 1) →
            KeepMine lib Call Spawn L H r b k')

/-! ## The statement -/

/-- **The window theorem** (stated, not proved; internal to the pool line). For any site whose row checks
(`SiteRow.Ok`), placed at `kS`, with its dispatch theorem in the site form (`hsite`: for any runtime state, scratch
lines and opening `o`, the pool's half `PoolAtOpen` and the function's half `SiteAtOpen` at `o` and its view `vw σ o`
give `DispatchAt`, its wait the row's, to the row's `out`), its claims (`SiteClaims`) and the function's half at its
sequential opening `o`: from a window's start `w` (`WinStart`) and thread 0's arrival at the opening at `s₀`
(`Arrive`), the window ends as `WinEnd` says, with `Post` the claims' (`ClaimsPost`). The code, the library, POOL's
layout and the workers' `WORKER_ID` cells (`tbs`, `off`, `cell`) are the program's (`WinCode`, `WinLib`,
`WinSetup`). The proof gives `hsite` the pool's half at the real opening. -/
def WindowThm : Prop :=
  ∀ (r : Run (arch lib Call Spawn)) (L : PoolLayout) (rt : Runtime) (k kD : Nat) (sp0 : Nat → BitVec 64)
    (num : Nat → Nat) (Bo K : Nat → BitVec 64 → Prop) (Kb : Nat → Nat → BitVec 64 → Prop) (box : Nat → BitVec 64)
    (Bl : G → BitVec 64 → Nat → Prop) (Img Th : BitVec 64 → Prop) (tbs : Nat → BitVec 64) (off : Nat)
    (cell : BitVec 64),
    WinCode lib k kD → WinLib lib Call Spawn rt Bl Img Th →
    WinSetup lib Call Spawn r L rt k sp0 num Bo K Kb box Bl Img Th →
  ∀ (w : Nat) (St : Nat → Prop), WinStart lib Call Spawn r L rt k sp0 num Bo K Kb St w →
  ∀ (P : SiteRow) (kS : Nat), Placed P.code kS → P.Ok = true →
  ∀ (S : Nat) (F : BitVec 64) (job : Job) (J R Z : BitVec 64 → Prop) (JobAt Inv : DataMem → Prop)
    (eff : Claim → DataMem → DataMem) (W : Claim → BitVec 64 → Prop) (vw : RtState → MachineState → MachineData)
    (slot : MachineData → BitVec 64 → Prop) (priv : BitVec 64 → Prop)
    (J₀ : RtState → MachineState → MachineState → Prop) (stop : MachineState → Prop),
    (∀ σ lines o, PoolAtOpen rt S L.T tbs off cell σ lines L.p L.wp job J Z o (vw σ o) →
      SiteAtOpen P kS rt S L.T cell L.p F job JobAt o (vw σ o) →
      DispatchAt rt S L.T tbs off job cell σ lines L.wp o (vw σ o) (slot (vw σ o)) priv (Host.addrOf (kS + P.out))
        (J₀ σ o) (Quiet.Inv ⟨L.p, vw σ o, P.pR, P.offs⟩ (kS + P.ret) P.table) stop) →
    SiteClaims lib rt S L.T job JobAt Inv J R eff W stop →
  ∀ (σ : RtState) (o : MachineState), SiteAtOpen P kS rt S L.T cell L.p F job JobAt o (vw σ o) →
  ∀ (H : List (BitVec 64 × Nat)) (s₀ : Nat) (σ' : RtState), w ≤ s₀ →
    Arrive lib Call Spawn r L H w s₀ rt S tbs (slot (vw σ o)) priv σ σ' o (vw σ o) →
    WinEnd lib Call Spawn r L rt k sp0 num Bo K Kb H w s₀ (Host.addrOf (kS + P.out))
      (Quiet.Inv ⟨L.p, vw σ o, P.pR, P.offs⟩ (kS + P.ret) P.table) (ClaimsPost L.T job J eff (vw σ o))

end

/-! ## Two instances -/

/-- `replicate`'s row: opening 95 (`r14`), wait 109 to 127, its opening's certificate. -/
def replRow : SiteRow :=
  ⟨ProverX64V3Clmul.Ntt.SourceReplicate.code, 95, .r14, 109, 18, [], [(.r12, 2 ^ 63)],
    ProverX64V3Clmul.Ntt.ReplicateFn.openCert, [], 60⟩

theorem replRow_ok : replRow.Ok = true := by decide +kernel

/-- `step_sums::<1>`'s row in `open`: opening 601 (`r12`), wait 614 to 631, its opening's certificate. -/
def sumsRow : SiteRow :=
  ⟨ProverX64V3Clmul.KeccakGkr.OpenOpen.code, 601, .r12, 614, 17, [], [(.r15, 2 ^ 63)],
    ProverX64V3Clmul.KeccakGkr.StepSums.SiteOpen.openCert, [], 60⟩

theorem sumsRow_ok : sumsRow.Ok = true := by decide +kernel

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}
  {r : Run (arch lib Call Spawn)} {L : PoolLayout} {rt : Runtime} {k kD : Nat} {sp0 : Nat → BitVec 64}
  {num : Nat → Nat} {Bo K : Nat → BitVec 64 → Prop} {Kb : Nat → Nat → BitVec 64 → Prop} {box : Nat → BitVec 64}
  {Bl : G → BitVec 64 → Nat → Prop} {Img Th : BitVec 64 → Prop} {w : Nat} {St : Nat → Prop}
  {H : List (BitVec 64 × Nat)} {s₀ : Nat} {tbs : Nat → BitVec 64} {off : Nat} {cell : BitVec 64}

open ProverX64V3Clmul.Ntt.ReplicateFn in
open ProverX64V3Clmul.Ntt.Replicate (Capture replStack) in
/-- **The window theorem at `replicate`'s site.** What the site's landed theorems give: the row (`replRow_ok`), the
job's `Shape` at each cell (`repl_shape`). What they do not give, each a premise here:
- `hsite`: the site's dispatch theorem in the site form. `replicate`'s kit (`ReplicateFn.AtOpen`, `RX.Pre`) builds
  `DispatchAt` inside `pool_dispatch` (`Ntt/Replicate/FnDispatch.lean`, `hDA`) through the opening checker
  (`Open.quietOpen_view`), so the one adapter `Open.dispatchAt_of` gives it, from the same landed checks;
- `hS0`: the function's half at the sequential opening (its proof up to 95: `RX.Pre`, `ReplicateFn.AtOpen`, with
  `Pub.replInv` for the job's invariant);
- `hoff`: the claims' confined run, by the job's checks (`repl_site_feet`'s `hoff`);
- `A`: thread 0's arrival (`between_jobs`, `IdleView`). -/
theorem repl_window (hW : WindowThm lib Call Spawn) (C : WinCode lib k kD) (Lb : WinLib lib Call Spawn rt Bl Img Th)
    (U : WinSetup lib Call Spawn r L rt k sp0 num Bo K Kb box Bl Img Th)
    (V : WinStart lib Call Spawn r L rt k sp0 num Bo K Kb St w)
    {kS : Nat} (hp : Placed ProverX64V3Clmul.Ntt.SourceReplicate.code kS)
    {Smc : Nat} {env : BitVec 64} {cp : Capture} {Bv : Nat → UInt8} {F : BitVec 64} {Z : BitVec 64 → Prop}
    {vw : RtState → MachineState → MachineData} {J₀ : RtState → MachineState → MachineState → Prop}
    {stop : MachineState → Prop}
    (hsite : ∀ σ lines o,
      PoolAtOpen rt (replStack Smc) L.T tbs off cell σ lines L.p L.wp (replJob env cp) (replJ env cp) Z o (vw σ o) →
      SiteAtOpen replRow kS rt (replStack Smc) L.T cell L.p F (replJob env cp) (ReplInv env cp Bv) o (vw σ o) →
      DispatchAt rt (replStack Smc) L.T tbs off (replJob env cp) cell σ lines L.wp o (vw σ o)
        (waitCtx L.p (vw σ o)).Slot (fun _ ↦ False) (Host.addrOf (kS + replRow.out)) (J₀ σ o)
        (Quiet.Inv ⟨L.p, vw σ o, replRow.pR, replRow.offs⟩ (kS + replRow.ret) replRow.table) stop)
    (hoff : ∀ cl, (∀ i < 8, ¬ InRange cp.dst cp.winBytes (cl + BitVec.ofNat 64 i)) →
      SeqOffLib.Claims lib rt (replStack Smc) L.T (replJob env cp) cl (ReplInv env cp Bv) (replJ env cp)
        (regionsEff (task cp Bv) (ntask cp)) (regionsW (taskReg cp) (ntask cp)) (fun _ ↦ replR env cp) stop)
    {σ σ' : RtState} {o : MachineState}
    (hS0 : SiteAtOpen replRow kS rt (replStack Smc) L.T cell L.p F (replJob env cp) (ReplInv env cp Bv) o (vw σ o))
    (hws : w ≤ s₀)
    (A : Arrive lib Call Spawn r L H w s₀ rt (replStack Smc) tbs (waitCtx L.p (vw σ o)).Slot (fun _ ↦ False) σ σ' o
      (vw σ o)) :
    WinEnd lib Call Spawn r L rt k sp0 num Bo K Kb H w s₀ (Host.addrOf (kS + replRow.out))
      (Quiet.Inv ⟨L.p, vw σ o, replRow.pR, replRow.offs⟩ (kS + replRow.ret) replRow.table)
      (ClaimsPost L.T (replJob env cp) (replJ env cp) (regionsEff (task cp Bv) (ntask cp)) (vw σ o)) := by
  have hcell : ∀ cl, (∀ q, InRange cl 8 q → ¬ replJ env cp q ∧ ¬ replR env cp q) →
      ∀ i < 8, ¬ InRange cp.dst cp.winBytes (cl + BitVec.ofNat 64 i) :=
    fun cl hcl i hi h ↦ (hcl _ (in_add hi (by decide))).1 (win_J h)
  exact hW r L rt k kD sp0 num Bo K Kb box Bl Img Th tbs off cell C Lb U w St V replRow kS hp replRow_ok
    (replStack Smc) F (replJob env cp) (replJ env cp) (replR env cp) Z (ReplInv env cp Bv) (ReplInv env cp Bv)
    (regionsEff (task cp Bv) (ntask cp)) (regionsW (taskReg cp) (ntask cp)) vw (fun m ↦ (waitCtx L.p m).Slot)
    (fun _ ↦ False) J₀ stop hsite
    ⟨fun _ h ↦ h, fun cl hcl ↦ ⟨repl_shape (hcell cl hcl), hoff cl (hcell cl hcl)⟩⟩ σ o hS0 H s₀ σ' hws A

open ProverX64V3Clmul.KeccakGkr.StepSums (Layout Bytes RdG) in
/-- **The window theorem at `step_sums::<1>`'s site in `open`** (opening 601): a site inside a long function with its
own frame `F` and five dispatches. The site's dispatch theorem in the site form is its landed
`SiteOpen.AtOpen.dispatchAt`, its `AtOpen` put together from the two halves field by field (the adapter at one
kit). What the site's landed theorems give: that, the row (`sumsRow_ok`), the job's `Shape` at each cell
(`sums_shape`). What they do not give, each a premise here and nothing else:
- `hS0`: the function's half at the sequential opening (its proof up to 601 in `open`; the job's memory at the call,
  `Inv` and the buffer zero);
- `hoff`: the claims' confined run, by the job's checks (`sums_hyp1`'s `hoff`);
- `A`: thread 0's arrival (`between_jobs`, `IdleView`). -/
theorem sums_window (hW : WindowThm lib Call Spawn) (C : WinCode lib k kD) (Lb : WinLib lib Call Spawn rt Bl Img Th)
    (U : WinSetup lib Call Spawn r L rt k sp0 num Bo K Kb box Bl Img Th)
    (V : WinStart lib Call Spawn r L rt k sp0 num Bo K Kb St w)
    {kS : Nat} (hp : Placed ProverX64V3Clmul.KeccakGkr.OpenOpen.code kS) (off : Nat)
    {S : Nat} {F : BitVec 64} {y : Layout}
    (hoff : ∀ cl, (∀ i < 8, ¬ InRange y.buf (24 * y.N) (cl + BitVec.ofNat 64 i)) →
      SeqOffLib.Claims lib rt S L.T (ProverX64V3Clmul.KeccakGkr.StepSums.job y) cl
        (ProverX64V3Clmul.KeccakGkr.StepSums.Inv y) (Bytes y) y.eff (regionsW y.reg y.tasks) (fun _ ↦ RdG y) AtStop)
    {σ σ' : RtState} {o : MachineState}
    (hS0 : SiteAtOpen sumsRow kS rt S L.T cell L.p F (ProverX64V3Clmul.KeccakGkr.StepSums.job y)
      (fun d ↦ ProverX64V3Clmul.KeccakGkr.StepSums.Inv y d ∧ ∀ q, InRange y.buf (24 * y.N) q → d.get? q = some 0) o
      (ProverX64V3Clmul.KeccakGkr.StepSums.SiteOpen.view kS S L.T L.p L.wp F σ.thr o.data))
    (hws : w ≤ s₀)
    (A : Arrive lib Call Spawn r L H w s₀ rt S tbs
      (ProverX64V3Clmul.KeccakGkr.StepSums.SiteOpen.waitCtx L.p
        (ProverX64V3Clmul.KeccakGkr.StepSums.SiteOpen.view kS S L.T L.p L.wp F σ.thr o.data)).Slot
      (fun _ ↦ False) σ σ' o (ProverX64V3Clmul.KeccakGkr.StepSums.SiteOpen.view kS S L.T L.p L.wp F σ.thr o.data)) :
    WinEnd lib Call Spawn r L rt k sp0 num Bo K Kb H w s₀ (Host.addrOf (kS + sumsRow.out))
      (Quiet.Inv ⟨L.p, ProverX64V3Clmul.KeccakGkr.StepSums.SiteOpen.view kS S L.T L.p L.wp F σ.thr o.data,
        sumsRow.pR, sumsRow.offs⟩ (kS + sumsRow.ret) sumsRow.table)
      (ClaimsPost L.T (ProverX64V3Clmul.KeccakGkr.StepSums.job y) (Bytes y) y.eff
        (ProverX64V3Clmul.KeccakGkr.StepSums.SiteOpen.view kS S L.T L.p L.wp F σ.thr o.data)) := by
  have hcell : ∀ cl, (∀ q, InRange cl 8 q → ¬ Bytes y q ∧ ¬ RdG y q) →
      ∀ i < 8, ¬ InRange y.buf (24 * y.N) (cl + BitVec.ofNat 64 i) :=
    fun cl hcl i hi hb ↦ (hcl _ (in_add hi (by decide))).1 (.inr hb)
  exact hW r L rt k kD sp0 num Bo K Kb box Bl Img Th tbs off cell C Lb U w St V sumsRow kS hp sumsRow_ok S F
    (ProverX64V3Clmul.KeccakGkr.StepSums.job y) (Bytes y) (RdG y) (fun q ↦ InRange y.buf (24 * y.N) q)
    (fun d ↦ ProverX64V3Clmul.KeccakGkr.StepSums.Inv y d ∧ ∀ q, InRange y.buf (24 * y.N) q → d.get? q = some 0)
    (ProverX64V3Clmul.KeccakGkr.StepSums.Inv y) y.eff (regionsW y.reg y.tasks)
    (fun σ o ↦ ProverX64V3Clmul.KeccakGkr.StepSums.SiteOpen.view kS S L.T L.p L.wp F σ.thr o.data)
    (fun m ↦ (ProverX64V3Clmul.KeccakGkr.StepSums.SiteOpen.waitCtx L.p m).Slot) (fun _ ↦ False)
    (fun σ o ↦ ProverX64V3Clmul.KeccakGkr.StepSums.SiteOpen.JO kS S L.T L.p L.wp F σ.thr o.data) AtStop
    (fun σ lines o hP hS ↦ ProverX64V3Clmul.KeccakGkr.StepSums.SiteOpen.AtOpen.dispatchAt
      { pc := hS.pc, rsp := hS.rsp, pool := hS.pool, df := hS.df, room := hS.room, budget := hS.budget,
        shut := hP.shut, rtO := hP.rtO, live := hP.live, array := hP.array, poolN := hP.poolN, exited := hP.exited,
        cellEq := hP.cellEq, cells := hP.cells, tasks := hS.tasks, pre := hS.pre, rtAt := hP.rtAt, tls := hP.tls,
        loc := hP.loc, there := hP.there, stk := hS.stk, top := hS.top, bar := hP.bar, inv := hS.jobAt.1,
        bytes := fun sl hsl stk mem ↦ ⟨(hP.bytes sl hsl stk mem).off, (hP.bytes sl hsl stk mem).fixed⟩,
        zero := hS.jobAt.2 } hp)
    ⟨fun _ h ↦ h.1, fun cl hcl ↦ ⟨sums_shape y (hcell cl hcl), hoff cl (hcell cl hcl)⟩⟩ σ o hS0 H s₀ σ' hws A

end

end ProverAsm.Threads.Pool

