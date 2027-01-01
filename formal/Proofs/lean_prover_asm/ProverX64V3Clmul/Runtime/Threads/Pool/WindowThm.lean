import ProverX64V3Clmul.Runtime.Threads.Pool.ReplFeet
import ProverX64V3Clmul.Runtime.Threads.Pool.ReplSite
import ProverX64V3Clmul.Runtime.Threads.Pool.NextOpen
import ProverX64V3Clmul.Runtime.Threads.Pool.Openings
import ProverX64V3Clmul.Runtime.Threads.Site.StepSums
import ProverX64V3Clmul.KeccakGkr.StepSums.SiteOpen

/-!
# One window theorem for every dispatch site: its statement, and two instances (threads, step 2)

The plan owner's cut: a site gives its `DispatchAt` and its claims, nothing else; one generic theorem derives
`site_feet`'s site-layout and phase premises (`hl`, `hctr`, `hz0`, `hwin`, `h0Q`, `hmem0`, `hW0g`, `hDP`, `hB0`, `hBc`,
`hFw` … `hWw`, `hrunK`, `hQ`, `h0o`, the window-start ones) from `DispatchAt.late`, `QuietOpen`/`QuietWait` and the
site's row of code. `WindowThm` is that theorem's statement, stated and not proved; `repl_window` and `sums_window`
instantiate it at two sites of different shape, with every premise that the site's landed theorems do not give named
as a premise of the instance.

Its premises, by giver:
- once for the program: `WinCode` (placed code), `WinLib` (the library, LibModel2's), `WinSetup` (POOL's layout,
  over the whole run);
- once per window: `WinStart` at the window's start `w`, given by the previous window's `WinEnd` (at the first site,
  by POOL's setup);
- once per site: its row of code `SiteRow` (`SiteRow.Ok`, one `decide`), its `DispatchAt` at the sequential opening,
  its claims (`SiteClaims`), and the internal premise `SeqOffLib.Open` on its opening's states (until the library's
  rebuild, LIB-STEP);
- the arrival at the opening (`Arrive`): `between_jobs` and `IdleView` (`repl_next_opening_or`'s premise), or a stop.

Its conclusion `WinEnd`: up to thread 0's first arrival at `out`, each step is atomic and off the library
(`AtomicAt`, `LibOffAt`: `Atomic`'s and `LibOff`'s clauses at one move); at that arrival, unless a thread stood at a
stop, `DrainEnds`' end clause, the next window's start and `KeepMine` up to the next opening.

- `SiteRow`, `SiteRow.Ok`: a site's row, read from its code (the opening's tail, the generation's locks, the wait off
  the library);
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

/-- No locked instruction on the generation but the one at `3`, counting from `j`. -/
def genLocksOnly (pR : Reg64) : List Directive → Nat → Bool
  | [], _ => true
  | d :: ds, j => (!lockGenR pR d || j == 3) && genLocksOnly pR ds (j + 1)

/-- **A dispatch site's row**, read from its code by one script: the function's code, the store of `0` to the entry
word (`o`, `QuietOpen`'s opening; the opening's tail starts at `o - 2`), the pool's register, the directive after
`drain`'s call (`ret`), the wait's length (`n`), the site's slots and the registers of known value at the wait (as
SiteEnds' `waitChecks`), and the end of the stretch from the opening in which no other locked instruction on the
generation stands (`hi`: the next opening's first store, or the function's end). -/
structure SiteRow where
  code : List Directive
  o : Nat
  pR : Reg64
  ret : Nat
  n : Nat
  offs : List Nat
  kn : List (Reg64 × Nat)
  hi : Nat

/-- The directive past the wait. -/
def SiteRow.out (P : SiteRow) : Nat := P.ret + P.n

/-- The checker's states of the wait. -/
def SiteRow.table (P : SiteRow) : List (Nat × Quiet.AS) :=
  Quiet.table P.pR P.offs ((P.code.drop P.ret).take (P.n + 1)) P.n (Quiet.start P.kn)

/-- **A site's row checks**, one `decide` per site: the opening's tail at `o - 2` (`OpeningShape`), the only locked
instruction on the generation in `[o - 2, hi)` the tail's (`OpenOnceGen`'s row, `repl_lockGen` at any site), and each
state of the wait within two directives of an instruction (`site0_q`'s `hIl`, `repl_wait_notLib` at any site). -/
def SiteRow.Ok (P : SiteRow) : Bool :=
  decide (OpeningShape P.code (P.o - 2) P.pR) &&
    genLocksOnly P.pR ((P.code.drop (P.o - 2)).take (P.hi - (P.o - 2))) 0 &&
    P.table.all fun x ↦ instrNear P.code (P.ret + x.1)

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

/-- **A site's claims**: the job's invariant at the call's view, room on the counter for `2^48 + 2` batches past the
tasks (`site_feet`'s `hroom`), and at each `WORKER_ID` cell off the job's bytes, the job's `Shape` and its claims'
confined run (`SeqOffLib.Claims`). -/
structure SiteClaims (rt : Runtime) (S T : Nat) (job : Job) (Inv : DataMem → Prop) (J R : BitVec 64 → Prop)
    (eff : Claim → DataMem → DataMem) (W : Claim → BitVec 64 → Prop) (stop : MachineState → Prop) (m : MachineData) :
    Prop where
  inv : Inv m.dmem
  room : job.tasks + 4096 * (2 ^ 48 + 2) ≤ 2 ^ 64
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

/-- **What a window gives**, from its start `w` and thread 0's arrival at the opening at `s₀`: each move from `w` up
to thread 0's first arrival at `out` and before any stop is atomic and off the library; at that arrival `b`, unless a
thread stood at a stop since `w`, thread 0 is in `I` with the wait over and `Post` of its view (`DrainEnds`' end
clause), the next window starts at `b` (`WinStart`), and the other threads keep off thread 0's bytes up to the next
opening (`KeepMine`). -/
def WinEnd (r : Run (arch lib Call Spawn)) (L : PoolLayout) (rt : Runtime) (k : Nat) (sp0 : Nat → BitVec 64)
    (num : Nat → Nat) (Bo K : Nat → BitVec 64 → Prop) (Kb : Nat → Nat → BitVec 64 → Prop)
    (H : List (BitVec 64 × Nat)) (w s₀ : Nat) (out : Int64) (I : MachineState → Prop) (Post : DataMem → Prop) :
    Prop :=
  (∀ i j, w ≤ j → NotOut lib Call Spawn r out s₀ (j + 1) → ¬ StopBefore r w (j + 1) →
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
(`SiteRow.Ok`), placed at `kS`, with `DispatchAt` at its sequential opening `o` and call `m` (RDI the pool `L.p`,
`o` at the row's `o`, its wait the row's, to the row's `out`), its opening's states off the library
(`SeqOffLib.Open`) and its claims (`SiteClaims`): from a window's start `w` (`WinStart`) and thread 0's arrival at the
opening at `s₀` (`Arrive`), the window ends as `WinEnd` says, with `Post` the claims' (`ClaimsPost`). The code, the
library and POOL's layout are the program's (`WinCode`, `WinLib`, `WinSetup`). -/
def WindowThm : Prop :=
  ∀ (r : Run (arch lib Call Spawn)) (L : PoolLayout) (rt : Runtime) (k kD : Nat) (sp0 : Nat → BitVec 64)
    (num : Nat → Nat) (Bo K : Nat → BitVec 64 → Prop) (Kb : Nat → Nat → BitVec 64 → Prop) (box : Nat → BitVec 64)
    (Bl : G → BitVec 64 → Nat → Prop) (Img Th : BitVec 64 → Prop),
    WinCode lib k kD → WinLib lib Call Spawn rt Bl Img Th →
    WinSetup lib Call Spawn r L rt k sp0 num Bo K Kb box Bl Img Th →
  ∀ (w : Nat) (St : Nat → Prop), WinStart lib Call Spawn r L rt k sp0 num Bo K Kb St w →
  ∀ (P : SiteRow) (kS : Nat), Placed P.code kS → P.Ok = true →
  ∀ (S : Nat) (tbs : Nat → BitVec 64) (off : Nat) (job : Job) (cell : BitVec 64) (σ : RtState)
    (lines : Nat → BitVec 64 × Nat) (o : MachineState) (m : MachineData) (slot priv : BitVec 64 → Prop)
    (J₀ stop : MachineState → Prop),
    reg m .rdi = L.p → o.pc = Host.addrOf (kS + P.o) →
    DispatchAt rt S L.T tbs off job cell σ lines L.wp o m slot priv (Host.addrOf (kS + P.out)) J₀
      (Quiet.Inv ⟨L.p, m, P.pR, P.offs⟩ (kS + P.ret) P.table) stop →
    (∀ μ, QuietOpen Host.exe rt S L.T L.wp σ slot priv o m J₀ μ → SeqOffLib.Open lib rt S m J₀ μ) →
  ∀ (Inv : DataMem → Prop) (J R : BitVec 64 → Prop) (eff : Claim → DataMem → DataMem) (W : Claim → BitVec 64 → Prop),
    SiteClaims lib rt S L.T job Inv J R eff W stop m →
  ∀ (H : List (BitVec 64 × Nat)) (s₀ : Nat) (σ' : RtState), w ≤ s₀ →
    Arrive lib Call Spawn r L H w s₀ rt S tbs slot priv σ σ' o m →
    WinEnd lib Call Spawn r L rt k sp0 num Bo K Kb H w s₀ (Host.addrOf (kS + P.out))
      (Quiet.Inv ⟨L.p, m, P.pR, P.offs⟩ (kS + P.ret) P.table) (ClaimsPost L.T job J eff m)

end

/-! ## Two instances -/

/-- `replicate`'s row: opening 95 (`r14`), wait 109 to 127, no other lock on the generation in the function. -/
def replRow : SiteRow :=
  ⟨ProverX64V3Clmul.Ntt.SourceReplicate.code, 95, .r14, 109, 18, [], [(.r12, 2 ^ 63)],
    ProverX64V3Clmul.Ntt.SourceReplicate.code.length⟩

theorem replRow_ok : replRow.Ok = true := by decide +kernel

/-- `step_sums::<1>`'s row in `open`: opening 601 (`r12`), wait 614 to 631, no other lock on the generation before the
next opening (1008). -/
def sumsRow : SiteRow :=
  ⟨ProverX64V3Clmul.KeccakGkr.OpenOpen.code, 601, .r12, 614, 17, [], [(.r15, 2 ^ 63)], 1008⟩

theorem sumsRow_ok : sumsRow.Ok = true := by decide +kernel

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}
  {r : Run (arch lib Call Spawn)} {L : PoolLayout} {rt : Runtime} {k kD : Nat} {sp0 : Nat → BitVec 64}
  {num : Nat → Nat} {Bo K : Nat → BitVec 64 → Prop} {Kb : Nat → Nat → BitVec 64 → Prop} {box : Nat → BitVec 64}
  {Bl : G → BitVec 64 → Nat → Prop} {Img Th : BitVec 64 → Prop} {w : Nat} {St : Nat → Prop}
  {H : List (BitVec 64 × Nat)} {s₀ : Nat}

open ProverX64V3Clmul.Ntt.ReplicateFn in
open ProverX64V3Clmul.Ntt.Replicate (Capture replStack) in
/-- **The window theorem at `replicate`'s site.** What the site's landed theorems give: the row (`replRow_ok`), the
job's `Shape` at each cell (`repl_shape`), the counter's room (`repl_room`, from the window not wrapping). What they
do not give, each a premise here:
- `hDA`: `DispatchAt` at the opening 95; it is built inside `pool_dispatch` (`Ntt/Replicate/FnDispatch.lean`, `hDA`),
  not exported, from `RX.Pre` and `ReplicateFn.AtOpen`, which no theorem produces (C12.11's row 7);
- `hinv`: the job's invariant at the call's view, also inside `pool_dispatch` (`Pub.replInv`);
- `hJo`: the opening's states off the library (`SeqOffLib.Open`, internal, until LIB-STEP's rebuild);
- `hoff`: the claims' confined run, `repl_site_feet`'s `hoff`. -/
theorem repl_window (hW : WindowThm lib Call Spawn) (C : WinCode lib k kD) (Lb : WinLib lib Call Spawn rt Bl Img Th)
    (U : WinSetup lib Call Spawn r L rt k sp0 num Bo K Kb box Bl Img Th)
    (V : WinStart lib Call Spawn r L rt k sp0 num Bo K Kb St w)
    {kS : Nat} (hp : Placed ProverX64V3Clmul.Ntt.SourceReplicate.code kS)
    {Smc : Nat} {tbs : Nat → BitVec 64} {off : Nat} {env : BitVec 64} {cp : Capture} {Bv : Nat → UInt8}
    {cell : BitVec 64} {σ σ' : RtState} {lines : Nat → BitVec 64 × Nat} {o : MachineState} {m : MachineData}
    {J₀ stop : MachineState → Prop}
    (hrdi : reg m .rdi = L.p) (hpc : o.pc = Host.addrOf (kS + 95))
    (hDA : DispatchAt rt (replStack Smc) L.T tbs off (replJob env cp) cell σ lines L.wp o m (waitCtx L.p m).Slot
      (fun _ ↦ False) (Host.addrOf (kS + 127)) J₀ (Quiet.Inv (waitCtx L.p m) (kS + 109) waitTable) stop)
    (hJo : ∀ μ, QuietOpen Host.exe rt (replStack Smc) L.T L.wp σ (waitCtx L.p m).Slot (fun _ ↦ False) o m J₀ μ →
      SeqOffLib.Open lib rt (replStack Smc) m J₀ μ)
    (hinv : ReplInv env cp Bv m.dmem) (hw : NoWrap cp.dst cp.winBytes)
    (hoff : ∀ cl, (∀ i < 8, ¬ InRange cp.dst cp.winBytes (cl + BitVec.ofNat 64 i)) →
      SeqOffLib.Claims lib rt (replStack Smc) L.T (replJob env cp) cl (ReplInv env cp Bv) (replJ env cp)
        (regionsEff (task cp Bv) (ntask cp)) (regionsW (taskReg cp) (ntask cp)) (fun _ ↦ replR env cp) stop)
    (hws : w ≤ s₀)
    (A : Arrive lib Call Spawn r L H w s₀ rt (replStack Smc) tbs (waitCtx L.p m).Slot (fun _ ↦ False) σ σ' o m) :
    WinEnd lib Call Spawn r L rt k sp0 num Bo K Kb H w s₀ (Host.addrOf (kS + 127))
      (Quiet.Inv (waitCtx L.p m) (kS + 109) waitTable)
      (ClaimsPost L.T (replJob env cp) (replJ env cp) (regionsEff (task cp Bv) (ntask cp)) m) := by
  have hcell : ∀ cl, (∀ q, InRange cl 8 q → ¬ replJ env cp q ∧ ¬ replR env cp q) →
      ∀ i < 8, ¬ InRange cp.dst cp.winBytes (cl + BitVec.ofNat 64 i) :=
    fun cl hcl i hi h ↦ (hcl _ (in_add hi (by decide))).1 (win_J h)
  exact hW r L rt k kD sp0 num Bo K Kb box Bl Img Th C Lb U w St V replRow kS hp replRow_ok (replStack Smc) tbs off
    (replJob env cp) cell σ lines o m _ _ J₀ stop hrdi hpc hDA hJo (ReplInv env cp Bv) (replJ env cp) (replR env cp)
    (regionsEff (task cp Bv) (ntask cp)) (regionsW (taskReg cp) (ntask cp))
    ⟨hinv, repl_room hw le_rfl, fun cl hcl ↦ ⟨repl_shape (hcell cl hcl), hoff cl (hcell cl hcl)⟩⟩ H s₀ σ' hws A

open ProverX64V3Clmul.KeccakGkr.StepSums (Layout Bytes RdG) in
/-- **The window theorem at `step_sums::<1>`'s site in `open`** (opening 601): a site inside a long function with its
own frame `F` and five dispatches. What the site's landed theorems give: the row (`sumsRow_ok`), `DispatchAt` from
the site's state at the opening (`SiteOpen.AtOpen.dispatchAt`), the job's invariant at the call's view
(`AtOpen.inv`), the job's `Shape` at each cell (`sums_shape`). What they do not give, each a premise here:
- `h`: the site's state at the opening, `SiteOpen.AtOpen`, which no theorem produces (C12.11's row 15). Of its 26
  fields, 14 are the pool's and the runtime's state at the opening, not the function's: `shut`, `rtO`, `live`,
  `array`, `poolN`, `exited`, `cellEq`, `cells`, `rtAt`, `tls`, `loc`, `there`, `bar`, `bytes`; the function's own are
  `pc`, `rsp`, `pool`, `df`, `room`, `budget`, `tasks`, `pre`, `stk`, `top`, `inv`, `zero`;
- the row's `hi` (1008, the next opening) bounds the generation's row, but the opening's certificate also names a
  label at 3388 (`.LOpenOpen_505`), outside `[599, 1008)`: the row must be the opening checker's visited directives,
  not a range, before `OpenOnceGen` can follow from it;
- `hroom`: the counter's room for `2^48 + 2` batches; `sums_hyp1` asks only `tasks + 4096 ≤ 2^64`, and no lemma
  bounds `y.tasks` further;
- `hJo`: the opening's states off the library (`SeqOffLib.Open`, internal, until LIB-STEP's rebuild);
- `hoff`: the claims' confined run (`sums_hyp1`'s `hoff`). -/
theorem sums_window (hW : WindowThm lib Call Spawn) (C : WinCode lib k kD) (Lb : WinLib lib Call Spawn rt Bl Img Th)
    (U : WinSetup lib Call Spawn r L rt k sp0 num Bo K Kb box Bl Img Th)
    (V : WinStart lib Call Spawn r L rt k sp0 num Bo K Kb St w)
    {kS : Nat} (hp : Placed ProverX64V3Clmul.KeccakGkr.OpenOpen.code kS)
    {S : Nat} {tbs : Nat → BitVec 64} {off : Nat} {cell : BitVec 64} {σ σ' : RtState} {lines : Nat → BitVec 64 × Nat}
    {F : BitVec 64} {y : Layout} {o : MachineState}
    (h : ProverX64V3Clmul.KeccakGkr.StepSums.SiteOpen.AtOpen kS rt S L.T tbs off cell σ lines L.p L.wp F y o)
    (hJo : ∀ μ, QuietOpen Host.exe rt S L.T L.wp σ
        (ProverX64V3Clmul.KeccakGkr.StepSums.SiteOpen.waitCtx L.p
          (ProverX64V3Clmul.KeccakGkr.StepSums.SiteOpen.view kS S L.T L.p L.wp F σ.thr o.data)).Slot
        (fun _ ↦ False) o (ProverX64V3Clmul.KeccakGkr.StepSums.SiteOpen.view kS S L.T L.p L.wp F σ.thr o.data)
        (ProverX64V3Clmul.KeccakGkr.StepSums.SiteOpen.JO kS S L.T L.p L.wp F σ.thr o.data) μ →
      SeqOffLib.Open lib rt S (ProverX64V3Clmul.KeccakGkr.StepSums.SiteOpen.view kS S L.T L.p L.wp F σ.thr o.data)
        (ProverX64V3Clmul.KeccakGkr.StepSums.SiteOpen.JO kS S L.T L.p L.wp F σ.thr o.data) μ)
    (hroom : (ProverX64V3Clmul.KeccakGkr.StepSums.job y).tasks + 4096 * (2 ^ 48 + 2) ≤ 2 ^ 64)
    (hoff : ∀ cl, (∀ i < 8, ¬ InRange y.buf (24 * y.N) (cl + BitVec.ofNat 64 i)) →
      SeqOffLib.Claims lib rt S L.T (ProverX64V3Clmul.KeccakGkr.StepSums.job y) cl
        (ProverX64V3Clmul.KeccakGkr.StepSums.Inv y) (Bytes y) y.eff (regionsW y.reg y.tasks) (fun _ ↦ RdG y) AtStop)
    (hws : w ≤ s₀)
    (A : Arrive lib Call Spawn r L H w s₀ rt S tbs
      (ProverX64V3Clmul.KeccakGkr.StepSums.SiteOpen.waitCtx L.p
        (ProverX64V3Clmul.KeccakGkr.StepSums.SiteOpen.view kS S L.T L.p L.wp F σ.thr o.data)).Slot
      (fun _ ↦ False) σ σ' o (ProverX64V3Clmul.KeccakGkr.StepSums.SiteOpen.view kS S L.T L.p L.wp F σ.thr o.data)) :
    WinEnd lib Call Spawn r L rt k sp0 num Bo K Kb H w s₀ (Host.addrOf (kS + 631))
      (Quiet.Inv (ProverX64V3Clmul.KeccakGkr.StepSums.SiteOpen.waitCtx L.p
          (ProverX64V3Clmul.KeccakGkr.StepSums.SiteOpen.view kS S L.T L.p L.wp F σ.thr o.data)) (kS + 614)
        ProverX64V3Clmul.KeccakGkr.StepSums.SiteOpen.waitTable)
      (ClaimsPost L.T (ProverX64V3Clmul.KeccakGkr.StepSums.job y) (Bytes y) y.eff
        (ProverX64V3Clmul.KeccakGkr.StepSums.SiteOpen.view kS S L.T L.p L.wp F σ.thr o.data)) := by
  have hrdi : reg (ProverX64V3Clmul.KeccakGkr.StepSums.SiteOpen.view kS S L.T L.p L.wp F σ.thr o.data) .rdi = L.p :=
    (Open.viewRegs_get (K := ProverX64V3Clmul.KeccakGkr.StepSums.SiteOpen.openCtx S L.T L.p L.wp F σ.thr o.data)
      (fin := ProverX64V3Clmul.KeccakGkr.StepSums.SiteOpen.openFin) o.data.regs).1
  have hcell : ∀ cl, (∀ q, InRange cl 8 q → ¬ Bytes y q ∧ ¬ RdG y q) →
      ∀ i < 8, ¬ InRange y.buf (24 * y.N) (cl + BitVec.ofNat 64 i) :=
    fun cl hcl i hi hb ↦ (hcl _ (in_add hi (by decide))).1 (.inr hb)
  exact hW r L rt k kD sp0 num Bo K Kb box Bl Img Th C Lb U w St V sumsRow kS hp sumsRow_ok S tbs off
    (ProverX64V3Clmul.KeccakGkr.StepSums.job y) cell σ lines o _ _ _ _ AtStop hrdi h.pc (h.dispatchAt hp) hJo
    (ProverX64V3Clmul.KeccakGkr.StepSums.Inv y) (Bytes y) (RdG y) y.eff (regionsW y.reg y.tasks)
    ⟨h.inv, hroom, fun cl hcl ↦ ⟨sums_shape y (hcell cl hcl), hoff cl (hcell cl hcl)⟩⟩ H s₀ σ' hws A

end

end ProverAsm.Threads.Pool
