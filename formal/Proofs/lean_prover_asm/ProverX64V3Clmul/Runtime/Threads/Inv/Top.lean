import ProverX64V3Clmul.Runtime.Threads.Pool.WindowThm
import ProverX64V3Clmul.Runtime.Threads.Inv.Gen.Frame
import ProverX64V3Clmul.Runtime.Threads.Inv.ClaimGo
import ProverX64V3Clmul.Runtime.Threads.Start.Statement

/-!
# The pool's global argument by one invariant: the top (threads, the invariant route)

The plan owner's decision (CSL trial 2): the pool's global argument is ONE invariant of our own run relation
(`Design/Run.lean`, the x86 `arch` of `Design/X64.lean`), with a ghost claimer, in place of the window theorem. This
file is its top, written before the general proof:

- `SiteData`, `SitePrem`: **every premise the invariant's general form asks**, in one place: the program's code and
  library (once), POOL's layout (once, static: no fact of a moment), the site (its row, its dispatch theorem in the
  site form, its claims, the function's half at its opening, the opening's first two stores), and the site's state
  `S0` (thread 0 at the opening's tail, each worker at its loop, parking or start, the buffers).
- `InvProps`: what the invariant's proof gives of an invariant `Inv` of the states: `S0` in it, every move from a
  state with no thread at an end of the process keeps it, and at each of its states: safety, the end clause's
  facts at `out`, `A` avoided. Three clauses are of runs, not of states (`live`, `keep`, `runs`): they are what does
  not fit a state invariant, named here so that the reader sees them.
- `PoolInvThm`: the invariant's theorem, stated and not proved: for every site meeting `SitePrem`, under
  `DrainEnds`' own four hypotheses, some `Inv` has `InvProps`.
- `drainEnds_of_inv`: **`DrainEnds` (trusted, unchanged) from `PoolInvThm` alone**, for every site meeting `SitePrem`.

The rely conditions of the window route (`WinSetup`'s facts of the moments, `WinRely`, `StartSafe`'s `KeepOn`,
`CountOn`, `BoxOn`, `BoxNotLib`, the library's state in `Lg`) are NOT premises here: the invariant is to carry them.
-/

namespace ProverAsm.Threads.Inv

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64 ProverX64V3Clmul.Pool
open ProverAsm.Threads.Pool ProverAsm.Threads.Site ProverAsm.Threads.DrainWalk ProverAsm.Threads.Start

/-! ## Fenced buffers -/

/-- A streaming store not yet fenced (not marked `fence`). -/
def Unf (a : Ent) : Prop := a.nt = true ∧ a.fence = false

/-- An `sfence` marker: nothing passes it and it passes nothing (`Ent.Pass`). -/
def Marker (f : Ent) : Prop := f.fence = true ∧ f.nt = false

/-- **Every streaming store of a thread's buffer is fenced**: each group holding a streaming store not marked `fence`
has an `sfence` marker in a LATER group. (A library-fenced streaming entry passes the older streaming entry it would
fence, and within one group a marker may land first: both refinements are needed on `Ent.Pass`.) The name is the
one both routes use. -/
def BufFenced : List (List Ent) → Prop
  | [] => True
  | g :: s => ((∃ a ∈ g, Unf a) → ∃ g' ∈ s, ∃ f ∈ g', Marker f) ∧ BufFenced s

section
variable [Host] (lib : Int64 → Prop) {G : Type} (Call : LibCalls G)
  (Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop)

/-! ## The premises -/

/-- **The data of a site**: the code's places (the workers' loop `k`, `drain` `kD`, the site's function `kS`), the
workers' frames and parking (`sp0`, `num`, `Bo`, `K`, `Kb`, `box`), the library's live blocks, the image and the
threads' own bytes (`Bl`, `Img`, `Th`), the workers' `WORKER_ID` cells (`tbs`, `off`, `cell`), the workers in their
start at `S0` (`St`), the site's row `P`, its frame `F` and stack `S`, the job and its bytes (`job`, `J`, `R`, `Z`,
`JobAt`, `JInv`, `eff`, `W`), the sequential view of `drain`'s call (`vw`), the wait's slots, the opening's states
(`J₀`), the stop entries the site's sequential proofs use (`stop`), the runtime's state at the opening and at the end
(`σ`, `σ'`), the site's sequential states at the opening's tail and at the opening (`o₂`, `o`), and the claims'
walks in `ClaimGo`'s form (`N`, `End`, `CR`, `CW`, `Pre`, `oR`, `oW`, `held`, `Sh`). -/
structure SiteData where
  k : Nat
  kD : Nat
  kS : Nat
  S : Nat
  sp0 : Nat → BitVec 64
  num : Nat → Nat
  Bo : Nat → BitVec 64 → Prop
  K : Nat → BitVec 64 → Prop
  Kb : Nat → Nat → BitVec 64 → Prop
  box : Nat → BitVec 64
  Bl : G → BitVec 64 → Nat → Prop
  Img : BitVec 64 → Prop
  Th : BitVec 64 → Prop
  tbs : Nat → BitVec 64
  off : Nat
  cell : BitVec 64
  St : Nat → Prop
  P : SiteRow
  F : BitVec 64
  job : Job
  J : BitVec 64 → Prop
  R : BitVec 64 → Prop
  Z : BitVec 64 → Prop
  JobAt : DataMem → Prop
  JInv : DataMem → Prop
  eff : Claim → DataMem → DataMem
  W : Claim → BitVec 64 → Prop
  vw : RtState → MachineState → MachineData
  slot : MachineData → BitVec 64 → Prop
  priv : BitVec 64 → Prop
  J₀ : RtState → MachineState → MachineState → Prop
  stop : MachineState → Prop
  σ : RtState
  σ' : RtState
  /-- The runtime's thread-local lines at the opening (`PoolAtOpen`'s, `Disp.lines`). -/
  lines : Nat → BitVec 64 × Nat
  o₂ : MachineState
  o : MachineState
  /-- The invariant's reading of the threads' states (`Gen.Cls`: their protocol phases, the generation they
  remember, the bytes a free worker may write). -/
  cls : Gen.Cls MachineState
  /-- The site as the invariant reads it (`Gen.Site`: its threads, tasks, the pool's words, the claims' bytes). -/
  site : Gen.Site
  /-- The site's start predicate (`Gen.InvW`'s, `start_move`'s prefix): worker `i` in its start at a state, the held
  bytes as they are (HANDOFF 4l (b)). -/
  st : Nat → (Nat → BitVec 64 → Prop) → Sys MachineState DataMem Ent G → Prop
  /-- Claim `c`'s segment ends before its last segment (`ClaimGo`'s index). -/
  N : Claim → Nat
  /-- Claim `c`'s end, entered at `m`, with the blocks it then keeps (`ClaimEnd`, `SlotEnd`, a return by `RetOf`). -/
  End : Claim → MachineData → List (BitVec 64 × Nat) → MachineState → Prop
  /-- The bytes claim `c` reads and writes (`ClaimGo`'s `R`, `W`: besides its stack, the GOT and its blocks). -/
  CR : Claim → BitVec 64 → Prop
  CW : Claim → BitVec 64 → Prop
  /-- What claim `c`'s walk asks at its entry beside `ClaimPre` and `GotSeen` (its form's own: `NumSeen`,
  `HoleUnmapped`, its worker's slot). -/
  Pre : Claim → MachineData → Prop
  /-- The bytes the other claims may read and write while claim `c` runs, the `Once` words on which another claim
  has a call open, and the bytes claim `c` may share (`SegEnd`'s `oR`, `oW`, `held`, `Sh`). -/
  oR : Claim → BitVec 64 → Prop
  oW : Claim → BitVec 64 → Prop
  held : Claim → BitVec 64 → Prop
  Sh : Claim → BitVec 64 → Prop

/-- **The x86 machine as the invariant reads it**: a memory's byte, an entry's bytes, streaming or a fence. -/
def x64Rd : Gen.Rd DataMem Ent := ⟨fun m q ↦ m.get? q, Ent.bytes, Ent.nt, Ent.fence⟩

/-- **The bytes a free worker may write**, its thread pointer `tb`: that worker's thread record, thread-locals,
`errno` word and stack, its own slot of the workers' array (slot `i` for thread `i`: the bytes of the array whose
offset from `L.wp` is in the `i`-th `workerBytes`), and the statics the idle pool writes. Left out of the statics:
the read-only words only the threads' code reads (`ThreadRo`: `L.statics` holds `syscall`'s and
`__errno_location`'s GOT slots, which no thread writes), the words a worker's start reads and the others keep
(`Start.StartImage`: GOT slots, vtables, `tls_index`es, the destructors' key), the pool's array pointer and length
(`p + poolWorkers`, 16 bytes) and the array: so no worker writes a byte another worker's start keeps
(`Start.StartKept`). -/
def x64Own (L : PoolLayout) (tb q : BitVec 64) : Prop :=
  (∃ i, 0 < i ∧ i < L.T ∧ L.tb i = tb ∧ (InRange (L.record i) threadBytes q ∨ InRange (L.tls i).1 (L.tls i).2 q ∨
    InRange ((L.tb i) + L.errnoOff) 4 q ∨ InRange (L.stack i).1 (L.stack i).2 q ∨
    InRange L.wp (workerBytes * L.T) q ∧ (q - L.wp).toNat / workerBytes = i)) ∨
    (L.statics q ∧ ¬ ThreadRo q ∧ ¬ Start.StartImage q ∧ ¬ InRange (L.p + BitVec.ofNat 64 poolWorkers) 16 q ∧
      ¬ InRange L.wp (workerBytes * L.T) q)

/-- **A thread's private bytes**, its thread pointer `tb`: the program's thread-locals, the `errno` word and the stack
of the thread of `L` whose block pointer is `tb` (`ThreadsOwn`'s regions of one thread; `LayoutApart` keeps two
threads' apart), and a worker's `Thread`'s two `Arc` counts (the first 16 bytes of its record): inside the window no
other thread touches them (thread 0 made the `Thread` before `S0`, unparks it through a reference to the parker word
at `+40`, and drops its handle only at the pool's teardown; `Inv/LOADS.md`). -/
def x64Pv (L : PoolLayout) (tb q : BitVec 64) : Prop :=
  ∃ i < L.T, L.tb i = tb ∧ (InRange (L.tls i).1 (L.tls i).2 q ∨ InRange ((L.tb i) + L.errnoOff) 4 q ∨
    InRange (L.stack i).1 (L.stack i).2 q ∨ 0 < i ∧ InRange (L.record i) 16 q)

/-- **No byte a free worker may write is thread 0's** (`Mine` leaves out the idle pool's bytes and the statics). -/
theorem x64Own_mine {L : PoolLayout} {H : List (BitVec 64 × Nat)} {tb q : BitVec 64} (h : x64Own L tb q) :
    ¬ X64.Mine L H q := fun ⟨_, _, hI, hs⟩ ↦ by
  rcases h with ⟨i, h0, hi, -, hr | hr | hr | hr | ⟨hw, -⟩⟩ | hs'
  · exact hI (.inr (.inr (.inr ⟨i, h0, hi, .inl hr⟩)))
  · exact hI (.inr (.inr (.inr ⟨i, h0, hi, .inr (.inl hr)⟩)))
  · exact hI (.inr (.inr (.inr ⟨i, h0, hi, .inr (.inr (.inl hr))⟩)))
  · exact hI (.inr (.inr (.inr ⟨i, h0, hi, .inr (.inr (.inr hr))⟩)))
  · exact hI (.inr (.inr (.inl hw)))
  · exact hs hs'.1

/-- **The library's states in which a free worker's steps are classified** (`Gen.Classified`'s `Lw`): in order, and
owning no byte of the idle pool's (`IdleW`, which holds the workers' private bytes) and none of the array's pointer
and length. Thread 0 keeps both after `out` (`Disc`'s `OwnKeptAt`, `ArrKeptAt`); `OwnApart` keeps thread 0's private
bytes off the library in every state. -/
def x64Lw (L : PoolLayout) (g : G) : Prop :=
  Call.ok g ∧ NoOwn Call (IdleW L) g ∧ NoOwn Call (InRange (L.p + BitVec.ofNat 64 poolWorkers) 16) g

/-- **The library's states in which the site's steps are classified** (`Gen.Classified`'s `Lc`): `x64Lw`, and owning
no tracked byte (the pool's block, the records and the claims' outputs are live blocks or image: `AllocCalls`). -/
def x64Lg (L : PoolLayout) (P : Gen.Site) (g : G) : Prop := x64Lw Call L g ∧ NoOwn Call P.Trk g

/-- **The site's steps as the invariant reads them** (the x86 instance of `Inv/Gen`, the classification `C` and the
site `P` of a site at the layout `L`): `x64Rd` reads the machine faithfully; a free worker may write `x64Own`; the
site's threads and the pool's words are `L`'s; the site's static premises; every step of a thread at a phase is
classified, and names no byte a thread holds (`held`, with the library's bytes `Call.own`); a thread's private bytes
are its regions of `L` (`x64Pv`); a thread stands at `out` only at the site's `out`; a free worker of the pool's
legal state (`Gen.PoolOk`, at any start predicate), running with an empty buffer, steps or stands at a stop; a
measure falls at each move that stays at a phase (`Gen.Dec`: the claims' termination, the loops' bounds), and only a
free worker's state waits on a futex (what `Gen.live_out` asks). -/
structure X64Inst (L : PoolLayout) (C : Gen.Cls MachineState) (P : Gen.Site) (out : Int64) (Lg : G → Prop) :
    Prop where
  laws : Gen.Laws (arch lib Call Spawn) x64Rd
  own : C.own = x64Own L
  pv : C.pv = x64Pv L
  /-- The read-only bytes a free worker reads are kept by thread 0 after `out`: bytes of `IdleW L` or the array's
  pointer and length (`Inv/LOADS.md`). -/
  roF : ∀ x, C.roF x → IdleW L x ∨ InRange (L.p + BitVec.ofNat 64 poolWorkers) 16 x
  T : P.T = L.T
  words : P.gen = L.p ∧ P.ctr = L.p + 128#64 ∧ P.ent = L.p + BitVec.ofNat 64 poolEntry ∧ P.exi = L.p + 384#64
  ok : P.Ok
  cls : Gen.Classified (arch lib Call Spawn) x64Rd C P Lg (x64Lw Call L)
  held : Gen.HeldCls (arch lib Call Spawn) x64Rd C P Call.own
  out : ∀ l, C.ph l = some .out → l.pc = out
  freeSafe : ∀ (St : Nat → (Nat → BitVec 64 → Prop) → Sys MachineState DataMem Ent G → Prop)
    (S : Sys MachineState DataMem Ent G) i t p, Gen.PoolOk (arch lib Call Spawn) x64Rd C P St S → 1 ≤ i → i < P.T →
    S.thr i = some t → t.mode = .run → S.buf i = [] → C.ph t.st = some p → p.free →
    (∃ S', Step (arch lib Call Spawn) i S S') ∨ EndStop lib t.st ∨ PanicStop lib t.st
  sleep : ∀ l p, C.ph l = some p → (arch lib Call Spawn).wait l ≠ none → p.free

/-- **A worker's start at `S0`** (`StartSafe`'s premises of the start's first moment, at the layout `L`): it stands at
a place of its start (`StartMid`) with its stack and thread-locals in `L`'s, its bytes apart as the start asks, the
count's room and `DTORS` aligned. What `StartSafe` asks of the moments after (`KeepOn`, `CountOn`, `BoxOn`,
`BoxNotLib`, the library in `Lg`) is not here: the invariant carries it. -/
def StartAt0 (rt : Runtime) (L : PoolLayout) (S0 : Sys MachineState DataMem Ent G) (i : Nat) : Prop :=
  ∃ (t0 : Thr MachineState) (sp box tp dp p wp np : BitVec 64) (x0 num nl o0 : Nat),
    S0.thr i = some t0 ∧ t0.mode = .run ∧ x0 + 3 < 2 ^ 63 ∧ (addrOf dtorsKeyLabel).toNat % 8 = 0 ∧
    StartStackIn L i rt sp ∧ StartTlsIn L i t0.tb ∧ StartStackApart L i rt sp box tp dp p wp np nl num ∧
    StartCountApart L i box tp dp p wp np nl num ∧ StartBoxApart box dp p np nl ∧
    StartWordsApart L i t0.tb box tp dp p wp np nl num ∧ o0 ≤ x0 ∧
    StartMid rt sp t0.tb box tp dp p wp np num nl o0 (view t0.st (S0.view (arch lib Call Spawn) i))
      (S0.view (arch lib Call Spawn) i)

/-- **The idle facts** that `PoolReady` carried to a dispatch and that the claims are given there, in their own
names, of the opening's runtime `σ`, the workers' thread pointers `tbs`, `SCRATCH`'s offset `off` and the lines
`lines`, in the memory `m`: the workers' `SCRATCH` cells and words (`TlsScratch`), the pool's blocks live
(`PoolLive`), what a worker's start writes in place (`StartReady`), each started worker's number (`WorkerIdsSet`),
and each started worker's parker word mapped. -/
def IdleAt (L : PoolLayout) (σ : RtState) (tbs : Nat → BitVec 64) (off : Nat) (lines : Nat → BitVec 64 × Nat)
    (m : DataMem) : Prop :=
  TlsScratch σ L.T tbs off lines m ∧ (2 ≤ L.T → PoolLive σ L.p L.wp L.T m) ∧ StartReady σ L.T tbs m ∧
    WorkerIdsSet L.T L.wp tbs m ∧
    ∀ i < L.T, WordAt m (onceAddr L.wp i) 4 0 → Mapped m (threadOf m L.wp i + BitVec.ofNat 64 threadParker) 4

/-- **Every premise of the general site theorem**, for `DrainEnds`' parameters (`rt`, `L`, `S0`, `out`, `I`, `Post`,
`H`, `A`) and the site's data `d`:

- the program, once: the workers' loop and `drain` placed, the library off the program's instructions (`LibOffInstr`); the library's
  premises (`WinLib`);
- POOL's layout, once and static (`WinSetup`'s fields that name no moment): the topology and the pool not wrapping,
  the thread count, the workers' parking writes in `Bo`, the start's box bytes off the frames and the words, `Bo` off
  the generation, the layout apart (`PoolApart`), the start's box in `box`;
- the site: its row checks (`SiteRow.Ok`) at its place, its dispatch theorem in the site form (`hsite`), its claims
  (`SiteClaims`), the function's half at its sequential opening (`SiteAtOpen`), the opening's first two stores
  (`TailTo`); `out`, `I` and `Post` are the row's and the claims' (`outEq`, `IEq`, `PostEq`); `A` holds none of the
  places thread 0 runs at from the opening to `out` (the site's function, `drain`, the library, and each state of
  the claims' confined runs: `avoidClaims` is `SiteClaims.run` with `A` avoided at each step);
- the site's state `S0`: thread 0 where `o₂` stands (the opening's tail), agreeing with it on its bytes `Mine L H`, at
  `IdleView` (`arrive`); each worker at a walked place with its words, on its parking path, or in its start
  (`WinStart` at the moment `0` of any run from `S0`), each worker in its start at its start's first moment
  (`starts`); thread 0's buffer fenced (`fenced`) and holding only its own bytes (`buf0`);
- the invariant's instance: the site's steps classified for the site's `Gen.Cls` and `Gen.Site` (`inst`), and the
  pool legal at `S0` (`legal0`) with the idle facts (`idle0`). -/
structure SitePrem (rt : Runtime) (L : PoolLayout) (S0 : Sys MachineState DataMem Ent G) (out : Int64)
    (I : MachineState → Prop) (Post : DataMem → Prop) (H : List (BitVec 64 × Nat)) (A : List Int64)
    (d : SiteData (G := G)) : Prop where
  /-- The workers' loop and `drain` placed, the library's text (`TextOk`: a directive with bytes at a place of the
  library is data; it gives `LibOffInstr`, and, unlike `WinCode`'s `LibOffProg`, it is true at the recorded host),
  the opening's two stores off the library, the stop labels alone. -/
  hp : Placed Closure0Closure1Closure12.code d.k
  hpD : Placed ParallelDrain.code d.kD
  hT : TextOk lib
  hl201 : ¬ lib (Host.addrOf (d.k + 201))
  hl205 : ¬ lib (Host.addrOf (d.k + 205))
  hst0 : LabelsAlone ProverX64V3Clmul.DispKit.stopLabels
  libm : WinLib lib Call Spawn rt d.Bl d.Img d.Th
  htn : NoWrap (addrOf topologyLabel) topoBytes
  hnw : NoWrap L.p poolBytes
  hT0 : 0 < L.T
  hT4 : 4 * L.T < 2 ^ 64
  hT32 : L.T < 2 ^ 32
  hBo : ∀ j, 1 ≤ j → j < L.T → ∀ q, ParkWr ⟨d.sp0 j - 376#64, L.p,
    Start.blockOf (L.tb j) (addrOf currentDtpoffLabel), BitVec.ofNat 64 (3 * d.num j), 0#64⟩ rt (L.record j) L.wp
    (L.tb j) L.errnoOff q → d.Bo j q
  xF : ∀ j, 1 ≤ j → j < L.T →
    ∀ q, XB (Start.blockOf (L.tb j) (addrOf currentDtpoffLabel)) (L.record j + 16#64) q →
      ¬ InRange (wframe (d.sp0 j - 376#64)) 80 q ∧ ¬ WordByte L.p q
  bog : ∀ j q, 1 ≤ j → j < L.T → d.Bo j q → ¬ GenByte L.p q
  hPA : PoolApart L L.p (fun j ↦ d.sp0 j - 376#64) d.Bo d.K (fun j ↦ L.record j) d.box
  hKb : ∀ i m q, d.Kb i m q → InRange (d.box i) 24 q
  placed : Placed d.P.code d.kS
  row : d.P.Ok = true
  /-- The site's frame words its wait reads stay as they are during the dispatch (`Disp.SlotsOk` of its `slot` and
  `priv` at the opening's view, the runtime's state `σ` and thread-local lines `lines`), proved by each site at its
  sequential state; `hsite` takes it. -/
  slots : ∀ stk mem, (dispOf rt d.S L.T d.tbs d.off d.job d.cell d.σ d.lines 0 (d.vw d.σ d.o) (d.slot (d.vw d.σ d.o))
    d.priv d.stop stk mem).SlotsOk
  hsite : ∀ σ lines o, PoolAtOpen rt d.S L.T d.tbs d.off d.cell σ lines L.p L.wp d.job d.J d.Z o (d.vw σ o) →
    SiteAtOpen d.P d.kS rt d.S L.T d.cell L.p d.F d.job d.JobAt o (d.vw σ o) →
    (∀ stk mem,
      (dispOf rt d.S L.T d.tbs d.off d.job d.cell σ lines 0 (d.vw σ o) (d.slot (d.vw σ o)) d.priv d.stop stk mem).SlotsOk) →
    DispatchAt rt d.S L.T d.tbs d.off d.job d.cell σ lines L.wp o (d.vw σ o) (d.slot (d.vw σ o)) d.priv
      (Host.addrOf (d.kS + d.P.out)) (d.J₀ σ o)
      (Quiet.Inv ⟨L.p, d.vw σ o, d.P.pR, d.P.offs⟩ (d.kS + d.P.ret) d.P.table) d.stop
  claimsInv : ∀ d', d.JobAt d' → d.JInv d'
  /-- The claims' walks in `ClaimGo`'s form (`ClaimsGo`). The old form (`SeqOffLib.Claims`) is false for every claim
  that calls the library but for a memory call (`eventually_off_lib`). The stop set does not depend on `short` until
  lane B's `DrainStop` lands (`d.stop` then takes it). -/
  claimsRun : ∀ cell, (∀ q, InRange cell 8 q → ¬ d.J q ∧ ¬ d.R q) →
    Shape L.T d.job d.JInv d.J d.R d.eff d.W ∧
      ClaimsGo lib rt d.S L.T d.tbs d.job cell d.JInv d.J d.Pre d.CR d.CW d.oR d.oW d.held d.Sh (fun _ ↦ d.stop)
        d.End d.N
  claimsFenced : ∀ cell c m (tr : List MachineState),
    ClaimTrace lib rt d.S (d.tbs c.worker) d.job cell d.JInv d.J c m tr → NtFenced Host.exe tr
  /-- The claims do not panic: every state of the claims' stop set ends the process. The claims' sequential proofs
  must use a stop set with NO panic entries; if their stop labels include a panic, this field is false and the
  theorem vacuous for the site. -/
  noPanic : ∀ st, d.stop st → EndStop lib st
  atOpen : SiteAtOpen d.P d.kS rt d.S L.T d.cell L.p d.F d.job d.JobAt d.o (d.vw d.σ d.o)
  tail : TailTo d.P d.kS L.p d.o₂ d.o
  outEq : out = Host.addrOf (d.kS + d.P.out)
  IEq : I = Quiet.Inv ⟨L.p, d.vw d.σ d.o, d.P.pR, d.P.offs⟩ (d.kS + d.P.ret) d.P.table
  PostEq : Post = ClaimsPost L.T d.job d.J d.eff (d.vw d.σ d.o)
  avoidSite : ∀ i, i < d.P.code.length → Host.addrOf (d.kS + i) ∉ A
  avoidDrain : ∀ i, i < ParallelDrain.code.length → Host.addrOf (d.kD + i) ∉ A
  avoidLib : ∀ pc, lib pc → pc ∉ A
  avoidClaims : ∀ cell, (∀ q, InRange cell 8 q → ¬ d.J q ∧ ¬ d.R q) → ∀ c, ClaimOf L.T d.job.tasks c →
    ∀ m (tr : List MachineState), ClaimTrace lib rt d.S (d.tbs c.worker) d.job cell d.JInv d.J c m tr →
      ∀ s ∈ tr, s.pc ∉ A
  arrive : ∃ t, S0.thr 0 = some t ∧ t.mode = .run ∧
    view t.st (S0.view (arch lib Call Spawn) 0) = view d.o₂ (S0.view (arch lib Call Spawn) 0) ∧
    (∀ q, X64.Mine L H q → (S0.view (arch lib Call Spawn) 0).get? q = d.o₂.data.dmem.get? q) ∧
    IdleView rt d.S L.T L.wp d.tbs (d.slot (d.vw d.σ d.o)) d.priv L H d.σ d.σ' d.o (d.vw d.σ d.o)
      (S0.view (arch lib Call Spawn) 0)
  h0 : Pool.BufsOk S0
  gs : ¬ Closed (wordsAt S0.mem L.p).entry → (wordsAt S0.mem L.p).entry = 0
  P0 : ∀ r : Run (arch lib Call Spawn), r.s 0 = S0 → PoolAt r L.p L.T 0
  cw : ∀ r : Run (arch lib Call Spawn), r.s 0 = S0 → CW r L.p L.T 0
  hb0e : ∀ r : Run (arch lib Call Spawn), r.s 0 = S0 → ∀ j, 1 ≤ j → j < L.T →
    BufIn r j 0 fun q ↦ ¬ OffFs L.p (d.sp0 j - 376#64) (d.Bo j) q
  hPS0 : ∀ r : Run (arch lib Call Spawn), r.s 0 = S0 → ∀ j, 1 ≤ j → j < L.T → ¬ d.St j →
    ¬ (Walked0 d.k r L.p (d.sp0 j - 376#64) (Start.blockOf (L.tb j) (addrOf currentDtpoffLabel))
      (BitVec.ofNat 64 (3 * d.num j)) j ∧ XAtL r L j 0) → ParkStart0 d.k r L rt j (d.num j) (d.sp0 j)
  hSt : ∀ j, d.St j → 1 ≤ j ∧ j < L.T
  hthr : ∀ j, d.St j → (S0.thr j).isSome
  hfK : ∀ j, d.St j → ∀ q, InRange (wframe (d.sp0 j - 376#64)) 80 q → d.K j q
  hY : ∀ j, 1 ≤ j → j < L.T → ParkLayAt L rt j (d.num j) (d.sp0 j)
  harr0 : ∀ j, 1 ≤ j → j < L.T → WordAt (S0.view (arch lib Call Spawn) j) (L.p + BitVec.ofNat 64 576) 8 L.wp.toNat
  hcT : ∀ j, 1 ≤ j → j < L.T → ∀ q, InRange (Start.blockOf (L.tb j) (addrOf currentDtpoffLabel)) 8 q →
    InRange (L.tls j).1 (L.tls j).2 q
  starts : ∀ i, d.St i → StartAt0 lib Call Spawn rt L S0 i
  fenced : BufFenced (S0.buf 0)
  buf0 : ∀ e ∈ (S0.buf 0).flatten, ∀ x ∈ e.bytes, X64.Mine L H x.1
  /-- The x86 instance of the invariant at this site (`X64Inst`). -/
  inst : X64Inst lib Call Spawn L d.cls d.site out (x64Lg Call L d.site)
  /-- The pool's legal state at `S0` (`Gen.PoolOk`): the end state of the window before, by `Gen.legal_next`. -/
  legal0 : Gen.PoolOk (arch lib Call Spawn) x64Rd d.cls d.site d.st S0
  /-- The idle facts at `S0` (`IdleAt`), handed on with the legal state by the window before. -/
  idle0 : IdleAt L d.σ d.tbs d.off d.lines (S0.view (arch lib Call Spawn) 0)

/-! ## What the invariant's proof gives -/

/-- **What the invariant's proof gives of `Inv`**, for `DrainEnds`' parameters:

- of states: `S0` is in `Inv`; every move (a step or a flush of any thread) from a state of `Inv` at which no thread
  stands at an end of the process keeps `Inv` (`move`; a panic is no such end: the claims' obligations exclude it, so
  `Inv` holds through one); at each state of `Inv` each running thread with an empty buffer can step or stands at a
  stop (`safe`); thread 0 at `out` is in `I`, the wait over, with `Post` of its view (`out`); thread 0 is at no place of
  `A` (`avoid`);
- of runs, what a state invariant does not give: in each fair run thread 0 reaches `out` or a thread ends the process
  (`live`: the end of the wait, `Run.Fair`'s work); after thread 0's first arrival at `out`, up to the next opening and
  the first stop, the others keep off its bytes (`keep`: `KeepMine` speaks of the steps after `out`, where thread 0 runs
  code of no site); every run from `S0` is atomic and off the library at EVERY moment (`runs`: `DrainEnds` asks it of
  the whole run, past `out` and past a stop, where no invariant of this site speaks). -/
structure InvProps (rt : Runtime) (L : PoolLayout) (S0 : Sys MachineState DataMem Ent G) (out : Int64)
    (I : MachineState → Prop) (Post : DataMem → Prop) (H : List (BitVec 64 × Nat)) (A : List Int64)
    (Inv : Sys MachineState DataMem Ent G → Prop) : Prop where
  start : Inv S0
  move : ∀ S S' i, Inv S → NoStop (EndStop lib) S →
    (Step (arch lib Call Spawn) i S S' ∨ Flush (arch lib Call Spawn) i S S') → Inv S'
  safe : ∀ S, Inv S → ∀ i t, S.thr i = some t → t.mode = .run → S.buf i = [] →
    (∃ S', Step (arch lib Call Spawn) i S S') ∨ EndStop lib t.st ∨ PanicStop lib t.st
  atOut : ∀ S t, Inv S → S.thr 0 = some t → t.st.pc = out →
    I (view t.st (S.view (arch lib Call Spawn) 0)) ∧
      (∃ j < entryClosed, Waited L.p j (S.view (arch lib Call Spawn) 0)) ∧ Post (S.view (arch lib Call Spawn) 0)
  avoid : ∀ S t, Inv S → S.thr 0 = some t → t.st.pc ∉ A
  live : ∀ r : Run (arch lib Call Spawn), r.s 0 = S0 → r.Fair → ∃ n,
    (∃ t, (r.s n).thr 0 = some t ∧ t.st.pc = out) ∨ ∃ i t, (r.s n).thr i = some t ∧ EndStop lib t.st
  keep : ∀ r : Run (arch lib Call Spawn), r.s 0 = S0 → ∀ n,
    (∀ k < n, ∀ t, (r.s k).thr 0 = some t → t.st.pc ≠ out) → (∃ t, (r.s n).thr 0 = some t ∧ t.st.pc = out) →
    Inv (r.s n) → ∀ k, n ≤ k → (∀ j, n ≤ j → j ≤ k → ¬ Opens L (r.s j)) →
    (∀ j, n ≤ j → j < k → NoStop (fun l ↦ EndStop lib l ∨ PanicStop lib l) (r.s j)) →
    KeepMine lib Call Spawn L H r n k
  runs : ∀ r : Run (arch lib Call Spawn), r.s 0 = S0 → Atomic lib Call Spawn r ∧ LibOff lib Call Spawn r

/-- **The invariant's theorem** (stated, not proved; the general proof's goal): for every site meeting `SitePrem`,
under `DrainEnds`' own four hypotheses, some invariant of the states has `InvProps`. -/
def PoolInvThm : Prop :=
  ∀ (rt : Runtime) (L : PoolLayout) (S0 : Sys MachineState DataMem Ent G) (out : Int64) (I : MachineState → Prop)
    (Post : DataMem → Prop) (H : List (BitVec 64 × Nat)) (A : List Int64) (d : SiteData (G := G)),
    SitePrem lib Call Spawn rt L S0 out I Post H A d →
    ThreadsAt lib Call Spawn L S0 → LibModel rt Call lib L.errnoOff → OwnApart Call (ThreadsOwn L) →
    SpawnOk Call Spawn rt L →
    ∃ Inv, InvProps lib Call Spawn rt L S0 out I Post H A Inv

/-! ## `DrainEnds` from the invariant's theorem -/

variable {lib Call Spawn}

/-- The invariant along a run, up to a moment before which no thread ends the process. -/
theorem inv_run {rt : Runtime} {L : PoolLayout} {S0 : Sys MachineState DataMem Ent G} {out : Int64}
    {I : MachineState → Prop} {Post : DataMem → Prop} {H : List (BitVec 64 × Nat)} {A : List Int64}
    {Inv : Sys MachineState DataMem Ent G → Prop} (hI : InvProps lib Call Spawn rt L S0 out I Post H A Inv)
    {r : Run (arch lib Call Spawn)} (h0 : r.s 0 = S0) {n : Nat} (hn : ∀ k < n, NoStop (EndStop lib) (r.s k)) :
    ∀ k ≤ n, Inv (r.s k) := by
  intro k
  induction k with
  | zero => intro _; rw [h0]; exact hI.start
  | succ k ih =>
    intro hk
    have hk' := ih (by omega)
    rcases r.next k with hs | hf | ⟨-, -, he⟩
    · exact hI.move _ _ _ hk' (hn k (by omega)) (.inl hs)
    · exact hI.move _ _ _ hk' (hn k (by omega)) (.inr hf)
    · rw [he]; exact hk'

/-- The invariant at every state reached before the first stop. -/
theorem inv_reachPre {rt : Runtime} {L : PoolLayout} {S0 : Sys MachineState DataMem Ent G} {out : Int64}
    {I : MachineState → Prop} {Post : DataMem → Prop} {H : List (BitVec 64 × Nat)} {A : List Int64}
    {Inv : Sys MachineState DataMem Ent G → Prop} (hI : InvProps lib Call Spawn rt L S0 out I Post H A Inv)
    {S : Sys MachineState DataMem Ent G}
    (h : ReachPre (arch lib Call Spawn) (fun l ↦ EndStop lib l ∨ PanicStop lib l) S0 S) : Inv S := by
  induction h with
  | refl => exact hI.start
  | tail i _ hns hs ih => exact hI.move _ _ i ih (fun j t ht h' ↦ hns j t ht (.inl h')) (.inl hs)
  | flush i _ hns hf ih => exact hI.move _ _ i ih (fun j t ht h' ↦ hns j t ht (.inl h')) (.inr hf)

open Classical in
/-- **`DrainEnds` (trusted, unchanged) from the invariant's theorem**, for every site meeting `SitePrem`. -/
theorem drainEnds_of_inv (hthm : PoolInvThm lib Call Spawn) {rt : Runtime} {L : PoolLayout}
    {S0 : Sys MachineState DataMem Ent G} {out : Int64} {I : MachineState → Prop} {Post : DataMem → Prop}
    {H : List (BitVec 64 × Nat)} {A : List Int64} {d : SiteData (G := G)}
    (hp : SitePrem lib Call Spawn rt L S0 out I Post H A d) : DrainEnds lib Call Spawn rt L S0 out I Post H A := by
  intro hTA hLM hOA hSO
  obtain ⟨Inv, hI⟩ := hthm rt L S0 out I Post H A d hp hTA hLM hOA hSO
  refine ⟨hI.runs, fun S hS i t ht hr hb ↦ hI.safe S (inv_reachPre hI hS) i t ht hr hb, fun r h0 hf ↦ ?_⟩
  let E : Nat → Prop := fun n ↦
    (∃ t, (r.s n).thr 0 = some t ∧ t.st.pc = out) ∨ ∃ i t, (r.s n).thr i = some t ∧ EndStop lib t.st
  have hex : ∃ n, E n := hI.live r h0 hf
  let n := Nat.find hex
  have hn : E n := Nat.find_spec hex
  have hmin : ∀ k < n, ¬ E k := fun k hk ↦ Nat.find_min hex hk
  have hns : ∀ k < n, NoStop (EndStop lib) (r.s k) := fun k hk i t ht he ↦ hmin k hk (.inr ⟨i, t, ht, he⟩)
  have hinv := inv_run hI h0 hns
  refine ⟨n, fun k hk t ht ho ↦ hmin k hk (.inl ⟨t, ht, ho⟩), fun k hk t ht ↦ hI.avoid _ t (hinv k hk) ht, ?_⟩
  by_cases ho : ∃ t, (r.s n).thr 0 = some t ∧ t.st.pc = out
  · obtain ⟨t, ht, hpc⟩ := ho
    refine .inl ⟨⟨t, ht, hpc⟩, ⟨t, ht, hI.atOut _ t (hinv n le_rfl) ht hpc⟩, fun k hk hop hst ↦ ?_⟩
    exact hI.keep r h0 n (fun k hk t' ht' ho' ↦ hmin k hk (.inl ⟨t', ht', ho'⟩)) ⟨t, ht, hpc⟩ (hinv n le_rfl) k hk
      hop hst
  · rcases hn with h | h
    · exact absurd h ho
    · exact .inr h

end

end ProverAsm.Threads.Inv
