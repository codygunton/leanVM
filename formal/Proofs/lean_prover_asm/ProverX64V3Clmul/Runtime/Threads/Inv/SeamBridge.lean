import ProverX64V3Clmul.Runtime.Threads.Inv.Shape
import ProverAsm.Runtime.X64.MaskedCall

/-!
# S3: the seam's bridge theorem, its statement (the invariant route)

The plan owner's ruling S3: before any file moves for the seam, the theorem that derives the pool's contract from the
window. This file states it:

- the seam's DRAFT text (SEAM-TRUSTED §1–2 as re-based on main's `DrainStop`, `short` and `Host.because`; nothing here
  is trusted yet): the opening store (`openingBase`, `AtOpening`), and the primed contract `DrainSpecMachine'`: its
  premises at the REAL opening `oᵣ` (thread 0's facts, the site's code `QuietOpen'`/`QuietWait'`, the idle facts given
  to the claims), its end in §2d's ANSWER form at the PLACEMENT `strip oᵣ` (`relocSt fd`);
- the seam's answers DEFINED from the thread model (`SeamAns`, S3-BREAK B1/B3): at a placement, the relocated window
  answers (`WinAns`) of the real openings with that strip: thread 0's state at its FIRST arrival at `out` (as
  `WinConcl.atOut`) or a thread's state at the first stop, never a later state;
- `seamAns_nonempty` (proved, the acceptance): at a real opening that a run reaches, with a fair run through that
  prefix (`FairRunFrom`, B4), there is an answer;
- `Owed`: what the window does not give, one field per gap;
- `bridge`: `WinAt` (every run from a real site meets `WinConcl`) → `Owed` → `DrainSpecMachine'` at `SeamAns`;
  `bridge_exit`: the same at P.08's masked host `exitHost A` for every stack of `ThreadsPassNoExit.drain`'s range,
  through `RunMask` (a masked run is a run of the host, by `passNoExit`).
-/

namespace ProverAsm.Threads.Inv.Seam

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64 ProverX64V3Clmul.Pool
open ProverAsm.Threads.Pool ProverAsm.Threads.Site ProverAsm.Threads.Inv

/-! ## The seam's draft text -/

/-- **The base register of an opening store** `movq $0, 256(%r)`, `r` not RSP, no index: `Pool::entry`'s store that
opens a dispatch (SEAM-TRUSTED §1's `isOpening` and `BaseOf` in one). -/
def openingBase : Instr → Option Reg64
  | .regular _ .W64 (.mov (.mem ⟨some (.reg r), none, .int64 256, none⟩) (.imm (.int64 0))) =>
    if r = .rsp then none else some r
  | _ => none

/-- **`o` stands at an opening of the pool at `p`**: the directive at `o.pc` is an opening store whose base holds `p`. -/
def AtOpening [Host] (p : BitVec 64) (o : MachineState) : Prop :=
  ∃ k i r, Host.prog[k]? = some (.instr i) ∧ Host.addrOf k = o.pc ∧ openingBase i = some r ∧ reg o.data r = p

/-- **The idle facts** the contract gives the claims (§2b), of the memory `m` they start from. -/
def IdleFacts [Host] (p wp : BitVec 64) (σ : RtState) (T : Nat) (tbs : Nat → BitVec 64) (off : Nat)
    (lines : Nat → BitVec 64 × Nat) (m : DataMem) : Prop :=
  TlsScratch σ T tbs off lines m ∧ PoolLive σ p wp T m ∧ StartReady σ T tbs m ∧ WorkerIdsSet T wp tbs m ∧
    ∀ i < T, WordAt m (onceAddr wp i) 4 0 → Mapped m (threadOf m wp i + BitVec.ofNat 64 threadParker) 4

/-- **`PoolThere`, thread 0's part** (§2a): addresses and off-ness; the array's pointer, `PoolLive`, `StartReady`,
`WorkerIdsOk`/`Set` leave (the first is `IdleBytes`', the rest §2b's). -/
structure PoolThere0 [Host] (S T : Nat) (tbs : Nat → BitVec 64) (off : Nat) (cell : BitVec 64) (σ : RtState)
    (lines : Nat → BitVec 64 × Nat) (job : Job) (wp : BitVec 64) (m : MachineData) : Prop where
  two : 2 ≤ T
  align : (reg m .rdi).toNat % 128 = 0
  len : WordAt m.dmem (reg m .rdi + BitVec.ofNat 64 poolWorkersLen) 8 T
  made : ∀ i, 0 < i → i < T → σ.tls i ≠ 0
  far : ∀ q, PoolMem (reg m .rdi) wp T m.dmem q ∨ DispatchStatics cell q ∨ InRange (addrOf globalPanicCountLabel) 8 q ∨
      LateMem σ T tbs q ∨ ThreadRo q →
    OffRt σ T tbs off lines q ∧ ¬ scratchRet m (S + drainFrame) q
  apart : ∀ q, PoolMem (reg m .rdi) wp T m.dmem q → ¬ DispatchStatics cell q ∧ ¬ InRange (addrOf globalPanicCountLabel) 8 q
  late : LateOff σ (reg m .rdi) wp T tbs cell
  ro : ∀ q, ThreadRo q → ¬ PoolMem (reg m .rdi) wp T m.dmem q ∧ ¬ LateMem σ T tbs q
  vtable : ∀ q, InRange (job.vtable + BitVec.ofNat 64 vtableCall) 8 q →
    ¬ σ.own q ∧ (∀ i < T, ¬ InScratch (scratchCell (tbs i) off) (lines i) q) ∧ ¬ scratchRet m (S + drainFrame) q ∧
      ¬ PoolMem (reg m .rdi) wp T m.dmem q ∧ ¬ LateMem σ T tbs q

/-- **What the primed contract still asks of the site at `o`** (§2a): thread 0's bytes and the addresses. Worker 0's
scratch is `TlsScratch` at one worker. The site's code is `QuietOpen'` and `QuietWait'` (below); `AtOpening` names
the opening store. -/
structure DrainPre' [Host] (rt : Runtime) (S : Nat) (cell : BitVec 64) (off T : Nat) (job : Job) (c : Nat)
    (σ : RtState) (tbs : Nat → BitVec 64) (lines : Nat → BitVec 64 × Nat) (wp : BitVec 64) (o : MachineState)
    (m : MachineData) (stop : Prop → MachineState → Prop) : Prop where
  pre : DrainPre S T job cell c 0 m
  hcell : cell = tbs 0 + addrOf workerIdDtpoffLabel
  hrt : RtAt rt σ m.dmem
  tls0 : TlsScratch σ 1 tbs off lines m.dmem
  got : CellsGot T tbs off
  ret : ∀ p, scratchRet m (S + drainFrame) p → OffRt σ T tbs off lines p
  pool : PoolThere0 S T tbs off cell σ lines job wp m
  room : CounterRoom T job.tasks c
  exited : WordAt m.dmem (reg m .rdi + BitVec.ofNat 64 poolExited) 8 0
  opening : AtOpening (reg m .rdi) o
  stops : ∀ short, StopsOk (stop short)

/-- **The job is safe** (§2b): `DrainSpecMachine`'s clause, with the idle facts given of the claims' memory. -/
def JobSafe' [Host] (rt : Runtime) (S T : Nat) (job : Job) (cell : BitVec 64) (c : Nat) (σ : RtState)
    (tbs : Nat → BitVec 64) (off : Nat) (lines : Nat → BitVec 64 × Nat) (wp : BitVec 64) (m : MachineData)
    (slot priv : BitVec 64 → Prop) (stop : Prop → MachineState → Prop) (Post : Ghost → DataMem → Prop) : Prop :=
  ∀ (short : Prop) stk mem, Placed S T stk σ m mem → IdleFacts (reg m .rdi) wp σ T tbs off lines mem →
    let D : Disp := ⟨rt, S, T, tbs, off, job, cell, σ, lines, c, m, stk, mem, fun w ↦ tbs w + addrOf workerIdDtpoffLabel,
      WorkerIdsOk S T tbs off cell σ lines m, slot, priv, stop short⟩
    D.SlotsOk ∧ ∃ (X : Type) (Inv : X → Conf → Prop) (fp : X → Conf → Nat → Foot),
      @Safe (Host.because short) D (fun γ M ↦ ∀ j < entryClosed, ∀ d, EndMem S T stk m j M d →
        ∀ σ' d', Late rt T wp tbs γ.rt d σ' d' → Post { γ with rt := σ' } d') X Inv fp

/-- **`QuietOpen`, primed**: `QuietOpen` field by field, minus the facts of the entry word (§2c). Dropped: `shut`
(the entry word closed at `o`). Changed: `opens` loses its conjunct `WordAt … poolEntry 8 0` (the store's value);
it keeps the step from `o` into `J`, writing only the entry word. Unchanged: `same`, `mapped`, `woken` (`m` is the
sequential view at `o`), `others`, `quiet` (the site's code to `drain`'s call, `J`, `μ`, `slot`, `priv`), `last`. -/
structure QuietOpen' [Kraken.Labels] (exe : Executable) (rt : Runtime) (S T : Nat) (wp : BitVec 64) (σ : RtState)
    (slot priv : BitVec 64 → Prop) (o : MachineState) (m : MachineData) (J : MachineState → Prop)
    (μ : MachineState → Nat) : Prop where
  opens : step1In exe (fun _ ↦ False) (InRange (reg m .rdi + BitVec.ofNat 64 poolEntry) 8) o J
  same : ∀ q, ¬ priv q → ¬ scratchRet m (S + drainFrame) q → ¬ InRange (reg m .rdi) 8 q →
    ¬ InRange (reg m .rdi + BitVec.ofNat 64 poolEntry) 8 q → (∀ i, 0 < i → i < T → WordAt o.data.dmem (onceAddr wp i) 4 0 →
      ¬ InRange (parkerOf o.data.dmem wp i) 4 q) → m.dmem.get? q = o.data.dmem.get? q
  mapped : ∀ q, (m.dmem.get? q).isSome → (o.data.dmem.get? q).isSome
  woken : Woken T wp σ.thr m.dmem o.data.dmem
  others : ∀ st d, J st → OthersOpen T (reg m .rdi) wp σ.thr (rspOf m) (fun q ↦ slot q ∨ priv q ∨ scratchRet m (S + drainFrame) q ∨
    InRange (reg m .rdi) 8 q ∨ InRange (reg m .rdi + BitVec.ofNat 64 poolWorkers) 16 q ∨ ¬ GotApart q 1) st.data.dmem d →
    J ⟨{ st.data with dmem := d }, st.pc⟩ ∧ μ ⟨{ st.data with dmem := d }, st.pc⟩ ≤ μ st
  quiet : ∀ st, J st →
    (st.pc = Kraken.label! drainLabel ∧ rspOf st.data = rspOf m ∧ reg st.data .rdi = reg m .rdi) ∨
    (∃ a : BitVec 64 × Nat, (∃ i < T, a = (wp + BitVec.ofNat 64 (workerBytes * i + workerThread), 8) ∨ a = (onceAddr wp i, 4) ∨
        a = (wp + BitVec.ofNat 64 (workerBytes * i + workerParked), 1)) ∧
      step1In exe (fun q ↦ slot q ∨ priv q ∨ InRange (reg m .rdi + BitVec.ofNat 64 poolWorkers) 16 q ∨ ¬ GotApart q 1 ∨ InRange a.1 a.2 q)
        (fun q ↦ priv q ∨ InRange (rspOf m) 8 q) st fun st' ↦ J st' ∧ μ st' < μ st) ∨
    (∃ a : BitVec 64 × Nat, (a = (reg m .rdi, 8) ∨ ∃ i, 0 < i ∧ i < T ∧ WordAt st.data.dmem (onceAddr wp i) 4 0 ∧
        a = (parkerOf st.data.dmem wp i, 4)) ∧
      AtomicAt exe [a] st ∧ step1In exe (InRange a.1 a.2) (InRange a.1 a.2) st fun st' ↦ J st' ∧ μ st' < μ st) ∨
    ∃ S', rt.budget ≤ S' ∧ S' ≤ S + drainFrame ∧ rspOf st.data = rspOf m ∧ st.pc = Kraken.label! "syscall" ∧ FutexWakePre S' st.data ∧ CallRule st.data ∧
      ∀ st', RetOf (fun m m' ↦ NoEffectPost S' m m' ∧ m'.df = false) st.data st' → J st' ∧ μ st' < μ st
  last : ∀ st, J st → st.pc = Kraken.label! drainLabel → rspOf st.data = rspOf m → reg st.data .rdi = reg m .rdi → st.data.df = false ∧
    ∀ q, priv q ∨ InRange (rspOf m) 8 q ∨ InRange (reg m .rdi) 8 q → st.data.dmem.get? q = m.dmem.get? q

/-- **`QuietWait`, primed**: `QuietWait` field by field, minus the wait's end (§2c). Dropped: `ends` (once all that
joined have left, the site reaches `out` with the wait over: the window's `live`). Unchanged: `enter`, `others`,
`quiet` (the wait's code, `J`, `I`, `slot`, `out`). -/
structure QuietWait' [Kraken.Labels] (exe : Executable) (p : BitVec 64) (slot : BitVec 64 → Prop) (m : MachineData)
    (J : MachineState → Prop) (out : Int64) (I : MachineState → Prop) : Prop where
  enter : ∀ st₀ st, J st₀ → st₀.pc = Kraken.label! drainLabel → rspOf st₀.data = rspOf m → reg st₀.data .rdi = p →
    st.pc = retOf m → rspOf st.data = rspOf m + 8#64 →
    (∀ g, calleeSaved g = true → st.data.regs.get64 g = st₀.data.regs.get64 g) → st.data.df = false →
    (∀ q, slot q → st.data.dmem.get? q = m.dmem.get? q) → (∀ q, Counts p q → (st.data.dmem.get? q).isSome) →
    (∃ k < entryClosed, WordAt st.data.dmem (p + BitVec.ofNat 64 poolEntry) 8 k) → I st
  others : ∀ st d, I st → OthersWait p slot st.data.dmem d → I ⟨{ st.data with dmem := d }, st.pc⟩
  quiet : ∀ st, I st → (st.pc = out ∧ ∃ j, Waited p j st.data.dmem) ∨ step1In exe slot (fun _ ↦ False) st I ∨
    AtomicAt exe [(p + BitVec.ofNat 64 poolEntry, 8), (p + BitVec.ofNat 64 poolExited, 8)] st ∧
    step1In exe (Counts p) (InRange (p + BitVec.ofNat 64 poolEntry) 8) st fun st' ↦ I st' ∧
      ∀ v, WordAt st.data.dmem (p + BitVec.ofNat 64 poolEntry) 8 v →
        WordAt st'.data.dmem (p + BitVec.ofNat 64 poolEntry) 8 v ∨
          v < entryClosed ∧ WordAt st'.data.dmem (p + BitVec.ofNat 64 poolEntry) 8 (entryClosed + v)

/-! ## Two states: the real opening `oᵣ` and its placement `strip oᵣ` -/

/-- **A state with its memory relocated by `fd`** (the seam's strip: the placement keeps thread 0's bytes and the
fake bytes, a-altlib's `stripOf`, and unmaps the rest; round 9's `relocSt`). -/
abbrev relocSt (fd : DataMem → DataMem) (st : MachineState) : MachineState :=
  ⟨{ st.data with dmem := fd st.data.dmem }, st.pc⟩

/-- The contract's data, as one predicate's arguments: `T job c σ tbs lines Post slot out priv I stop wp o m J μ`,
`o` the REAL opening. -/
abbrev CtxT : Type :=
  Nat → Job → Nat → RtState → (Nat → BitVec 64) → (Nat → BitVec 64 × Nat) → (Ghost → DataMem → Prop) →
    (BitVec 64 → Prop) → Int64 → (BitVec 64 → Prop) → (MachineState → Prop) → (Prop → MachineState → Prop) →
    BitVec 64 → MachineState → MachineData → (MachineState → Prop) → (MachineState → Nat) → Prop

/-- **The primed contract's premises at the real opening `oᵣ`**: §2a, the site's code (`QuietOpen'`,
`QuietWait'`, of `oᵣ`, where the pool's words are mapped), §2b. -/
def ContractAt [Host] (rt : Runtime) (S : Nat) (cell : BitVec 64) (off : Nat) : CtxT :=
  fun T job c σ tbs lines Post slot out priv I stop wp oᵣ m J μ ↦
    DrainPre' rt S cell off T job c σ tbs lines wp oᵣ m stop ∧ QuietOpen' Host.exe rt S T wp σ slot priv oᵣ m J μ ∧
      QuietWait' Host.exe (reg m .rdi) slot m J out I ∧ JobSafe' rt S T job cell c σ tbs off lines wp m slot priv stop Post

/-- **The primed contract** (§2d, the ANSWER form, at the placement): for a real opening `oᵣ` meeting the premises,
each answer `t` of the seam's library at the placement `strip oᵣ` is a stop the claims may reach, or at `out`, the
strip of a real state in `I`, with `Post` of its memory. `Waited` leaves the end. -/
def DrainSpecMachine' [Host] (fd : DataMem → DataMem) (Ans : MachineState → MachineState → Prop) (rt : Runtime)
    (S : Nat) (cell : BitVec 64) (off : Nat) : Prop :=
  ∀ T job c σ tbs lines Post slot out priv I stop wp oᵣ m J μ,
    ContractAt rt S cell off T job c σ tbs lines Post slot out priv I stop wp oᵣ m J μ →
    ∀ t, Ans (relocSt fd oᵣ) t →
      DrainStop stop t ∨ t.pc = out ∧ (∃ tᵣ, t = relocSt fd tᵣ ∧ I tᵣ) ∧ ∃ γ, Post γ t.data.dmem

/-! ## The seam's answers, DEFINED from the thread model -/

section
variable [Host] (lib : Int64 → Prop) {G : Type} (Call : LibCalls G)
  (Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop)

/-- **A site of the window**: `WinConcl`'s parameters. -/
structure SeamSite where
  L : PoolLayout
  S0 : Sys MachineState DataMem Ent G
  out : Int64
  I : MachineState → Prop
  Post : DataMem → Prop
  H : List (BitVec 64 × Nat)
  A : List Int64
  d : SiteData (G := G)
  B : Int64 → Prop

/-- **The window at the real sites** `Real`: every run from a real site's `S0` meets `WinConcl` (what `Window` gives
of a site meeting `SitePrem`). -/
def WinAt (rt : Runtime) (Real : SeamSite (G := G) → Prop) : Prop :=
  ∀ w, Real w → ∀ r : Run (arch lib Call Spawn), r.s 0 = w.S0 →
    WinConcl lib Call Spawn rt w.L w.S0 w.out w.I w.Post w.H w.A w.d w.B r

/-- **A run of the real host passes the real opening `oᵣ` and the window has not ended by `n`**: `r` runs from the
real site `w`'s `S0`; thread 0 stands at `oᵣ` (with its view as memory) at `k ≤ n`; thread 0 is at `out` at no
moment before `n`, and no thread at a stop. -/
def PassesAt (Real : SeamSite (G := G) → Prop) (w : SeamSite (G := G)) (r : Run (arch lib Call Spawn))
    (oᵣ : MachineState) (k n : Nat) : Prop :=
  Real w ∧ r.s 0 = w.S0 ∧ k ≤ n ∧
    (∃ t₀, (r.s k).thr 0 = some t₀ ∧ view t₀.st ((r.s k).view (arch lib Call Spawn) 0) = oᵣ) ∧
    NotOut lib Call Spawn r w.out 0 n ∧ NoStopTo lib Call Spawn r n

/-- **The window's end at `n`**: thread 0's state at `out` with its view, or a thread's state at a stop with its view
and `oᵣ`'s FS base (`HostLib.fs`). -/
def EndAt (w : SeamSite (G := G)) (r : Run (arch lib Call Spawn)) (oᵣ : MachineState) (n : Nat)
    (tᵣ : MachineState) : Prop :=
  (∃ t', (r.s n).thr 0 = some t' ∧ t'.st.pc = w.out ∧ tᵣ = view t'.st ((r.s n).view (arch lib Call Spawn) 0)) ∨
    ∃ i t', (r.s n).thr i = some t' ∧ (EndStop lib t'.st ∨ PanicStop lib t'.st) ∧
      tᵣ = ⟨{ t'.st.data with dmem := (r.s n).view (arch lib Call Spawn) i, fsBase := oᵣ.data.fsBase }, t'.st.pc⟩

/-- **The window's answers at the real opening `oᵣ`**: at the moment `n` that ends the window after thread 0
passed `oᵣ`, thread 0's state at its FIRST arrival at `out`, or a thread's at the first stop. Never a later state:
`PassesAt` has no arrival and no stop before `n`. -/
def WinAns (Real : SeamSite (G := G) → Prop) (oᵣ tᵣ : MachineState) : Prop :=
  ∃ w r k n, PassesAt lib Call Spawn Real w r oᵣ k n ∧ EndAt lib Call Spawn w r oᵣ n tᵣ

/-- **The seam library's answers, DEFINED** (ruling after S3-BREAK): at a placement `o`, the relocated window answers
of every real opening `oᵣ` whose strip is `o`. No premise relates them: the seam host's `ans` is this. -/
def SeamAns (fd : DataMem → DataMem) (Real : SeamSite (G := G) → Prop) (o t : MachineState) : Prop :=
  ∃ oᵣ tᵣ, relocSt fd oᵣ = o ∧ WinAns lib Call Spawn Real oᵣ tᵣ ∧ t = relocSt fd tᵣ

/-- **The gaps**: what the window's conclusion does not give the primed contract. `CA` is the contract's premises at
its host at the real opening `oᵣ`; the window's run passes another real opening `oᵣ'` with the same strip
(G-strip: the contract was met at `oᵣ`, the run is from `oᵣ'`; they agree on thread 0's bytes and the fake bytes
only). Each field is asked at the window's end `n` of that run. -/
structure Owed (fd : DataMem → DataMem) (CA : CtxT) (DS : (Prop → MachineState → Prop) → MachineState → Prop)
    (Real : SeamSite (G := G) → Prop) : Prop where
  /-- G1: the contract's `out` is the window's (the exit table, ruling (a1), against `SitePrem.outEq`). -/
  out : ∀ T job c σ tbs lines Post slot out priv I stop wp oᵣ m J μ oᵣ' w r k n,
    CA T job c σ tbs lines Post slot out priv I stop wp oᵣ m J μ → relocSt fd oᵣ' = relocSt fd oᵣ →
    PassesAt lib Call Spawn Real w r oᵣ' k n → w.out = out
  /-- G1 with G-strip: at thread 0's first arrival at `out`, its state is in the contract's `I`: thread 0 ran
  `QuietOpen'`'s `J` and `QuietWait'`'s `I` from `oᵣ'`, the others' writes being `OthersOpen`, then `OthersWait`. -/
  inv : ∀ T job c σ tbs lines Post slot out priv I stop wp oᵣ m J μ oᵣ' w r k n,
    CA T job c σ tbs lines Post slot out priv I stop wp oᵣ m J μ → relocSt fd oᵣ' = relocSt fd oᵣ →
    PassesAt lib Call Spawn Real w r oᵣ' k n →
    ∀ t, (r.s n).thr 0 = some t → t.st.pc = w.out → I (view t.st ((r.s n).view (arch lib Call Spawn) 0))
  /-- G2 with G-strip: there, the window's `Post` (`ClaimsPost`, `SitePrem.PostEq`) gives the job's `Post` of the
  stripped memory for some ghost; the job's `Safe` (`JobSafe'`) must give its claims' `ClaimsGo` form. -/
  post : ∀ T job c σ tbs lines Post slot out priv I stop wp oᵣ m J μ oᵣ' w r k n,
    CA T job c σ tbs lines Post slot out priv I stop wp oᵣ m J μ → relocSt fd oᵣ' = relocSt fd oᵣ →
    PassesAt lib Call Spawn Real w r oᵣ' k n →
    ∀ t, (r.s n).thr 0 = some t → t.st.pc = w.out → w.Post ((r.s n).view (arch lib Call Spawn) 0) →
      ∃ γ, Post γ (fd ((r.s n).view (arch lib Call Spawn) 0))
  /-- G3 (stop sets): a thread at the window's first stop is, stripped, at a stop the claims may reach, with
  `short → Host.refuses` (`RealB2` rules out the start's and the keys' stops). -/
  stop : ∀ T job c σ tbs lines Post slot out priv I stop wp oᵣ m J μ oᵣ' w r k n,
    CA T job c σ tbs lines Post slot out priv I stop wp oᵣ m J μ → relocSt fd oᵣ' = relocSt fd oᵣ →
    PassesAt lib Call Spawn Real w r oᵣ' k n →
    ∀ i t, (r.s n).thr i = some t → EndStop lib t.st ∨ PanicStop lib t.st →
      let d := (r.s n).view (arch lib Call Spawn) i
      DS stop (relocSt fd ⟨{ t.st.data with dmem := d, fsBase := oᵣ'.data.fsBase }, t.st.pc⟩)

/-! ### The stops (G3): LateStartFails stays (the plan owner's ruling (b2)) -/

/-- **A key call of a thread's start returned an error**: the thread stands where std reports a failed
`pthread_setspecific` or `pthread_key_delete`, or prints one of its two messages on keys after `pthread_key_create`
(`Spawn.StartRefused`'s first two arms; its third, `LibAbort`, is a refused request, `StartRequestsAnswered`). -/
def KeyRefused (st : MachineState) : Prop :=
  st.pc = Kraken.label! ProverAsm.Runtime.Spawn.keyFailLabel ∨
    st.pc = Kraken.label! ProverAsm.Runtime.Spawn.stderrFmtLabel ∧
      (reg st.data .rsi = addrOf ProverAsm.Runtime.Spawn.noKeysMessageLabel ∨
        reg st.data .rsi = addrOf ProverAsm.Runtime.Spawn.zeroKeyMessageLabel)

/-- **LateStartFails, in `TCB-runtime.md`'s words**, up to the moment `n` of the run `r`: no key call of a worker's
start returns an error (`KeyRefused`), and each worker's own words hold what the setup or the worker wrote (`Words i`:
`ID`, the record's counts and name, `SPAWN_HOOKS` with no hook, the entry's `Once` word; `CURRENT` is not among
them). An assumption, as today; `Words` is its list, named by the caller. -/
def NoLateFail (Words : Nat → Sys MachineState DataMem Ent G → Prop) (r : Run (arch lib Call Spawn)) (n : Nat) :
    Prop :=
  ∀ j ≤ n, (∀ i t, (r.s j).thr i = some t → ¬ KeyRefused t.st) ∧ ∀ i, 0 < i → Words i (r.s j)

/-- **The start's requests are answered** (an OPEN named premise, not in LateStartFails), up to `n`: every thread
that stands at a stop (`EndStop`, `PanicStop`) stands at a stop of the site's claims (`d.stop`) or at a key
refusal. It rules out what a refused request of a worker's start leads to: glibc's `abort` when `calloc` gives no
destructor record (`DtorNoMemory`, `FatalStop`, `LibAbort`), std's abort on an allocation of the start, and a
worker's `PanicStop`/`AbortStop` outside the claims. Intended end (HANDOFF): a caused arm, the call and its null
answer carried by the thread model's state, under the end theorems' `Host.refuses` end. -/
def StartRequestsAnswered (w : SeamSite (G := G)) (r : Run (arch lib Call Spawn)) (n : Nat) : Prop :=
  ∀ j ≤ n, ∀ i t, (r.s j).thr i = some t → EndStop lib t.st ∨ PanicStop lib t.st → w.d.stop t.st ∨ KeyRefused t.st

/-- **The real sites, under LateStartFails and the start's answered requests** (`RealSeamB2`, now a restriction of
`Real`, not a relation to `Ans`): every run from the site meets `NoLateFail` and `StartRequestsAnswered` up to
every moment before the window's end. `Owed.stop` is then asked only at the claims' stops. -/
def RealB2 (Words : Nat → Sys MachineState DataMem Ent G → Prop) (Real : SeamSite (G := G) → Prop) : Prop :=
  ∀ w r oᵣ k n, PassesAt lib Call Spawn Real w r oᵣ k n →
    NoLateFail lib Call Spawn Words r n ∧ StartRequestsAnswered lib Call Spawn w r n

/-! ### Acceptance: at a reached real opening there IS an answer -/

/-- **A fair run extends the reached prefix** (FairWorkers' missing part, the plan owner's B4): from the site's start
through the moment `k`, some run of the real host is fair (a round-robin schedule whose steps are never stuck). -/
def FairRunFrom (w : SeamSite (G := G)) (r : Run (arch lib Call Spawn)) (k : Nat) : Prop :=
  ∃ r' : Run (arch lib Call Spawn), r'.s 0 = w.S0 ∧ r'.Fair ∧ ∀ j ≤ k, r'.s j = r.s j

variable {lib Call Spawn}

open Classical in
/-- **S3's acceptance (proved)**: at each real opening `oᵣ` that a run from a real site reaches before the window's
end, given a fair run through that prefix, the seam library has an answer at the placement `strip oᵣ`. So the seam
step at a reached opening does not hold for every `Q`. -/
theorem seamAns_nonempty {rt : Runtime} {Real : SeamSite (G := G) → Prop} (fd : DataMem → DataMem)
    (hW : WinAt lib Call Spawn rt Real) {w : SeamSite (G := G)} {r : Run (arch lib Call Spawn)} {k : Nat}
    {oᵣ : MachineState} (hw : Real w) (hat : ∃ t₀, (r.s k).thr 0 = some t₀ ∧
      view t₀.st ((r.s k).view (arch lib Call Spawn) 0) = oᵣ)
    (hno : NotOut lib Call Spawn r w.out 0 k) (hns : NoStopTo lib Call Spawn r k)
    (hf : FairRunFrom lib Call Spawn w r k) : ∃ t, SeamAns lib Call Spawn fd Real (relocSt fd oᵣ) t := by
  obtain ⟨r', h0', hfr, hsame⟩ := hf
  let E : Nat → Prop := fun n ↦ (∃ t, (r'.s n).thr 0 = some t ∧ t.st.pc = w.out) ∨
    ∃ i t, (r'.s n).thr i = some t ∧ (EndStop lib t.st ∨ PanicStop lib t.st)
  have hex : ∃ n, E n := by
    obtain ⟨n, h | ⟨i, t, ht, he⟩⟩ := (hW w hw r' h0').live hfr
    · exact ⟨n, .inl h⟩
    · exact ⟨n, .inr ⟨i, t, ht, .inl he⟩⟩
  let n := Nat.find hex
  have hn : E n := Nat.find_spec hex
  have hmin : ∀ j < n, ¬ E j := fun j hj ↦ Nat.find_min hex hj
  have hkn : k ≤ n := Nat.le_of_not_lt fun hlt ↦ by
    rcases hn with ⟨t, ht, hpc⟩ | ⟨i, t, ht, hs⟩
    · rw [hsame n (Nat.le_of_lt hlt)] at ht; exact hno n (Nat.zero_le _) hlt t ht hpc
    · rw [hsame n (Nat.le_of_lt hlt)] at ht; exact hns n hlt i t ht hs
  have hat' : ∃ t₀, (r'.s k).thr 0 = some t₀ ∧ view t₀.st ((r'.s k).view (arch lib Call Spawn) 0) = oᵣ := by
    rw [hsame k (Nat.le_refl _)]; exact hat
  have hp : PassesAt lib Call Spawn Real w r' oᵣ k n :=
    ⟨hw, h0', hkn, hat', fun j _ hj t ht hpc ↦ hmin j hj (.inl ⟨t, ht, hpc⟩),
      fun j hj i t ht hs ↦ hmin j hj (.inr ⟨i, t, ht, hs⟩)⟩
  rcases hn with ⟨t, ht, hpc⟩ | ⟨i, t, ht, hs⟩
  · exact ⟨_, oᵣ, _, rfl, ⟨w, r', k, n, hp, .inl ⟨t, ht, hpc, rfl⟩⟩, rfl⟩
  · exact ⟨_, oᵣ, _, rfl, ⟨w, r', k, n, hp, .inr ⟨i, t, ht, hs, rfl⟩⟩, rfl⟩

/-- **An answer of the seam meets the primed contract's end**, given the gaps. -/
theorem seamAns_end {rt : Runtime} {Real : SeamSite (G := G) → Prop} {fd : DataMem → DataMem} {CA : CtxT}
    {DS : (Prop → MachineState → Prop) → MachineState → Prop} (hW : WinAt lib Call Spawn rt Real)
    (hO : Owed lib Call Spawn fd CA DS Real) {T job c σ tbs lines Post slot out priv I stop wp oᵣ m J μ}
    (hC : CA T job c σ tbs lines Post slot out priv I stop wp oᵣ m J μ) {t : MachineState}
    (ht : SeamAns lib Call Spawn fd Real (relocSt fd oᵣ) t) :
    DS stop t ∨ t.pc = out ∧ (∃ tᵣ, t = relocSt fd tᵣ ∧ I tᵣ) ∧ ∃ γ, Post γ t.data.dmem := by
  obtain ⟨oᵣ', tᵣ, hrel, ⟨w, r, k, n, hp, hend⟩, rfl⟩ := ht
  rcases hend with ⟨t', ht', hpc, rfl⟩ | ⟨i, t', ht', hs, rfl⟩
  · obtain ⟨-, -, hPost⟩ := (hW w hp.1 r hp.2.1).atOut n t' hp.2.2.2.2.1 hp.2.2.2.2.2 ht' hpc
    exact .inr ⟨(hO.out _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hC hrel hp) ▸ hpc,
      ⟨_, rfl, hO.inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hC hrel hp t' ht' hpc⟩,
      hO.post _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hC hrel hp t' ht' hpc hPost⟩
  · exact .inl (hO.stop _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hC hrel hp i t' ht' hs)

end

/-! ## The bridge -/

variable {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}

/-- **S3's bridge**: with the seam's answers DEFINED as the window's (`SeamAns`), the window at the real sites and
the gaps give the primed contract at the host. -/
theorem bridge [Host] {rt : Runtime} {S : Nat} {cell : BitVec 64} {off : Nat} {fd : DataMem → DataMem}
    {Real : SeamSite (G := G) → Prop} (hW : WinAt lib Call Spawn rt Real)
    (hO : Owed lib Call Spawn fd (ContractAt rt S cell off) DrainStop Real) :
    DrainSpecMachine' fd (SeamAns lib Call Spawn fd Real) rt S cell off :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hC _ ht ↦ seamAns_end hW hO hC ht

/-- **A window answer of the masked host is one of the host**: a run of `exitHost A` up to the window's end is a run
of the host, as the host's window runs stand at no address of `A` (`WinConcl.passNoExit` at `B ⊇ A`). Provable
from `WinAt` and `B ⊇ A`; owed. -/
def RunMask (H : Host) (A : List Int64) (Real : SeamSite (G := G) → Prop) : Prop :=
  ∀ o t, @WinAns (H.mask (AtBad (· ∈ A))) lib G Call Spawn Real o t → @WinAns H lib G Call Spawn Real o t

/-- **S3's bridge at P.08's masked host**: `ThreadsPassNoExit.drain`'s content, primed, at `exitHost A` for every
stack of its range, the masked seam's answers the masked window's, through the transfer (`RunMask`). -/
theorem bridge_exit (H : Host) {rt : Runtime} {Sw : Nat} {cell : BitVec 64} {off : Nat} {fd : DataMem → DataMem}
    {A : List Int64} {Real : SeamSite (G := G) → Prop} (hW : WinAt lib Call Spawn rt Real)
    (hM : RunMask (lib := lib) (Call := Call) (Spawn := Spawn) H A Real)
    (hO : ∀ S', rt.budget ≤ S' → S' ≤ Sw → Owed lib Call Spawn fd
      (@ContractAt (H.mask (AtBad (· ∈ A))) rt S' cell off) (@DrainStop (H.mask (AtBad (· ∈ A)))) Real) :
    ∀ S', rt.budget ≤ S' → S' ≤ Sw → @DrainSpecMachine' (H.mask (AtBad (· ∈ A))) fd
      (@SeamAns (H.mask (AtBad (· ∈ A))) lib G Call Spawn fd Real) rt S' cell off :=
  fun _ h1 h2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hC _ ⟨oᵣ', tᵣ, hrel, hwa, he⟩ ↦
    seamAns_end hW (hO _ h1 h2) hC ⟨oᵣ', tᵣ, hrel, hM _ _ hwa, he⟩

end ProverAsm.Threads.Inv.Seam

