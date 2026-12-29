module

public import ProverX64V3Clmul.Execute.SegRun.Top.PassPre
public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Stack
public import ProverX64V3Clmul.Pool.FinishCall.FinCtx

/-!
# `segments::run`'s pool at one of its dispatches (x86-64)

`AtFin` and the cuts before it have the pool only as the abstract `DispatchEnv`. `AtSite` is the pool itself at a cut: the dispatch's context `PassCtx`,
for the pool at the places `PoolPlace`, and that the call's own memory is none of the pool's. With it, a call of a function that dispatches gets its
precondition `EntryOk` (`AtSite.entry`) for the call's blocks and objects.

Every clause of `AtSite` is about bytes or blocks that no step between two dispatches changes, but for the blocks that a runtime call hands out or
takes back. `SegOut.next` (the end of the segments' dispatch) gives `PassCtx` again after a dispatch.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.Runtime
open ProverAsm.Statement.Commit.X64 (Scratches PoolReady)
open ProverX64V3Clmul.Execute.ExecOnce (SegRunPre segRunRoRegions segRunFrame)
open ProverX64V3Clmul.Pool.FinishCall (SiteG FinG live_eq live_mapped linePos inScratch_regions)
open ProverX64V3Clmul.Trace.Append (InLive not_own_of_live)
open ProverX64V3Clmul.Hints (GPowHdr TableMem)

@[expose] public section

/-- **Where the pool and its threads are**: the `Pool`, its workers, `WORKER_ID`, the threads' blocks of thread-local storage, `SCRATCH`'s `@DTPOFF`; and
`drain`'s stack. None of it changes in the call once the pool is set up. -/
structure PoolPlace where
  p : BitVec 64
  wp : BitVec 64
  cell : BitVec 64
  tbs : Nat → BitVec 64
  off : Nat
  Sd : Nat

variable [Kraken.Labels]

/-- **The call's dispatch site** at memory `d`, the runtime at `σ`, the scratches' lines `l`: `segments::run`'s frame, and the stack of the call itself. -/
abbrev site (c : Ctx) (P : PoolPlace) (σ : RtState) (l : Nat → BitVec 64 × Nat) (d : DataMem) : SiteG where
  m0 := c.virt d
  S0 := c.S + segRunFrame
  R := c.R
  T := c.threads
  p := P.p
  wp := P.wp
  cell := P.cell
  tbs := P.tbs
  off := P.off
  lines := l
  σ := σ
  S := c.S + WalkMem.walkFrame
  Sd := P.Sd

/-- **The live blocks that the pool needs**: the scratches' lines and, with two threads or more, the `Pool`, its workers' array and the threads' records. -/
def SiteNeeds (F : SiteG) (b : Region) : Prop :=
  (∃ i < F.T, b = lineBlock (F.lines i)) ∨
    (2 ≤ F.T ∧ (b = (F.p, poolBytes) ∨ b = (F.wp, workerBytes * F.T) ∨
      (∃ i < F.T, WordAt F.d (onceAddr F.wp i) 4 0 ∧ b = (threadOf F.d F.wp i, threadBytes)) ∨ ∃ i, 0 < i ∧ i < F.T ∧ b = (F.σ.thr i, threadBytes)))

/-- **The image's and the dispatcher's words that no heap block holds**: the statics that a dispatch reads or a thread's start writes, `IN_TASK`, and
with two threads or more the read-only words of the threads' code. -/
def ImageWord (F : SiteG) (q : BitVec 64) : Prop :=
  Statics q ∨ InRange F.it 1 q ∨ 2 ≤ F.T ∧ (ThreadRo q ∨ ∃ l ∈ startStatics, InRange (addrOf l.1) l.2 q)

/-- A byte that no dispatch reads or writes but by its job: `Still`, and none of the words that the pool's code reads. -/
def Quiet (F : SiteG) (q : BitVec 64) : Prop := F.Still q ∧ ¬ Statics q ∧ ¬ InRange F.cell 8 q ∧ (2 ≤ F.T → ¬ ThreadRo q)

/-- `Quiet`, but for the words that the threads' code only reads. -/
def QuietRo (F : SiteG) (q : BitVec 64) : Prop := F.Still q ∧ ¬ Statics q ∧ ¬ InRange F.cell 8 q

/-- **The bytes that a dispatch may change beside its job**: `IN_TASK`, the pool's memory and what its threads write at any time, the scratches. -/
def SiteW (F : SiteG) (q : BitVec 64) : Prop :=
  InRange F.it 1 q ∨ (2 ≤ F.T ∧ (PoolMem F.p F.wp F.T F.d q ∨ LateMem F.σ F.T F.tbs q)) ∨ ∃ i < F.T, InScratch (scratchCell (F.tbs i) F.off) (F.lines i) q

/-- **A byte that a dispatch in the call may change**: one that the pool's environment writes, or one that was the runtime's, unmapped or the caller's blocks' at the entry. -/
def EnvW (c : Ctx) (q : BitVec 64) : Prop :=
  c.E.writes c.m0 q ∨ c.σ0.own q ∨ (c.m0.dmem.get? q).isNone ∨ InRegions c.bl0 q

/-- **What a dispatch may change of the pool the call may write**, beside `PoolSite`: `fit`, the pool's `SCRATCH` is at the offset of the link; `wr`, at the entry a
fact of the caller's environment, later kept: a line or a thread's record that comes later is the runtime's memory. -/
structure PoolHeld (c : Ctx) (P : PoolPlace) (σ : RtState) (l : Nat → BitVec 64 × Nat) (d : DataMem) : Prop where
  fit : ScratchDtpoff P.off
  wr : ∀ q, SiteW (site c P σ l d) q → EnvW c q

/-- **The pool at a point of `segments::run`**, from its entry on, for the call's blocks `lv`, `TABLE` at `tb`, memory `d`, the runtime at `σ`, the
scratches' lines `l`. Producers:
- `ctx`: before the segments' dispatch the pool in the caller's ready state (`PoolHome.site`); after it `SegOut.next`; from there on
  `PassCtx.move` over each call of the runtime;
- `ready`: the same (with two threads or more it is part of `ctx`);
- `image`: the loaded image and the thread's storage are no heap memory: a fact of `execute_once`'s entry, kept as a new block comes from the runtime's
  memory (`RtReach.newLive`);
- `objs`: where the caller has the result, the `Mem`, the `Run` and the steps' header: a fact of `execute_once`'s frame, kept by `Still.move`;
- `ro`: the link: `segments::run`'s read-only objects are off the pool, kept by `Still.move`. They may share bytes with what the threads' code only
  reads: the linker can make one `tls_index` for the module;
- `blks`: a block of the call was handed out while the pool's were live, so it is none of them;
- `table`: the link and the same for the blocks of `TABLE`. -/
structure PoolSite (c : Ctx) (P : PoolPlace) (σ : RtState) (l : Nat → BitVec 64 × Nat) (tb : Option GPowHdr) (lv : List Region) (d : DataMem) : Prop where
  ctx : (site c P σ l d).PassCtx c.rt
  ready : PoolReady σ c.threads P.p P.wp P.cell ⟨P.tbs, P.off, l⟩ d
  image : ∀ q, ImageWord (site c P σ l d) q → ¬ InLive σ q
  objs : ∀ q, InRegions (objRegions c) q → Quiet (site c P σ l d) q
  ro : ∀ q, InRegions segRunRoRegions q → QuietRo (site c P σ l d) q
  blks : ∀ b ∈ lv, ¬ SiteNeeds (site c P σ l d) b
  table : ∀ q, TableMem tb q → Quiet (site c P σ l d) q

/-- **The pool at a cut of `segments::run`**: `PoolSite`; the frame's word `64` has `IN_TASK`'s address, which `__tls_get_addr` gave before the
loop; and `IN_TASK` is clear (`clear`: the caller's ready state; the end of each dispatch clears it, `SegOut.it`). -/
structure AtSite (c : Ctx) (P : PoolPlace) (σ : RtState) (l : Nat → BitVec 64 × Nat) (tb : Option GPowHdr) (lv : List Region) (d : DataMem) : Prop
    extends PoolSite c P σ l tb lv d where
  inTask : WordAt d (c.R + BitVec.ofNat 64 64) 8 (site c P σ l d).it.toNat
  clear : WordAt d (site c P σ l d).it 1 0

end

public section

/-- **`finish`'s stack is the call's own.** -/
theorem stk_iff [Kraken.Labels] (c : Ctx) (d : DataMem) (q : BitVec 64) :
    Pool.FinishCall.stk c.R (c.S + WalkMem.walkFrame) q ↔ scratchRet (c.virt d) (c.S + segRunFrame) q := by
  have e : c.R - BitVec.ofNat 64 (c.S + WalkMem.walkFrame + 8) = rspOf (c.virt d) - BitVec.ofNat 64 (c.S + segRunFrame) := by
    show rspOf c.m0 - BitVec.ofNat 64 2440 - BitVec.ofNat 64 (c.S + WalkMem.walkFrame + 8) = rspOf c.m0 - BitVec.ofNat 64 (c.S + segRunFrame)
    rw [BitVec.sub_sub, ← BitVec.ofNat_add, show 2440 + (c.S + WalkMem.walkFrame + 8) = c.S + segRunFrame by unfold segRunFrame; omega]
  unfold Pool.FinishCall.stk scratchRet
  rw [e, show c.S + WalkMem.walkFrame + 2456 = c.S + segRunFrame + 8 by unfold segRunFrame; omega]

section
variable [Host] {c : Ctx} {P : PoolPlace} {σ : RtState} {l : Nat → BitVec 64 × Nat} {lv : List Region} {tb : Option GPowHdr} {d : DataMem}

/-- **A byte of a live block that is none of the pool's is quiet**: no word of the image or of a thread is in a live block. -/
theorem quiet_live (ctx : (site c P σ l d).PassCtx c.rt) (ready : PoolReady σ c.threads P.p P.wp P.cell ⟨P.tbs, P.off, l⟩ d)
    (image : ∀ q, ImageWord (site c P σ l d) q → ¬ InLive σ q) (so : Sofar c σ lv tb d) {b : Region} (hl : b ∈ σ.live)
    (hn : ¬ SiteNeeds (site c P σ l d) b) {q : BitVec 64} (hq : InRange b.1 b.2 q) : Quiet (site c P σ l d) q := by
  have la := so.apart
  have hin : InLive σ q := ⟨b, hl, hq⟩
  have tls := ctx.tls
  have wd : ∀ {i}, i < c.threads → ∀ {q}, InRange (scratchCell (P.tbs i) P.off) scratchCellBytes q ∨ ThreadWord P.tbs i q → ¬ InLive σ q :=
    fun hi _ hx ⟨b, hb, hq⟩ ↦ (tls _ hi).2.2.2.2.2.2 _ hx b hb hq
  -- a live block that the pool needs does not hold `q`
  have off : ∀ {b'}, b' ∈ σ.live → SiteNeeds (site c P σ l d) b' → ¬ InRange b'.1 b'.2 q := fun hb' hs hq' ↦ hn (live_eq la hl hb' hq hq' ▸ hs)
  have hpl := fun hT : 2 ≤ c.threads ↦ ready.1.2.2.2.2.2.2.1 hT
  refine ⟨⟨live_mapped la hl hq, ⟨not_own_of_live la hl hq, fun s hs i hi hx ↦ ?_, fun i hi hx ↦ ?_⟩, fun hs ↦ ?_, fun hi ↦ image q (.inr (.inl hi)) hin,
    fun hT ↦ ⟨?_, ?_⟩⟩, fun hs ↦ image q (.inl hs) hin, fun hc ↦ wd (i := 0) (Nat.lt_of_lt_of_le Nat.zero_lt_one ?_) ?_ hin,
    fun hT ht ↦ image q (.inr (.inr ⟨hT, .inl ht⟩)) hin⟩
  · have e := BarFix.one hx
    exact so.got.2.1 b hl s hs i hi (by rw [e]; exact hq)
  · rcases hx with hx | hx
    · exact wd hi (.inl hx) hin
    · exact off ((tls i hi).2.1 (linePos hx)) (.inl ⟨i, hi, rfl⟩) hx
  · have hs := (stk_iff c d q).1 hs
    exact not_inRange_of_apart (so.stackLive b hl) (la.2.2 b hl).2.1 so.stack_noWrap hs hq
  · obtain ⟨p1, p2, p3, -⟩ := hpl hT
    rintro ⟨-, hx | hx | ⟨i, hi, ho, hx⟩⟩
    · exact off p1 (.inr ⟨hT, .inl rfl⟩) hx
    · exact off p2 (.inr ⟨hT, .inr (.inl rfl)⟩) hx
    · exact off (p3 i hi ho).1 (.inr ⟨hT, .inr (.inr (.inl ⟨i, hi, ho, rfl⟩))⟩)
        (BarFix.sub hx (show threadParker + 4 ≤ threadBytes by decide) (show threadBytes ≤ 2 ^ 32 by decide))
  · obtain ⟨-, -, -, p4⟩ := hpl hT
    rintro ((⟨i, h0, hi, hx | ⟨s, hs, hx⟩⟩ | ⟨s, hs, hx⟩) | ⟨i, h0, hi, hx⟩)
    · exact off (p4 i h0 hi).1 (.inr ⟨hT, .inr (.inr (.inr ⟨i, h0, hi, rfl⟩))⟩) hx
    · exact wd hi (.inr (.inr ⟨h0, s, hs, hx⟩)) hin
    · exact image q (.inr (.inr ⟨hT, .inr ⟨s, hs, hx⟩⟩)) hin
    · exact wd hi (.inr (.inl hx)) hin
  · obtain ⟨_, _, -, -, -, -, h1⟩ := ready.1.1
    exact h1
  · have e : P.cell = P.tbs 0 + addrOf workerIdDtpoffLabel := ready.1.2.2.2.2.1
    exact .inr (.inl (e ▸ hc))

/-- **A byte of a block of the call is quiet.** -/
theorem PoolSite.blk_quiet (h : PoolSite c P σ l tb lv d) (so : Sofar c σ lv tb d) {b : Region} (hb : b ∈ lv) {q : BitVec 64} (hq : InRange b.1 b.2 q) :
    Quiet (site c P σ l d) q := quiet_live h.ctx h.ready h.image so (so.live_of_lv hb) (h.blks b hb) hq

/-! ## The pool's bytes -/

/-- **The bytes that the pool's code uses**: a byte that is none of the pool's memory, of what its threads write at any time, of the statics and of
`WORKER_ID` is none of them. -/
theorem PoolSite.pool_off (h : PoolSite c P σ l tb lv d) {q : BitVec 64} (h1 : 2 ≤ c.threads → ¬ PoolMem P.p P.wp c.threads d q ∧ ¬ LateMem σ c.threads P.tbs q)
    (h2 : ¬ Statics q) (h3 : ¬ InRange P.cell 8 q) : ¬ PoolBytes σ c.threads P.p P.wp P.cell P.tbs d q := by
  have e : P.cell = P.tbs 0 + addrOf workerIdDtpoffLabel := h.ready.1.2.2.2.2.1
  rintro ((hq | hq | hq | hq | hq) | ⟨i, hi, ⟨hT, h0, ho, hq⟩ | hq⟩ | ⟨hT, hq⟩)
  · exact (h1 hq.1).1 hq
  · exact h2 (.inl hq)
  · exact h2 (.inr (.inl hq))
  · exact h3 hq
  · exact h2 (.inr (.inr hq))
  · have e := ((h.ready.1.2.2.2.2.2.2.1 hT).2.2.2 i h0 hi).2.2 ho
    exact (h1 hT).2 (.inl (.inl ⟨i, h0, hi, .inl (e ▸ hq)⟩))
  · rcases Nat.eq_zero_or_pos i with rfl | h0
    · exact h3 (e ▸ hq)
    · exact (h1 (by omega)).2 (.inr ⟨i, h0, hi, hq⟩)
  · exact (h1 hT).2 (.inl hq)

/-- A quiet byte is none of them. -/
theorem PoolSite.quietRo_pool (h : PoolSite c P σ l tb lv d) {q : BitVec 64} (hq : QuietRo (site c P σ l d) q) :
    ¬ PoolBytes σ c.threads P.p P.wp P.cell P.tbs d q := h.pool_off hq.1.pool hq.2.1 hq.2.2

theorem PoolSite.quiet_pool (h : PoolSite c P σ l tb lv d) {q : BitVec 64} (hq : Quiet (site c P σ l d) q) :
    ¬ PoolBytes σ c.threads P.p P.wp P.cell P.tbs d q := h.quietRo_pool ⟨hq.1, hq.2.1, hq.2.2.1⟩

/-- `IN_TASK`'s byte is none of them. -/
theorem PoolSite.it_pool (h : PoolSite c P σ l tb lv d) : ¬ PoolBytes σ c.threads P.p P.wp P.cell P.tbs d (site c P σ l d).it :=
  h.pool_off (fun hT ↦ ⟨(h.ready.1.2.1 hT).itApart, (h.ready.2.2.2 hT).1⟩) (fun hs ↦ (h.ctx.stat (.inl hs)).it (BarFix.self _))
    fun hc ↦ (h.ctx.stat (.inr hc)).it (BarFix.self _)

omit [Host] in
/-- A byte in no scratch is in none of the scratches' regions. -/
theorem not_regions {T : Nat} {sc : Scratches} {q : BitVec 64} (h : ∀ i < T, ¬ InScratch (scratchCell (sc.tbs i) sc.off) (sc.lines i) q) :
    ¬ ProverAsm.Statement.Commit.X64.InRegions (sc.regions T) q := by
  rintro ⟨r, hr, hin⟩
  obtain ⟨i, hi, hr⟩ := List.mem_flatMap.1 hr
  rcases List.mem_cons.1 hr with rfl | hr
  · exact h i (List.mem_range.1 hi) (.inl hin)
  · rw [List.mem_singleton.1 hr] at hin
    exact h i (List.mem_range.1 hi) (.inr hin)

/-- **What a callee may give back**: regions of the call's blocks, of its objects, and `IN_TASK`. -/
theorem PoolSite.given (h : PoolSite c P σ l tb lv d) (so : Sofar c σ lv tb d) {q : BitVec 64}
    (hq : InRegions lv q ∨ InRegions (objRegions c) q ∨ InRange (site c P σ l d).it 1 q) :
    ¬ PoolBytes σ c.threads P.p P.wp P.cell P.tbs d q ∧ ¬ scratchRet (c.virt d) (c.S + segRunFrame) q ∧ GotApart q 1 ∧ (2 ≤ c.threads → ¬ ThreadRo q) := by
  have key : Quiet (site c P σ l d) q → ¬ PoolBytes σ c.threads P.p P.wp P.cell P.tbs d q ∧ ¬ scratchRet (c.virt d) (c.S + segRunFrame) q ∧
      GotApart q 1 ∧ (2 ≤ c.threads → ¬ ThreadRo q) := fun hQ ↦
    ⟨h.quiet_pool hQ, fun hs ↦ hQ.1.stk ((stk_iff c d q).2 hs), hQ.1.off.2.1, hQ.2.2.2⟩
  rcases hq with ⟨b, hb, hq⟩ | hq | hq
  · exact key (h.blk_quiet so hb hq)
  · exact key (h.objs q hq)
  · obtain rfl := BarFix.one hq
    exact ⟨h.it_pool, fun hs ↦ h.ctx.itStk ((stk_iff c d _).2 hs), h.ctx.itOff.2.1, fun hT ht ↦ (h.ctx.ro hT ht).it (BarFix.self _)⟩

/-- The pool's bytes are off the stack, the runtime's memory, the GOT and the scratches. -/
theorem PoolSite.pool_place (h : PoolSite c P σ l tb lv d) {q : BitVec 64} (hq : PoolBytes σ c.threads P.p P.wp P.cell P.tbs d q) :
    ¬ scratchRet (c.virt d) (c.S + segRunFrame) q ∧ ¬ σ.own q ∧ GotApart q 1 ∧
      ¬ ProverAsm.Statement.Commit.X64.InRegions (Scratches.regions ⟨P.tbs, P.off, l⟩ c.threads) q := by
  by_cases hT : 2 ≤ c.threads
  · obtain ⟨_, E⟩ := h.ctx.ex hT
    obtain ⟨a1, a2, a3, a4⟩ := E.shared.2.2.2.1 q hq
    exact ⟨a1, a2, a3, fun ⟨r, hr, hin⟩ ↦ a4 ⟨r, List.mem_append_left _ hr, hin⟩⟩
  · have hS : (site c P σ l d).Still q := by
      by_contra hn
      exact h.pool_off (fun h2 ↦ absurd h2 hT) (fun hs ↦ hn (h.ctx.stat (.inl hs))) (fun hs ↦ hn (h.ctx.stat (.inr hs))) hq
    exact ⟨fun hs ↦ hS.stk ((stk_iff c d q).2 hs), hS.off.1, hS.off.2.1, not_regions hS.off.2.2⟩

/-- **The pool's bytes are apart from what a callee may write.** -/
theorem PoolSite.shared (h : PoolSite c P σ l tb lv d) (so : Sofar c σ lv tb d) {rs : List Region}
    (hrs : ∀ q, InRegions rs q → InRegions lv q ∨ InRegions (objRegions c) q ∨ InRange (site c P σ l d).it 1 q) :
    ProverAsm.Statement.Commit.X64.SharedApart σ (c.S + segRunFrame) P.p P.wp c.threads P.cell ⟨P.tbs, P.off, l⟩ rs (c.virt d) := by
  refine ⟨fun q hq ↦ ?_, h.ctx.topoNw, h.ctx.poolNw, fun q hq ↦ ?_, fun hT q hq ↦ ?_, fun hT ↦ ?_⟩
  · have hs := (h.ready.1.2.1 hq.1).statics q hq
    rintro (h' | h' | h' | h')
    · exact hs.1 (.inl h')
    · exact hs.1 (.inr (.inl h'))
    · exact hs.1 (.inr (.inr h'))
    · exact hs.2 h'
  · obtain ⟨a1, a2, a3, a4⟩ := h.pool_place hq
    refine ⟨a1, a2, a3, fun ⟨r, hr, hin⟩ ↦ ?_⟩
    rcases List.mem_append.1 hr with hr | hr
    · exact a4 ⟨r, hr, hin⟩
    · exact (h.given so (hrs q ⟨r, hr, hin⟩)).1 hq
  · obtain ⟨_, E⟩ := h.ctx.ex hT
    obtain ⟨a1, a2, a3, a4, -⟩ := E.shared.2.2.2.2.1 hT q hq
    exact ⟨a1, a2, a3, a4, fun r hr hin ↦ absurd hq ((h.given so (hrs q ⟨r, hr, hin⟩)).2.2.2 hT)⟩
  · obtain ⟨_, E⟩ := h.ctx.ex hT
    exact E.shared.2.2.2.2.2 hT

/-- A read-only byte of the call is in none of the regions that a callee may give back. -/
theorem PoolSite.ro_given (h : PoolSite c P σ l tb lv d) (so : Sofar c σ lv tb d) {r : Region} (hr : r ∈ segRunRoRegions) {q : BitVec 64}
    (hq : InRange r.1 r.2 q) : ¬ (InRegions lv q ∨ InRegions (objRegions c) q ∨ InRange (site c P σ l d).it 1 q) := by
  have hB : RoByte c q := roByte_of hr hq
  rintro (⟨b, hb, hin⟩ | ⟨b, hb, hin⟩ | hin)
  · exact so.off_block hB hb hin
  · exact (so.image q hB).1.2.2.2 ⟨b, List.mem_append_left _ hb, hin⟩
  · exact (h.ro q ⟨r, hr, hq⟩).1.it hin

/-- **A read-only byte of the call is off all that a dispatch writes.** -/
theorem PoolSite.ro_place (h : PoolSite c P σ l tb lv d) (so : Sofar c σ lv tb d) {rs : List Region}
    (hrs : ∀ q, InRegions rs q → InRegions lv q ∨ InRegions (objRegions c) q ∨ InRange (site c P σ l d).it 1 q) {r : Region}
    (hr : r ∈ segRunRoRegions) {q : BitVec 64} (hq : InRange r.1 r.2 q) :
    (d.get? q).isSome ∧ ¬ σ.own q ∧ ¬ scratchRet (c.virt d) (c.S + segRunFrame) q ∧
      ¬ ProverAsm.Statement.Commit.X64.InRegions (Scratches.regions ⟨P.tbs, P.off, l⟩ c.threads ++ rs) q := by
  have hQ : (site c P σ l d).Still q := (h.ro q ⟨r, hr, hq⟩).1
  have hs : ¬ ProverAsm.Statement.Commit.X64.InRegions (Scratches.regions ⟨P.tbs, P.off, l⟩ c.threads) q := not_regions hQ.off.2.2
  refine ⟨hQ.m, hQ.off.1, fun hs ↦ hQ.stk ((stk_iff c d q).2 hs), fun ⟨r', hr', hin⟩ ↦ ?_⟩
  rcases List.mem_append.1 hr' with hr' | hr'
  · exact hs ⟨r', hr', hin⟩
  · exact h.ro_given so hr hq (hrs q ⟨r', hr', hin⟩)

/-- **The precondition of a call that dispatches**, at a cut of `segments::run`: the callee may give back the regions `rs`, each of whose bytes is in a
block of the call, one of its objects, or `IN_TASK`; its job's vtable `vt` is one of the call's read-only objects. -/
theorem PoolSite.entry (h : PoolSite c P σ l tb lv d) (so : Sofar c σ lv tb d) {rs : List Region} {vt : BitVec 64}
    (hrs : ∀ q, InRegions rs q → InRegions lv q ∨ InRegions (objRegions c) q ∨ InRange (site c P σ l d).it 1 q)
    (hvt : (vt + BitVec.ofNat 64 vtableCall, 8) ∈ segRunRoRegions) :
    EntryOk c.rt (c.S + segRunFrame) σ c.threads P.p P.wp P.cell ⟨P.tbs, P.off, l⟩ rs vt (c.virt d) where
  rt := h.ctx.rtp
  ready := h.ready
  shared := h.shared so hrs
  scr := h.ctx.scr.2
  given q hq := ⟨(h.given so (hrs q hq)).2.1, (h.given so (hrs q hq)).2.2.1⟩
  ro hT q ht hq := (h.given so (hrs q hq)).2.2.2 hT ht
  vt _ hq := h.ro_place so hrs hvt hq

end

end

end ProverX64V3Clmul.Execute.SegRun.Top

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.PoolSite.entry
