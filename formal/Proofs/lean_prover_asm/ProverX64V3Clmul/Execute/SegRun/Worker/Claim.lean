module

public import ProverX64V3Clmul.Execute.SegRun.Worker.Top
public import ProverX64V3Clmul.Execute.SegRun.Launch.SegKeep
public import ProverX64V3Clmul.Hints.ClaimGo
public import ProverX64V3Clmul.Pool.SegRun.Once
import ProverAsm.Heavy

/-!
# A claim of the segments' job: from the worker's run to the claim's confined walk (x86-64)

The pool gives a claim `c` of the segments' job a stretch of segments, `c.start` to `c.stop`. The claim calls the C library and may build `TABLE`, the cell that all the
claims share. `seg_claims`: each claim has a confined walk (`ClaimRunOnce`) with the effect `JobQ`: its segments ran, and their outputs own the claim's blocks.

- `SegJob`: the job's data, the same for all its claims. `SegJob.Rd`, `SegJob.W`: what the claims read, and what the claim writes. `SegJob.Pages`: the pages' bytes, also
  those of the cells that other claims write. No claim touches these (`OnceCell.Z`); the worker's contract only says that they are data memory, not the runtime's.
- `ClaimAt`: a worker's call in ANY state of ANY runtime, given by the machine's facts there. `SegJob.Ok`: the job's facts at its dispatch. Its field `pre`, the worker's
  precondition at such a call, is what `segments::run`'s launch proves (`workerPre_of`).
- `workerPre_ghost`: the call from the ghost runtime's first state is such a call. `on_ghost`: the claim's bytes are the run's bytes.
- `seg_go`: the claim's walk, by `worker_run` and `ClaimTable.go`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Worker

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Statement (AtAllocFailure)
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions BlocksLive)
open ProverAsm.Model.Execute (GPowTable Plan WalkState)
open ProverAsm.Model.Segments (SharedGPowTable Prediction Arg segMachine)
open ProverX64V3Clmul.Execute.SegRun
open ProverX64V3Clmul.Execute.SegWalk (sitesFoot)
open ProverX64V3Clmul.Execute.ExecuteRunClosure0 (code)
open ProverX64V3Clmul.Hints

@[expose] public section

/-- **The data of the segments' job**: `WorkerPre`'s, with the number `segs` of segments. -/
structure SegJob (T : Type) where
  K : WalkKit T
  S : Nat
  plan : Plan
  s : WalkState T
  p : Prediction Arg
  bs : List Nat
  E : WorkerEnv
  hc : VecHdr
  hd : VecHdr
  ha : VecHdr
  hp : VecHdr
  hs : VecHdr
  hcv : VecHdr
  es : Nat → BitVec 64 × Nat
  pcs : Nat
  pg : Nat → BitVec 64
  n : Nat
  segs : Nat
  /-- More of the job's bytes that no claim writes: the blocks of the objects that the claims read, whole. -/
  X : BitVec 64 → Prop

namespace SegJob

variable {T : Type}

/-- The worker's call from `m`, the runtime `rt` at `σ`. -/
def call (j : SegJob T) (rt : Runtime) (σ : RtState) (m : MachineData) : Call T where
  K := j.K
  rt := rt
  S := j.S
  σ := σ
  plan := j.plan
  s := j.s
  p := j.p
  bs := j.bs
  E := j.E
  hc := j.hc
  hd := j.hd
  ha := j.ha
  hp := j.hp
  hs := j.hs
  hcv := j.hcv
  es := j.es
  pcs := j.pcs
  pg := j.pg
  n := j.n
  m0 := m

/-- A claim's stack: the worker's frame and its callees'. -/
abbrev Sd (j : SegJob T) : Nat := j.S + workerFrame

/-- The g-power table's blocks, which all the claims read. -/
def F (j : SegJob T) (e : DataMem) : List Region := j.K.gBlocks e j.E.ga j.s.1.g

/-- What the claims of segments `lo` to `hi` write: their outputs' slots and their own cells. -/
abbrev Wr (j : SegJob T) (lo hi : Nat) : BitVec 64 → Prop := WorkerW j.s j.p j.bs j.E.base lo hi j.pg j.n

/-- What the claim `c` writes. -/
abbrev W (j : SegJob T) (c : Claim) : BitVec 64 → Prop := j.Wr c.start c.stop

/-- **What the job's claims read**, but for the claim's own cells. -/
def Rd [Kraken.Labels] (j : SegJob T) (e : DataMem) (q : BitVec 64) : Prop :=
  WorkerR j.K j.s j.p j.bs j.E j.hc j.hd j.ha j.hp j.hs 0 j.segs j.pg j.n q ∨
    InRegions (walkConsts ++ HashTable.poolRegions SegWalk.segConsts ++ segJtRegions) q ∨ InRange j.E.ga gpowBytes q ∨ InRegions (j.F e) q ∨
      InRange (j.E.pl + 72#64) 8 q ∨ (∃ prog, WordAt e (j.E.pl + 72#64) 8 prog ∧ sitesFoot e (BitVec.ofNat 64 prog) q) ∨ j.X q

/-- What the claims read, but for the blocks that they share. -/
def Rd0 [Kraken.Labels] (j : SegJob T) (e : DataMem) (q : BitVec 64) : Prop := j.Rd e q ∧ ¬ InRegions (j.F e) q

/-- The pages' bytes. -/
def Pages (j : SegJob T) (q : BitVec 64) : Prop := ∃ i < j.n, InRange (j.pg i) (cellBytes * pageCells) q

/-- **A worker's call for segments `lo` to `hi` at `m`**, the runtime `rt` at `σ`: the machine's facts there. `e` is memory at the job's dispatch. -/
structure ClaimAt [Kraken.Labels] (j : SegJob T) (e : DataMem) (rt : Runtime) (lo hi : Nat) (σ : RtState) (m : MachineData) : Prop where
  rt : RtPre rt j.Sd σ m
  df : m.df = false
  align : (rspOf m).toNat % 16 = 8
  rdi : reg m .rdi = j.E.env
  rsi : (reg m .rsi).toNat = lo
  rdx : (reg m .rdx).toNat = hi
  /-- The job's bytes are data memory, none of the runtime's or of the call's stack. -/
  good : ∀ q, j.Rd e q ∨ j.Wr lo hi q ∨ j.Pages q → (m.dmem.get? q).isSome ∧ ¬ σ.own q ∧ ¬ scratchRet m j.Sd q
  /-- No claim has written what this one reads or writes. -/
  same : ∀ q, j.Rd e q ∨ j.Wr lo hi q → m.dmem.get? q = e.get? q
  live : BlocksLive σ m.dmem (j.F e)
  table : ∃ tb, DlogTableAt σ m.dmem tb ∧ (∀ hb, tb = some hb → ∀ b ∈ hb.blocks ProverAsm.Model.Hints.babyTable, 0 < b.2) ∧
    ∀ q, TableMem tb q → ¬ scratchRet m j.Sd q ∧ ¬ (j.Rd e q ∨ j.Wr lo hi q ∨ j.Pages q)

/-- **The segments' job at its dispatch**, memory `e`: the machine's facts that its launch proves. `J` is the job's bytes. -/
structure Ok [Kraken.Labels] [GPowTable T] [SharedGPowTable T] (j : SegJob T) (e : DataMem) (J : BitVec 64 → Prop) : Prop where
  /-- The worker's precondition at a call in any state of any runtime. -/
  pre : ∀ rt σ m lo hi, lo < hi → hi ≤ j.segs → j.ClaimAt e rt lo hi σ m → (j.call rt σ m).Entry
  room : ∀ c < j.segs, CountsRoom ((segMachine j.plan).init j.s j.p j.bs c)
  few : min j.p.at2.cursors.length j.p.dcur.length < 2 ^ 60
  streams : j.plan.streams.size ≤ min j.s.2.1.streams.size (min j.p.at2.cursors.length j.p.dcur.length)
  stream : j.p.stream < min j.s.2.1.streams.size (min j.p.at2.cursors.length j.p.dcur.length)
  /-- The streams' `Vec` is a live block, so the worker's copy of its streams fits. -/
  copy : 40 * j.s.2.1.streams.size < 2 ^ 63
  owned : ∀ c < j.segs, ∀ k, j.p.Owns (j.bs.getD c 0) (j.bs.getD (c + 1) 0) k → k < pageCells * j.n
  kitRo : ∀ q, InRegions j.K.ro q → InRegions walkConsts q
  gBlocks : ∀ d d' ga g, (∀ p, j.K.reads p → d'.get? p = d.get? p) → j.K.gBlocks d' ga g = j.K.gBlocks d ga g
  counts : WordAt e (j.E.cv + 16#64) 8 j.pcs
  /-- The job's bytes, `TABLE` among them. -/
  job : ∀ q, j.Rd e q ∨ j.Wr 0 j.segs q ∨ j.Pages q ∨ InRange (addrOf tableLabel) tableBytes q → J q
  tableNoWrap : NoWrap (addrOf tableLabel) tableBytes
  tableGot : GotApart (addrOf tableLabel) tableBytes
  tableOff : ∀ q, j.Rd e q ∨ j.Wr 0 j.segs q ∨ j.Pages q → ¬ InRange (addrOf tableLabel) tableBytes q
  got : runtimeSyms.Pairwise fun l l' ↦ Apart (gotAddr l) 8 (gotAddr l') 8
  /-- The g-power table's blocks: live, so pairwise apart, and apart from the rest. -/
  gOk : ∀ b ∈ j.F e, NoWrap b.1 b.2 ∧ b.1 ≠ 0 ∧ b.2 < 2 ^ 63 ∧ 0 < b.2 ∧ b.1.toNat + b.2 < 2 ^ 64
  gApart : (j.F e).Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2
  gGot : ∀ b ∈ j.F e, GotApart b.1 b.2
  gOff : ∀ q, InRegions (j.F e) q → ¬ j.Wr 0 j.segs q ∧ ¬ j.Pages q ∧ ¬ ConstByte q
  /-- What a segment writes, no other segment writes, and no claim reads as shared data. -/
  wrApart : ∀ i < j.segs, ∀ i' < j.segs, i ≠ i' → ∀ q, j.Wr i (i + 1) q → ¬ j.Wr i' (i' + 1) q
  wrOff : ∀ q, j.Wr 0 j.segs q → ¬ j.Rd e q

/-- **What a claim needs to stop only at a failed allocation**, at the job's dispatch memory `e`: the names that the program's sites and the streams give to the error texts are
short, and each segment's walk has room for its lists (`walkRoom_init`). -/
structure Narrow [Kraken.Labels] [GPowTable T] [SharedGPowTable T] (j : SegJob T) (e : DataMem) : Prop where
  /-- The names in the program's sites. -/
  short : ∀ prog, WordAt e (j.E.pl + 72#64) 8 prog → SegWalk.NoLong (sitesFoot e (BitVec.ofNat 64 prog))
  /-- The streams' names. -/
  names : ∀ i < j.s.2.1.streams.size, SegWalk.NameFew e (j.hs.ptr + BitVec.ofNat 64 (40 * i))
  walk : ∀ i, ProverAsm.Model.Segments.WalkRoom j.plan ((segMachine j.plan).init j.s j.p j.bs i)

/-- **The effect of the claim `c`**, its blocks `bs`: each segment of its stretch ran, and its output owns its share of the blocks. -/
def Ran [GPowTable T] [SharedGPowTable T] (j : SegJob T) (c : Claim) (bs : List Region) (d : DataMem) : Prop :=
  ∃ bl : Nat → List Region, bs.Perm ((List.range' c.start (c.stop - c.start)).flatMap bl) ∧ ((List.range' c.start (c.stop - c.start)).flatMap bl).Nodup ∧
    ∀ i, c.start ≤ i → i < c.stop → SegRanL j.K j.plan j.s j.p j.bs i j.E.base j.pg (bl i) j.pcs d

end SegJob

end

public section

/-- A constant of the callees is one of the walk's. -/
theorem const_walk [Kraken.Labels] {q : BitVec 64} (h : ConstByte q) : InRegions walkConsts q := by
  rcases h with ⟨l, hl, hin⟩ | hin | hin
  · refine ⟨(addrOf l, 16), ?_, hin⟩
    unfold walkConsts
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨l, hl, rfl⟩))))
  · refine ⟨(addrOf Field.Inv.frobLabel, 6144), ?_, hin⟩
    unfold walkConsts
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (by simp))))
  · refine ⟨(errnoSlot, 8), ?_, hin⟩
    unfold walkConsts
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (by simp))))

private theorem range_mem {a q : BitVec 64} {n : Nat} (h : InRange a n q) : ∃ i < n, a + BitVec.ofNat 64 i = q :=
  ⟨(q - a).toNat, h, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]⟩

variable {T : Type} [GPowTable T] [SharedGPowTable T] [Host] {k : Nat} {j : SegJob T} {e : DataMem} {J : BitVec 64 → Prop} {rt : Runtime} {tb : BitVec 64}
  {c : Claim} {m : MachineData}

omit [GPowTable T] [SharedGPowTable T] [Host] in
/-- What a claim writes, the job's claims write. -/
theorem wr_sub {lo hi lo' hi' : Nat} (h1 : lo' ≤ lo) (h2 : hi ≤ hi') {q : BitVec 64} (h : j.Wr lo hi q) : j.Wr lo' hi' q := by
  rcases h with ⟨i, a, b, h⟩ | ⟨i, a, b, h⟩
  · exact .inl ⟨i, by omega, by omega, h⟩
  · exact .inr ⟨i, by omega, by omega, h⟩

/-- **A claim's entry**, as the pool gives it. -/
structure EntryAt (j : SegJob T) (e : DataMem) (J : BitVec 64 → Prop) (c : Claim) (m : MachineData) : Prop where
  lt : c.start < c.stop
  le : c.stop ≤ j.segs
  rdi : reg m .rdi = j.E.env
  rsi : (reg m .rsi).toNat = c.start
  rdx : (reg m .rdx).toNat = c.stop
  stack : StackOk m j.Sd
  align : (rspOf m).toNat % 16 = 8
  off : ∀ q, scratchRet m j.Sd q → ¬ J q
  df : m.df = false
  got : GotSeen m j.Sd
  mapped : ∀ q, J q → (m.dmem.get? q).isSome
  hole : HoleUnmapped m.dmem
  same : ∀ q, j.Rd e q ∨ j.W c q → m.dmem.get? q = e.get? q

/-- The job's bytes at a claim. -/
private theorem job_of (hj : j.Ok e J) (hm : EntryAt j e J c m) {q : BitVec 64} (h : j.Rd e q ∨ j.W c q ∨ j.Pages q) : J q :=
  hj.job q (h.imp_right fun h ↦ h.elim (fun h ↦ .inl (wr_sub (Nat.zero_le _) hm.le h)) fun h ↦ .inr (.inl h))

private theorem tab_of (hj : j.Ok e J) (hm : EntryAt j e J c m) {q : BitVec 64} (h : j.Rd e q ∨ j.W c q ∨ j.Pages q) :
    ¬ InRange (addrOf tableLabel) tableBytes q :=
  hj.tableOff q (h.imp_right fun h ↦ h.imp_left (wr_sub (Nat.zero_le _) hm.le))

/-- **`TABLE`'s facts at a claim's entry.** -/
theorem claimTable (hj : j.Ok e J) (hm : EntryAt j e J c m) : ClaimTable (j.F e) j.Sd (j.Rd0 e) (j.W c) j.Pages m m.dmem where
  off q hq := by
    rcases hq with hq | hq | hq
    · exact tab_of hj hm (.inl hq.1)
    · exact tab_of hj hm (.inr (.inl hq))
    · exact fun h ↦ hm.off q hq (hj.job q (.inr (.inr (.inr h))))
  got := hj.tableGot
  noWrap := hj.tableNoWrap
  map i hi := hm.mapped _ (hj.job _ (.inr (.inr (.inr (inRange_of_lt _ hi)))))
  mine q hq := by
    rcases hq with hq | hq | hq
    · exact hm.mapped q (job_of hj hm (.inl hq.1))
    · exact hm.mapped q (job_of hj hm (.inr (.inl hq)))
    · obtain ⟨i, hi, rfl⟩ := range_mem hq
      exact hm.stack.2.2 i hi
  gotMap l hl := (hm.got.1 l hl).1.1
  hole := hm.hole
  consts q hq := ⟨.inr (.inl (by
    obtain ⟨r, hr, h⟩ := const_walk hq
    exact ⟨r, List.mem_append_left _ (List.mem_append_left _ hr), h⟩)), fun h ↦ (hj.gOff q h).2.2 hq⟩
  shared q hq h := h.2 hq
  other q hq := hm.mapped q (job_of hj hm (.inr (.inr hq)))

/-- The shared blocks are off the claim's own bytes, the GOT slots, `TABLE` and the pages. -/
theorem shared_off (hj : j.Ok e J) (hm : EntryAt j e J c m) (q : BitVec 64) (hq : InWords (j.F e) q) :
    ¬ GBase j.Sd (j.Rd0 e) (j.W c) (tableCellZ j.Pages).B m q := by
  have hR : j.Rd e q := .inr (.inr (.inr (.inl hq)))
  have hg : ∀ l ∈ runtimeSyms, ¬ InRange (gotAddr l) 8 q := fun l hl h ↦ by
    obtain ⟨b, hb, hin⟩ := hq
    obtain ⟨i, hi, rfl⟩ := range_mem h
    exact hj.gGot b hb l hl i hi hin
  rintro ((h | h | h | ⟨l, hl, -, h⟩ | ⟨b, hb, -⟩) | ⟨l, hl, h⟩ | h | h)
  · exact h.2 hq
  · exact (hj.gOff q hq).1 (wr_sub (Nat.zero_le _) hm.le h)
  · exact hm.off q h (job_of hj hm (.inl hR))
  · exact hg l hl h
  · cases hb
  · exact hg l hl h
  · exact tab_of hj hm (.inl hR) (tableCell_all.mp h)
  · exact (hj.gOff q hq).2.1 h

section
variable {g : DataMem} {σ : RtState}

omit [GPowTable T] [SharedGPowTable T] in
/-- **What the claim reads, the ghost memory has.** -/
private theorem ghost_same (hm : EntryAt j e J c m)
    (hg : ∀ q, AllocRd j.Sd (j.Rd0 e) (j.W c) m [] q ∨ AnyGot q ∨ InWords (j.F e) q → g.get? q = m.dmem.get? q) {q : BitVec 64} (hq : j.Rd e q ∨ j.W c q) :
    g.get? q = e.get? q := by
  refine (hg q ?_).trans (hm.same q hq)
  rcases hq with hq | hq
  · by_cases hF : InRegions (j.F e) q
    · exact .inr (.inr hF)
    · exact .inl (.inl ⟨hq, hF⟩)
  · exact .inl (.inr (.inl hq))

/-- **The worker's call from the ghost runtime's first state is a call of the job** (`ClaimAt`), so its precondition holds there. -/
theorem claimAt_ghost (hj : j.Ok e J) (hm : EntryAt j e J c m)
    (hrt : RtAt (ghostRt rt j.Sd tb (j.Rd0 e) (j.W c) (tableCellZ j.Pages).B m) σ g) (hlive : σ.live = j.F e) (htab : DlogTableAt σ g none)
    (hg : ∀ q, AllocRd j.Sd (j.Rd0 e) (j.W c) m [] q ∨ AnyGot q ∨ InWords (j.F e) q → g.get? q = m.dmem.get? q) (hfull : ∀ q, (g.get? q).isSome) :
    j.ClaimAt e (ghostRt rt j.Sd tb (j.Rd0 e) (j.W c) (tableCellZ j.Pages).B m) c.start c.stop σ { m with dmem := g } where
  rt := ⟨⟨hm.stack.1, hm.stack.2.1, fun _ _ ↦ hfull _⟩, hrt.1, hrt.2.1, fun q hq ho ↦ ((hrt.1.own q).mp ho).1 (.inl (.inr (.inr (.inl hq)))), hrt.2.2,
    fun l hl i hi h ↦ hm.got.2 _ h l hl i hi (by unfold InRange; rw [BitVec.sub_self]; decide)⟩
  df := hm.df
  align := hm.align
  rdi := hm.rdi
  rsi := hm.rsi
  rdx := hm.rdx
  good q hq := by
    refine ⟨hfull q, fun ho ↦ ?_, fun h ↦ hm.off q h (job_of hj hm hq)⟩
    obtain ⟨h1, h2⟩ := (hrt.1.own q).mp ho
    rw [hlive] at h2
    rcases hq with hq | hq | hq
    · by_cases hF : InRegions (j.F e) q
      · exact h2 hF
      · exact h1 (.inl (.inl ⟨hq, hF⟩))
    · exact h1 (.inl (.inr (.inl hq)))
    · exact h1 (.inr (.inr (.inr hq)))
  same q hq := ghost_same hm hg hq
  live b hb := ⟨hlive ▸ hb, fun _ _ ↦ hfull _, (hj.gOk b hb).1⟩
  table := ⟨none, htab, fun _ h ↦ (nomatch h), fun q hq ↦ by
    rcases hq with hq | ⟨_, h, -⟩
    · exact ⟨fun h ↦ hm.off q h (hj.job q (.inr (.inr (.inr hq)))), fun h ↦ tab_of hj hm h hq⟩
    · cases h⟩

/-- **The worker's precondition at the claim's ghost entry.** -/
theorem workerPre_ghost (hj : j.Ok e J) (hm : EntryAt j e J c m)
    (hrt : RtAt (ghostRt rt j.Sd tb (j.Rd0 e) (j.W c) (tableCellZ j.Pages).B m) σ g) (hlive : σ.live = j.F e) (htab : DlogTableAt σ g none)
    (hg : ∀ q, AllocRd j.Sd (j.Rd0 e) (j.W c) m [] q ∨ AnyGot q ∨ InWords (j.F e) q → g.get? q = m.dmem.get? q) (hfull : ∀ q, (g.get? q).isSome) :
    (j.call (ghostRt rt j.Sd tb (j.Rd0 e) (j.W c) (tableCellZ j.Pages).B m) σ { m with dmem := g }).Entry :=
  hj.pre _ _ _ _ _ hm.lt hm.le (claimAt_ghost hj hm hrt hlive htab hg hfull)

/-- The shared blocks at the ghost entry are the dispatch's. -/
private theorem gBlocks_ghost (hj : j.Ok e J) (hm : EntryAt j e J c m)
    (hg : ∀ q, AllocRd j.Sd (j.Rd0 e) (j.W c) m [] q ∨ AnyGot q ∨ InWords (j.F e) q → g.get? q = m.dmem.get? q) : j.K.gBlocks g j.E.ga j.s.1.g = j.F e :=
  hj.gBlocks e g _ _ fun _ hq ↦ ghost_same hm hg (.inl (.inl (.inr (.inl hq))))

/-- **The claim's bytes are its run's**, its stop set `P` named: every allocation failure, or the failed allocations and what these need (`Narrow`). -/
theorem on_ghost (hj : j.Ok e J) (hS : rt.budget ≤ j.S) (hm : EntryAt j e J c m) {P : MachineState → Prop}
    (hP : ∀ st, ProverX64V3Clmul.Runtime.AllocAbort st → P st) (hN : (∀ st, AtAllocFailure st → P st) ∨ j.Narrow e)
    (hg : ∀ q, AllocRd j.Sd (j.Rd0 e) (j.W c) m [] q ∨ AnyGot q ∨ InWords (j.F e) q → g.get? q = m.dmem.get? q) :
    On ({ onceCfg (tableCellZ j.Pages) (j.F e) rt j.Sd tb (j.Rd0 e) (j.W c) m with Stp := P } : RunCfg)
      (j.call (ghostRt rt j.Sd tb (j.Rd0 e) (j.W c) (tableCellZ j.Pages).B m) σ { m with dmem := g }) := by
  have hT := claimTable hj hm
  have hF := shared_off hj hm
  have hrd : ∀ d q, j.Rd e q → (onceCfg (tableCellZ j.Pages) (j.F e) rt j.Sd tb (j.Rd0 e) (j.W c) m).Rd d q := fun d q hq ↦ by
    by_cases h : InRegions (j.F e) q
    · exact .inr (.inl h)
    · exact .inl (.inl (.inl ⟨hq, h⟩))
  have hW : ∀ q, (j.call (ghostRt rt j.Sd tb (j.Rd0 e) (j.W c) (tableCellZ j.Pages).B m) σ { m with dmem := g }).W q ↔ j.W c q := fun q ↦ by
    show WorkerW j.s j.p j.bs j.E.base (reg m .rsi).toNat (reg m .rdx).toNat j.pg j.n q ↔ _
    rw [hm.rsi, hm.rdx]
  have hown : ∀ d q, j.W c q → (onceCfg (tableCellZ j.Pages) (j.F e) rt j.Sd tb (j.Rd0 e) (j.W c) m).Rd d q ∧
      (onceCfg (tableCellZ j.Pages) (j.F e) rt j.Sd tb (j.Rd0 e) (j.W c) m).Wr d q := fun d q hq ↦
    ⟨.inl (.inl (.inr (.inl hq))), hT.not_hole q (.inl (.inr (.inl hq))), .inl hq⟩
  have hgb := gBlocks_ghost hj hm hg
  have hword : ∀ prog, WordAt g (j.E.pl + 72#64) 8 prog → WordAt e (j.E.pl + 72#64) 8 prog := fun prog hw ↦ hw.of_agree fun i hi ↦
    (ghost_same hm hg (.inl (.inr (.inr (.inr (.inr (.inl (inRange_of_lt _ hi)))))))).symm
  have hfoot : ∀ prog, WordAt g (j.E.pl + 72#64) 8 prog → ∀ q, sitesFoot g (BitVec.ofNat 64 prog) q → sitesFoot e (BitVec.ofNat 64 prog) q := fun prog hw q hq ↦
    sitesFoot_back (fun q hq ↦ ghost_same hm hg (.inl (.inr (.inr (.inr (.inr (.inr (.inl ⟨prog, hword prog hw, hq⟩)))))))) hq
  have hfull : (onceCfg (tableCellZ j.Pages) (j.F e) rt j.Sd tb (j.Rd0 e) (j.W c) m).Full := once_full
  refine { ok := hT.okAt hP, full := ⟨hfull.kept⟩, rt := rfl, budget := hS, stk := fun q hq ↦ hq, reads := fun d q hq ↦ hrd d q (.inl (.inl hq)),
           shared := fun d q hq ↦ hrd d q (.inl (.inr (.inl hq))),
           names := hN.imp_right fun hN i (hi : i < j.s.2.1.streams.size) ↦ (hN.names i hi).agree fun n hn ↦
             ghost_same hm hg (.inl (.inl (.inl ⟨(j.hs.ptr, 40 * j.s.2.1.streams.size), by simp [workerReads], by
               rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact inRange_of_lt _ (by omega)⟩))), own := fun d q hq ↦ hown d q ((hW q).mp hq), cells := fun cc h1 h2 k hk hr d q hq ↦ ?_,
           ro := fun d q hq ↦ hrd d q (.inr (.inl hq)), gtab := fun d q hq ↦ hrd d q (.inr (.inr (.inl hq))), gblocks := fun d q hq ↦ ?_,
           prog := fun d q hq ↦ hrd d q (.inr (.inr (.inr (.inr (.inl hq))))), sites := fun prog hw d q hq ↦ ?_,
           short := fun prog hw ↦ hN.imp_right fun hN ↦ (hN.short prog (hword prog hw)).mono (hfoot prog hw),
           frozen := fun σ1 d0 d tb1 ht hd q hq ↦ ?_,
           gOff := fun q hq ↦ ?_, fits := ⟨hj.few, hj.streams, hj.stream⟩, copy := hj.copy }
  · have h1' : c.start ≤ cc := hm.rsi ▸ h1
    have h2' : cc < c.stop := hm.rdx ▸ h2
    cases ho : segOwn (seg0 j.s j.p j.bs cc) k with
    | true => exact (hown d q (.inr ⟨cc, h1', h2', k, hk, ho, hq⟩)).1
    | false => exact hrd d q (.inl (.inr (.inr ⟨cc, Nat.zero_le _, Nat.lt_of_lt_of_le h2' hm.le, k, hk, hr, ho, hq⟩)))
  · exact .inr (.inl (hgb ▸ hq))
  · exact hrd d q (.inr (.inr (.inr (.inr (.inr (.inl ⟨prog, hword prog hw, hfoot prog hw q hq⟩))))))
  · rcases hq with hq | ⟨h0, hq⟩
    · exact .inr (hgb ▸ hq)
    · have hV : ∀ q, InRange tableCell.a 4 q ∨ tableCell.V q → d.get? q = d0.get? q := fun q hq ↦ hd q (.inl (tableCell_all.mp hq))
      cases tb1 with
      | none =>
        have h3 : WordAt d0 tableCell.a 4 3 := ht.2.2.2.2
        have h4 : WordAt d tableCell.a 4 3 := h3.of_agree fun i hi ↦ hV _ (.inl (inRange_of_lt _ hi))
        have := h0.2.symm.trans h4.2
        omega
      | some h =>
        have hn := (tableCell_named ht).2
        have he := (tableCell_read d0 d fun q hq ↦ hq.elim (fun hq ↦ hV q (.inr hq)) fun hq ↦ hd q (.inr ⟨h, rfl, hn ▸ hq⟩)).1
        exact .inl (.inr ⟨h, rfl, hn ▸ he ▸ hq⟩)
  · have hq' : InWords (j.F e) q := hgb ▸ hq
    exact ⟨fun h ↦ hF q hq' (.inl (.inr (.inr (.inl h)))), fun h ↦ hF q hq' (.inl (.inr (.inl ((hW q).mp h))))⟩

end

/-- **The return of the worker's ghost run is a claim's** (`GhostRet`), the claim's blocks its outputs'. -/
theorem ghostRet_of (hj : j.Ok e J) (hm : EntryAt j e J c m) {g : DataMem} {σ : RtState} {ρ : RunCfg} {G : Runtime}
    (hrt : RtAt G σ g) (hlive : σ.live = j.F e) (htab : DlogTableAt σ g none)
    (hg : ∀ q, AllocRd j.Sd (j.Rd0 e) (j.W c) m [] q ∨ AnyGot q ∨ InWords (j.F e) q → g.get? q = m.dmem.get? q) {st : MachineState}
    (h : Q ρ (j.call G σ { m with dmem := g }) st) : ρ.Stp st ∨ GhostRet G (j.F e) m (j.Ran c) st := by
  rcases h with ⟨hpc, hsp, σ', bl, tb0, tb', h1, h2, -, hpost, hdf, -, hseg, hlv, -, hnew, -, hfr, hdis⟩ | h
  swap
  · exact .inl h
  obtain rfl : tb0 = none := by
    cases tb0 with
    | none => rfl
    | some t =>
      have h0 : WordAt g tableCell.a 4 0 := h1.2.2.2.2.1
      have h3 : WordAt g tableCell.a 4 3 := htab.2.2.2.2
      have := h0.2.symm.trans h3.2
      omega
  have hret : retOf ({ m with dmem := g } : MachineData) = retOf m :=
    ProverX64V3Clmul.Runtime.retOf_congr rfl fun i hi ↦ hg _ (.inl (.inr (.inr (.inl (by
      have : rspOf m + BitVec.ofNat 64 i = rspOf m - BitVec.ofNat 64 j.Sd + BitVec.ofNat 64 (j.Sd + i) := by
        rw [show BitVec.ofNat 64 (j.Sd + i) = BitVec.ofNat 64 j.Sd + BitVec.ofNat 64 i from BitVec.ofNat_add _ _, ← BitVec.add_assoc, BitVec.sub_add_cancel]
      rw [this]
      exact inRange_of_lt _ (by omega))))))
  have hla : LiveApart σ' st.data.dmem := hpost.2.2.1
  have hlo : (reg ({ m with dmem := g } : MachineData) .rsi).toNat = c.start := hm.rsi
  have hhi : (reg ({ m with dmem := g } : MachineData) .rdx).toNat = c.stop := hm.rdx
  change ∀ i, (reg ({ m with dmem := g } : MachineData) .rsi).toNat ≤ i → i < (reg ({ m with dmem := g } : MachineData) .rdx).toNat → _ at hseg hfr
  change ∀ b, b ∈ σ'.live ↔ b ∈ σ.live ∨ (∃ i, (reg ({ m with dmem := g } : MachineData) .rsi).toNat ≤ i ∧ i < (reg ({ m with dmem := g } : MachineData) .rdx).toNat ∧ b ∈ bl i) ∨ _ at hlv
  change ProverAsm.Statement.TranscriptTier.Disjoint ((List.range' (reg ({ m with dmem := g } : MachineData) .rsi).toNat
    ((reg ({ m with dmem := g } : MachineData) .rdx).toNat - (reg ({ m with dmem := g } : MachineData) .rsi).toNat)).flatMap bl) at hdis
  rw [hlo, hhi] at hseg hfr hdis
  simp only [hlo, hhi, hlive] at hlv
  change ∀ b ∈ tableNew none tb', b ∉ σ.live at hnew
  rw [hlive] at hnew
  have hmem : ∀ b, b ∈ (List.range' c.start (c.stop - c.start)).flatMap bl ↔ ∃ i, c.start ≤ i ∧ i < c.stop ∧ b ∈ bl i := fun b ↦ by
    have := hm.lt
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨i, hi, hb⟩
      rw [List.mem_range'_1] at hi
      exact ⟨i, hi.1, by omega, hb⟩
    · rintro ⟨i, h1, h2, hb⟩
      exact ⟨i, List.mem_range'_1.mpr ⟨h1, by omega⟩, hb⟩
  have hsize : ∀ b ∈ σ'.live, 0 < b.2 ∧ b.1.toNat + b.2 < 2 ^ 64 := fun b hb ↦ (hla.2.2 b hb).2.2.2.2
  have hn1 : ((List.range' c.start (c.stop - c.start)).flatMap bl).Nodup :=
    BlocksGood.nodup ⟨hdis.2, fun b hb ↦ hsize b ((hlv b).mpr (.inr (.inl ((hmem b).mp hb))))⟩
  have hn2 : (j.F e).Nodup := hlive ▸ live_nodup hrt.2.1
  have hn3 : (tableNew none tb').Nodup := by
    cases tb' with
    | none => exact List.nodup_nil
    | some t =>
      have hd := h2.2.2.2.2.2.2.2.2.1.2
      exact BlocksGood.nodup ⟨(List.pairwise_cons.mp hd).2, fun b hb ↦ hsize b ((hlv b).mpr (.inr (.inr hb)))⟩
  refine .inr ⟨hpc.trans hret, hsp, hpost.1.1, hdf, σ', tb', _, ⟨hpost.2.1, hla, hpost.2.2.2.2.2.1⟩, h2, ?_, bl, .refl _, hn1, fun i a b ↦ ⟨(hseg i a b).1, (hseg i a b).2 _ ?_⟩⟩
  · refine (List.perm_ext_iff_of_nodup (live_nodup hla) ?_).mpr fun b ↦ ?_
    · refine List.nodup_append'.mpr ⟨List.nodup_append'.mpr ⟨hn1, hn2, fun b h1 h2 ↦ ?_⟩, hn3, fun b h1 h2 ↦ ?_⟩
      · obtain ⟨i, a, a', hb⟩ := (hmem b).mp h1
        exact (hfr i a a' b hb).1 (hlive ▸ h2)
      · rcases List.mem_append.mp h1 with h1 | h1
        · obtain ⟨i, a, a', hb⟩ := (hmem b).mp h1
          exact (hfr i a a' b hb).2 h2
        · exact hnew b h2 h1
    · rw [hlv, List.mem_append, List.mem_append, hmem]
      constructor
      · rintro (h | h | h)
        exacts [.inl (.inr h), .inl (.inl h), .inr h]
      · rintro ((h | h) | h)
        exacts [.inr (.inl h), .inl h, .inr (.inr h)]
  · refine hj.counts.of_agree fun i hi ↦ ghost_same hm hg (.inl (.inl (.inl ⟨(j.E.cv, 24), ?_, ?_⟩)))
    · refine List.mem_append_left _ ?_
      simp only [List.mem_cons, true_or, or_true]
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact inRange_of_lt _ (by omega)

/-- **A claim's confined walk**, from the worker's run, its stop set `P` named. `hcal`: the callees' contracts under the claim's run; `hst`: `P` reads the PC and the
registers only. -/
theorem seg_go (hp : Placed code k) (hj : j.Ok e J) (hS : rt.budget ≤ j.S) (hm : EntryAt j e J c m) {P stop : MachineState → Prop}
    (hP : ∀ st, ProverX64V3Clmul.Runtime.AllocAbort st → P st) (hN : (∀ st, AtAllocFailure st → P st) ∨ j.Narrow e)
    (hst : ∀ s st : MachineState, st.pc = s.pc → st.data.regs = s.data.regs → P s → stop st)
    (hcal : Callees ({ onceCfg (tableCellZ j.Pages) (j.F e) rt j.Sd tb (j.Rd0 e) (j.W c) m with Stp := P } : RunCfg) j.K (ghostRt rt j.Sd tb (j.Rd0 e) (j.W c) (tableCellZ j.Pages).B m) j.S) :
    ∃ N, OnceGo (tableCellZ j.Pages) rt j.Sd tb (j.Rd e) (j.W c) m stop (GoRet j.Sd (j.Rd e) (j.W c) m (j.Ran c)) N [] .closed
      ⟨m, Kraken.label! ExecuteRunClosure0.entryLabel⟩ := by
  have hR : RdF (j.Rd0 e) (j.F e) = j.Rd e := funext fun q ↦ propext ⟨fun h ↦ h.elim (·.1) fun h ↦ .inr (.inr (.inr (.inl h))), fun h ↦ by
    by_cases h' : InRegions (j.F e) q
    · exact .inr h'
    · exact .inl ⟨h, h'⟩⟩
  rw [← hR]
  refine (claimTable hj hm).goAt rt hP hst hm.got.1 hj.got (fun b hb ↦ ?_) hj.gApart (shared_off hj hm) hj.gGot fun g σ hrt hlive htab hg hfull ↦ ?_
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hj.gOk b hb
    exact ⟨fun i hi ↦ hm.mapped _ (hj.job _ (.inl (.inr (.inr (.inr (.inl ⟨b, hb, inRange_of_lt _ hi⟩)))))), h1, h2, h3, h4, h5⟩
  · refine Eventually.monoR (worker_run (ρ := { onceCfg (tableCellZ j.Pages) (j.F e) rt j.Sd tb (j.Rd0 e) (j.W c) m with Stp := P }) hp (workerPre_ghost hj hm hrt hlive htab hg hfull) (fun i _ h2 ↦ hj.room i ?_) (on_ghost hj hS hm hP hN hg) (hN.imp_right fun h : j.Narrow e ↦ h.walk) hcal) fun st h ↦
      ghostRet_of hj hm hrt hlive htab hg h
    have h3 : i < (reg m .rdx).toNat := h2
    exact Nat.lt_of_lt_of_le (hm.rdx ▸ h3) hm.le

/-- **The claim's effect reads its bytes and its blocks.** -/
theorem ran_keep (hj : j.Ok e J) (hle : c.stop ≤ j.segs) {bs : List Region} {d d' : DataMem} (h : j.Ran c bs d)
    (hd : ∀ q, j.Rd e q ∨ j.W c q ∨ InWords bs q → d'.get? q = d.get? q) : j.Ran c bs d' := by
  obtain ⟨bl, hbl, hn, h⟩ := h
  refine ⟨bl, hbl, hn, fun i h1 h2 ↦ ⟨(h i h1 h2).1.keep fun q hq ↦ hd q ?_, (h i h1 h2).2.keep fun q hq ↦ hd q (.inr (.inl (.inl ⟨i, h1, h2, hq⟩)))⟩⟩
  rcases hq with hq | hq | hq | hq | ⟨k, hk, hq⟩
  · exact .inr (.inl (.inl ⟨i, h1, h2, hq⟩))
  · obtain ⟨b, hb, hq⟩ := hq
    exact .inr (.inr ⟨b, hbl.mem_iff.mpr (List.mem_flatMap.mpr ⟨i, List.mem_range'_1.mpr ⟨h1, by omega⟩, hb⟩), hq⟩)
  · exact .inl (.inl (.inr (.inl hq)))
  · obtain ⟨r, hr, hq⟩ := hj.kitRo q hq
    exact .inl (.inr (.inl ⟨r, List.mem_append_left _ (List.mem_append_left _ hr), hq⟩))
  · refine .inr (.inl (.inr ⟨i, h1, h2, k, hj.owned i (by omega) k hk, ?_, hq⟩))
    simp only [SegRun.segOwn, seg0, ProverAsm.Model.Segments.segInit, ProverAsm.Model.Segments.inRange, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq]
    exact hk

/-- **Each claim of the segments' job has its confined walk** (see the module's docstring), with one bound for every memory `e'` that has the job's bytes as `e`. The
claims' stop set `P` is named: every allocation failure, or the failed allocations and what these need (`Narrow`). -/
theorem seg_claims_at (hp : Placed code k) (hj : j.Ok e J) (hS : rt.budget ≤ j.S) {P stop : MachineState → Prop}
    (hP : ∀ st, ProverX64V3Clmul.Runtime.AllocAbort st → P st) (hN : (∀ st, AtAllocFailure st → P st) ∨ j.Narrow e)
    (hst : ∀ s st : MachineState, st.pc = s.pc → st.data.regs = s.data.regs → P s → stop st)
    (hcal : ∀ tb c m, ClaimTable (j.F e) j.Sd (j.Rd0 e) (j.W c) j.Pages m m.dmem → (∀ q, InWords (j.F e) q → ¬ GBase j.Sd (j.Rd0 e) (j.W c) (tableCellZ j.Pages).B m q) →
      Callees ({ onceCfg (tableCellZ j.Pages) (j.F e) rt j.Sd tb (j.Rd0 e) (j.W c) m with Stp := P } : RunCfg) j.K (ghostRt rt j.Sd tb (j.Rd0 e) (j.W c) (tableCellZ j.Pages).B m) j.S)
    {T' : Nat} {tbs : Nat → BitVec 64} {cell : BitVec 64} {job : Job} (hdata : job.data = j.E.env) (htasks : job.tasks = j.segs)
    (hentry : job.entry = Kraken.label! ExecuteRunClosure0.entryLabel) :
    ∃ N : Claim → Nat, ∀ e', (∀ q, j.Rd e q ∨ j.Wr 0 j.segs q → e'.get? q = e.get? q) →
      ClaimRunOnce (tableCellZ j.Pages) rt j.Sd T' tbs False job cell J (fun _ ↦ j.Rd e) j.W j.Ran N stop e' := by
  refine ClaimRunOnce.of_go (fun c bs d d' hc h hd ↦ ran_keep hj (htasks ▸ hc.2.1) h hd) fun e' he c hc m h1 h2 _ h4 h5 h6 ↦ ?_
  obtain ⟨a1, a2, a3, a4, a5, a6, -, -, -, a7⟩ := h1
  have hle : c.stop ≤ j.segs := htasks ▸ hc.2.1
  have hm : EntryAt j e J c m := ⟨hc.1, hle, a1.trans hdata, a2, a3, a4, a5, a6, a7, h2, h4, h5,
    fun q hq ↦ (h6 q hq).trans (he q (hq.imp_right (wr_sub (Nat.zero_le _) hle)))⟩
  have hRd : RdNum False (tbs c.worker) (j.Rd e) = j.Rd e := funext fun q ↦ propext ⟨fun h ↦ h.elim id fun h ↦ h.1.elim, .inl⟩
  rw [hRd, hentry]
  obtain ⟨N, h⟩ := seg_go (rt := rt) (tb := tbs c.worker) hp hj hS hm hP hN hst (hcal _ c m (claimTable hj hm) (shared_off hj hm))
  refine ⟨N, h.stops (fun bs st h ↦ .inr ?_) N [] .closed _⟩
  obtain ⟨b1, b2, b3, b4, bl, d, b5, ⟨bl', b6, b7⟩, b8⟩ := h
  exact ⟨b1, b2, b3, b4, ran_keep hj hle ⟨bl', b5.trans b6, b7⟩ fun q hq ↦ b8 q (by
    rcases hq with hq | hq | hq
    exacts [.inl hq, .inr (.inl hq), .inr (.inr (.inr (.inr hq)))])⟩

/-- **`seg_claims_at` for claims that may stop at each allocation failure's entry.** -/
theorem seg_claims (hp : Placed code k) (hj : j.Ok e J) (hS : rt.budget ≤ j.S) {stop : MachineState → Prop} (hst : ∀ st, AtAllocFailure st → stop st)
    (hcal : ∀ tb c m, ClaimTable (j.F e) j.Sd (j.Rd0 e) (j.W c) j.Pages m m.dmem → (∀ q, InWords (j.F e) q → ¬ GBase j.Sd (j.Rd0 e) (j.W c) (tableCellZ j.Pages).B m q) →
      Callees (onceCfg (tableCellZ j.Pages) (j.F e) rt j.Sd tb (j.Rd0 e) (j.W c) m) j.K (ghostRt rt j.Sd tb (j.Rd0 e) (j.W c) (tableCellZ j.Pages).B m) j.S)
    {T' : Nat} {tbs : Nat → BitVec 64} {cell : BitVec 64} {job : Job} (hdata : job.data = j.E.env) (htasks : job.tasks = j.segs)
    (hentry : job.entry = Kraken.label! ExecuteRunClosure0.entryLabel) :
    ∃ N : Claim → Nat, ∀ e', (∀ q, j.Rd e q ∨ j.Wr 0 j.segs q → e'.get? q = e.get? q) →
      ClaimRunOnce (tableCellZ j.Pages) rt j.Sd T' tbs False job cell J (fun _ ↦ j.Rd e) j.W j.Ran N stop e' :=
  seg_claims_at (P := AtAllocFailure) hp hj hS (fun _ h ↦ h.1) (.inl fun _ h ↦ h) (fun _ _ hpc _ ⟨l, hl, e⟩ ↦ hst _ ⟨l, hl, hpc.trans e⟩) hcal hdata htasks hentry

/-- **`seg_claims_at` for claims that stop only at a failed allocation.** -/
theorem seg_claims_abort (hp : Placed code k) (hj : j.Ok e J) (hS : rt.budget ≤ j.S) (hN : j.Narrow e) {stop : MachineState → Prop}
    (hst : ∀ st, ProverX64V3Clmul.Runtime.AllocAbort st → stop st)
    (hcal : ∀ tb c m, ClaimTable (j.F e) j.Sd (j.Rd0 e) (j.W c) j.Pages m m.dmem → (∀ q, InWords (j.F e) q → ¬ GBase j.Sd (j.Rd0 e) (j.W c) (tableCellZ j.Pages).B m q) →
      Callees ({ onceCfg (tableCellZ j.Pages) (j.F e) rt j.Sd tb (j.Rd0 e) (j.W c) m with Stp := ProverX64V3Clmul.Runtime.AllocAbort } : RunCfg) j.K
        (ghostRt rt j.Sd tb (j.Rd0 e) (j.W c) (tableCellZ j.Pages).B m) j.S)
    {T' : Nat} {tbs : Nat → BitVec 64} {cell : BitVec 64} {job : Job} (hdata : job.data = j.E.env) (htasks : job.tasks = j.segs)
    (hentry : job.entry = Kraken.label! ExecuteRunClosure0.entryLabel) :
    ∃ N : Claim → Nat, ∀ e', (∀ q, j.Rd e q ∨ j.Wr 0 j.segs q → e'.get? q = e.get? q) →
      ClaimRunOnce (tableCellZ j.Pages) rt j.Sd T' tbs False job cell J (fun _ ↦ j.Rd e) j.W j.Ran N stop e' :=
  seg_claims_at hp hj hS (fun _ h ↦ h) (.inr hN) (fun _ _ hpc hr ⟨⟨l, hl, e⟩, h⟩ ↦
    hst _ ⟨⟨l, hl, hpc.trans e⟩, h.of_eq hpc (congrArg (·.get64 .rdi) hr)⟩) hcal hdata htasks hentry

omit [GPowTable T] [SharedGPowTable T] [Host] in
/-- A byte that a claim writes, one of its segments writes. -/
private theorem wr_one {lo hi : Nat} {q : BitVec 64} (h : j.Wr lo hi q) : ∃ i, lo ≤ i ∧ i < hi ∧ j.Wr i (i + 1) q := by
  rcases h with ⟨i, a, b, h⟩ | ⟨i, a, b, h⟩
  · exact ⟨i, a, b, .inl ⟨i, Nat.le_refl _, Nat.lt_succ_self _, h⟩⟩
  · exact ⟨i, a, b, .inr ⟨i, Nat.le_refl _, Nat.lt_succ_self _, h⟩⟩

/-- **What the job shows of its claims' bytes and of `TABLE`** (`OnceUse`), at a memory `d` with the job's bytes. `hblk`: the table's blocks, if it is built, are the
job's bytes and none of the claims'. -/
theorem seg_use (hj : j.Ok e J) {T' : Nat} {d : DataMem} {σ : RtState} {tb' : Option GPowHdr} (ht : DlogTableAt σ d tb') (hal : (addrOf tableLabel).toNat % 8 = 0)
    (hblk : ∀ h, tb' = some h → ∀ q, InWords (h.blocks ProverAsm.Model.Hints.babyTable) q → J q ∧ ¬ (j.Rd e q ∨ j.Wr 0 j.segs q ∨ j.Pages q))
    (hgot : GotSlots σ d) (hl : LiveApart σ d) : OnceUse T' j.segs J (tableCellZ j.Pages) (fun _ ↦ j.Rd e) j.W j.Ran d :=
  ProverX64V3Clmul.Pool.SegRun.table_use ht hal
    (fun c c' hc hc' hr q hq ↦ ⟨fun hq' ↦ by
      obtain ⟨i, h1, h2, h3⟩ := wr_one hq
      obtain ⟨i', h1', h2', h3'⟩ := wr_one hq'
      have a := hc.2.1
      have b := hc'.2.1
      refine hj.wrApart i (by omega) i' (by omega) ?_ q h3 h3'
      rcases hr with hr | hr <;> omega, hj.wrOff q (wr_sub (Nat.zero_le _) hc.2.1 hq)⟩)
    (fun c bs d d' hc h hd ↦ ran_keep hj hc.2.1 h hd)
    (fun q hq ↦ hj.job q (.inr (.inr (.inr (tableCell_all.mp hq)))))
    (fun c q hc hq h ↦ hj.tableOff q (hq.imp_right fun hq ↦ .inl (wr_sub (Nat.zero_le _) hc.2.1 hq)) (tableCell_all.mp h))
    (fun h e q hq ↦ ⟨(hblk h e q hq).1, fun c hc ↦ ⟨fun hw ↦ (hblk h e q hq).2 (.inr (.inl (wr_sub (Nat.zero_le _) hc.2.1 hw))), fun hr ↦ (hblk h e q hq).2 (.inl hr)⟩⟩)
    (fun q hq ↦ ⟨hj.job q (.inr (.inr (.inl hq))), fun h e hb ↦ (hblk h e q hb).2 (.inr (.inr hq))⟩) hgot hl

omit [GPowTable T] [SharedGPowTable T] [Host] in
/-- What a claim of the job writes: nothing past the job's segments. -/
theorem segJob_w {T' : Nat} (hc : ClaimOf T' j.segs c) : j.W c = fun q ↦ c.stop ≤ j.segs ∧ j.W c q := funext fun _ ↦ propext ⟨fun h ↦ ⟨hc.2.1, h⟩, fun h ↦ h.2⟩

omit [GPowTable T] [SharedGPowTable T] in
/-- The confined walks depend on what the claims of the job write, not on other claims. -/
theorem _root_.ProverAsm.Runtime.ClaimRunOnce.congr {O : OnceCell} {S T' : Nat} {tbs : Nat → BitVec 64} {ids : Prop} {job : Job} {cell : BitVec 64} {R W W' : Claim → BitVec 64 → Prop}
    {Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop} {N : Claim → Nat} {stop : MachineState → Prop} (hW : ∀ c, ClaimOf T' job.tasks c → W c = W' c)
    (h : ClaimRunOnce O rt S T' tbs ids job cell J R W Q N stop e) : ClaimRunOnce O rt S T' tbs ids job cell J R W' Q N stop e := by
  intro c hc
  rw [← hW c hc]
  exact h c hc

omit [GPowTable T] [SharedGPowTable T] in
/-- The same for the job's side facts. -/
theorem _root_.ProverAsm.Runtime.OnceUse.congr {O : OnceCell} {T' n : Nat} {R W W' : Claim → BitVec 64 → Prop} {Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop}
    (hW : ∀ c, ClaimOf T' n c → W c = W' c) (h : OnceUse T' n J O R W Q e) : OnceUse T' n J O R W' Q e where
  apart c c' hc hc' := by rw [← hW c hc, ← hW c' hc']; exact h.apart c c' hc hc'
  frame c bs d d' hc := by rw [← hW c hc]; exact h.frame c bs d d' hc
  cell := h.cell
  off c q hc := by rw [← hW c hc]; exact h.off c q hc
  word := h.word
  noWrap := h.noWrap
  align := h.align
  read := h.read
  entry := h.entry.imp_right fun h' ↦ ⟨h'.1, fun q hq ↦ ⟨(h'.2 q hq).1, (h'.2 q hq).2.1, fun c hc ↦ by rw [← hW c hc]; exact (h'.2 q hq).2.2 c hc⟩⟩
  other := h.other
  valueOff := h.valueOff

end

#guard_axioms seg_claims
#guard_axioms seg_claims_abort
#guard_axioms seg_use

end ProverX64V3Clmul.Execute.SegRun.Worker
