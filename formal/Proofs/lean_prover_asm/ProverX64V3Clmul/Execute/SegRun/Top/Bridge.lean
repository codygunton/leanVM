module

public import ProverX64V3Clmul.Execute.SegRun.Top.AtFin
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Base
public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Stack
public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Write
public import Elf.X64.Sym.Cfg.RtKeep

/-!
# `segments::run`'s cuts (x86-64): from a cut to a part's symbolic template and back

Every part of `segments::run` proves its walks on symbolic templates built by `Serial.sc`
(`Elf.X64.Sym.Cfg.At2`, frame size `2448`): region 0 the frame from `R - 8` (2456 bytes), 1 to 5
the result, the plan's header, the `Mem`, the `Run`, the steps' `Vec`, 6 to 12 the label regions
(`baseRegions`), a part's own regions from 13. This module fixes what the parts share:

- the outer memory `Out c`: every byte outside the five writable regions (`wrs`); no heap part
  (`NoH`); so `At2`'s frame says nothing, and the memory facts are the cut's (`Sofar`);
- the ghosts `BaseG c it g`: 0 to 17 the entry's (`Fixed`), 18 to 24 the label regions' bases,
  40 to 43 the plan's words `8`, `16`, `40`, `32`, 44 `IN_TASK`'s address `it`;
- the entry's address facts `Layout c` (the regions do not wrap, are data memory at the entry, the
  writable ones apart from every other; RSP `8` modulo `16`), proved once at the entry.

The bridge:

- `at2_of_base`: a cut's `Base` and `HeadSlots`, with a template's own registers, words, regions
  and aliases, is `At2` at that template;
- `sc_at`, `sc_saved`, `sc_headSlots`: `At2` at a template gives the cut's pc and RSP,
  the frame's saved words and `HeadSlots` back (`base_of_at2` with the cut's `Sofar`);
- `Sofar.leaf`: `Sofar` across a walk's leaf whose writes lie in bytes the call writes itself
  (`LimGood`; `limGood_base` for the frame below the pushes and the objects);
- `BaseG.of_gOf`: the ghosts across an edge that binds none of them.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

open ProverAsm.Statement.TranscriptTier

open ProverX64V3Clmul.Hints

open ProverX64V3Clmul.Hints (get?_of_wordAt byteOf_eq' wordAt_of_kword)

open ProverX64V3Clmul.Execute.WalkMem

open ProverX64V3Clmul.Execute.ExecOnce

@[expose] public section

/-- **The five regions the call writes**: the frame from `R - 8` (a callee's return slot, the
locals, the pushes, the return address), the result, the `Mem`, the `Run`, the steps' `Vec`. -/
def wrs [Kraken.Labels] (c : Ctx) : List Region :=
  [(c.R - 8#64, 2456), (c.res, 104), (c.ma, 768), (c.ra, 288), (c.la, 24)]

/-- **The outer memory** of the templates: every byte outside the writable regions. -/
def Out [Kraken.Labels] (c : Ctx) (a : BitVec 64) : Prop := ¬ InRegions (wrs c) a

/-- **What the call may have unmapped at a cut**: the runtime's memory at the entry and the objects' old blocks,
outside the regions that the call writes itself. -/
abbrev Ctx.relB [Kraken.Labels] (c : Ctx) (p : BitVec 64) : Prop :=
  (c.σ0.own p ∨ InRegions c.bl0 p) ∧ Out c p

/-- The last argument of the templates' `At2` and `CallEff`: what a cut keeps of the entry's memory. -/
abbrev Ctx.rel [Kraken.Labels] (c : Ctx) : Option (BitVec 64 → Prop) := rtRel c.relB

/-- No heap part. -/
def NoH : (Nat → BitVec 64) → BitVec 64 → Prop := fun _ _ ↦ False

/-- **The regions every template has** (`Serial.baseRs` at `BaseG`'s ghosts). -/
def baseRegions [Kraken.Labels] (c : Ctx) : List Region :=
  [(c.R - 8#64, 2456), (c.res, 104), (c.pl, 48), (c.ma, 768), (c.ra, 288), (c.la, 24),
    (gotAddr "malloc", 8), (gotAddr "free", 8), (gotAddr "calloc", 8), (gotAddr "bcmp", 8),
    (addrOf Serial.lcpi0, 16), (addrOf Serial.lcpi1, 16), (addrOf ProverAsm.Runtime.topologyLabel, 20)]

/-- **A byte of the `Run` that no constant read touches**: none of the plan's shared reads
(`c.K.reads`), the walk's read-only data (`roData`), the hints' constants (`ConstByte`), the
vtable's word at `32`, the error strings, `segments::run`'s constant pools (`runRoData`),
`Prediction::args`' (`ArgsFoot`: hashbrown's empty table and its 16-byte constants) and the segment
workers' kit's (`KS.ro`, `KS.reads`). A write of the `Run` (`run.steps += r.steps`) keeps what
reads those (`RunEnv`, `ArgsEnv`, the outputs' facts). -/
def RunOff [Kraken.Labels] (c : Ctx) (p : BitVec 64) : Prop :=
  ¬ c.K.reads p ∧ (∀ r ∈ roData, ¬ InRange r.1 r.2 p) ∧ ¬ ConstByte p ∧
    ¬ InRange (addrOf vtableLabel + 32#64) 8 p ∧ ¬ InRegions errConstRegions p ∧
    (∀ q ∈ runRoData, ¬ InRange (addrOf q.1) q.2.length p) ∧
    ¬ InRange (addrOf SegRun.Args.emptyTableLabel) 32 p ∧
    (∀ q ∈ SegRun.Args.argsConsts, ¬ InRange (addrOf q.1) q.2.length p) ∧
    ¬ InRegions c.KS.ro p ∧ ¬ c.KS.reads p

/-- The writable regions' indices among `baseRegions`. -/
def wIdx : List Nat := [0, 1, 3, 4, 5]

/-- **The entry's address facts**: the base regions do not wrap and are data memory at the entry,
each writable one apart from every other; RSP is `8` modulo `16`. -/
structure Layout [Kraken.Labels] (c : Ctx) : Prop where
  noWrap : ∀ r ∈ baseRegions c, NoWrap r.1 r.2
  mapped : ∀ r ∈ baseRegions c, Mapped c.m0.dmem r.1 r.2
  apart : ∀ i j (a b : Region), i ∈ wIdx → i ≠ j → (baseRegions c)[i]? = some a →
    (baseRegions c)[j]? = some b → Apart a.1 a.2 b.1 b.2
  align : (rspOf c.m0).toNat % 16 = 8
  /-- `.LCPI485_0` and `.LCPI485_1` are 16-aligned (`vmovdqa`; `SegRunPre.runRo`). -/
  lcpi : (addrOf Serial.lcpi0).toNat % 16 = 0 ∧ (addrOf Serial.lcpi1).toNat % 16 = 0
  /-- The constant pools (`runRoData`) at the entry: data memory, neither the runtime's nor the
  caller's blocks' (`SegRunPre.runRo`). -/
  runRo0 : ∀ q ∈ runRoData, ∀ i < 16, ¬ c.σ0.own (addrOf q.1 + BitVec.ofNat 64 i) ∧
    ¬ InRegions c.bl0 (addrOf q.1 + BitVec.ofNat 64 i) ∧
    (c.m0.dmem.get? (addrOf q.1 + BitVec.ofNat 64 i)).isSome
  /-- The plan's header (region 2) and `TOPOLOGY` (region 12) at the entry: data memory, neither
  the runtime's nor the caller's blocks', so apart from every block the call hands out
  (`Sofar.lv_not_entry`). -/
  entry0 : ∀ p, InRegions [(c.pl, 48), (addrOf ProverAsm.Runtime.topologyLabel, 20)] p →
    ¬ c.σ0.own p ∧ ¬ InRegions c.bl0 p ∧ (c.m0.dmem.get? p).isSome
  /-- The plan's first word off the call's stack (`SegRunPre.planHead`); its other header bytes
  are shared reads (`K.shared_hdr`, `RunEnv.readsOk`). -/
  planHeadOff : ∀ i < 8, ¬ scratchRet c.m0 (c.S + segRunFrame) (c.pl + BitVec.ofNat 64 i)
  /-- The `Run`'s bytes are none of the constant reads (`RunOff`), so a write of the `Run`
  (`run.steps += r.steps`) keeps what reads them (`RunEnv`, `ArgsEnv`, `ObjsHeld`, the outputs'
  facts). Producer: `Layout.runOff_of_pre` where `Layout` is built at the entry (`SegRunPre`'s
  `wOk`, `errConsts`, `runRo`, `segRo`, `disj`; the kit's part from `WorkerPre.kitRo`'s bound and
  the open `hkitReads`). -/
  runOff : ∀ p, InRange c.ra runBytes p → RunOff c p
  /-- No byte of the hole is data memory at the entry (`SegRunPre.hole`). -/
  hole : HoleUnmapped c.m0.dmem

/-- A byte of a range is its base plus an offset below its length (as
`ProverAsm.Commit.X64.InRange.exists`, whose module this one does not import). -/
private theorem inRange_exists {b p : BitVec 64} {n : Nat} (h : InRange b n p) :
    ∃ i < n, p = b + BitVec.ofNat 64 i :=
  ⟨(p - b).toNat, h, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm,
    BitVec.sub_add_cancel]⟩

/-- A byte of `n` bytes from `a` is none of `k` bytes from `b` apart from them. -/
private theorem inRange_apart_not {a b q : BitVec 64} {n k : Nat} (h : Apart a n b k)
    (ha : NoWrap a n) (hb : NoWrap b k) (hq : InRange a n q) : ¬ InRange b k q := fun hq' ↦ by
  unfold NoWrap at ha hb
  rw [ProverX64V3Clmul.Runtime.inRange_iff ha] at hq
  rw [ProverX64V3Clmul.Runtime.inRange_iff hb] at hq'
  clear ha hb
  unfold Apart at h
  omega

/-- **What the call writes is off the segment workers' constants** (`walkConsts`): `SegRunPre` keeps
the objects and the caller's blocks (`WalkW`) off each of its regions. -/
theorem walkConsts_off [Host] {c : Ctx}
    (h : SegRunPre c.K c.E c.rt c.S c.σ0 c.plan c.prog c.threads c.x0 c.es0 c.bl0 c.tb0 c.m0)
    {p : BitVec 64} (hW : ProverX64V3Clmul.Execute.WalkMem.WalkW c.m0 c.bl0 p) :
    ∀ r ∈ SegRun.walkConsts, ¬ InRange r.1 r.2 p := by
  obtain ⟨-, -, -, -, -, hro, hlk, hfr, hvt, her, hpl⟩ := h.wOk p hW
  have hseg : ∀ r ∈ segRunRoRegions, ¬ InRange r.1 r.2 p := fun r hr hin ↦ by
    obtain ⟨i, hi, e⟩ := inRange_exists hin
    rw [e] at hW
    exact ((h.segRo.2.1 r hr).2.2.2 i hi).2.2.1 hW
  intro r hr hin
  unfold SegRun.walkConsts at hr
  rcases List.mem_append.mp hr with hr | hr
  · rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · rcases List.mem_append.mp hr with hr | hr
        · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hr
          exact hlk l hl hin
        · rcases List.mem_cons.mp hr with rfl | hr
          · exact hfr hin
          · rcases List.mem_cons.mp hr with rfl | hr
            · exact hvt hin
            · rcases List.mem_cons.mp hr with rfl | hr
              · exact her hin
              · cases hr
      · exact hpl r hr hin
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact hseg (addrOf SegRun.Args.emptyGroupLabel, 16)
          (List.mem_append_right _ (List.mem_append_right _
            (List.mem_map.mpr ⟨_, List.mem_cons_self, rfl⟩))) hin
      · refine hro r ?_ hin
        unfold roData
        unfold keccakRoRegions at hr
        exact List.mem_append_right _ hr
  · exact (h.errConsts.2.2 p ⟨r, hr, hin⟩).1 hW

/-- **`Layout.runOff` at the entry**: the `Run` is written by the call (`WalkW`'s third region),
so `SegRunPre` keeps it off the shared reads, `roData`, the hints' constants and the vtable's word
(`wOk`, the segment workers' pools too), the error strings (`errConsts`), the constant pools
(`runRo`) and `Prediction::args`' data (`segRo`: the empty table, the 16-byte constants, the
static empty group); the `Mem` and the blocks `bl0` apart from it (`disj`).

The segment workers' kit (`c.KS`, a choice of `segments::run`'s proof that `SegRunPre` does not
name) enters by two hypotheses:

- `hkitRo`: its read-only data is among `walkConsts`. This is `WorkerPre.kitRo`'s statement, about
  the kit alone: any `WorkerPre c.KS …` gives it, and the worker's kit
  `SegWalk.Kit.workerKit` (`ro := walkConsts`) by `fun _ h ↦ h`. `SegRunPre` keeps the `Run` off
  every region of `walkConsts`.
- `hkitReads`: its shared reads among the call's (`c.K.reads`), the `Mem`'s bytes (the g-power
  table's header at `Mem + 48`) and the call's blocks (the g-power table's, the streams' entries).
  OPEN; producer: the composition that fixes `c.KS` (`workerKit` of its shared reads), Agent B. -/
theorem Layout.runOff_of_pre [Host] {c : Ctx}
    (h : SegRunPre c.K c.E c.rt c.S c.σ0 c.plan c.prog c.threads c.x0 c.es0 c.bl0 c.tb0 c.m0)
    (hkitRo : ∀ q, InRegions c.KS.ro q → InRegions SegRun.walkConsts q)
    (hkitReads : ∀ q, c.KS.reads q →
      c.K.reads q ∨ InRegions ((c.ma, WalkMem.memBytes) :: c.bl0) q) :
    ∀ p, InRange c.ra runBytes p → RunOff c p := by
  intro p hp
  have hW : ProverX64V3Clmul.Execute.WalkMem.WalkW c.m0 c.bl0 p :=
    ⟨(c.ra, runBytes), List.mem_append_left _ (by simp [Ctx.ra]), hp⟩
  obtain ⟨-, -, hrd, -, -, hro, hlk, hfr, hvt, herr, -⟩ := h.wOk p hW
  have hseg : ∀ r ∈ segRunRoRegions, ¬ InRange r.1 r.2 p := fun r hr hin ↦ by
    obtain ⟨i, hi, e⟩ := inRange_exists hin
    rw [e] at hW
    exact ((h.segRo.2.1 r hr).2.2.2 i hi).2.2.1 hW
  have hwc := walkConsts_off h hW
  have hobj : ∀ r ∈ (c.ma, WalkMem.memBytes) :: c.bl0, ¬ InRange r.1 r.2 p := by
    obtain ⟨hnw, hpw⟩ := h.disj
    rw [List.pairwise_append] at hpw
    obtain ⟨hpw4, -, hpwx⟩ := hpw
    have hnr : NoWrap c.ra runBytes :=
      hnw (c.ra, runBytes) (List.mem_append_left _ (by simp [Ctx.ra]))
    intro r hr hin
    rcases List.mem_cons.mp hr with rfl | hb
    · have hap : Apart c.ma WalkMem.memBytes c.ra runBytes :=
        (List.pairwise_cons.mp (List.pairwise_cons.mp hpw4).2).1 _ List.mem_cons_self
      exact inRange_apart_not hap
        (hnw (c.ma, WalkMem.memBytes) (List.mem_append_left _ (by simp [Ctx.ma]))) hnr hin hp
    · exact inRange_apart_not (hpwx (c.ra, runBytes) (by simp [Ctx.ra]) r hb) hnr
        (hnw r (List.mem_append_right _ hb)) hp hin
  refine ⟨hrd, hro, ?_, hvt, fun he ↦ (h.errConsts.2.2 p he).1 hW,
    fun q hq hin ↦ (h.runRo.2.2 p ⟨_, List.mem_map.mpr ⟨q, hq, rfl⟩, hin⟩).1 hW,
    hseg (addrOf SegRun.Args.emptyTableLabel, 32)
      (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)),
    fun q hq hin ↦ ?_, fun hk ↦ ?_, fun hk ↦ ?_⟩
  · rintro (⟨l, hl, hin⟩ | hin | hin)
    · exact hlk l hl hin
    · exact hfr hin
    · exact herr hin
  · have hlen : ∀ q ∈ SegRun.Args.argsConsts, q.2.length = 16 := by
      simp [SegRun.Args.argsConsts]
    rw [hlen q hq] at hin
    exact hseg (addrOf q.1, 16)
      (List.mem_append_right _ (List.mem_append_right _ (List.mem_map.mpr ⟨q, hq, rfl⟩))) hin
  · obtain ⟨r, hr, hin⟩ := hkitRo p hk
    exact hwc r hr hin
  · rcases hkitReads p hk with hK | ⟨r, hr, hin⟩
    · exact hrd hK
    · exact hobj r hr hin

/-- **The `Run`'s steps word is off the constant reads** (`Layout.runOff`). -/
theorem Layout.stepsWord_off [Kraken.Labels] {c : Ctx} (hL : Layout c) {p : BitVec 64}
    (hp : InRange (c.ra + 264#64) 8 p) : RunOff c p := by
  obtain ⟨k, hk, rfl⟩ := inRange_exists hp
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact hL.runOff _ (inRange_off0 (show 264 + k < 288 by omega))

/-- **The templates' shared ghosts**: the entry's (`Fixed`), the label regions' bases, the plan's
words `8`, `16`, `40`, `32` (40 to 43), `IN_TASK`'s address (44). -/
structure BaseG [Host] (c : Ctx) (it : BitVec 64) (g : Nat → BitVec 64) : Prop where
  fixed : Fixed c.m0 Serial.frameSize g
  g18 : g 18 = gotAddr "malloc"
  g19 : g 19 = gotAddr "free"
  g20 : g 20 = gotAddr "calloc"
  g21 : g 21 = gotAddr "bcmp"
  g22 : g 22 = addrOf Serial.lcpi0
  g23 : g 23 = addrOf Serial.lcpi1
  g24 : g 24 = addrOf ProverAsm.Runtime.topologyLabel
  plan8 : (g 40).toNat = wordOf c.m0.dmem (c.pl + 8#64) 8
  plan16 : (g 41).toNat = wordOf c.m0.dmem (c.pl + 16#64) 8
  plan40 : (g 42).toNat = wordOf c.m0.dmem (c.pl + 40#64) 8
  plan32 : (g 43).toNat = wordOf c.m0.dmem (c.pl + 32#64) 8
  it : g 44 = it

/-- **A range a leaf may write** (`(r, lo, hi)` of the template's environment `env`): bytes the call
writes itself (`Wable`) below the pushed registers' words. -/
def LimGood [Kraken.Labels] (c : Ctx) (lv : List Region) (env : Env) (q : Nat × Nat × Nat) : Prop :=
  ∀ a, InLim env [q] a → Wable c lv a ∧ ¬ InRange (c.R + 2392#64) 56 a

end

/-! ## Facts of the base regions -/

public section

variable [Kraken.Labels] {c : Ctx}

theorem baseRegions_length (c : Ctx) : (baseRegions c).length = 13 := rfl

omit [Kraken.Labels] in
theorem wIdx_of : ∀ r < 13, r ∉ Serial.baseRo → r ∈ wIdx := by decide

omit [Kraken.Labels] in
theorem not_baseRo_of_wIdx : ∀ r ∈ wIdx, r ∉ Serial.baseRo := by decide

omit [Kraken.Labels] in
theorem wIdx_lt : ∀ r ∈ wIdx, r < 13 := by decide

/-- A writable base region is one of `wrs`. -/
theorem wrs_of_wIdx {r : Nat} (hr : r ∈ wIdx) {b : Region} (hb : (baseRegions c)[r]? = some b) :
    b ∈ wrs c := by
  simp only [wIdx, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> cases hb <;> simp [wrs]

/-- Each of `wrs` is a writable base region. -/
theorem wIdx_of_wrs {b : Region} (hb : b ∈ wrs c) : ∃ r ∈ wIdx, (baseRegions c)[r]? = some b := by
  simp only [wrs, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl
  exacts [⟨0, by decide, rfl⟩, ⟨1, by decide, rfl⟩, ⟨3, by decide, rfl⟩, ⟨4, by decide, rfl⟩,
    ⟨5, by decide, rfl⟩]

/-- **The objects do not wrap** (`Layout`'s). -/
theorem Layout.objs_noWrap (hL : Layout c) : ∀ r ∈ objRegions c, NoWrap r.1 r.2 := by
  intro r hr
  simp only [objRegions, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact hL.noWrap (c.res, 104) (by simp [baseRegions])
  · exact hL.noWrap (c.ma, 768) (by simp [baseRegions])
  · exact hL.noWrap (c.ra, 288) (by simp [baseRegions])
  · exact hL.noWrap (c.la, 24) (by simp [baseRegions])

/-- **A live block of the call holds no byte that was data memory at the entry, neither the
runtime's nor the caller's blocks'**: it is the caller's, or was the runtime's or unmapped at the
entry (`Sofar.handed`). -/
theorem Sofar.lv_not_entry {σ : RtState} {lv : List Region} {tb : Option GPowHdr}
    {d : DataMem} (h : Sofar c σ lv tb d) {b : Region} (hb : b ∈ lv) {p : BitVec 64}
    (h1 : ¬ c.σ0.own p) (h2 : ¬ InRegions c.bl0 p) (h3 : (c.m0.dmem.get? p).isSome) :
    ¬ InRange b.1 b.2 p := by
  intro hin
  rcases h.handed b hb with hb0 | hh
  · exact h2 ⟨b, hb0, hin⟩
  · obtain ⟨hj, he⟩ := eq_add_of_inRange hin
    obtain ⟨hx, -, -⟩ := hh.2.2 _ hj
    rw [he] at hx
    rcases hx with hx | hx | hx
    · exact h1 hx
    · rw [Option.isNone_iff_eq_none.mp hx] at h3
      exact absurd h3 (by decide)
    · exact h2 hx

/-- **A live block of the call holds no constant pool's byte** (`.LCPI485_*`). -/
theorem Sofar.lv_not_runRo (hL : Layout c) {σ : RtState} {lv : List Region} {tb : Option GPowHdr}
    {d : DataMem} (h : Sofar c σ lv tb d) {b : Region} (hb : b ∈ lv) {q : Label × List UInt8}
    (hq : q ∈ runRoData) {i : Nat} (hi : i < 16) :
    ¬ InRange b.1 b.2 (addrOf q.1 + BitVec.ofNat 64 i) :=
  let ⟨h1, h2, h3⟩ := hL.runRo0 q hq i hi
  h.lv_not_entry hb h1 h2 h3

/-- **A live block of the call holds no byte of the plan's header or of `TOPOLOGY`.** -/
theorem Sofar.lv_not_entry0 (hL : Layout c) {σ : RtState} {lv : List Region}
    {tb : Option GPowHdr} {d : DataMem} (h : Sofar c σ lv tb d) {b : Region} (hb : b ∈ lv)
    {p : BitVec 64} (hp : InRegions [(c.pl, 48), (addrOf ProverAsm.Runtime.topologyLabel, 20)] p) :
    ¬ InRange b.1 b.2 p :=
  let ⟨h1, h2, h3⟩ := hL.entry0 p hp
  h.lv_not_entry hb h1 h2 h3

omit [Kraken.Labels] in
/-- A byte of two apart ranges is in at most one. -/
theorem notInRange_of_apart {a b q : BitVec 64} {n k : Nat} (h : Apart a n b k) (ha : NoWrap a n)
    (hb : NoWrap b k) (hq : InRange a n q) : ¬ InRange b k q := fun hq' ↦ by
  unfold NoWrap at ha hb
  rw [inRange_iff ha] at hq; rw [inRange_iff hb] at hq'
  unfold Apart at h
  omega

omit [Kraken.Labels] in
/-- `x - N` for `N ≤ x`. -/
theorem toNat_sub_ofNat_le {x : BitVec 64} {N : Nat} (h : N ≤ x.toNat) :
    (x - BitVec.ofNat 64 N).toNat = x.toNat - N := by
  have hN : N < 2 ^ 64 := lt_of_le_of_lt h x.isLt
  have e : (BitVec.ofNat 64 N).toNat = N := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hN]
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, e]; exact h), e]

/-- The frame's base, from RSP at the entry. -/
theorem Ctx.R8_toNat (c : Ctx) (h : 2448 ≤ (rspOf c.m0).toNat) :
    (c.R - 8#64).toNat = (rspOf c.m0).toNat - 2448 := by
  have e : c.R - 8#64 = rspOf c.m0 - BitVec.ofNat 64 2448 := by
    unfold Ctx.R
    rw [show BitVec.ofNat 64 2448 = 2440#64 + 8#64 from rfl]
    abel
  rw [e, toNat_sub_ofNat_le h]

/-- The pushed registers' words, from the frame's base. -/
theorem Layout.push_toNat (hL : Layout c) :
    (c.R + 2392#64).toNat = (c.R - 8#64).toNat + 2400 := by
  have hfnw : (c.R - 8#64).toNat + 2456 ≤ 2 ^ 64 := hL.noWrap _ List.mem_cons_self
  rw [show c.R + 2392#64 = c.R - 8#64 + BitVec.ofNat 64 2400 by
    rw [show BitVec.ofNat 64 2400 = 8#64 + 2392#64 from rfl]; abel,
    toNat_add_ofNat _ _ (by omega)]

/-- **An object's byte** is written by the call itself and is none of the pushed registers'. -/
theorem obj_good (hL : Layout c) {lv : List Region} {r : Nat} (hr : r ∈ wIdx) (hr0 : r ≠ 0)
    {b : Region} (hb : (baseRegions c)[r]? = some b) (hobj : b ∈ objRegions c) {a : BitVec 64}
    (h1 : b.1.toNat ≤ a.toNat) (h2 : a.toNat < b.1.toNat + b.2) :
    Wable c lv a ∧ ¬ InRange (c.R + 2392#64) 56 a := by
  have hnw : b.1.toNat + b.2 ≤ 2 ^ 64 := hL.noWrap b (List.mem_of_getElem? hb)
  have hfnw : (c.R - 8#64).toNat + 2456 ≤ 2 ^ 64 := hL.noWrap _ List.mem_cons_self
  have hap : b.1.toNat + b.2 ≤ (c.R - 8#64).toNat ∨ (c.R - 8#64).toNat + 2456 ≤ b.1.toNat :=
    hL.apart r 0 b _ hr hr0 hb rfl
  refine ⟨.inr ⟨b, List.mem_append_left _ hobj, (inRange_iff hnw).mpr ⟨h1, h2⟩⟩, fun hin ↦ ?_⟩
  have hp := hL.push_toNat
  rw [inRange_iff (by rw [hp]; omega), hp] at hin
  omega

omit [Kraken.Labels] in
/-- Byte `i` of `n` bytes from `b` is in them. -/
theorem inRange_of_lt {b : BitVec 64} {n i : Nat} (hn : n < 2 ^ 64) (hi : i < n) :
    InRange b n (b + BitVec.ofNat 64 i) := by
  unfold InRange
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact hi

/-- A byte of a base region that is not writable is outer memory. -/
theorem out_of_not_wIdx (hL : Layout c) {r : Nat} (hr : r ∉ wIdx) {b : Region}
    (hb : (baseRegions c)[r]? = some b) {i : Nat} (hi : i < b.2) : Out c (b.1 + BitVec.ofNat 64 i) := by
  rintro ⟨w, hw, hin⟩
  obtain ⟨j, hj, hbj⟩ := wIdx_of_wrs hw
  have hne : j ≠ r := fun h ↦ hr (h ▸ hj)
  have hap := hL.apart j r w b hj hne hbj hb
  have hnw := hL.noWrap b (List.mem_of_getElem? hb)
  have hnw' := hL.noWrap w (List.mem_of_getElem? hbj)
  have hb2 : b.2 < 2 ^ 64 := by
    have := (List.mem_of_getElem? hb)
    simp only [baseRegions, List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  exact notInRange_of_apart hap.symm hnw hnw' (inRange_of_lt hb2 hi) hin

/-- A byte of a writable region is not outer memory. -/
theorem not_out_of_wIdx {r : Nat} (hr : r ∈ wIdx) {b : Region}
    (hb : (baseRegions c)[r]? = some b) {i : Nat} (hi : i < b.2) :
    ¬ Out c (b.1 + BitVec.ofNat 64 i) := fun h ↦ by
  have hw := wrs_of_wIdx hr hb
  have hb2 : b.2 < 2 ^ 64 := by
    simp only [wrs, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with h | h | h | h | h <;> subst h <;> simp
  exact h ⟨b, hw, inRange_of_lt hb2 hi⟩

end

/-! ## The templates' regions -/

public section

variable [Host] {c : Ctx} {it : BitVec 64} {g : Nat → BitVec 64}

theorem BaseG.g17 (hg : BaseG c it g) : g 17 = c.R - 8#64 := by
  rw [hg.fixed.base_eq]
  show rspOf c.m0 - BitVec.ofNat 64 2448 = rspOf c.m0 - 2440#64 - 8#64
  rw [show BitVec.ofNat 64 2448 = 2440#64 + 8#64 from rfl]
  abel

/-- **A template's regions**: the base regions, then its own. -/
theorem BaseG.regions (hg : BaseG c it g) (i : Nat) (regs : List (Reg64 × Sym))
    (words : List Write) (rs : List (Nat × Nat)) (al : List (Sym × Nat × Int))
    (ro born : List Nat) (vregs : List (RegMm × List Sym)) (ret : Nat)
    (labs : List (Label × Nat)) (bnds : List (Sym × Nat)) (dty : List (Nat × Nat × Nat)) :
    (Serial.sc i regs words rs al ro born vregs ret labs bnds dty).regions g =
      baseRegions c ++ rs.map fun p ↦ (g p.1, p.2) := by
  show (Serial.baseRs ++ rs).map (fun p ↦ (g p.1, p.2)) = _
  rw [List.map_append]
  congr 1
  have hr : ∀ r : Reg64, g r.idx = reg c.m0 r := hg.fixed.regs
  simp only [Serial.baseRs, List.map_cons, List.map_nil, hg.g17, hr, hg.g18, hg.g19, hg.g20,
    hg.g21, hg.g22, hg.g23, hg.g24]
  rfl

/-- A base region's place in a template. -/
theorem BaseG.region_base (hg : BaseG c it g) {i : Nat} {regs : List (Reg64 × Sym)}
    {words : List Write} {rs : List (Nat × Nat)} {al : List (Sym × Nat × Int)}
    {ro born : List Nat} {vregs : List (RegMm × List Sym)} {ret : Nat} {labs : List (Label × Nat)} {bnds : List (Sym × Nat)}
    {dty : List (Nat × Nat × Nat)} {r : Nat} (hr : r < 13) :
    ((Serial.sc i regs words rs al ro born vregs ret labs bnds dty).regions g)[r]? = (baseRegions c)[r]? := by
  rw [hg.regions, List.getElem?_append_left (by rw [baseRegions_length]; exact hr)]

/-- **The ghosts across an edge** that binds none of them (`σ` from 45 on). -/
theorem BaseG.of_gOf (hg : BaseG c it g) {σ : List (Nat × Sym)} (hσ : ∀ q ∈ σ, 45 ≤ q.1)
    {env : Env} (hv : ∀ j, env.vars j = g j) : BaseG c it (gOf σ env) := by
  have hs : ∀ j < 45, gOf σ env j = g j := fun j hj ↦ by
    unfold gOf sv
    have : σ.lookup j = none := by
      rw [List.lookup_eq_none_iff]
      intro q hq
      have := hσ q hq
      simp only [bne_iff_ne, ne_eq]
      omega
    rw [this]
    exact hv j
  refine ⟨⟨fun r ↦ (hs _ (by cases r <;> decide)).trans (hg.fixed.regs r),
      (hs 16 (by decide)).trans hg.fixed.ret, by rw [hs 17 (by decide)]; exact hg.fixed.base⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    rw [hs _ (by decide)]
  exacts [hg.g18, hg.g19, hg.g20, hg.g21, hg.g22, hg.g23, hg.g24, hg.plan8, hg.plan16,
    hg.plan40, hg.plan32, hg.it]

end

/-! ## From a cut to a template -/

public section

variable [Host] {c : Ctx} {it : BitVec 64} {g : Nat → BitVec 64}

omit [Host] in
/-- A word of the frame (`R + o`), as bytes of region 0 at `o + 8`. -/
theorem frame_byte [Kraken.Labels] {c : Ctx} {d : DataMem} {o off v : Nat}
    (h : WordAt d (c.R + BitVec.ofNat 64 o) 8 v) (ho : o + 8 = off) {x : BitVec 64}
    (hx : x.toNat = v) {i : Nat} (hi : i < 8) :
    d.get? (c.R - 8#64 + BitVec.ofNat 64 (off + i)) = some (Sym.byteOf x i) := by
  subst ho
  rw [show c.R - 8#64 + BitVec.ofNat 64 (o + 8 + i) = c.R + BitVec.ofNat 64 o + BitVec.ofNat 64 i by
    rw [BitVec.ofNat_add, BitVec.ofNat_add]; abel, get?_of_wordAt h hi, byteOf_eq', hx]

omit [Host] in
/-- A word's bytes at `a + 0 + i`. -/
theorem word_byte {d : DataMem} {a : BitVec 64} {v : Nat} (h : WordAt d a 8 v) {x : BitVec 64}
    (hx : x.toNat = v) {i : Nat} (hi : i < 8) :
    d.get? (a + BitVec.ofNat 64 (0 + i)) = some (Sym.byteOf x i) := by
  rw [Nat.zero_add, get?_of_wordAt h hi, byteOf_eq', hx]

omit [Host] in
/-- `x + o` modulo `16`, from `x` modulo `16`. -/
theorem toNat_add_mod16 {x : BitVec 64} {a o : Nat} (hx : x.toNat % 16 = a) (ho : o < 2 ^ 64) :
    (x + BitVec.ofNat 64 o).toNat % 16 = (a + o) % 16 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ho,
    Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2 ^ 64), Nat.add_mod, hx, Nat.add_mod_mod]

omit [Host] in
/-- `x - 2448` modulo `16`, from `x` modulo `16`. -/
theorem toNat_sub2448_mod16 {x : BitVec 64} (hx : x.toNat % 16 = 8) :
    (x - BitVec.ofNat 64 2448).toNat % 16 = 8 := by
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2 ^ 64),
    Nat.add_mod, hx]

/-- **The frame's 16-byte spills are aligned** (`Serial.spillAligned`). -/
theorem spill_ok (hg : BaseG c it g) (hL : Layout c) {env : Env}
    (h0 : env.regions[0]? = some (c.R - 8#64, 2456))
    (h10 : env.regions[10]? = some (addrOf Serial.lcpi0, 16))
    (h11 : env.regions[11]? = some (addrOf Serial.lcpi1, 16)) :
    ∀ q ∈ Serial.spillAligned, (q.1.eval env).toNat < q.2 := by
  have hb : (c.R - 8#64).toNat % 16 = 8 := by
    rw [← hg.g17, hg.fixed.base_eq]; exact toNat_sub2448_mod16 hL.align
  have hq : ∀ o : Nat, o < 2 ^ 64 → (o + 8) % 16 = 0 →
      ((alignFactAt 0 o 16).1.eval env).toNat < (alignFactAt 0 o 16).2 := by
    intro o ho h16
    show (BinOp.apply .and .W64 ((Sym.ptr 0 (o : Int)).eval env) (BitVec.ofNat 64 15)).toNat < 1
    rw [eval_ptr h0 o]
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_and]
    rw [show (BitVec.ofNat 64 15).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      toNat_add_mod16 hb ho, Nat.add_comm, h16]
    decide
  have hl : ∀ (r : Nat) (b : BitVec 64), env.regions[r]? = some (b, 16) → b.toNat % 16 = 0 →
      ((alignFact r 16).1.eval env).toNat < (alignFact r 16).2 := by
    intro r b hr hb16
    show (BinOp.apply .and .W64 ((Sym.ptr r ((0 : Nat) : Int)).eval env) (BitVec.ofNat 64 15)).toNat < 1
    rw [eval_ptr hr 0, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_and]
    rw [show (BitVec.ofNat 64 15).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, hb16]
    decide
  intro q hq'
  simp only [Serial.spillAligned, List.mem_cons, List.not_mem_nil, or_false] at hq'
  rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hq 136 (by decide) (by decide)
  · exact hq 488 (by decide) (by decide)
  · exact hq 904 (by decide) (by decide)
  · exact hq 920 (by decide) (by decide)
  · exact hq 1752 (by decide) (by decide)
  · exact hl 10 _ h10 hL.lcpi.1
  · exact hl 11 _ h11 hL.lcpi.2

/-- The entry's return address is data memory: the frame's last 8 bytes. -/
theorem Layout.ret_mapped (hL : Layout c) : Mapped c.m0.dmem (rspOf c.m0) 8 := fun j hj ↦ by
  have := hL.mapped _ (List.mem_cons_self) (2448 + j) (by omega)
  rwa [show c.R - 8#64 + BitVec.ofNat 64 (2448 + j) = rspOf c.m0 + BitVec.ofNat 64 j by
    unfold Ctx.R; rw [BitVec.ofNat_add, show BitVec.ofNat 64 2448 = 2440#64 + 8#64 from rfl]
    abel] at this

/-- The entry's return address, as a word. -/
theorem Layout.ret_word (hL : Layout c) :
    WordAt c.m0.dmem (rspOf c.m0) 8 (word c.m0.dmem (rspOf c.m0)).toNat :=
  wordAt_of_kword fun j hj ↦ by
    have hj' : j < 8 := by simpa using hj
    rw [List.getElem_map, List.getElem_range]
    exact get?_of_word hL.ret_mapped hj'

/-- The return address's bytes, from `Saved`. -/
theorem ret_byte {d : DataMem} (hL : Layout c) (h : WordAt d (c.R + 2440#64) 8
    (wordOf c.m0.dmem (rspOf c.m0) 8)) {i : Nat} (hi : i < 8) :
    d.get? (c.R - 8#64 + BitVec.ofNat 64 (2448 + i)) = some (Sym.byteOf (word c.m0.dmem (rspOf c.m0)) i) := by
  rw [hL.ret_word.2] at h
  exact frame_byte h rfl rfl hi

/-- The regions that the call writes stay data memory. -/
theorem Sofar.wrs_mapped {σ : RtState} {lv : List Region} {tb : Option GPowHdr} {d : DataMem}
    (h : Sofar c σ lv tb d) {p : BitVec 64} (hp : InRegions (wrs c) p) : (d.get? p).isSome := by
  obtain ⟨w, hw, hin⟩ := hp
  have obj : w ∈ objRegions c → (d.get? p).isSome := fun hw ↦
    (h.wOk p (.inr ⟨w, List.mem_append_left _ hw, hin⟩)).2.2.2.2
  simp only [wrs, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl
  · exact h.stack_mapped (h.frame_stack hin)
  · exact obj (by simp [objRegions, walkResBytes])
  · exact obj (by simp [objRegions, WalkMem.memBytes])
  · exact obj (by simp [objRegions, SegRun.runBytes])
  · exact obj (by simp [objRegions])

/-- **What a cut keeps of the entry's memory**, as the templates' `At2` says it. -/
theorem Sofar.keptRel {σ : RtState} {lv : List Region} {tb : Option GPowHdr} {d : DataMem}
    (h : Sofar c σ lv tb d) : KeptRel c.rel c.m0.dmem d :=
  KeptOff.rel fun p hp hm ↦ by
    by_cases h0 : c.σ0.own p ∨ InRegions c.bl0 p
    · exact h.wrs_mapped (Classical.not_not.mp fun ho ↦ hp ⟨h0, ho⟩)
    · exact h.kept p h0 hm

/-- The regions that every template has are data memory at a cut. -/
theorem Sofar.base_mapped (hL : Layout c) {σ : RtState} {lv : List Region} {tb : Option GPowHdr}
    {d : DataMem} (h : Sofar c σ lv tb d) : ∀ b ∈ baseRegions c, Mapped d b.1 b.2 := by
  intro b hb i hi
  have w : ∀ r ∈ wrs c, i < r.2 → (d.get? (r.1 + BitVec.ofNat 64 i)).isSome := fun r hr hi ↦
    h.wrs_mapped ⟨r, hr, inRange_off0 hi⟩
  have g : ∀ l ∈ runtimeSyms, i < 8 → (d.get? (gotAddr l + BitVec.ofNat 64 i)).isSome := fun l hl hi ↦
    (h.got.1 l hl).1.1 i hi
  have e : ∀ p, InRegions [(c.pl, 48), (addrOf ProverAsm.Runtime.topologyLabel, 20)] p → (d.get? p).isSome :=
    fun p hp ↦ have ⟨h1, h2, h3⟩ := hL.entry0 p hp; h.kept p (fun hs ↦ hs.elim h1 h2) h3
  have ro : ∀ q ∈ runRoData, i < 16 → (d.get? (addrOf q.1 + BitVec.ofNat 64 i)).isSome := fun q hq hi ↦
    have ⟨h1, h2, h3⟩ := hL.runRo0 q hq i hi; h.kept _ (fun hs ↦ hs.elim h1 h2) h3
  simp only [baseRegions, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact w _ (by simp [wrs]) hi
  · exact w _ (by simp [wrs]) hi
  · exact e _ ⟨_, List.mem_cons_self, inRange_off0 hi⟩
  · exact w _ (by simp [wrs]) hi
  · exact w _ (by simp [wrs]) hi
  · exact w _ (by simp [wrs]) hi
  · exact g _ (by decide) hi
  · exact g _ (by decide) hi
  · exact g _ (by decide) hi
  · exact g _ (by decide) hi
  · have ⟨bs, hq⟩ : ∃ bs, (Serial.lcpi0, bs) ∈ runRoData := ⟨_, List.mem_cons_self⟩
    exact ro (Serial.lcpi0, bs) hq hi
  · have ⟨bs, hq⟩ : ∃ bs, (Serial.lcpi1, bs) ∈ runRoData := ⟨_, List.mem_cons_of_mem _ List.mem_cons_self⟩
    exact ro (Serial.lcpi1, bs) hq hi
  · exact e _ ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, inRange_off0 hi⟩

/-- **A cut is at a template**: `Base` and `HeadSlots` at the ghosts `BaseG`, the entry's `Layout`,
and the template's own registers, words, aliases, vector registers and regions (data memory, not
wrapping, apart from the others unless both are read-only, outer memory or not data memory at the
entry), with its facts `P`. -/
theorem at2_of_base {i : Nat} {σ : RtState} {lv : List Region} {tb : Option GPowHdr}
    {st : MachineState} (hb : Base c i σ lv tb st) (hL : Layout c) (hg : BaseG c it g)
    (hs : HeadSlots c it st.data.dmem) {C : Cut2} {regs : List (Reg64 × Sym)}
    {words : List Write} {rs : List (Nat × Nat)} {al : List (Sym × Nat × Int)}
    {ro born : List Nat} {vregs : List (RegMm × List Sym)} {ret : Nat}
    {labs : List (Label × Nat)} {bnds : List (Sym × Nat)}
    {dty : List (Nat × Nat × Nat)} (hC : C = Serial.sc i regs words rs al ro born vregs ret labs bnds dty)
    {P : (Nat → BitVec 64) → MachineData → Prop}
    (hborn : ∀ r ∈ born, r ∉ wIdx)
    (hregs : ∀ p ∈ regs, st.data.regs.get64 p.1 = p.2.eval (C.envAt c.k g st.data))
    (hwords : ∀ w ∈ words, ∀ j < w.n,
      st.data.dmem.get? ((C.envAt c.k g st.data).base w.r + BitVec.ofNat 64 (w.off + j)) =
        some (Sym.byteOf (w.v.eval (C.envAt c.k g st.data)) j))
    (hal : ∀ p ∈ al, p.1.eval (C.envAt c.k g st.data) =
      (C.envAt c.k g st.data).base p.2.1 + BitVec.ofInt 64 p.2.2)
    (hvr : ∀ p ∈ vregs, VecOk (C.envAt c.k g st.data) p.2 (st.data.zmms.get512 p.1))
    (hbnds : ∀ q ∈ bnds, (q.1.eval (C.envAt c.k g st.data)).toNat < q.2)
    (hlabs : ∀ p ∈ labs, (C.envAt c.k g st.data).base p.2 = (Kraken.Labels.label! p.1).toBitVec)
    (hrs : ∀ r b n, 13 ≤ r → (C.regions g)[r]? = some (b, n) →
      Mapped st.data.dmem b n ∧ NoWrap b n ∧
      (∀ r2 b2 n2, r2 ≠ r → (C.regions g)[r2]? = some (b2, n2) → (r ∉ C.ro ∨ r2 ∉ C.ro) →
        Apart b n b2 n2) ∧
      ∀ j < n, Out c (b + BitVec.ofNat 64 j) ∨ c.m0.dmem.get? (b + BitVec.ofNat 64 j) = none)
    (hP : P g st.data) :
    At2 c.k c.m0 Serial.frameSize (Out c) NoH C P g st c.rel := by
  subst hC
  set C := Serial.sc i regs words rs al ro born vregs ret labs bnds dty with hCdef
  have hR : ∀ r, r < 13 → (C.regions g)[r]? = (baseRegions c)[r]? := fun r hr ↦
    hg.region_base hr
  -- the environment's regions are the template's
  have hE : (C.envAt c.k g st.data).regions = C.regions g := rfl
  have h0 : (C.envAt c.k g st.data).regions[0]? = some (c.R - 8#64, 2456) := by
    rw [hE, hR 0 (by decide)]; rfl
  have hbase : ∀ r b, r < 13 → (baseRegions c)[r]? = some b →
      (C.envAt c.k g st.data).base r = b.1 := fun r b hr hb' ↦
    Env.base_eq (n := b.2) (by rw [hE, hR r hr, hb'])
  have hbaseE : ∀ r b, r < 13 → (baseRegions c)[r]? = some b →
      (C.env g st.data (Host.addrOf (c.k + C.ret)).toBitVec).base r = b.1 := hbase
  have hlt : ∀ r b n, (C.regions g)[r]? = some (b, n) → r < 13 + rs.length := fun r b n h ↦ by
    have := (List.getElem?_eq_some_iff.mp h).1
    simp [Cut.regions, C, Serial.sc, Serial.baseRs] at this
    omega
  have hro : C.ro = Serial.baseRo ++ ro := rfl
  have hborn' : C.born = Serial.baseBorn ++ (List.range rs.length).map (13 + ·) ++ born := rfl
  -- the base region at `r`, as `baseRegions`'
  have hbr : ∀ r b n, r < 13 → (C.regions g)[r]? = some (b, n) →
      (baseRegions c)[r]? = some (b, n) := fun r b n hr h ↦ (hR r hr) ▸ h
  refine ⟨hb.at'.1, hg.fixed, ⟨fun r b n h ↦ ?_, fun r b n h j hj ↦ ?_,
    fun r r' b b' n n' hro' hne h h' ↦ ?_⟩, ?_, hb.sofar.keptRel, ?_, fun r b n h hnb j hj ↦ ?_,
    fun r hr b n h j hj ↦ ?_, hP⟩
  · -- noWrap
    by_cases hr : r < 13
    · exact hL.noWrap _ (List.mem_of_getElem? (hbr r b n hr h))
    · exact (hrs r b n (by omega) h).2.1
  · -- mapped
    by_cases hr : r < 13
    · exact hb.sofar.base_mapped hL _ (List.mem_of_getElem? (hbr r b n hr h)) j hj
    · exact (hrs r b n (by omega) h).1 j hj
  · -- disjoint
    have hro'' : r ∉ C.ro := hro'
    by_cases hr : r < 13
    · by_cases hr' : r' < 13
      · have hw : r ∈ wIdx := wIdx_of r hr fun h ↦ hro'' (hro ▸ List.mem_append_left _ h)
        exact hL.apart r r' (b, n) (b', n') hw hne (hbr r b n hr h) (hbr r' b' n' hr' h')
      · exact ((hrs r' b' n' (by omega) h').2.2.1 r b n hne h (.inr hro'')).symm
    · exact (hrs r b n (by omega) h).2.2.1 r' b' n' (Ne.symm hne) h' (.inl hro'')
  · -- the match
    refine Cut2.match_of (fun p hp ↦ ?_) (fun w hw j hj ↦ ?_) (fun p hp ↦ ?_) hal
      (fun p hp ↦ hvr p hp) (fun q hq ↦ ?_)
    · rcases List.mem_cons.mp hp with rfl | hp
      · exact hb.at'.2.trans ((eval_ptr h0 8).trans (BitVec.sub_add_cancel _ _)).symm
      · exact hregs p hp
    · have hw' : w ∈ Serial.frameWords ++ Serial.headW ++ Serial.labWords ++ words := hw
      have hb0 : (C.env g st.data (Host.addrOf (c.k + C.ret)).toBitVec).base 0 = c.R - 8#64 :=
        hbase 0 _ (by decide) rfl
      have hv : ∀ j, (Sym.var j).eval (C.env g st.data (Host.addrOf (c.k + C.ret)).toBitVec) = g j :=
        fun _ ↦ rfl
      have hp : ∀ r (o : Int) b, r < 13 → (baseRegions c)[r]? = some b →
          (Sym.ptr r o).eval (C.env g st.data (Host.addrOf (c.k + C.ret)).toBitVec) =
            b.1 + BitVec.ofInt 64 o := fun r o b hr hb' ↦ by
        show (C.env g st.data (Host.addrOf (c.k + C.ret)).toBitVec).base r + _ = _
        rw [hbaseE r b hr hb']
      have hd := hb.saved
      have hgot : ∀ l ∈ runtimeSyms, WordAt st.data.dmem (gotAddr l) 8
          (Kraken.label! l).toBitVec.toNat := fun l hl ↦ (hb.sofar.got.1 l hl).1
      rcases List.mem_append.mp hw' with hw' | hw'
      rcases List.mem_append.mp hw' with hw' | hw'
      rcases List.mem_append.mp hw' with hw' | hw'
      · -- the pushed registers and the return address
        simp only [Serial.frameWords, List.mem_cons, List.not_mem_nil, or_false] at hw'
        rcases hw' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at hj ⊢ <;> rw [hb0, hv]
        · rw [hg.fixed.ret]; exact ret_byte hL hd.2 hj
        · exact frame_byte (hd.1 5 (by decide)) rfl (by rw [hg.fixed.regs]; rfl) hj
        · exact frame_byte (hd.1 4 (by decide)) rfl (by rw [hg.fixed.regs]; rfl) hj
        · exact frame_byte (hd.1 3 (by decide)) rfl (by rw [hg.fixed.regs]; rfl) hj
        · exact frame_byte (hd.1 2 (by decide)) rfl (by rw [hg.fixed.regs]; rfl) hj
        · exact frame_byte (hd.1 1 (by decide)) rfl (by rw [hg.fixed.regs]; rfl) hj
        · exact frame_byte (hd.1 0 (by decide)) rfl (by rw [hg.fixed.regs]; rfl) hj
      · -- the head's slots
        simp only [Serial.headW, List.mem_cons, List.not_mem_nil, or_false] at hw'
        rcases hw' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at hj ⊢ <;> rw [hb0]
        · exact frame_byte hs.ma rfl (by rw [hp 3 0 _ (by decide) rfl]; simp) hj
        · exact frame_byte hs.ra rfl (by rw [hp 4 0 _ (by decide) rfl]; simp) hj
        · exact frame_byte hs.la rfl (by rw [hp 5 0 _ (by decide) rfl]; simp) hj
        · exact frame_byte hs.res rfl (by rw [hp 1 0 _ (by decide) rfl]; simp) hj
        · exact frame_byte hs.pl rfl (by rw [hp 2 0 _ (by decide) rfl]; simp) hj
        · exact frame_byte hs.plan8 rfl (by rw [hv]; exact hg.plan8) hj
        · exact frame_byte hs.plan16 rfl (by rw [hv]; exact hg.plan16) hj
        · exact frame_byte hs.plan40 rfl (by rw [hv]; exact hg.plan40) hj
        · exact frame_byte hs.plan32 rfl (by rw [hv]; exact hg.plan32) hj
        · exact frame_byte hs.links rfl (by rw [hp 3 696 _ (by decide) rfl]; rfl) hj
        · exact frame_byte hs.g rfl (by rw [hp 3 48 _ (by decide) rfl]; rfl) hj
        · exact frame_byte hs.prog rfl (by rw [hp 3 728 _ (by decide) rfl]; rfl) hj
        · exact frame_byte hs.counts rfl (by rw [hp 4 24 _ (by decide) rfl]; rfl) hj
        · exact frame_byte hs.rows rfl (by rw [hp 4 48 _ (by decide) rfl]; rfl) hj
        · exact frame_byte hs.inTask rfl (by rw [hv, hg.it]) hj
        · exact frame_byte hs.zero rfl rfl hj
        · exact frame_byte hs.mask rfl rfl hj
        · exact frame_byte hs.anon rfl rfl hj
      · -- the GOT slots
        simp only [Serial.labWords, gotWords, Serial.gotSyms, List.mapIdx_cons, List.mapIdx_nil,
          List.mem_cons, List.not_mem_nil, or_false] at hw'
        rcases hw' with rfl | rfl | rfl | rfl <;> simp only [Nat.reduceAdd] at hj ⊢
        · rw [hbaseE 6 _ (by decide) rfl]; exact word_byte (hgot "malloc" (by decide)) rfl hj
        · rw [hbaseE 7 _ (by decide) rfl]; exact word_byte (hgot "free" (by decide)) rfl hj
        · rw [hbaseE 8 _ (by decide) rfl]; exact word_byte (hgot "calloc" (by decide)) rfl hj
        · rw [hbaseE 9 _ (by decide) rfl]; exact word_byte (hgot "bcmp" (by decide)) rfl hj
      · exact hwords w hw' j hj
    · -- the label regions
      have hp' : p ∈ Serial.baseLabels ++ labs := hp
      rcases List.mem_append.mp hp' with hp' | hp'
      swap
      · exact hlabs p hp'
      simp only [Serial.baseLabels, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hbase 6 _ (by decide) rfl
      · exact hbase 7 _ (by decide) rfl
      · exact hbase 8 _ (by decide) rfl
      · exact hbase 9 _ (by decide) rfl
      · exact hbase 10 _ (by decide) rfl
      · exact hbase 11 _ (by decide) rfl
      · exact hbase 12 _ (by decide) rfl
    · -- the bounds: the spills' and the labels' alignment, the template's own
      have hq : q ∈ Serial.spillAligned ++ bnds := hq
      rcases List.mem_append.mp hq with hq | hq
      · exact spill_ok hg hL h0 (by rw [hE, hR 10 (by decide)]; rfl)
          (by rw [hE, hR 11 (by decide)]; rfl) q hq
      · exact hbnds q hq
  · -- the frame: every byte is in a writable region or outer memory
    intro a ha
    refine absurd ?_ ha
    by_cases hin : InRegions (wrs c) a
    · obtain ⟨w, hw, hin⟩ := hin
      obtain ⟨r, hr, hbr'⟩ := wIdx_of_wrs hw
      have hnw := hL.noWrap w (List.mem_of_getElem? hbr')
      rw [inRange_iff hnw] at hin
      refine .inl ⟨(r, 0, w.2), ?_, w.1, w.2, ?_, by dsimp only; omega, by dsimp only; omega⟩
      · simp only [wIdx, List.mem_cons, List.not_mem_nil, or_false] at hr
        show _ ∈ Serial.writable ++ dty
        refine List.mem_append_left _ ?_
        rcases hr with rfl | rfl | rfl | rfl | rfl <;> cases hbr' <;> simp [Serial.writable]
      · rw [hE, hR r (wIdx_lt r hr), hbr']
    · exact .inr (.inr (.inl hin))
  · -- outer: the regions not born are the writable ones
    have hr : r < 13 := by
      have := hlt r b n h
      by_contra hr
      exact hnb (hborn' ▸ List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.mpr ⟨r - 13, List.mem_range.mpr (by omega), by omega⟩)))
    have hw : r ∈ wIdx := wIdx_of r hr fun h' ↦ hnb (hborn' ▸ List.mem_append_left _
      (List.mem_append_left _ (by simpa [Serial.baseBorn, Serial.baseRo] using h')))
    exact not_out_of_wIdx hw (hbr r b n hr h) hj
  · -- born: outer memory, or the template's own
    by_cases hr' : r < 13
    · have hw : r ∉ wIdx := by
        rw [hborn'] at hr
        rcases List.mem_append.mp hr with hr | hr
        · rcases List.mem_append.mp hr with hr | hr
          · intro hw
            exact not_baseRo_of_wIdx r hw (by simpa [Serial.baseBorn, Serial.baseRo] using hr)
          · obtain ⟨x, -, hx⟩ := List.mem_map.mp hr
            omega
        · exact hborn r hr
      exact .inl (out_of_not_wIdx hL hw (hbr r b n hr' h) hj)
    · exact (hrs r b n (by omega) h).2.2.2 j hj

end

/-! ## From a template back to a cut -/

public section

variable [Host] {c : Ctx} {it : BitVec 64} {g : Nat → BitVec 64}
  {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
  {st : MachineState} {i : Nat} {regs : List (Reg64 × Sym)} {words : List Write}
  {rs : List (Nat × Nat)} {al : List (Sym × Nat × Int)} {ro born : List Nat}
  {vregs : List (RegMm × List Sym)} {ret : Nat} {labs : List (Label × Nat)} {bnds : List (Sym × Nat)}
    {dty : List (Nat × Nat × Nat)}

/-- The words of a template at a machine. -/
theorem sc_known {C : Cut2} (hA : At2 c.k c.m0 Serial.frameSize (Out c) H C P g st c.rel)
    {w : Write} (hw : w ∈ C.words) {j : Nat} (hj : j < w.n) :
    st.data.dmem.get? ((C.envAt c.k g st.data).base w.r + BitVec.ofNat 64 (w.off + j)) =
      some (Sym.byteOf (w.v.eval (C.envAt c.k g st.data)) j) :=
  hA.m.known w hw j hj

/-- A word of the frame at `R + o` (region 0's `o + 8`), from a template's word. -/
theorem wordAt_frame {d : DataMem} {env : Env} (h0 : env.base 0 = c.R - 8#64) {o : Nat}
    {x : BitVec 64}
    (h : ∀ j < 8, d.get? (env.base 0 + BitVec.ofNat 64 (o + 8 + j)) = some (Sym.byteOf x j)) :
    WordAt d (c.R + BitVec.ofNat 64 o) 8 x.toNat :=
  wordAt_of_kword fun j hj ↦ by
    have hj' : j < 8 := by simpa using hj
    rw [List.getElem_map, List.getElem_range, ← h j hj', h0]
    congr 1
    rw [BitVec.ofNat_add, BitVec.ofNat_add]
    abel

/-- **A template's frame base and RSP**: region 0 at `R - 8`, RSP `R`. -/
theorem sc_at {C : Cut2} (hA : At2 c.k c.m0 Serial.frameSize (Out c) H C P g st c.rel)
    (hC : C = Serial.sc i regs words rs al ro born vregs ret labs bnds dty) :
    c.At i st ∧ (C.envAt c.k g st.data).base 0 = c.R - 8#64 := by
  subst hC
  have hb0 : ((Serial.sc i regs words rs al ro born vregs ret labs bnds dty).envAt c.k g st.data).base 0 =
      c.R - 8#64 := by
    show ((((Serial.sc i regs words rs al ro born vregs ret labs bnds dty).regions g)[0]?).map (·.1)).getD 0 = _
    rw [Cut.regions_get]
    show g 17 = _
    rw [hA.fixed.base_eq]
    show rspOf c.m0 - BitVec.ofNat 64 2448 = rspOf c.m0 - 2440#64 - 8#64
    rw [show BitVec.ofNat 64 2448 = 2440#64 + 8#64 from rfl]
    abel
  refine ⟨⟨hA.pc, ?_⟩, hb0⟩
  have := hA.m.regs .rsp (.ptr 0 8) rfl
  rw [show rspOf st.data = st.data.regs.get64 .rsp from rfl, this]
  show ((Serial.sc i regs words rs al ro born vregs ret labs bnds dty).envAt c.k g st.data).base 0 +
    BitVec.ofInt 64 8 = _
  rw [hb0]
  exact BitVec.sub_add_cancel _ _

/-- **The frame's saved words** from a template (`Serial.frameWords`). -/
theorem sc_saved {C : Cut2} (hA : At2 c.k c.m0 Serial.frameSize (Out c) H C P g st c.rel)
    (hC : C = Serial.sc i regs words rs al ro born vregs ret labs bnds dty) (hL : Layout c) :
    Saved c st.data.dmem := by
  have h0 := (sc_at hA hC).2
  have hw : ∀ w ∈ Serial.frameWords, w ∈ C.words := fun w hw ↦ by
    subst hC; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hw))
  have hfw : ∀ (o r : Nat), (⟨0, o + 8, 8, .var r⟩ : Write) ∈ Serial.frameWords →
      WordAt st.data.dmem (c.R + BitVec.ofNat 64 o) 8 (g r).toNat := fun o r hm ↦
    wordAt_frame h0 fun j hj ↦ sc_known hA (hw _ hm) hj
  have hreg : ∀ r : Reg64, (g r.idx).toNat = (reg c.m0 r).toNat := fun r ↦ by
    rw [hA.fixed.regs]
  refine ⟨fun i hi ↦ ?_, ?_⟩
  · simp only [savedRegs, List.length_cons, List.length_nil] at hi
    match i, hi with
    | 0, _ => exact (hreg .rbx) ▸ hfw 2392 _ (by simp [Serial.frameWords])
    | 1, _ => exact (hreg .r12) ▸ hfw 2400 _ (by simp [Serial.frameWords])
    | 2, _ => exact (hreg .r13) ▸ hfw 2408 _ (by simp [Serial.frameWords])
    | 3, _ => exact (hreg .r14) ▸ hfw 2416 _ (by simp [Serial.frameWords])
    | 4, _ => exact (hreg .r15) ▸ hfw 2424 _ (by simp [Serial.frameWords])
    | 5, _ => exact (hreg .rbp) ▸ hfw 2432 _ (by simp [Serial.frameWords])
  · have h := hfw 2440 16 (by simp [Serial.frameWords])
    rw [hA.fixed.ret, ← (hL.ret_word).2] at h
    exact h

/-- **`HeadSlots` from a template** (`Serial.headW`), at the ghosts `BaseG`. -/
theorem sc_headSlots {C : Cut2} (hA : At2 c.k c.m0 Serial.frameSize (Out c) H C P g st c.rel)
    (hC : C = Serial.sc i regs words rs al ro born vregs ret labs bnds dty) (hg : BaseG c it g)
 : HeadSlots c it st.data.dmem := by
  have h0 := (sc_at hA hC).2
  have hw : ∀ w ∈ Serial.headW, w ∈ C.words := fun w hw ↦ by
    subst hC
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hw))
  have hfw : ∀ (o : Nat) (v : Sym), (⟨0, o + 8, 8, v⟩ : Write) ∈ Serial.headW →
      WordAt st.data.dmem (c.R + BitVec.ofNat 64 o) 8 (v.eval (C.envAt c.k g st.data)).toNat :=
    fun o v hm ↦ wordAt_frame h0 fun j hj ↦ sc_known hA (hw _ hm) hj
  have hp : ∀ r (o : Int) (b : Region), r < 13 → (baseRegions c)[r]? = some b →
      (Sym.ptr r o).eval (C.envAt c.k g st.data) = b.1 + BitVec.ofInt 64 o := fun r o b hr hb ↦ by
    subst hC
    show ((Serial.sc i regs words rs al ro born vregs ret labs bnds dty).envAt c.k g st.data).base r + _ = _
    rw [Env.base_eq (n := b.2) (by
      show ((Serial.sc i regs words rs al ro born vregs ret labs bnds dty).regions g)[r]? = _
      rw [hg.region_base hr, hb])]
  have hv : ∀ j, (Sym.var j).eval (C.envAt c.k g st.data) = g j := fun _ ↦ rfl
  have e0 : ∀ x : BitVec 64, x + BitVec.ofInt 64 0 = x := fun x ↦ BitVec.add_zero x
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := hfw 8 (.ptr 3 0) (by simp [Serial.headW])
    rwa [hp 3 0 _ (by decide) rfl, e0] at h
  · have h := hfw 120 (.ptr 4 0) (by simp [Serial.headW])
    rwa [hp 4 0 _ (by decide) rfl, e0] at h
  · have h := hfw 272 (.ptr 5 0) (by simp [Serial.headW])
    rwa [hp 5 0 _ (by decide) rfl, e0] at h
  · have h := hfw 320 (.ptr 1 0) (by simp [Serial.headW])
    rwa [hp 1 0 _ (by decide) rfl, e0] at h
  · have h := hfw 440 (.ptr 2 0) (by simp [Serial.headW])
    rwa [hp 2 0 _ (by decide) rfl, e0] at h
  · have h := hfw 1016 (.var 40) (by simp [Serial.headW])
    rwa [hv, hg.plan8] at h
  · have h := hfw 760 (.var 41) (by simp [Serial.headW])
    rwa [hv, hg.plan16] at h
  · have h := hfw 752 (.var 42) (by simp [Serial.headW])
    rwa [hv, hg.plan40] at h
  · have h := hfw 1008 (.var 43) (by simp [Serial.headW])
    rwa [hv, hg.plan32] at h
  · have h := hfw 976 (.ptr 3 696) (by simp [Serial.headW])
    rwa [hp 3 696 _ (by decide) rfl] at h
  · have h := hfw 656 (.ptr 3 48) (by simp [Serial.headW])
    rwa [hp 3 48 _ (by decide) rfl] at h
  · have h := hfw 968 (.ptr 3 728) (by simp [Serial.headW])
    rwa [hp 3 728 _ (by decide) rfl] at h
  · have h := hfw 1000 (.ptr 4 24) (by simp [Serial.headW])
    rwa [hp 4 24 _ (by decide) rfl] at h
  · have h := hfw 992 (.ptr 4 48) (by simp [Serial.headW])
    rwa [hp 4 48 _ (by decide) rfl] at h
  · have h := hfw 64 (.var 44) (by simp [Serial.headW])
    rwa [hv, hg.it] at h
  · exact hfw 744 (.lit 0) (by simp [Serial.headW])
  · exact hfw 984 (.lit 36028797018963966) (by simp [Serial.headW])
  · exact hfw 432 (.label Serial.anon331) (by simp [Serial.headW])

/-- **A template's cut**, with the cut's `Sofar` and direction flag: `Base`. -/
theorem base_of_at2 {C : Cut2} (hA : At2 c.k c.m0 Serial.frameSize (Out c) H C P g st c.rel)
    (hC : C = Serial.sc i regs words rs al ro born vregs ret labs bnds dty) (hL : Layout c)
    {σ : RtState} {lv : List Region} {tb : Option GPowHdr} (hdf : st.data.df = false)
    (hso : Sofar c σ lv tb st.data.dmem) : Base c i σ lv tb st :=
  ⟨(sc_at hA hC).1, hdf, sc_saved hA hC hL, hso⟩

end

/-! ## Across a walk's leaf -/

public section

variable [Host] {c : Ctx} {it : BitVec 64} {g : Nat → BitVec 64}
  {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
  {st : MachineState} {σ : RtState} {lv : List Region} {tb : Option GPowHdr}

/-- **`Base` across a walk's leaf** to directive `j` with RSP `R`, whose writes lie in ranges the
call writes itself (`LimGood`). -/
theorem Base.leaf {A : Cut2} (hA : At2 c.k c.m0 Serial.frameSize (Out c) H A P g st c.rel) {i : Nat}
    (hb : Base c i σ lv tb st) {S : SState} {st' : MachineState}
    (hm : Match (A.envAt c.k g st.data) S st'.data) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin S lim = true) (hlim : ∀ q ∈ lim, LimGood c lv (A.envAt c.k g st.data) q)
    {j : Nat} (hpc : st'.pc = Host.addrOf (c.k + j)) (hrsp : rspOf st'.data = c.R) :
    Base c j σ lv tb st' := by
  have hso : SameOutside st.data.dmem st'.data.dmem (InLim (A.envAt c.k g st.data) lim) :=
    hm.sameOutside_within hA.wf hw
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hq : ∀ a, InLim (A.envAt c.k g st.data) lim a →
      Wable c lv a ∧ ¬ InRange (c.R + 2392#64) 56 a := fun a ⟨q, hq, rest⟩ ↦
    hlim q hq a ⟨q, List.mem_singleton_self _, rest⟩
  have hag : ∀ a, InRange (c.R + 2392#64) 56 a → st'.data.dmem.get? a = st.data.dmem.get? a :=
    fun a ha ↦ hso a fun h ↦ (hq a h).2 ha
  have hpush : ∀ o, o + 8 ≤ 56 → ∀ v, WordAt st.data.dmem (c.R + 2392#64 + BitVec.ofNat 64 o) 8 v →
      WordAt st'.data.dmem (c.R + 2392#64 + BitVec.ofNat 64 o) 8 v := fun o ho v h ↦
    h.of_agree fun t ht ↦ hag _ (by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact inRange_of_lt (n := 56) (by decide) (by omega))
  refine ⟨⟨hpc, hrsp⟩, (hm.df).trans hb.df, ⟨fun t ht ↦ ?_, ?_⟩,
    hb.sofar.write (fun a ha ↦ (hq a ha).1) hso hk⟩
  · simp only [savedRegs, List.length_cons, List.length_nil] at ht
    have e : c.R + BitVec.ofNat 64 (2392 + 8 * t) = c.R + 2392#64 + BitVec.ofNat 64 (8 * t) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [e]
    exact hpush (8 * t) (by omega) _ (e ▸ hb.saved.1 t (by simpa [savedRegs] using ht))
  · have e : c.R + 2440#64 = c.R + 2392#64 + BitVec.ofNat 64 48 := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [e]
    exact hpush 48 (by decide) _ (e ▸ hb.saved.2)

/-- **A range of a base region a leaf may write**: the frame below the pushed registers (region 0
to `2400`), the result, the `Mem`, the `Run`, the steps' `Vec` (regions 1, 3, 4, 5). -/
@[expose] def BaseLim (q : Nat × Nat × Nat) : Prop :=
  (q.1 = 0 ∧ q.2.2 ≤ 2400) ∨ (q.1 = 1 ∧ q.2.2 ≤ 104) ∨ (q.1 = 3 ∧ q.2.2 ≤ 768) ∨
    (q.1 = 4 ∧ q.2.2 ≤ 288) ∨ (q.1 = 5 ∧ q.2.2 ≤ 24)

/-- **The base ranges are good** (`LimGood`) at every template. -/
theorem limGood_base (hg : BaseG c it g) (hL : Layout c) {d : DataMem} (hso : Sofar c σ lv tb d)
    {C : Cut2} {i : Nat} {regs : List (Reg64 × Sym)} {words : List Write} {rs : List (Nat × Nat)}
    {al : List (Sym × Nat × Int)} {ro born : List Nat} {vregs : List (RegMm × List Sym)}
    {ret : Nat} {labs : List (Label × Nat)} {bnds : List (Sym × Nat)}
    {dty : List (Nat × Nat × Nat)} (hC : C = Serial.sc i regs words rs al ro born vregs ret labs bnds dty) {dd : MachineData}
    {q : Nat × Nat × Nat} (hq : BaseLim q) : LimGood c lv (C.envAt c.k g dd) q := by
  rintro a ⟨q', hq', b, sz, hb, h1, h2⟩
  rw [List.mem_singleton] at hq'
  subst hq'
  have hreg : ∀ r, r < 13 → (C.envAt c.k g dd).regions[r]? = some (b, sz) →
      (baseRegions c)[r]? = some (b, sz) := fun r hr h ↦ by
    subst hC
    rw [← hg.region_base (i := i) (regs := regs) (words := words) (rs := rs) (al := al) (ro := ro)
      (born := born) (vregs := vregs) (ret := ret) (labs := labs) (bnds := bnds) (dty := dty) hr]
    exact h
  have hst := hso.rtPre.1
  have hN : c.S + segRunFrame ≤ (rspOf c.m0).toNat := hst.1
  have hN8 : (rspOf c.m0).toNat + 8 ≤ 2 ^ 64 := hst.2.1
  rcases hq with ⟨h0, hhi⟩ | ⟨h0, hhi⟩ | ⟨h0, hhi⟩ | ⟨h0, hhi⟩ | ⟨h0, hhi⟩ <;>
    rw [h0] at hb <;> have hb' := hreg _ (by decide) hb <;> cases hb'
  · -- the frame below the pushes: the call's stack
    have hNge : 2448 ≤ c.S + segRunFrame := by show 2448 ≤ c.S + (2448 + walkFrame); omega
    have hR8 := c.R8_toNat (by omega)
    have hp := hL.push_toNat
    rw [hR8] at h1 h2 hp
    refine ⟨.inl ?_, fun hin ↦ ?_⟩
    · unfold scratch
      generalize c.S + segRunFrame = N at hN hNge ⊢
      have hs := toNat_sub_ofNat_le hN
      rw [inRange_iff (by rw [hs]; omega), hs]
      omega
    · rw [inRange_iff (by rw [hp]; omega), hp] at hin
      omega
  · exact obj_good hL (r := 1) (by decide) (by decide) rfl (List.mem_cons_self)
      (show c.res.toNat ≤ a.toNat by omega) (show a.toNat < c.res.toNat + 104 by omega)
  · exact obj_good hL (r := 3) (by decide) (by decide) rfl
      (List.mem_cons_of_mem _ List.mem_cons_self)
      (show c.ma.toNat ≤ a.toNat by omega) (show a.toNat < c.ma.toNat + 768 by omega)
  · exact obj_good hL (r := 4) (by decide) (by decide) rfl
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      (show c.ra.toNat ≤ a.toNat by omega) (show a.toNat < c.ra.toNat + 288 by omega)
  · exact obj_good hL (r := 5) (by decide) (by decide) rfl
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      (show c.la.toNat ≤ a.toNat by omega) (show a.toNat < c.la.toNat + 24 by omega)

end

end ProverX64V3Clmul.Execute.SegRun.Top
