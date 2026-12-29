module

public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Base
public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Write

/-!
# Part of `Bridge` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.SegRun.Top.Bridge`:
`lv_not_entry0`, `RunOff`, `wIdx`, `objs_noWrap`, `lv_not_entry`, `Layout`, `baseRegions`, `rel`, `relB`, `keptRel`, `Out`, `wrs`, `wrs_mapped`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

open ProverAsm.Statement.TranscriptTier

open ProverX64V3Clmul.Hints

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

end

public section

variable [Kraken.Labels] {c : Ctx}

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

/-- **A live block of the call holds no byte of the plan's header or of `TOPOLOGY`.** -/
theorem Sofar.lv_not_entry0 (hL : Layout c) {σ : RtState} {lv : List Region}
    {tb : Option GPowHdr} {d : DataMem} (h : Sofar c σ lv tb d) {b : Region} (hb : b ∈ lv)
    {p : BitVec 64} (hp : InRegions [(c.pl, 48), (addrOf ProverAsm.Runtime.topologyLabel, 20)] p) :
    ¬ InRange b.1 b.2 p :=
  let ⟨h1, h2, h3⟩ := hL.entry0 p hp
  h.lv_not_entry hb h1 h2 h3

end

public section

variable [Host] {c : Ctx} {it : BitVec 64} {g : Nat → BitVec 64}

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

end

end ProverX64V3Clmul.Execute.SegRun.Top
