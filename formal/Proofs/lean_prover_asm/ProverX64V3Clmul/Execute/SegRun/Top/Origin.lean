module

public import ProverX64V3Clmul.Execute.SegRun.Top.LayoutPre
public import ProverX64V3Clmul.Execute.SegRun.Top.PassPre
public import ProverX64V3Clmul.Execute.SegRun.Top.Rebase
import ProverAsm.Heavy

/-!
# The entry's facts for a call that set the pool up (x86-64)

A dispatch in a process with no pool sets the pool up, and the call goes on as `Ctx.rebase`. The machine at the entry is the same; the runtime has the pool's blocks
live, and those of the caller's blocks that are among them count as its own. So what the entry says of memory stays: `Layout.rebase`, `EntryHeld.rebase`.
`EntryFacts`: what the merge and `finish` take from the entry, for both forms of the call (`entryFacts`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecOnce (SegRunPre)
open ProverX64V3Clmul.Execute.SegRun.Top.Merge (KitImage)
open ProverX64V3Clmul.Hints (GPowHdr DlogTableAt)

@[expose] public section

/-- **What the merge and `finish` take from the call's entry.** -/
structure EntryFacts [Host] (c : Ctx) : Prop where
  layout : Layout c
  kit : KitImage c
  held : EntryHeld c

/-- **The call `c` comes from the call `e` with the precondition**: it is `e`, or `e` after a setup of the pool from a point of `e` (`Sofar`), where `pn` are blocks
that the setup made. -/
def Origin [Kraken.Labels] (e c : Ctx) : Prop :=
  c = e ∨ ∃ (σ σ1 : RtState) (pn lv : List Region) (tb : Option GPowHdr) (W : BitVec 64 → Prop) (d d1 : DataMem),
    Sofar e σ lv tb d ∧ SetupStep e W σ d σ1 d1 ∧ (∀ b ∈ pn, b ∈ σ1.live ∧ b ∉ σ.live) ∧ c = e.rebase σ1 pn

end

public section

variable [Host] {c e : Ctx} {σ σ1 : RtState} {pn lv : List Region} {tb : Option GPowHdr} {W : BitVec 64 → Prop} {d d1 : DataMem} {q : BitVec 64}

/-- **The address facts** are the same. -/
theorem Layout.rebase (h : Layout c) : Layout (c.rebase σ1 pn) where
  noWrap := h.noWrap
  mapped := h.mapped
  apart := h.apart
  align := h.align
  lcpi := h.lcpi
  runRo0 t ht i hi := by
    obtain ⟨h1, h2, h3⟩ := h.runRo0 t ht i hi
    exact ⟨fun ho ↦ ho.elim h1 fun ⟨b, hb, _, hin⟩ ↦ h2 ⟨b, hb, hin⟩, fun ⟨b, hb, hin⟩ ↦ h2 ⟨b, (List.mem_filter.1 hb).1, hin⟩, h3⟩
  entry0 p hp := by
    obtain ⟨h1, h2, h3⟩ := h.entry0 p hp
    exact ⟨fun ho ↦ ho.elim h1 fun ⟨b, hb, _, hin⟩ ↦ h2 ⟨b, hb, hin⟩, fun ⟨b, hb, hin⟩ ↦ h2 ⟨b, (List.mem_filter.1 hb).1, hin⟩, h3⟩
  planHeadOff := h.planHeadOff
  runOff := h.runOff
  hole := h.hole

/-- **`TABLE` at the entry**: none of its bytes is in the caller's blocks (`hoff`). -/
theorem table_rebase (h : DlogTableAt c.σ0 c.m0.dmem tb) (hoff : ∀ q, InRange (addrOf Hints.tableLabel) Hints.tableBytes q → ¬ InRegions c.bl0 q) :
    DlogTableAt (c.rebase σ1 pn).σ0 c.m0.dmem tb := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, h2, fun q ⟨r, hr, hq⟩ ho ↦ ?_, h4, ?_⟩
  · refine ho.elim (h3 q ⟨r, hr, hq⟩) fun ⟨b, hb, _, hin⟩ ↦ ?_
    rw [List.mem_singleton.1 hr] at hq
    exact hoff q hq ⟨b, hb, hin⟩
  · cases tb with
    | none => exact h5
    | some g => exact ⟨h5.1, h5.2.1, h5.2.2.1, fun b hb ↦ ⟨List.mem_append_left _ (h5.2.2.2.1 b hb).1, (h5.2.2.2.1 b hb).2⟩, h5.2.2.2.2⟩

/-- **The call's read-only objects are in no block that a setup makes**: they are data memory of the program's at each point of the call. -/
theorem EntryHeld.rebase (h : EntryHeld c) (so : Sofar c σ lv tb d) (H : SetupStep c W σ d σ1 d1) (hpn : ∀ b ∈ pn, b ∈ σ1.live ∧ b ∉ σ.live)
    (hoff : ∀ q, InRange (addrOf Hints.tableLabel) Hints.tableBytes q → ¬ InRegions c.bl0 q) : EntryHeld (c.rebase σ1 pn) where
  ro := h.ro
  table := table_rebase h.table hoff
  live r hr q hq b hb hin := by
    rcases List.mem_append.1 hb with hb | hb
    · exact h.live r hr q hq b hb hin
    obtain ⟨⟨h1, h2, -, h4⟩, -, h5⟩ := so.image q (roByte_of hr hq)
    have hn : ¬ (c.m0.dmem.get? q).isNone := fun hx ↦ by
      rw [Option.isNone_iff_eq_none.1 hx] at h2
      cases h2
    rcases H.new b (hpn b hb).1 (hpn b hb).2 q hin with ho | ho
    · rcases so.own q ho with hx | hx | ⟨x, hx, hq'⟩
      · exact h1 hx
      · exact hn hx
      · exact h4 ⟨x, List.mem_append_right _ hx, hq'⟩
    · exact hn (h5 ▸ ho)

/-- **The entry's facts for the call that runs.** `hks`: the segment workers' shared reads are the call's; `hpl`, `htopo`: the plan's header and `TOPOLOGY` do not
wrap; `so1`: a later point of the call that runs. -/
theorem entryFacts (he : SegRunPre e.K e.E e.rt e.S e.σ0 e.plan e.prog e.threads e.x0 e.es0 e.bl0 e.tb0 e.m0) (hks : ∀ q, e.KSreads q → e.K.reads q)
    (hpl : NoWrap e.pl 48) (htopo : NoWrap (addrOf topologyLabel) 20) (hc : Origin e c) (so1 : Sofar c σ1 lv tb d1)
    (hal : (addrOf Serial.lcpi0).toNat % 16 = 0 ∧ (addrOf Serial.lcpi1).toNat % 16 = 0) : EntryFacts c := by
  have hK : KitImage e := .of_reads fun q hq ↦ .inr (.inl (hks q hq))
  have hR := entryHeld_of_pre he
  -- the call does not write the plan's first word, as a point of the call says
  have p8 : ∀ {σ : RtState} {lv : List Region} {tb : Option GPowHdr} {d : DataMem}, Sofar e σ lv tb d → ∀ q, InRange e.pl 8 q → ¬ WalkMem.WalkW e.m0 e.bl0 q :=
    fun so q hq ↦ (so.image q (.inr (.inr hq))).1.2.2.2
  rcases hc with rfl | ⟨σ, σ', pn, lv', tb', W', d', d2, so, H, hpn, rfl⟩
  · exact ⟨.of_pre he (p8 so1) hpl htopo hK hal, hK, hR⟩
  · refine ⟨(Layout.of_pre he (p8 so) hpl htopo hK hal).rebase, hK, hR.rebase so H hpn fun q hq ⟨b, hb, hin⟩ ↦ ?_⟩
    exact (he.wOk q ⟨b, List.mem_append_right _ hb, hin⟩).2.2.2.2.1 (.inl hq)

end

end ProverX64V3Clmul.Execute.SegRun.Top

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.entryFacts
