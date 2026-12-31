module

public import ProverAsm.Contract.Prove.Handoff.RetainedSetup
public import ProverAsm.Contract.Prove.ColdReturn
import ProverAsm.Heavy

/-!
# The memory that the process keeps at the end of the joined run

The run with no pool at the start is with the runtime that owns the hole.

- `ReadyAt.unhole`, `RetainedAt.unhole`: the ready state, and where its memory comes from, with that runtime are those with the caller's;
- **`Cx.Ended.backReady`**: `Cx.Ended.back` with `RetainedAt` and `StaysAt` for the same runtime, pool and scratches, for two threads or more.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Layout
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64
open ProverAsm.Contract.Bus.LayoutDrop
open ProverAsm.Layout.X64.Build.Back
open ProverX64V3Clmul.Runtime (holeRt withHole not_own_of_withHole rtPre_hole poolReady_unhole)
open LeanVM.Prover LeanVM.Semantics LeanVM.Extraction LeanVM

public section

section
variable [Kraken.Labels] {σ σ' : RtState} {tb cell pool wp : BitVec 64} {off T : Nat} {M : BitVec 64 → Prop} {sc : Scratches} {m m0 : MachineData} {d0 : DataMem}

/-- **The ready state with a runtime that owns the hole is the ready state with the runtime.** -/
theorem ReadyAt.unhole (h : ReadyAt (withHole σ d0) tb cell off M m) : ReadyAt σ tb cell off M m := by
  have hw : PoolWarm σ tb cell off M m.dmem := by
    obtain ⟨T, pool, wp, sc, h1, h2, h3, h4, h5⟩ := h.warm
    exact ⟨T, pool, wp, sc, h1, h2, poolReady_unhole h3, fun hT ↦ ⟨(h4 hT).start, (h4 hT).lines, (h4 hT).cells, (h4 hT).words⟩, h5⟩
  have hR := h.ready
  exact {
    ready := {
      topology := hR.topology
      pool := .inr hw
      starts := ⟨hR.starts.mapped, hR.starts.noWrap, fun p hp ↦ ⟨not_own_of_withHole (hR.starts.off p hp).1, (hR.starts.off p hp).2⟩⟩
      tables := ⟨fun i hi ↦ not_own_of_withHole (hR.tables.1 i hi), hR.tables.2⟩
      tablesMem := hR.tablesMem
      panic := hR.panic
      env := hR.env
      random := hR.random
      inTask := hR.inTask
      thread := hR.thread }
    warm := hw
    safe := fun p hp ↦ ⟨not_own_of_withHole (h.safe p hp).1, (h.safe p hp).2⟩
    map := h.map
    image := fun r hr ↦ ⟨(h.image r hr).1, fun q hq ↦ ⟨not_own_of_withHole ((h.image r hr).2 q hq).1, ((h.image r hr).2 q hq).2⟩⟩
    live := ⟨fun b hb i hi ↦ not_own_of_withHole (h.live.1 b hb i hi), h.live.2⟩
    hole := h.hole }

omit [Kraken.Labels] in
/-- **A byte that the runtime with the hole or the heap can give** is one of the runtime's: the hole's bytes that it owns are unmapped. -/
theorem srcByte_unhole {q : BitVec 64} (h : SrcByte (withHole σ m.dmem) m q) : SrcByte σ m q := by
  rcases h with (h | h) | h
  · exact .inl h
  · exact .inr (.inl h.2)
  · exact .inr h

/-- **The memory that the process keeps, from a start with the hole owned**, is the one from the start. -/
theorem RetainedAt.unhole (h : RetainedAt (withHole σ m0.dmem) M m0 (withHole σ' d0) tb off T pool wp sc m) : RetainedAt σ M m0 σ' tb off T pool wp sc m where
  ready := h.ready.unhole
  back q hq := srcByte_unhole (h.back q (hq.imp_left .inl))
  src q hq := (h.src q hq).imp_right srcByte_unhole

/-- What stays, from a start with the hole owned, stays from the start. -/
theorem StaysAt.unhole {S : Nat} {freed : List (BitVec 64 × Nat)} (h : StaysAt S (withHole σ m0.dmem) M tb freed m0 (withHole σ' d0) T pool wp sc m) :
    StaysAt S σ M tb freed m0 σ' T pool wp sc m where
  byte q hm ho := h.byte q hm ⟨fun hx ↦ hx.elim ho.1 fun hx ↦ isNone_not_some hx.2 hm, ho.2⟩
  block := h.block
  warm q hq := by
    rcases h.warm q hq with h | (h | h) | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h.2))
    · exact .inr (.inr h)

end

section
variable [Host] {rt : Runtime} {c : Cx} {σ : RtState} {iv pi : LeanVM.Protocol.Digest256} {w : BitVec 64} {Q : BitVec 64 × BitVec 64} {hold : List (BitVec 64 × Nat)}
  {M : BitVec 64 → Prop}

/-- **`Cx.Ended.backReady` for the pool `p`, `wp` that the end has.** -/
theorem Cx.backReady_on {p wp : BitVec 64} (hrt : c.rt = holeRt rt c.m0.dmem) (hσ : c.σ0 = withHole σ c.m0.dmem)
    (F : WarmStartAt (some c.n) c.rt c.S c.σ0 c.tb c.off c.prog c.img c.steps c.a 1 c.pool c.wp0 c.sc0 c.m0)
    (hreads : RegionsApart (imageList c.tb) (buildReads proveBuildLoc c.m0)) (hd : c.σ0.tls 0 = c.tb)
    (hs : SeedIn c.S c.σ0 1 c.pool c.wp0 c.tb c.sc0 iv pi w c.m0)
    (hx : ∀ q, InRegions (seedRegions w c.m0) q → ¬ InRegions (proveImage.writable ++ proveImage.cells c.tb) q)
    (hrate : 1 ≤ (reg c.m0 .r13).toNat ∧ (reg c.m0 .r13).toNat ≤ 4)
    (hh : Keeps c.σ0 1 c.pool c.wp0 c.sc0 c.a hold c.m0)
    (hlt : ∀ b ∈ layoutBlocks c.a.layout c.m0.dmem (proveBuildLoc.layout c.m0),
      b ∉ traceBlocks c.m0.dmem (Statement.Commit.off (proveBuildLoc.exec c.m0) 56))
    (h2 : 2 ≤ c.n) (hT : c.n < 2 ^ 64) (hR : ReadyState σ c.tb c.cell c.off M c.m0.dmem)
    {cut m' : MachineData} (hQ : StackAt Q m')
    (E : ∃ rt₀ σ1 T sc a1 m1, c.Started rt₀ σ1 T p wp sc a1 m1 ∧ BuildPostRtTabs c.rt c.S σ1 T p wp c.cell c.tb sc proveBuildLoc a1 m1 m' ∧ StackAt (ProverAsm.Layout.X64.Build.stackQ cut) m') :
    ∃ σ' T sc W, EndAt rt c.S σ σ' T p wp c.tb c.off sc c.a W Q iv pi w hold
        (traceBlocks m'.dmem (frameAt m' 536)) c.m0 m' ∧
      TraceEnd c.S σ' T p wp c.cell sc c.a W.q.toList (traceBlocks m'.dmem (frameAt m' 536)) c.m0 m' ∧
      sc.tbs 0 = c.tb ∧ sc.off = c.off ∧ T = c.n ∧ RetainedAt σ M c.m0 σ' c.tb c.off T p wp sc m' ∧
      StaysAt c.S σ M c.tb (buildFreed c.a c.m0) c.m0 σ' T p wp sc m' := by
  obtain ⟨rt₀, σ1, T, sc, a1, m1, St, hB, -⟩ := E
  obtain ⟨a2, gone, ha, ⟨i, rfl⟩, hg, -, W1, K⟩ := St.kept
  have hr := St.regs
  obtain ⟨σ2, lines, hE⟩ := BuildPostRtTabs.toEnd hB
  have hO := build_rt W1.buildPre hE
  rw [hrt] at hO
  obtain ⟨_, -, -, hn⟩ := rtPre_hole hO
  have hU : HoleUnmapped m'.dmem := fun q hq ↦ hn q ⟨hq, F.hole q hq⟩
  obtain ⟨w', E, D⟩ := W1.endAt hE (fun q hq _ ↦ hU q hq) hQ (K.seed F hreads hr hs hx) (by
      rw [reg_regs hr]; exact hrate)
    (K.keeps F hg ha hh) (by
      rw [K.layout, K.trace]
      rcases ha with rfl | rfl <;> exact hlt)
  have R := K.retained F W1 (by rw [St.count]; exact hT) (by rw [St.count]; exact h2) hR hE fun q hq _ ↦ hU q hq
  have Y := K.stays F W1 hg ha hr (by rw [St.count]; exact hT) (by rw [St.count]; exact h2) hR hE
  have E := EndAt.back F hreads K hg ha hr hd St.main hh E
  have D := D.back K ha
  rw [hrt, hσ] at E
  rw [hσ] at R Y
  obtain ⟨σ', rfl, E2⟩ := E.unhole
  exact ⟨σ', T, _, w', E2, D.unhole, W1.tbs, St.off, St.count, R.unhole, Y.unhole⟩

/-- **The end of the joined run, from the build's own start, with the memory that the process keeps**: `Cx.Ended.back`, and `RetainedAt` and `StaysAt` for the same runtime `σ'`,
pool and scratches. `h2`, `hT`: the threads detected are two or more, below `2 ^ 64`. `hR`: the ready state at the start, with the caller's runtime `σ` and the memory `M`. -/
theorem Cx.Ended.backReady (hrt : c.rt = holeRt rt c.m0.dmem) (hσ : c.σ0 = withHole σ c.m0.dmem)
    (F : WarmStartAt (some c.n) c.rt c.S c.σ0 c.tb c.off c.prog c.img c.steps c.a 1 c.pool c.wp0 c.sc0 c.m0)
    (hreads : RegionsApart (imageList c.tb) (buildReads proveBuildLoc c.m0)) (hd : c.σ0.tls 0 = c.tb)
    (hs : SeedIn c.S c.σ0 1 c.pool c.wp0 c.tb c.sc0 iv pi w c.m0)
    (hx : ∀ q, InRegions (seedRegions w c.m0) q → ¬ InRegions (proveImage.writable ++ proveImage.cells c.tb) q)
    (hrate : 1 ≤ (reg c.m0 .r13).toNat ∧ (reg c.m0 .r13).toNat ≤ 4)
    (hh : Keeps c.σ0 1 c.pool c.wp0 c.sc0 c.a hold c.m0)
    (hlt : ∀ b ∈ layoutBlocks c.a.layout c.m0.dmem (proveBuildLoc.layout c.m0),
      b ∉ traceBlocks c.m0.dmem (Statement.Commit.off (proveBuildLoc.exec c.m0) 56))
    (h2 : 2 ≤ c.n) (hT : c.n < 2 ^ 64) (hR : ReadyState σ c.tb c.cell c.off M c.m0.dmem)
    {cut m' : MachineData} (hQ : StackAt Q m') (E : c.Ended cut m') :
    ∃ σ' T p wp sc W, EndAt rt c.S σ σ' T p wp c.tb c.off sc c.a W Q iv pi w hold
        (traceBlocks m'.dmem (frameAt m' 536)) c.m0 m' ∧
      TraceEnd c.S σ' T p wp c.cell sc c.a W.q.toList (traceBlocks m'.dmem (frameAt m' 536)) c.m0 m' ∧
      sc.tbs 0 = c.tb ∧ sc.off = c.off ∧ T = c.n ∧ RetainedAt σ M c.m0 σ' c.tb c.off T p wp sc m' ∧
      StaysAt c.S σ M c.tb (buildFreed c.a c.m0) c.m0 σ' T p wp sc m' :=
  let ⟨rt₀, σ1, T, p, wp, sc, a1, m1, E⟩ := E
  let ⟨σ', T', sc', W, h⟩ := Cx.backReady_on hrt hσ F hreads hd hs hx hrate hh hlt h2 hT hR hQ ⟨rt₀, σ1, T, sc, a1, m1, E⟩
  ⟨σ', T', p, wp, sc', W, h⟩

end

end

#guard_axioms ReadyAt.unhole
#guard_axioms RetainedAt.unhole
#guard_axioms Cx.backReady_on
#guard_axioms Cx.Ended.backReady

end ProverAsm.Contract.Prove.EntryImage
