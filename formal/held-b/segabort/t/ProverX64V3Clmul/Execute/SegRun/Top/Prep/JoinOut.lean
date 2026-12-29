module

public import ProverX64V3Clmul.Execute.SegRun.Launch.Effect
public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.SegDispatch
public import ProverX64V3Clmul.Execute.SegRun.Top.SiteAfter
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.FirstHalf
public import ProverX64V3Clmul.Execute.SegRun.Worker.KitFixups
import ProverAsm.Heavy

/-!
# The join of the segments' dispatch (x86-64): what it leaves

- `launch_out`: what the dispatch leaves (`SegOut` with the cell's end `CellOut`), read at the memory of `2131`: the runtime's step, the claims' results with their
  blocks, `TABLE` there, and the pool's site for the call's blocks there.

`hro`: the read-only data is quiet w.r.t. the pool, no fact of the launch.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Prep

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions VecHdr)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow babyTable)
open ProverAsm.Model.Segments (Prediction Arg segmentCount)
open ProverX64V3Clmul.Hints (GPowHdr TableMem DlogTableAt TableStep tableNew tableLabel tableBytes tableCell tableCellZ tableCell_read tableCell_named tableCell_all inRange_off0)
open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame)
open ProverX64V3Clmul.Execute.SegRun (outBytes WorkerW SegRan SegRanFix OutLen outsBlocks slot)
open ProverX64V3Clmul.Execute.SegRun.Worker (SegJob ran_keep)
open ProverX64V3Clmul.Pool.SegRun (CellOut SegOut near_hole table_out frame_not_it)
open ProverX64V3Clmul.Pool.FinishCall (SiteG RtReach live_eq live_mapped linePos inRange_first)

@[expose] public section

/-- **What the segments' dispatch leaves at `2131`**: the runtime at `σ'`, the scratches' lines `l'` as before; the claims `cs` with their blocks `gs`, each claim's
result in memory; the new live blocks are the claims' and the table's; `TABLE` at `tb'`; the hole unmapped; and the pool's site there. -/
structure Joined [Host] (c : Ctx) (P : PoolPlace) (j : SegJob GPow) (σ : RtState) (l : Nat → BitVec 64 × Nat) (tb : Option GPowHdr) (d : DataMem)
    (σ' : RtState) (l' : Nat → BitVec 64 × Nat) (tb' : Option GPowHdr) (cs : List Claim) (gs : Claim → List Region) (d' : DataMem) : Prop where
  reach : RtReach c.threads P.p P.wp σ l d σ' l' d'
  rt : RtAt c.rt σ' d'
  tiles : Tiles c.threads 0 j.segs cs
  ran : ∀ cl ∈ cs, j.Ran cl (gs cl) d'
  new : ∀ b, (∃ cl ∈ cs, b ∈ gs cl) ∨ b ∈ tableNew tb tb' → b ∈ σ'.live ∧ b ∉ σ.live ∧ ¬ SiteNeeds (site c P σ' l' d') b
  apart : ∀ cl ∈ cs, ∀ cl' ∈ cs, cl ≠ cl' → ∀ b ∈ gs cl, b ∉ gs cl'
  off : ∀ cl ∈ cs, ∀ b ∈ gs cl, b ∉ tableNew tb tb'
  only : ∀ b ∈ σ'.live, b ∉ σ.live → (∃ cl ∈ cs, b ∈ gs cl) ∨ b ∈ tableNew tb tb'
  live : ∀ b ∈ σ.live, b ∈ σ'.live
  lines : ∀ w < c.threads, l' w = l w
  hole : HoleUnmapped d'
  table : DlogTableAt σ' d' tb'
  step : TableStep tb tb'
  site : ∀ {lv tb2}, (∀ b ∈ lv, ¬ SiteNeeds (site c P σ' l' d') b) → (∀ q, TableMem tb2 q → Quiet (Top.site c P σ' l' d') q) → AtSite c P σ' l' tb2 lv d'

end

public section

variable [Host] {c : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n S : Nat} {es' : List ProverAsm.Model.Trace.Emit} {bl own : List Region} {σ : RtState}
  {tb : Option GPowHdr} {ob : BitVec 64} {pg : Nat → BitVec 64} {r : Fx} {st : MachineState} {hc hd ha hpv hs hcv : VecHdr}
  {ent : Nat → BitVec 64 × Nat} {pcs : Nat} {P : PoolPlace} {l : Nat → BitVec 64 × Nat}

/-- **The end of the segments' dispatch, read at `2131`** (see the module's docstring). -/
theorem launch_out (hsl : ProverAsm.Runtime.SmallLive c.rt) (hN : SegWalk.NoLong c.K.reads) (L : LIn c s t yp p n es' bl own σ tb ob pg r st) (hH : LHdrs c yp p n ob pg bl own st.data.dmem hc hd ha hpv hs hcv ent pcs) (hR : RoomIn yp p)
    (A : PoolSite c P σ l tb (bl ++ own) st.data.dmem) (hwit : WordAt st.data.dmem (c.R + BitVec.ofNat 64 64) 8 (site c P σ l st.data.dmem).it.toNat)
    (hro : ∀ q, Top.RoByte c q → QuietRo (site c P σ l st.data.dmem) q) {b : BitVec 64} {m' : MachineData}
    (ho : SegOut (site c P σ l st.data.dmem) c.rt (segPassJob (launchJob c S yp p n ob pg r bl own hc hd ha hpv hs hcv ent pcs) st.data.dmem tb)
      (CellOut (site c P σ l st.data.dmem) (segmentCount n c.threads) (tableCellZ (launchJob c S yp p n ob pg r bl own hc hd ha hpv hs hcv ent pcs).Pages) (launchJob c S yp p n ob pg r bl own hc hd ha hpv hs hcv ent pcs).Ran) b m') :
    ∃ σ' l' tb' cs gs, Joined c P (launchJob c S yp p n ob pg r bl own hc hd ha hpv hs hcv ent pcs) σ l tb st.data.dmem σ' l' tb' cs gs m'.dmem := by
  have hj := launch_jobPre (S := S) L hH A hro
  have hk := launchJob_ok (S := S) hsl (launchNames_of hN L hH) L hH hR
  have hT2 : 2 ≤ c.threads := SegRun.Launch.threads_two_of_launch L.launch.pass.choose_spec.1
  obtain ⟨σ', l', d2, hr, hit, ⟨m, e, hN, -, ⟨cs, gs, new, ht, hQ, hlv, hdj, hoff, hnl, hhole, hlines, htab⟩, -, hs2⟩, hsite⟩ := A.seg_next hwit L.sofar hj ho
  have S0 : AtSite c P σ' l' none [] m'.dmem := hsite (fun _ h ↦ absurd h List.not_mem_nil) fun q hq ↦ by
    rcases hq with hq | ⟨_, h, -⟩
    · have h0 := A.table q (.inl hq)
      exact ⟨h0.1.move hr, h0.2⟩
    · cases h
  have hrt : RtAt c.rt σ' m'.dmem := SiteG.Near.rtAt S0.ctx ⟨fun _ h ↦ h, fun _ _ ↦ rfl⟩
  have hla := hrt.2.1
  -- the pool's block, before and after
  have hpl : (P.p, poolBytes) ∈ σ'.live := (S0.ready.1.2.2.2.2.2.2.1 hT2).1
  have hpl0 : (P.p, poolBytes) ∈ σ.live := (A.ready.1.2.2.2.2.2.2.1 hT2).1
  -- memory from the end of the wait to `2131`, on the bytes that the claims' results read
  have blkE : ∀ b ∈ σ'.live, ¬ SiteNeeds (site c P σ' l' m'.dmem) b → ∀ q, InRange b.1 b.2 q → m'.dmem.get? q = e.get? q := fun b hb hn q hq ↦
    (hit q fun h ↦ S0.image q (.inr (.inl h)) ⟨b, hb, hq⟩).trans (hs2 q fun h ↦ hn (live_eq hla hb hpl hq h ▸ .inr ⟨hT2, .inl rfl⟩))
  have quietE : ∀ q, (site c P σ l st.data.dmem).Still q → m'.dmem.get? q = e.get? q := fun q h ↦
    (hit q h.it).trans (hs2 q fun hp ↦ (h.pool hT2).1 ⟨hT2, .inl hp⟩)
  have frE : ∀ i < 2448, m'.dmem.get? (c.R + BitVec.ofNat 64 i) = e.get? (c.R + BitVec.ofNat 64 i) := fun i hi ↦
    (hit _ (frame_not_it A.ctx hi)).trans (hs2 _ fun hp ↦ (A.pool_place (.inl (.inl ⟨hT2, .inl hp⟩))).1 (fr_stack L.sofar hi))
  have jobE : ∀ q, jobBytes (launchJob c S yp p n ob pg r bl own hc hd ha hpv hs hcv ent pcs) st.data.dmem tb q → m'.dmem.get? q = e.get? q := fun q hq ↦ by
    rcases launch_quiet L hH A hro hq with ⟨i, -, h2, rfl⟩ | h
    · exact frE i h2
    · exact quietE q h.1
  -- the claims' and the table's blocks
  have nn : ∀ b, (∃ cl ∈ cs, b ∈ gs cl) ∨ b ∈ new → ¬ SiteNeeds (site c P σ' l' m'.dmem) b := fun b h ↦
    A.needs_new hr hrt (hlv b h).1 (hlv b h).2.1 (hlv b h).2.2 hlines
  have fresh : ∀ b, (∃ cl ∈ cs, b ∈ gs cl) ∨ b ∈ new → b ∉ σ.live := fun b h ↦
    (hlv b h).2.2.resolve_right fun ⟨w, hw, hx⟩ ↦ (hlv b h).2.1 w hw (by rw [hlines w hw]; exact hx)
  have hpos : ∀ b ∈ σ.live, 0 < b.2 := fun b hb ↦ (A.ctx.live.2.2 b hb).2.2.2.2.1
  have hkeep : ∀ b ∈ σ.live, b ∈ σ'.live := fun b hb ↦ by
    by_cases h : ∃ i < c.threads, b = lineBlock (l i)
    · obtain ⟨i, hi, rfl⟩ := h
      have h1 := (S0.ctx.tls i hi).2.1
      change 0 < (l' i).2 → lineBlock (l' i) ∈ σ'.live at h1
      rw [hlines i hi] at h1
      exact h1 (linePos (inRange_first (hpos _ hb)))
    · exact hr.keep b hb fun i hi e ↦ h ⟨i, hi, e⟩
  -- `TABLE` at `2131`
  have hT : DlogTableAt σ m.dmem tb := L.launch.env.1.table.1.of_agree fun q hq ↦ hN.still (A.table q hq).1
  have hV : ∀ q, tableCell.V q → InRange (addrOf tableLabel) tableBytes q := fun q hq ↦ tableCell_all.mp (.inr hq)
  have hcell : ∀ q, InRange (addrOf tableLabel) tableBytes q → m'.dmem.get? q = e.get? q := fun q hq ↦ quietE q (A.table q (.inl hq)).1
  have h4 : ∀ v, WordAt e tableCell.a 4 v → WordAt m'.dmem tableCell.a 4 v := fun v h ↦ h.of_agree fun i hi ↦ hcell _ (tableCell_all.mp (.inl (inRange_off0 hi)))
  have built : ∀ hs, tableCell.Built hs e → (∀ b ∈ hs, ∀ q, InRange b.1 b.2 q → m'.dmem.get? q = e.get? q) → tableCell.Built hs m'.dmem := by
    rintro _ ⟨h1, rfl, h3⟩ hb
    have h := tableCell_read e m'.dmem fun q hq ↦ hq.elim (fun h ↦ hcell q (hV q h)) fun ⟨b, hm, hin⟩ ↦ hb b hm q hin
    exact ⟨h4 0 h1, h.1, h.2 h3⟩
  have clash : ∀ {e : DataMem} {a : BitVec 64}, WordAt e a 4 3 → WordAt e a 4 0 → False := fun h h' ↦ by
    have := h.2.symm.trans h'.2
    omega
  have htab' : (new = [] ∧ (WordAt m.dmem tableCell.a 4 3 ∧ WordAt m'.dmem tableCell.a 4 3 ∧ (∀ q, tableCell.V q → m'.dmem.get? q = m.dmem.get? q) ∨
      ∃ hs, tableCell.Built hs m'.dmem ∧ tableCell.Built hs m.dmem)) ∨ WordAt m.dmem tableCell.a 4 3 ∧ tableCell.Built new m'.dmem := by
    rcases htab with ⟨h0, ⟨h1, h2, h3⟩ | ⟨hs, h1, h2⟩⟩ | ⟨h1, h2⟩
    · exact .inl ⟨h0, .inl ⟨h1, h4 3 h2, fun q hq ↦ (hcell q (hV q hq)).trans (h3 q hq)⟩⟩
    · refine .inl ⟨h0, .inr ⟨hs, built hs h1 fun b hb q hq ↦ ?_, h2⟩⟩
      cases tb with
      | none =>
        have h5 : WordAt m.dmem tableCell.a 4 3 := hT.2.2.2.2
        exact (clash h5 h2.1).elim
      | some g =>
        have e1 : g.blocks babyTable = hs := (tableCell_named hT).2.symm.trans h2.2.1
        exact quietE q (A.table q (.inr ⟨g, rfl, b, e1 ▸ hb, hq⟩)).1
    · exact .inr ⟨h1, built new h2 fun b hb ↦ blkE b (hlv b (.inr hb)).1 (nn b (.inr hb))⟩
  have hTm : Mapped m'.dmem (addrOf tableLabel) tableBytes := fun i hi ↦ ((A.table _ (.inl (inRange_off0 hi))).1.move hr).m
  have hTo : ProverAsm.Statement.TranscriptTier.NotOwned σ' [(addrOf tableLabel, tableBytes)] := by
    rintro q ⟨_, h, hin⟩
    obtain rfl := List.mem_singleton.mp h
    exact ((A.table q (.inl hin)).1.move hr).off.1
  obtain ⟨tb', h1, h2, rfl⟩ := table_out hT htab' hla (fun b hb ↦ (hlv b (.inr hb)).1)
    (fun h eh b hb ↦ hkeep b (by subst eh; exact table_live L.launch.env.1.table.1 rfl hb)) hTm hTo
  -- the hole
  have hh : HoleUnmapped st.data.dmem := fun q hq ↦ L.sofar.hole q hq (L.layout.hole q hq)
  refine ⟨σ', l', tb', cs, gs, hr, hrt, ht, fun cl hcl ↦ ?_, fun b hb ↦ ⟨(hlv b hb).1, fresh b hb, nn b hb⟩, hdj, hoff, fun b hb hn ↦ ?_, hkeep, hlines, fun q hq ↦ ?_, h1, h2, hsite⟩
  · have hle := (ht.claimOf cl hcl).2.1
    refine ran_keep hk hle (hQ cl hcl) fun q hq ↦ ?_
    rcases hq with hq | hq | ⟨b, hb, hq⟩
    · exact jobE q (.inl hq)
    · exact jobE q (.inr (.inl (Worker.wr_sub (Nat.zero_le _) hle hq)))
    · exact blkE b (hlv b (.inl ⟨cl, hcl, hb⟩)).1 (nn b (.inl ⟨cl, hcl, hb⟩)) q hq
  · rcases hnl b hb (.inl hn) with h | ⟨i, hi, h⟩
    · rcases List.mem_append.mp h with h | h
      · obtain ⟨cl, hcl, h⟩ := List.mem_flatMap.mp h
        exact .inl ⟨cl, hcl, h⟩
      · exact .inr h
    · refine absurd ?_ hn
      have hp : 0 < b.2 := (hla.2.2 b hb).2.2.2.2.1
      have h5 := (A.ctx.tls i hi).2.1
      change 0 < (l i).2 → lineBlock (l i) ∈ σ.live at h5
      rw [h, hlines i hi] at hp ⊢
      exact h5 (linePos (inRange_first hp))
  · have h5 : (e.get? q).isNone := hhole q hq (near_hole A.ctx hN hh q hq)
    have hno : ∀ {x : Option UInt8}, x.isSome → x.isNone → False := fun h1 h2 ↦ isSome_isNone h1 h2
    rw [hit q fun h ↦ ?_, hs2 q fun h ↦ ?_]
    · exact h5
    · exact hno (live_mapped A.ctx.live hpl0 h) (hh q hq)
    · obtain rfl := BarFix.one h
      exact hno A.ctx.itM (hh _ hq)

end

end ProverX64V3Clmul.Execute.SegRun.Top.Prep

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.Prep.launch_out
