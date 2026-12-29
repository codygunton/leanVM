module

public import ProverX64V3Clmul.Execute.SegRun.Top.ColdWalk
import ProverAsm.Heavy
public import ProverAsm.Contract.Prove.ReadySharedDef
public import ProverX64V3Clmul.Execute.SegRun.Top.SiteMoveDef

/-!
# A process with no pool across a step of `segments::run` (x86-64)

`ColdSite.step`: with two threads or more and no pool, the cold state goes from the entry of `segments::run` to the segments' dispatch, over the call's own
writes and its calls of the runtime (`SiteStep`: `SiteStep.of_write`, `SiteStep.of_call`), as `PoolSite.step` carries a pool.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.Runtime
open ProverAsm.Contract.Prove.EntryImage
open ProverX64V3Clmul.Pool.FinishCall (live_eq live_mapped linePos)
open ProverX64V3Clmul.Trace.Append (not_own_of_live)
open ProverX64V3Clmul.Hints (GPowHdr TableMem)

@[expose] public section

/-- A byte of the image or of the dispatcher's line. -/
def ColdByte [Kraken.Labels] (I : Image) (tb : BitVec 64) (line : BitVec 64 × Nat) (q : BitVec 64) : Prop :=
  ProverAsm.Statement.Commit.X64.InRegions (imageRegions I tb) q ∨ InRange (lineBlock line).1 (lineBlock line).2 q

/-- **The call writes none of the image and of the dispatcher's line**: they are in none of its objects, its blocks and `TABLE`'s bytes. -/
def ColdOff [Kraken.Labels] (I : Image) (c : Ctx) (tb : BitVec 64) (line : BitVec 64 × Nat) (tbl : Option GPowHdr) (lv : List Region) : Prop :=
  ∀ q, ColdByte I tb line q → ¬ InRegions (objRegions c ++ lv) q ∧ ¬ TableMem tbl q

end

public section

variable [Host] {I : Image} {c : Ctx} {σ σ' : RtState} {tb : BitVec 64} {off : Nat} {line : BitVec 64 × Nat} {tbl tbl' : Option GPowHdr}
  {lv lv' rs : List Region} {d d' : DataMem} {q : BitVec 64}

/-- **Such a byte is the program's**, off the call's stack. -/
theorem ColdSite.byte (h : ColdSite I c σ tb off line d) (hq : ColdByte I tb line q) :
    (d.get? q).isSome ∧ ¬ σ.own q ∧ ¬ scratchRet c.m0 (c.S + ExecOnce.segRunFrame) q := by
  refine ⟨?_, ?_, fun hs ↦ hq.elim (h.stk q hs).1 (h.stk q hs).2⟩
  · rcases hq with ⟨r, hr, hq⟩ | hq
    · exact BarFix.mapped (h.cold.image r hr).1 hq
    · exact live_mapped h.cold.run.2.1 ((h.cold.scratch 0 Nat.one_pos).2.1 (linePos hq)) hq
  · rcases hq with ⟨r, hr, hq⟩ | hq
    · exact ((h.cold.image r hr).2 q hq).1
    · exact not_own_of_live h.cold.run.2.1 ((h.cold.scratch 0 Nat.one_pos).2.1 (linePos hq)) hq

omit [Host] in
private theorem cold_sub : coldObjs ⊆ setupObjs := by decide +kernel

/-- **The cold state across a step of the call.** `hlv`, `htb`: as in `PoolSite.step`; `hh`: the hole is unmapped at the entry. -/
theorem ColdSite.step (h : ColdSite I c σ tb off line d) (hoff : ColdOff I c tb line tbl lv) (H : SiteStep c σ tbl lv rs d σ' d')
    (so' : Sofar c σ' lv' tbl' d') (hlv : ∀ b ∈ lv', ∀ q, InRange b.1 b.2 q → σ.own q ∨ (d.get? q).isNone ∨ InRegions lv q)
    (hh : HoleUnmapped c.m0.dmem) (htb : ∀ q, TableMem tbl' q → TableMem tbl q ∨ σ.own q ∨ (d.get? q).isNone ∨ InRegions lv q) :
    ColdSite I c σ' tb off line d' ∧ ColdOff I c tb line tbl' lv' := by
  have hrs : ∀ {q}, ColdByte I tb line q → ¬ InRegions rs q := fun hq ⟨b, hb, hin⟩ ↦ (hoff _ hq).1 ⟨b, List.mem_append_right _ (H.sub b hb), hin⟩
  have nfree : ∀ {q}, ColdByte I tb line q → ¬ (σ.own q ∨ (d.get? q).isNone ∨ InRegions lv q) := fun hq h' ↦ by
    obtain ⟨h1, h2, -⟩ := h.byte hq
    exact h'.elim h2 fun h' ↦ h'.elim (not_none h1) fun ⟨b, hb, hin⟩ ↦ (hoff _ hq).1 ⟨b, List.mem_append_right _ hb, hin⟩
  have same : ∀ {q}, ColdByte I tb line q → d'.get? q = d.get? q := fun hq ↦ by
    obtain ⟨h1, h2, h3⟩ := h.byte hq
    exact H.same _ fun h' ↦ h'.elim h2 fun h' ↦ h'.elim (not_none h1) fun h' ↦ h'.elim h3 fun h' ↦ h'.elim (hoff _ hq).1 (hoff _ hq).2
  have stay : ∀ {q}, ColdByte I tb line q → ¬ σ'.own q ∧ (d'.get? q).isSome := fun hq ↦ by
    obtain ⟨h1, h2, -⟩ := h.byte hq
    exact H.stay h2 h1 (hrs hq)
  have obj : ∀ {o : Obj}, o ∈ setupObjs → ∀ {q}, InRange (o.at tb).1 (o.at tb).2 q → ColdByte I tb line q := fun ho _ hq ↦
    .inl ⟨_, Obj.region (setupObj_in h.sub ho), hq⟩
  have fixed : ∀ r ∈ I.fixed, ∀ q, InRange r.1 r.2 q → d'.get? q = d.get? q := fun r hr q hq ↦ same (.inl ⟨r, fixed_region hr, hq⟩)
  have keep : ∀ b ∈ σ.live, Meets (ColdByte I tb line) b → b ∈ σ'.live := fun b hb ⟨q, hq, hin⟩ ↦ H.live b hb fun hr ↦ hrs hq ⟨b, hr, hin⟩
  have new : ∀ b ∈ σ'.live, b ∈ σ.live ∨ ¬ Meets (ColdByte I tb line) b := fun b hb ↦ by
    by_cases hl : b ∈ σ.live
    · exact .inl hl
    · exact .inr fun ⟨q, hq, hin⟩ ↦ nfree hq ((H.new b hb hl q hin).imp_right (Or.imp_right fun ⟨b, hb, h'⟩ ↦ ⟨b, H.sub b hb, h'⟩))
  have hQ : ProverAsm.Contract.Prove.EntryImage.Quiet σ σ' d d' (ColdByte I tb line) :=
    ⟨H.threads, so'.apart, fun _ hq ↦ same hq, fun _ hq ↦ (stay hq).1, keep, new⟩
  have hscr : OwnScratch σ tb off (ColdByte I tb line) d line := ⟨h.cold.scratch, fun q hq ↦ hq.elim (fun hq ↦ obj scratch_obj (by
    rwa [scratchCell_obj h.cold.loader.scratch] at hq)) .inr⟩
  obtain ⟨v1, v2, v3, v4, v5⟩ := cold_values (tb := tb) (d := d) (d' := d') fun o ho q hq ↦ same (obj (cold_sub ho) hq)
  refine ⟨⟨⟨⟨so'.inv, so'.apart, so'.got⟩, v3 h.cold.once, v1 h.cold.std, v5 h.cold.worker, fun i hi ↦ ?_, (hscr.step hQ fun q hq ↦ ?_).1, v4 h.cold.panic,
    v2 h.cold.random, h.cold.file.of_same fixed, h.cold.loader.of_same (m' := c.virt d') fixed, fun r hr ↦ ⟨fun i hi ↦ (stay (.inl ⟨r, hr, inRange_ofLt hi⟩)).2,
      fun q hq ↦ ⟨(stay (.inl ⟨r, hr, hq⟩)).1, fun b hb hin ↦ ?_⟩⟩, ?_⟩, h.link, h.sub, ?_, h.two, h.lt, so'.rtPre, h.stk⟩, fun q hq ↦ ⟨fun ⟨b, hb, hin⟩ ↦ ?_, fun ht ↦ ?_⟩⟩
  · rw [H.threads.1]
    exact h.cold.threads i hi
  · exact obj worker_obj (hq.resolve_right fun h ↦ absurd h.1 (Nat.lt_irrefl 0))
  · rcases new b hb with hl | hn
    · exact ((h.cold.image r hr).2 q hq).2 b hl hin
    · exact hn ⟨q, .inl ⟨r, hr, hq⟩, hin⟩
  · exact fun q hq ↦ so'.hole q hq (hh q hq)
  · exact TopologyAt.of_agree h.topo fun i hi ↦ same (obj topology_obj (Nat.lt_of_lt_of_le (inRange_ofLt hi : InRange (addrOf topologyLabel) topoBytes _)
      (show topoBytes ≤ 24 by decide)))
  · rcases List.mem_append.1 hb with hb | hb
    · exact (hoff q hq).1 ⟨b, List.mem_append_left _ hb, hin⟩
    · exact nfree hq (hlv b hb q hin)
  · exact (htb q ht).elim (hoff q hq).2 (nfree hq)

end

end ProverX64V3Clmul.Execute.SegRun.Top

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.ColdSite.step
