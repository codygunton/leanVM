module

public import ProverX64V3Clmul.Execute.SegRun.Top.SiteWr
public import ProverX64V3Clmul.Execute.SegRun.Top.ColdNext
import ProverAsm.Heavy

/-!
# The call's read-only bytes and the pool (x86-64)

A dispatch changes only what the call may write (`PoolHeld`), and no read-only byte is such a byte (`Sofar.image`). So the read-only
bytes are none of the pool's at each cut: `ro_quiet`, `ro_plain`. What is left is a fact of the call (`RoOff`): the read-only bytes are off what its
environment writes, the setups' objects and the runtime's GOT slots.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.Runtime
open ProverAsm.Contract.Prove.EntryImage
open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame)
open ProverX64V3Clmul.Hints (GPowHdr TableMem TableOffStack TableBlocksOffStack)
open ProverX64V3Clmul.Pool.FinishCall (live_mapped)
open ProverX64V3Clmul.Trace.Append (not_own_of_live)

@[expose] public section

/-- **The call's read-only bytes are off the setups' objects, the GOT slots and what the pool's environment writes**: a fact of the call, no cut in it. -/
def RoOff [Kraken.Labels] (c : Ctx) : Prop :=
  ∀ q, RoByte c q → GotApart q 1 ∧ ¬ c.E.writes c.m0 q ∧ ∀ o ∈ setupObjs, ¬ InRange (o.at (c.σ0.tls 0)).1 (o.at (c.σ0.tls 0)).2 q

end

public section

variable [Host] {c : Ctx} {P : PoolPlace} {σ : RtState} {l : Nat → BitVec 64 × Nat} {lv : List Region} {tb : Option GPowHdr} {d : DataMem} {q : BitVec 64}
  {I : Image} {tls : BitVec 64} {off : Nat} {line : BitVec 64 × Nat}

/-- **A read-only byte is none that the call may write.** -/
theorem ro_envW (so : Sofar c σ lv tb d) (hR : RoOff c) (hq : RoByte c q) : ¬ EnvW c q := by
  obtain ⟨⟨s1, s2, -, s4⟩, -, -⟩ := so.image q hq
  rintro (h | h | h | ⟨b, hb, hin⟩)
  · exact (hR q hq).2.1 h
  · exact s1 h
  · exact not_none s2 h
  · exact s4 ⟨b, List.mem_append_right _ hb, hin⟩

/-- A read-only byte is data memory of the program, off the call's stack. -/
theorem ro_mem (so : Sofar c σ lv tb d) (hR : RoOff c) (hq : RoByte c q) :
    (d.get? q).isSome ∧ ¬ σ.own q ∧ ¬ scratchRet c.m0 (c.S + segRunFrame) q := by
  have hn := ro_envW so hR hq
  obtain ⟨⟨-, s2, s3, -⟩, -, e⟩ := so.image q hq
  exact ⟨by rw [e]; exact s2, fun h ↦ hn (.inr (so.free_src (.inl h))), s3⟩

/-- **A byte that the call may not write is none of the pool's**, at each cut. -/
theorem still_off (A : PoolHeld c P σ l d) (hn : ¬ EnvW c q) (g : GotApart q 1) (hm : (d.get? q).isSome) (ho : ¬ σ.own q)
    (hs : ¬ scratchRet c.m0 (c.S + segRunFrame) q) : (site c P σ l d).Still q := by
  have nw : ¬ SiteW (site c P σ l d) q := fun h ↦ hn (A.wr q h)
  exact ⟨hm, ⟨ho, g, fun i hi hin ↦ nw (.inr (.inr ⟨i, hi, hin⟩))⟩, fun h ↦ hs ((stk_iff c d q).1 h), fun h ↦ nw (.inl h),
    fun hT ↦ ⟨fun h ↦ nw (.inr (.inl ⟨hT, .inl h⟩)), fun h ↦ nw (.inr (.inl ⟨hT, .inr h⟩))⟩⟩

/-- **The read-only bytes are none of the pool's.** -/
theorem ro_quiet (so : Sofar c σ lv tb d) (A : PoolSite c P σ l tb lv d) (hh : PoolHeld c P σ l d) (h0 : P.tbs 0 = c.σ0.tls 0) (hR : RoOff c) (hq : RoByte c q) :
    QuietRo (site c P σ l d) q := by
  obtain ⟨m1, m2, m3⟩ := ro_mem so hR hq
  obtain ⟨g, -, ho⟩ := hR q hq
  have at' : ∀ o ∈ setupObjs, ∀ n ≤ (o.at (c.σ0.tls 0)).2, ¬ InRange (o.at (c.σ0.tls 0)).1 n q := fun o h n hn hin ↦ ho o h (Nat.lt_of_lt_of_le hin hn)
  refine ⟨still_off hh (ro_envW so hR hq) g m1 m2 m3, ?_, fun h ↦ ?_⟩
  · rintro (h | h | h)
    · exact at' (.static (topologyLabel, 24)) (by decide +kernel) topoBytes (by show topoBytes ≤ 24; decide) h
    · exact at' (.static (poolLabel, 16)) (by decide +kernel) poolStaticBytes (by show poolStaticBytes ≤ 16; decide) h
    · exact at' (.static (globalPanicCountLabel, 8)) (by decide +kernel) 8 (Nat.le_refl _) h
  · have e : P.cell = P.tbs 0 + addrOf workerIdDtpoffLabel := A.ready.1.2.2.2.2.1
    refine at' (.cell (workerIdDtpoffLabel, 8)) (by decide +kernel) 8 (Nat.le_refl _) ?_
    show InRange (c.σ0.tls 0 + addrOf workerIdDtpoffLabel) 8 q
    rw [← h0, ← e]
    exact h

/-- **The same where there is no pool**: none of the setups' objects' and of the dispatcher's line's, which the call may write (`hl`). -/
theorem ro_plain (so : Sofar c σ lv tb d) (hR : RoOff c) (hl : ∀ q, InRange (lineBlock line).1 (lineBlock line).2 q → c.E.writes c.m0 q)
    (hq : RoByte c q) : Plain c σ (c.σ0.tls 0) line d q := by
  obtain ⟨m1, m2, m3⟩ := ro_mem so hR hq
  obtain ⟨g, -, ho⟩ := hR q hq
  exact ⟨m1, m2, g, m3, ho, fun h ↦ ro_envW so hR hq (.inl (hl q h))⟩

/-- **`TABLE` at a point of the call**: data memory of the program's, off the GOT slots and the call's stack. -/
theorem table_mem (so : Sofar c σ lv tb d) (hT : ProverX64V3Clmul.Hints.DlogTableAt σ d tb) (h1 : TableOffStack (c.virt d) (c.S + segRunFrame))
    (h2 : TableBlocksOffStack tb (c.virt d) (c.S + segRunFrame)) (hq : TableMem tb q) :
    (d.get? q).isSome ∧ ¬ σ.own q ∧ GotApart q 1 ∧ ¬ scratchRet c.m0 (c.S + segRunFrame) q := by
  obtain ⟨hm, hn, ho, hg, hw⟩ := hT
  have got : ∀ {a : BitVec 64} {n : Nat}, NoWrap a n → GotApart a n → InRange a n q → GotApart q 1 := fun _ hg hq l hl i hi hx ↦
    hg l hl i hi (by rw [BarFix.one hx]; exact hq)
  rcases hq with hq | ⟨g, rfl, b, hb, hq⟩
  · exact ⟨BarFix.mapped hm hq, ho q ⟨_, List.mem_singleton_self _, hq⟩, got hn hg hq, fun hs ↦ not_inRange_of_apart h1 hn so.stack_noWrap hs hq⟩
  · have hl := (hw.2.2.2.1 b hb).1
    have hL := so.apart.2.2 b hl
    exact ⟨live_mapped so.apart hl hq, not_own_of_live so.apart hl hq, got hL.2.1 (so.got.2.1 b hl) hq, fun hs ↦ not_inRange_of_apart (h2 g rfl b hb) hL.2.1 so.stack_noWrap hs hq⟩

/-- **What the call holds where the setup starts**, from the cold state that `PoolAt` carries. `hT`: `TABLE`'s bytes there. -/
theorem coldHeld_at (so : Sofar c σ lv tb d) (hR : RoOff c) (C : ColdSite I c σ (c.σ0.tls 0) off line d) (hoff : ColdOff I c (c.σ0.tls 0) line tb lv)
    (hl : ∀ q, InRange (lineBlock line).1 (lineBlock line).2 q → c.E.writes c.m0 q) (hO : ∀ r ∈ objRegions c, NoWrap r.1 r.2)
    (hT : ∀ q, TableMem tb q → (d.get? q).isSome ∧ ¬ σ.own q ∧ GotApart q 1 ∧ ¬ scratchRet c.m0 (c.S + segRunFrame) q) :
    ColdHeld c σ (c.σ0.tls 0) line tb lv d := by
  refine .of_off C hoff (fun q hq ↦ hq.elim (fun ⟨r, hr, hin⟩ ↦ ?_) (hT q)) (fun q hq ↦ ro_plain so hR hl (.inl ?_))
    fun b hb ↦ (so.apart.2.2 b (so.live_of_lv hb)).2.2.2.2.1
  · obtain ⟨h1, -, -, h4, h5⟩ := so.wOk q (.inr ⟨r, List.mem_append_left _ hr, hin⟩)
    exact ⟨h5, h1, fun l hl i hi hx ↦ h4 l hl i hi (BarFix.one hx).symm, fun hs ↦ not_inRange_of_apart (so.objsOff r hr) (hO r hr) so.stack_noWrap hs hin⟩
  · obtain ⟨r, hr, hin⟩ := hq
    exact ⟨r, List.mem_append_right _ (List.mem_append_left _ hr), hin⟩

end

end ProverX64V3Clmul.Execute.SegRun.Top

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.ro_quiet
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.coldHeld_at
