module

public import ProverX64V3Clmul.Execute.SegRun.Top.ColdWalk
public import ProverX64V3Clmul.Execute.SegRun.Top.SiteWr
import ProverAsm.Heavy

/-!
# The pool at a cut, at other places for `drain`'s stack and for the offset of `SCRATCH` (x86-64)

The cuts have the pool's places under `∃`; a contract names its own. `PoolSite.withPlace`: the stack `Sd` of `drain` only has to fit, and the offset of `SCRATCH` counts
only as the 64-bit word that the link fixes (`ScratchDtpoff`), so two offsets with the same word name the same cells. `ColdSite.withOff`: the same with no pool.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.Runtime
open ProverAsm.Statement.Commit.X64 (Scratches PoolReady SharedApart)
open ProverAsm.Contract.Prove.EntryImage
open ProverX64V3Clmul.Execute.WalkMem (walkFrame)
open ProverX64V3Clmul.Hints (GPowHdr)

public section

section
variable [Kraken.Labels] {σ : RtState} {T S : Nat} {tbs : Nat → BitVec 64} {a b : Nat} {l : Nat → BitVec 64 × Nat} {d : DataMem} {q p wp cell vt : BitVec 64}
  {rs : List (BitVec 64 × Nat)} {rt : Runtime} {m : MachineData}

omit [Kraken.Labels] in
theorem scratchCell_off (e : BitVec.ofNat 64 b = BitVec.ofNat 64 a) (t : BitVec 64) : scratchCell t b = scratchCell t a := congrArg (t + ·) e

theorem tlsScratch_off (e : BitVec.ofNat 64 b = BitVec.ofNat 64 a) (h : TlsScratch σ T tbs a l d) : TlsScratch σ T tbs b l d := by
  unfold TlsScratch at h ⊢
  simpa only [scratchCell_off e] using h

theorem cellsGot_off (e : BitVec.ofNat 64 b = BitVec.ofNat 64 a) (h : CellsGot T tbs a) : CellsGot T tbs b := by
  unfold CellsGot at h ⊢
  simpa only [scratchCell_off e] using h

theorem offRt_off (e : BitVec.ofNat 64 b = BitVec.ofNat 64 a) (h : OffRt σ T tbs a l q) : OffRt σ T tbs b l q := by
  unfold OffRt at h ⊢
  simpa only [scratchCell_off e] using h

omit [Kraken.Labels] in
theorem regions_off (e : BitVec.ofNat 64 b = BitVec.ofNat 64 a) : Scratches.regions ⟨tbs, b, l⟩ T = Scratches.regions ⟨tbs, a, l⟩ T := by
  unfold Scratches.regions
  simp only [scratchCell_off e]

theorem poolReady_off (e : BitVec.ofNat 64 b = BitVec.ofNat 64 a) (h : PoolReady σ T p wp cell ⟨tbs, a, l⟩ d) : PoolReady σ T p wp cell ⟨tbs, b, l⟩ d :=
  have ⟨⟨a1, a2, a3, a4, a5⟩, h2, h3⟩ := h
  ⟨⟨a1, a2, a3, tlsScratch_off e a4, a5⟩, cellsGot_off e h2, h3⟩

theorem entryOk_off (e : BitVec.ofNat 64 b = BitVec.ofNat 64 a) (h : EntryOk rt S σ T p wp cell ⟨tbs, a, l⟩ rs vt m) :
    EntryOk rt S σ T p wp cell ⟨tbs, b, l⟩ rs vt m where
  rt := h.rt
  ready := poolReady_off e h.ready
  shared := by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.shared
    refine ⟨h1, h2, h3, fun q hq ↦ ?_, fun hT q hq ↦ ?_, h6⟩
    · rw [regions_off e]
      exact h4 q hq
    · rw [regions_off e]
      exact h5 hT q hq
  scr q hq := h.scr q (by rwa [regions_off e] at hq)
  given := h.given
  ro := h.ro
  vt q hq := by
    rw [regions_off e]
    exact h.vt q hq

end

variable [Host] {c : Ctx} {P : PoolPlace} {σ : RtState} {l : Nat → BitVec 64 × Nat} {tb : Option GPowHdr} {lv : List Region} {d : DataMem} {Sd off off' : Nat}

/-- **The pool at a cut with another stack for `drain`**, which only has to fit (`hs`), **and with another offset of the same word** (`e`). -/
theorem PoolSite.withPlace (h : PoolSite c P σ l tb lv d) (hs : Sd + drainFrame + 232 ≤ c.S + walkFrame) (e : BitVec.ofNat 64 off = BitVec.ofNat 64 P.off) :
    PoolSite c { P with Sd := Sd, off := off } σ l tb lv d := by
  have still : ∀ {q}, (site c P σ l d).Still q → (site c { P with Sd := Sd, off := off } σ l d).Still q := fun h ↦ ⟨h.m, offRt_off e h.off, h.stk, h.it, h.pool⟩
  have quiet : ∀ {q}, Quiet (site c P σ l d) q → Quiet (site c { P with Sd := Sd, off := off } σ l d) q := fun h ↦ ⟨still h.1, h.2⟩
  have k := h.ctx
  exact
    { ctx :=
        { stack := ⟨k.stack.frame, k.stack.align, hs, k.stack.low⟩
          rtp := k.rtp
          scr := ⟨tlsScratch_off e k.scr.1, fun q hq ↦ k.scr.2 q (by
            have hq : ProverAsm.Statement.Commit.X64.InRegions (Scratches.regions ⟨P.tbs, off, l⟩ c.threads) q := hq
            rw [regions_off e] at hq
            exact hq)⟩
          ex := fun hT ↦ (k.ex hT).imp fun _ h ↦ entryOk_off e h
          topo := k.topo
          cellW := k.cellW
          topoNw := k.topoNw
          poolNw := k.poolNw
          panicNw := k.panicNw
          tlt := k.tlt
          itM := k.itM
          itOff := offRt_off e k.itOff
          itStk := k.itStk
          stat := fun hq ↦ still (k.stat hq)
          ro := fun hT _ hq ↦ still (k.ro hT hq) }
      ready := poolReady_off e h.ready
      image := h.image
      objs := fun q hq ↦ quiet (h.objs q hq)
      ro := fun q hq ↦ ⟨still (h.ro q hq).1, (h.ro q hq).2⟩
      blks := h.blks
      table := fun q hq ↦ quiet (h.table q hq) }

theorem PoolHeld.withPlace (h : PoolHeld c P σ l d) (e : BitVec.ofNat 64 off = BitVec.ofNat 64 P.off) : PoolHeld c { P with Sd := Sd, off := off } σ l d :=
  ⟨e.trans h.fit, fun q hq ↦ h.wr q (hq.imp_right (Or.imp_right fun ⟨i, hi, h⟩ ↦ ⟨i, hi, scratchCell_off e (P.tbs i) ▸ h⟩)), h.named⟩

/-- **The process with no pool, with another offset of the same word.** -/
theorem ColdSite.withOff {I : Image} {tls : BitVec 64} {line : BitVec 64 × Nat} (h : ColdSite I c σ tls off' line d) (e : BitVec.ofNat 64 off = BitVec.ofNat 64 off') :
    ColdSite I c σ tls off line d :=
  { h with
    cold := { h.cold with
      scratch := tlsScratch_off e h.cold.scratch
      loader := ⟨h.cold.loader.got, h.cold.loader.weak, h.cold.loader.tls, e.trans h.cold.loader.scratch, h.cold.loader.cxa⟩ } }

end

end ProverX64V3Clmul.Execute.SegRun.Top

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.PoolSite.withPlace
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.ColdSite.withOff
