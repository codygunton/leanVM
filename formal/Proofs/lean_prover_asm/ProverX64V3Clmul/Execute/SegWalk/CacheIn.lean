module

public import ProverX64V3Clmul.Execute.SegWalk.HintRun
public import ProverX64V3Clmul.Execute.SegWalk.CovKit
public import ProverX64V3Clmul.Execute.SegWalk.Callee.CacheInsert.Confined

/-!
# What the cache insert takes from a later machine of a handler (x86-64)
-/

namespace ProverX64V3Clmul.Execute.SegWalk

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

public section

/-- **What the cache insert takes at a handler's call after a step** (`HIn.cacheIn`), the tables `h'` with no new static group. -/
theorem HIn.cacheInAt [Kraken.Labels] {E : RunCfg} {c : HCtx} (h : HIn E c) {h' : SegHdrs} (he : ∀ e ∈ emptyCtrls h', e ∈ emptyCtrls c.h) (hnw : NoWrap c.sa segBytes) {m : MachineData}
    (hr : rspOf m = c.R - 8#64) (hdi : reg m .rdi = c.sa + 192#64) {rt : Runtime} {σ : RtState} {s : SegMem GPow} {tb : Option GPowHdr}
    (O : SegOn rt c.S σ c.sa h' s c.pg c.pgt c.ga c.n c.gh tb m) (hg : s.mem.g = c.s.mem.g) : TableIn E σ c.S 16 cachePools h'.cx.ctrl h'.cx.t.mask m :=
  have hw : ∀ q, InRange (reg m .rdi) 32 q → InRange c.sa segBytes q := fun q hq ↦
    inRange_of_off (o := 192) (k := 32) hnw (by decide) (by rw [hdi] at hq; exact hq)
  {
  stk := h.onStk hr
  hdr d q hq := h.seg d q (hw q hq)
  pools d q := fun ⟨r, hr, hq⟩ ↦ h.pools d q ⟨r, by simp [walkRo, segPoolRegions, hr], hq⟩
  empty hm := h.empty _ (he _ (by simp [emptyCtrls, hm]))
  thaw := SegOn.thaw (hg ▸ h.frozen) O fun q hq ↦ hq.elim
    (fun hq ↦ .inl (hw q hq))
    fun ⟨b, hb, hin⟩ ↦ .inr ⟨b, by simp [SegHdrs.blocks, hb], hin⟩ }

end

end ProverX64V3Clmul.Execute.SegWalk
