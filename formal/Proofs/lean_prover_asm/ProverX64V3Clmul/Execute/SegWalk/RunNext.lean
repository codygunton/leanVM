module

public import ProverX64V3Clmul.Execute.SegWalk.RunIn

/-!
# `walk::<Segment>` under a run (x86-64): from one handler to the next

`HIn.next`: the bytes that the run holds for a handler (`HIn`) are those for the next one, whose machine is a step later: a step keeps the segment's own and
read cells, the g-power table and the program's sites, and a new table's static group is an old one.
-/

namespace ProverX64V3Clmul.Execute.SegWalk

open NativeRustcX64 ProverAsm.Runtime
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints

public section

variable [Kraken.Labels] {E : RunCfg} {z z' : HCtx}

/-- **The next handler's bytes are the run's** (see the module's docstring). -/
theorem HIn.next (h : HIn E z) (hrt : z'.rt = z.rt) (hS : z'.S = z.S) (hsa : z'.sa = z.sa) (hpg : z'.pg = z.pg) (hpt : z'.pgt = z.pgt) (hga : z'.ga = z.ga)
    (hn : z'.n = z.n) (hgh : z'.gh = z.gh) (hR : z'.R = z.R) (hpr : z'.prog = z.prog) (hg : z'.s.mem.g = z.s.mem.g)
    (hown : z'.s.seg.own = z.s.seg.own) (hrd : segReads z'.s.seg = segReads z.s.seg) (he : ∀ e ∈ emptyCtrls z'.h, e ∈ emptyCtrls z.h)
    (hsi : ∀ d : DataMem, (∀ q, ¬ InRange (frameReg z.R).1 (frameReg z.R).2 q → d.get? q = z'.m0.dmem.get? q) →
      ∀ q, sitesFoot d (BitVec.ofNat 64 z.prog) q → sitesFoot z.m0.dmem (BitVec.ofNat 64 z.prog) q) (hroom : Room E z'.s 1 1) : HIn E z' where
  room := hroom
  rt := hrt.trans h.rt
  frame := by rw [hR]; exact h.frame
  below := by rw [hR, hS]; exact h.below
  seg := by rw [hsa]; exact h.seg
  own := by
    have : OwnCells z'.s.seg z'.pg z'.n = OwnCells z.s.seg z.pg z.n := by
      funext p
      unfold OwnCells segOwn
      rw [hown, hpg, hn]
    rw [this]
    exact h.own
  cells := by rw [hn, hrd, hpg]; exact h.cells
  pgt := by rw [hpt, hn]; exact h.pgt
  ga := by rw [hga]; exact h.ga
  gblocks := by rw [hgh, hg]; exact h.gblocks
  empty e hm := h.empty e (he e hm)
  consts := h.consts
  pools := h.pools
  errConsts := h.errConsts
  frozen := by rw [hgh, hg]; exact h.frozen
  sites := by
    rw [hR, hpr]
    exact fun d hd e q hq ↦ h.sites z.m0.dmem (fun _ _ ↦ rfl) e q (hsi d hd q hq)
  short := by
    rw [hR, hpr]
    exact fun d hd ↦ (h.short z.m0.dmem fun _ _ ↦ rfl).mono (hsi d hd)
  paged k hk := by rw [hn]; exact h.paged k (by unfold segOwn at hk ⊢; rwa [← hown])

end

end ProverX64V3Clmul.Execute.SegWalk
