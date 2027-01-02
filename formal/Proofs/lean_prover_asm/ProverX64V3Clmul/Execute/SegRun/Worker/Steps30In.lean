module

public import ProverX64V3Clmul.Execute.SegRun.Worker.Steps30Pre

/-!
# The segment worker (x86-64): the bytes and the model at `walk::<Segment>`'s call (node 30)

Beside `SegWalkPre` (`walkPre_of`), the walk takes the bytes of the worker's run (`walkIn_of`) and a start of the model with an empty cache and the plan's streams (`walkModel_of`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Worker

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Model.Execute (GPowTable Cell)
open ProverAsm.Model.Segments (SharedGPowTable)
open ProverX64V3Clmul.Execute.SegRun

public section

variable {T : Type} [GPowTable T] [SharedGPowTable T] [Host] {c : Call T}

/-- **The walk's bytes are the worker's run's**, at its call for segment `cc`. -/
theorem walkIn_of (he : c.Entry) {ρ : RunCfg} (hρ : On ρ c) {cc : Nat} (hlo : c.lo ≤ cc) (hhi : cc < c.hi)
    (hgb : ∀ d d' ga g, (∀ p, c.K.reads p → d'.get? p = d.get? p) → c.K.gBlocks d' ga g = c.K.gBlocks d ga g)
    {σ' : RtState} {bl0 : Nat → List Region} {xb : List Region} {F : Option (Nat → Cell)} {d : MachineData} (hmid : Mid c cc σ' bl0 xb F d)
    (hrsp : rspOf d = c.fr.base) (hrdi : reg d .rdi = c.fw 784) (hrsi : reg d .rsi = c.E.pl) (hrdx : reg d .rdx = c.fw 224) (hrcx : reg d .rcx = c.fw 496) (hr8 : reg d .r8 = c.fw 96)
    (hr9 : reg d .r9 = c.fw 888)
    (hfew : SegWalk.AnyStop ρ ∨ ∀ hs es hc pcs, RunAt d.dmem (reg d .rcx) hs es hc pcs (c.x0 cc).2.1 →
      ∀ i < (c.x0 cc).2.1.streams.size, SegWalk.NameFew d.dmem (hs.ptr + BitVec.ofNat 64 (40 * i))) :
    WalkIn ρ c.K c.rt c.S (c.x0 cc) c.pg c.hp.ptr c.E.ga c.n d := by
  have hF : ∀ {o m}, o + m ≤ frameSize → SegWalk.Owns ρ (InRange (c.fw o) m) := fun ho d q hq ↦ by
    obtain ⟨i, hi, rfl⟩ := inRange_addr hq
    rw [fb_add]
    exact hρ.ok.stk d _ (hρ.stk _ (fw_scratchRet he (by omega)))
  exact
    { rt := hρ.rt
      stk := hρ.onStk he hrsp
      res := by rw [hrdi]; exact hF (by decide)
      seg := by rw [hrdx]; exact hF (by decide)
      run := by rw [hrcx]; exact hF (by decide)
      lanes := by rw [hr8]; exact hF (by decide)
      own := fun d q hq ↦ hρ.own d q (.inr ⟨cc, hlo, hhi, hq⟩)
      cells := fun k hk hr ↦ hρ.cells cc hlo hhi k hk hr
      pgt := fun d q hq ↦ hρ.reads d q ⟨(c.hp.ptr, 8 * c.n), by simp [Call.reads, workerReads], hq⟩
      stop := by rw [hr9]; exact fun d q hq ↦ (hF (by decide) d q hq).1
      shared := hρ.shared
      names := hfew
      gtab := hρ.gtab
      gblocks := by rw [x0_g, hgb _ _ _ _ fun p hp ↦ hmid.same_ro hhi (reads_safe he hp)]; exact hρ.gblocks
      consts := fun d q ⟨r, hr, h⟩ ↦ hρ.ro d q ⟨r, List.mem_append_left _ (List.mem_append_left _ hr), h⟩
      segConsts := fun d q ⟨r, hr, h⟩ ↦ hρ.ro d q ⟨r, List.mem_append_left _ (List.mem_append_right _ hr), h⟩
      jt := fun d q ⟨r, hr, h⟩ ↦ hρ.ro d q ⟨r, List.mem_append_right _ hr, h⟩
      prog := by rw [hrsi]; exact hρ.prog
      sites := fun prog hw ↦ (sites_in he hρ hhi hmid (hrsi ▸ hw)).1
      short := fun prog hw ↦ (sites_in he hρ hhi hmid (hrsi ▸ hw)).2
      frozen := by rw [x0_g, hgb _ _ _ _ fun p hp ↦ hmid.same_ro hhi (reads_safe he hp)]; exact hρ.frozen }

/-- **The model's start** at the walk's call for segment `cc`. -/
theorem walkModel_of {ρ : RunCfg} (hρ : On ρ c) (cc : Nat) : WalkModel c.plan (c.p.stop (c.kb cc)) (c.x0 cc) := by
  have hsz : (c.x0 cc).2.1.streams.size = min c.s.2.1.streams.size (min c.p.at2.cursors.length c.p.dcur.length) := by
    show (Array.zipWith _ c.s.2.1.streams (c.p.start (c.ka cc)).cursors.toArray).size = _
    rw [Array.size_zipWith, List.size_toArray]
    exact congrArg _ List.length_zipWith
  refine ⟨rfl, hsz ▸ hρ.fits.streams, fun p q n h ↦ ?_⟩
  obtain ⟨-, rfl, -⟩ := ProverAsm.Model.Segments.Stop.at.inj h
  exact hsz ▸ hρ.fits.stream

end

#guard_axioms walkIn_of
#guard_axioms walkModel_of

end ProverX64V3Clmul.Execute.SegRun.Worker
