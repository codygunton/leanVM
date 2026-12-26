module

public import ProverX64V3Clmul.Ntt.Transform.ValGaJob
public import ProverX64V3Clmul.Ntt.Transform.ValKitDrain

/-!
# `drain`'s contract at a gathered pass's site

`ga_drain`, from the pool's contract for race-free jobs (`DrainSpecRaceFree`) and `GatheredRunSpec`.
The pool's contract is only here, so that the definitions and the job's lemmas in `ValGaJob` do not depend on its form.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Model.Ntt LeanVM.Parameters
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.TransformJobs ProverAsm.Statement ProverX64V3Clmul.DispKit

@[expose] public section

section
variable [Host] {rt : Runtime} {S T : Nat} {tbs : Nat → BitVec 64} {off : Nat} {cell : BitVec 64}
  {gp : Gathered} {src : GSrc} {stream : Bool} {msg : Array K} {env pass win ntt basep w ev tb : BitVec 64}

/-- **`drain`'s contract at a gathered pass's site**, from the pool's for race-free jobs and `GatheredRunSpec`, the
output's bytes the window's words and worker `0`'s `SCRATCH` cell, for the job's regions but the window apart from
them, the window and the invariant's regions off the cell, and a `WORKER_ID` cell off the window. -/
theorem ga_drain {w0 : Nat} {σ : RtState} {lines : Nat → BitVec 64 × Nat}
    (hd : DrainSpecRaceFree rt S cell off) (hs : GatheredRunSpec rt S cell tbs off) (hok : gp.Ok)
    (hn0 : 0 < gp.numNtts) (hsg : src.staged → 8 ∣ gp.numNtts ∧ 3 ≤ gp.logStep)
    (hstep : gp.step * gp.numNtts < 2 ^ 64) (hal : stream = true → 64 ∣ w.toNat) (hN : gaN gp ≤ 2 ^ 64)
    (hdt : ScratchDtpoff off) (hcxa : CxaThreadAtexitLinked)
    (hgr : GRunOk gp src stream (winRegion w gp.numNtts gp.held) (gaInvR gp src env pass win ntt basep ev tb))
    (hap : ∀ p, InRegions (gaInvR gp src env pass win ntt basep ev tb) p → ¬ InRange w (gaN gp) p)
    (hwc : ∀ i < 8, ¬ InRange w (gaN gp) (cell + BitVec.ofNat 64 i))
    (hwcell : ∀ p, InRange w (gaN gp) p → ¬ ScratchCellByte (tbs 0) off p)
    (hicell : ∀ p, InRegions (gaInvR gp src env pass win ntt basep ev tb) p → ¬ ScratchCellByte (tbs 0) off p)
    (hcg : CellsGot T tbs off) :
    SpecOrStop (Kraken.label! drainLabel)
      (fun m ↦ DrainPre S T (gaJob gp src env) cell 0 w0 m ∧
        DrainIn rt S T tbs off (gaJob gp src env) (GaInv gp src stream msg env pass win ntt basep w ev tb)
          (fun p ↦ InRegions (gaJobRs gp src env pass win ntt basep w ev tb) p) (fun _ _ ↦ True) (fun _ ↦ [])
          (fun q ↦ InRange w (gaN gp) q ∨ ScratchCellByte (tbs 0) off q) σ lines m)
      (fun m m' ↦ DispPost (S + drainFrame) (InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8)
        (fun q ↦ InRange w (gaN gp) q ∨ ScratchCellByte (tbs 0) off q) rt σ T tbs off lines
        (JobVal T (gaJob gp src env).tasks (gaEff gp (src.model msg) (gaBatch src) w) (CellSame (tbs 0) off)
          (fun q ↦ InRange w (gaN gp) q ∨ ScratchCellByte (tbs 0) off q) (fun _ ↦ False) tbs off (fun _ ↦ [])
          (KeepsLiveJob rt S T tbs off (gaJob gp src env) cell (GaInv gp src stream msg env pass win ntt basep w ev tb)
            (fun p ↦ InRegions (gaJobRs gp src env pass win ntt basep w ev tb) p) (fun _ _ ↦ True)
            (gaEff gp (src.model msg) (gaBatch src) w) (CellSame (tbs 0) off) (fun _ ↦ [])))
        m m') := by
  have hkl := ga_keepsLive (T := T) (env := env) (pass := pass) (win := win) (ntt := ntt) (basep := basep) (ev := ev)
    (tb := tb) (msg := msg) hs hok hn0 hsg hstep hal hN hdt hcxa hgr
  obtain ⟨hcf, hrace, hcom⟩ := ga_race (src := src.model msg) (batch := gaBatch src) hok hN hwc
  exact kit_drain hd (ga_upTo hok hN hwcell)
    (fun hcg cl hcl σ lines m hm ↦ (hkl hcg cl hcl σ lines m hm).mono fun _ h ↦
      h.imp_left fun ⟨h1, h2, σ', l', h3, h4, h5, _⟩ ↦ ⟨h1, h2, σ', l', h3, h4, h5⟩)
    (fun _ ↦ rfl) (fun _ _ _ ↦ rfl) hcf (ga_invFrame hap) (fun _ _ _ _ _ _ ↦ trivial)
    (fun _ _ hsm hi ↦ hi.congr (fun p hp ↦ hsm p (hicell p hp)) fun i hi' hm ↦ by
      rw [hsm _ (hwcell _ (ProverAsm.Commit.X64.inRange_add _ hi'))]; exact hm)
    (fun _ _ _ _ _ ↦ trivial) (freeFrame_none _ _ _) hrace (fun _ h ↦ h.elim)
    (fun cl cl' hc d _ _ ↦ by rw [hcom cl cl' hc d])
    (fun q hq ↦ ⟨fun _ hw ↦ hq (.inl hw.1), id, fun _ h ↦ h, fun h ↦ hq (.inr h)⟩) hcg

end

end

end ProverX64V3Clmul.Ntt.Transform
