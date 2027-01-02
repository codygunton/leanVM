module

public import ProverX64V3Clmul.Execute.SegRun.Top.LaunchFence
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred.NoneDrops
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.StepsGrow
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.WalksD
import all ProverX64V3Clmul.Execute.SegRun.Top.Serial.WalksD

/-!
# `segments::run`'s serial part (x86-64): a test of the two starts that fails

The tests between iteration 2's cursors (549) and `predict`'s loop (704) fail when the model's `predict` gives `None` (`Tw.quits`). From each, the blocks
of the pass given back and the loop's head: `Bas.quit` from 1021 (no steps' `Vec`), `Sta.quit626` from 626 (a cursor went down in the loop), `Sta.quit1015`
from 1015 (the steps whole).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region VecHdr)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (execDriver prep)
open ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred (ToHead FlagG hdA hdC hdD none_1021 none_1015 block_one)

@[expose] public section

/-- **The tests end the pass at iteration 2**: `continue 'loops`, and the loop's head next. -/
abbrev Quit [Host] (c : Ctx) (p : Ps) (st : MachineState) : Prop :=
  Pred.Quit c p.y p.u (it2Es c p.s p.y p.t p.mark p.es') p.bl p.tb st

end

public section

/-- The steps' `Vec`'s `free` (626 to 1021). -/
theorem dx_free : stFree none dx.S = true ∧ wSx.S1.reg .rsp = some (.ptr 0 0) ∧ wSx.S1.reg .rdi = some (.var 139) ∧
    callOk2 [] [] [] (dx.withRet 1021) pn3 13 wSx.S1 Pred.limA [] [] = true ∧
    ((dx.withRet 1021).dirty ++ Pred.limA).all (covered [] [] (dx.withRet 1021) pn3) = true := by
  decide +kernel

variable [Host] {c : Ctx} {p : Ps} {σ : RtState} {g : Nat → BitVec 64} {st : MachineState} {j : Nat} {cp pp : BitVec 64}

omit [Host] in
/-- `frame1`'s block by its flag. -/
theorem F1Own.flagG [Host] {c : Ctx} {g : Nat → BitVec 64} {y t : WalkState GPow} {fb : List Region} {d : DataMem} (h : F1Own c y t g fb d) : FlagG fb g :=
  h.flag.symm.imp (fun h ↦ ⟨h.2.1, _, h.2.2, rfl⟩) fun h ↦ h.2

/-- The blocks of the pass in the drops' order. -/
theorem Mid.ownPerm {d : DataMem} (h : Mid c p g d) :
    ((hdC g).block 8 ++ ((hdA g).block 8 ++ p.fb)).Perm (ownR p.N g p.fb) := by
  obtain ⟨h1, h2⟩ := h.blk
  rw [show (hdC g).block 8 = _ from h1, show (hdA g).block 8 = _ from h2]
  exact (List.perm_append_comm (l₁ := [(g 65, 8 * p.N)]) (l₂ := p.fb)).append_left _

section
variable (G : Lib c) (hq : prep (execDriver (T := GPow) c.plan) c.threads p.y (.exit (.cont p.u)))
include G hq

/-- **No steps' `Vec`** (1021). -/
theorem Bas.quit (h : Bas c p [] pn3 σ g st) :
    Eventually (step1 Host.exe) (Quit c p) st := by
  obtain ⟨hc, hE⟩ := h.mid.tw.back hq
  exact (none_1021 G.placed G.pre G.layout G.free h.mid.f1.flagG hc hE (h.held.perm h.mid.ownPerm)).mono fun _ h ↦ ⟨hq, h⟩

/-- **A cursor went down in the steps' loop** (626). -/
theorem Sta.quit626 (h : Sta c p dx j cp pp σ g st) (h138 : g 138 = cp) (h139 : g 139 = pp) :
    Eventually (step1 Host.exe) (Quit c p) st := by
  obtain ⟨hS, hrsp, hrdi, hok, hcv⟩ := dx_free
  refine At2.walkRetB G.placed h.bas.held.at2 hS wSx 1021 ⟨fun _ ↦ trivial, fun _ ↦ rfl, trivial⟩
    ⟨fun st1 ⟨_, hc, _⟩ ↦ ?_, fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  · have h1 : CmpOp.apply .eq .W64 (g 138) (BitVec.ofNat 64 0) = true := hc.1
    have h2 : g 138 = 0#64 := by simpa only [CmpOp.apply, low_W64, beq_iff_eq] using h1
    have h4 := h.cap4
    rw [← h138, h2] at h4
    exact absurd h4 (by decide)
  · obtain ⟨hc, hE⟩ := h.bas.mid.tw.back hq
    exact ((Pred.PHeld.free (L1 := []) (B := pn3) G.pre G.layout G.free (h.bas.held.ret 1021 hS) rfl hm hrsp Pred.limA_fr Pred.limA_64 hpc
      ((hm.regs .rdi _ hrdi).trans h139) rfl rfl rfl rfl rfl hok hcv).bindR fun _ ⟨_, h2, _⟩ ↦
        none_1021 G.placed G.pre G.layout G.free h.bas.mid.f1.flagG hc hE (h2.perm h.bas.mid.ownPerm)).mono fun _ h ↦ ⟨hq, h⟩

/-- **A test after the steps** (1015). -/
theorem Sta.quit1015 (h : Sta c p pn2 j cp pp σ g st) (h141 : g 141 = cp) (h140 : g 140 = pp) :
    Eventually (step1 Host.exe) (Quit c p) st := by
  obtain ⟨hc, hE⟩ := h.bas.mid.tw.back hq
  refine (none_1015 G.placed G.pre G.layout G.free h.bas.mid.f1.flagG hc hE (h.bas.held.perm ?_)).mono fun _ h ↦ ⟨hq, h⟩
  have e : (hdD g).block 8 = [(pp, 8 * cp.toNat)] := by
    refine (block_one (h := hdD g) (fun h0 ↦ ?_) 8).trans ?_
    · have h0 : g 141 = 0#64 := h0
      have h4 := h.cap4
      rw [← h141, h0] at h4
      exact absurd h4 (by decide)
    · show [(g 140, 8 * (g 141).toNat)] = _
      rw [h140, h141]
  rw [e]
  exact h.bas.mid.ownPerm.append_left _

end

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial
