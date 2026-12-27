module

public import ProverX64V3Clmul.Ntt.GatheredRun.Seg1
import ProverAsm.Heavy

/-!
# `GatheredPass::run`'s job as a `LocalJob`, from its later segments

A claim runs in 5 segments. `seg0` and `seg1` are proved; `Later` states what the other three, and the return, have to
give. `localJob_of` puts them together: the footprint, the facts on the claims' bytes, the start and the first two
segments are proved here, for claims that use their workers' scratches (`U := True`).
-/

namespace ProverX64V3Clmul.Ntt.GatheredRun

open NativeRustcX64 ProverAsm.Runtime
open ProverX64V3Clmul.Runtime.SegQuiet

set_option Elab.async false

@[expose] public section

/-- **The later segments**, from boundary `2` on, with the boundaries `3` to `5` at `Rest`: a proof obligation of the
closure's code after the borrow. The fields are `LocalJob`'s. -/
structure Later [Host] (k : Nat) (D : Disp) (y : GJob)
    (Rest : Claim → MachineData → Nat → List (BitVec 64 × Nat) → MachineState → Prop) : Prop where
  stable : ∀ c m0 i tk st M, ClaimOf D.T D.job.tasks c → Rest c m0 i tk st → (∀ b ∈ tk, Mapped M b.1 b.2) →
    KeptOff (RtMem D.σ D.T D.lines D.mem) D.mem M →
    (∀ q, D.Local q ∨ y.R q ∨ y.W c q ∨ Scr D.tbs D.off c.worker tk q → M.get? q = st.data.dmem.get? q) →
    Rest c m0 i tk ⟨{ st.data with dmem := M }, st.pc⟩
  walk : ∀ c m0 i γ st, ClaimOf D.T D.job.tasks c → i < 3 → Bd k D y Rest c m0 (i + 2) (γ.tok c.worker) st →
    GhostOk D.rt D.T γ st.data.dmem → Solid D γ st.data.dmem →
    (∀ q, InWords (γ.tok c.worker) q → RtMem D.σ D.T D.lines D.mem q) →
    (∀ b ∈ γ.rt.live, b ∉ D.σ.live → ∀ q, InRange b.1 b.2 q → RtMem D.σ D.T D.lines D.mem q) →
    SameThreads D.σ γ.rt →
    let Rd := jRd D True (fun _ => y.R) y.W c m0 γ
    let Wr := jWr D True y.W c m0 γ
    let Post := SegPost D True False y.W (y.Q D.m.dmem) (fun _ => 5) (Bd k D y Rest) c m0 (i + 2) γ st
    Eventually (RunStepIn Host.exe D.rt Rd Wr) (fun st₁ => D.stop st₁ ∨ Post (fun _ => False) st₁ ∨
      FreeIn (D.rt.at γ.rt) Rd Wr st₁ Post ∨ ReallocIn (D.rt.at γ.rt) Rd Wr st₁ Post ∨
      RtCallIn (D.rt.at γ.rt) (D.tbs c.worker) Rd Wr st₁ (Post fun _ => False)) st
  done : ∀ c m0 tk st, ClaimOf D.T D.job.tasks c → Rest c m0 2 tk st →
    st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
      (∀ g, calleeSaved g = true → st.data.regs.get64 g = m0.regs.get64 g) ∧ st.data.df = false ∧
      ∃ line, ScratchAt st.data.dmem (scratchCell (D.tbs c.worker) D.off) line ∧ tk = lineTok line

end

public section

variable [Host] {k kr : Nat} {D : Disp} {y : GJob}
  {Rest : Claim → MachineData → Nat → List (BitVec 64 × Nat) → MachineState → Prop}

/-- **The gathered pass's job is a `LocalJob`**, given its later segments. -/
theorem localJob_of (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k)
    (hkr : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.Register.code kr) (h : Site D y) (hL : Later k D y Rest) :
    LocalJob D True False (fun _ => y.R) y.W (y.Q D.m.dmem) (fun _ => 5) (Bd k D y Rest) where
  pos _ := Nat.succ_pos 4
  apart _ _ _ _ hap _ hq := GJob.claim_apart h.winNw (fun q hq => (h.winOff q hq).1) hap hq
  bytes _ _ _ hq := h.use hq
  fixed _ q _ hq := (h.winOff q hq.win).2
  frame _ _ _ _ _ hQ hag := hQ.frame fun q hq => hag q (.inr (.inl hq))
  start _ _ _ _ hp hstk _ hm _ hl := Bd.start hp hstk hm hl
  stable _ _ _ _ _ _ hco hb hm hk' hag := Bd.stable h hL.stable hco hb hm hk' hag
  walk c m0 i γ st hco hi hb hg hstk hpl htok hnew hth _ := by
    match i, hi, hb with
    | 0, _, hb =>
      exact (seg0 hk h id (show 1 ≠ 5 by decide) hco hb hg hpl).monoR fun _ h' => .inr (.inr (.inr (.inr h')))
    | 1, _, hb =>
      exact (seg1 hk hkr h id (show 2 ≠ 5 by decide) hco hb hg hpl).monoR fun _ h' =>
        .inr (h'.imp_right fun h' => .inr (.inr h'))
    | i + 2, hi, hb =>
      have hi : i + 2 < 5 := hi
      exact hL.walk c m0 i γ st hco (by omega) hb hg hpl htok hnew hth
  done c m0 tk st hco hb := hL.done c m0 tk st hco hb

end

#guard_axioms localJob_of

end ProverX64V3Clmul.Ntt.GatheredRun
