module

public import ProverX64V3Clmul.Execute.SegWalk.HintCert
public import ProverX64V3Clmul.Execute.SegWalk.WitnessStack.Run
import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `WitnessStack` handler (x86-64): the contract proved

`spec`: from the entry (`entry_at`), the entry walk's two leaves: `b + len > MAX_CELLS`
(`run_err`), else `chk` (`chk_at`), then the pop (`pop_run`: the stream's bounds panic, the
model's pop succeeding to the next hint, or failing to `afterErrP`, then `pop_exit`). The
callees' contracts are hypotheses: `ExecError::new`, the
values' `put`'s (`over`, `grow_one<Event>`, `spread`), `Stream::pop`'s success (`Pop.pop_spec`'s
contract, `Stream::pop`'s frame within the callees' stack) and its failure (`PopFailE`, an open
step).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.WitnessStack

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverAsm.Model.Execute (maxCells Run popStream)

public section

variable [Host] {ρ : RunCfg} {k : Nat} {c : HCtx} {rd : BitVec 64 → Prop} {r : Run} {sp : BitVec 64}
  {es : Nat → BitVec 64 × Nat} {base len : Nat}

/-- **`WitnessStack`'s contract** (`Spec`), its code placed at `k`. -/
theorem spec (hp : WOn ρ k c rd sp) (hE : ExecErrorNewE ρ c.rt c.S) (hO : OverE ρ c.rt c.S)
    (hG : GrowOneE ρ ProverAsm.Statement.RawVec.eventGrowOneSym 32 8
      c.rt c.S) (hSp : SpreadE ρ c.rt c.S)
    (hpop : PopE ρ) (hps : Pop.popFrame + 8 ≤ c.S) (hfail : PopFailE ρ c.rt c.S)
    (H : WitnessPre c rd r sp es) (hsid : c.sid < r.streams.size) (hh : HintAt c.m0.dmem c.q base len) :
    Spec ρ k c r sp es base len := by
  have hA := entry_at (k := k) H hh
  have hg := gE_gh (r := r) (sp := sp) (base := base) (len := len) H.toHandlerPre
  obtain ⟨hfp, hb, hl⟩ := nums H hh
  refine hp.walk hA (hp.cut3 hg.toGhR rfl rfl _) wEntry ⟨trivial, rfl, trivial⟩ ⟨fun st1 hl1 ↦ ?_, fun st1 hl1 ↦ ?_, trivial⟩
  · -- `b + len ≤ MAX_CELLS`: `chk`, then the pop
    obtain ⟨hm, hc, hpc⟩ := hl1
    refine (pop_run hp hE hO hG hSp hpop hps hfail H hsid popCode loopCode rfl (.refl _) hp.hin.room hl
      (F := fw c) (fun _ h ↦ h)
      (fun _ _ _ hsid hg h hp ↦ dirty_fw H rfl (Or.inr ⟨rfl, hsid⟩) rfl hg h hp)
      (chk_at H hh hm hpc hc.1)).bindR fun st2 h2 ↦ ?_
    rcases h2 with h2 | ⟨hsid, hrun, f, hmod, _, hA4⟩ | h2
    · exact .done _ (.inl h2)
    · exact (pop_exit hp H hsid hA4).monoR fun _ h ↦ .inr (.inl ⟨h.1, hrun, f, hmod, h.2⟩)
    · exact .done _ (.inr (.inr (.inr h2)))
  · -- `b + len > MAX_CELLS`
    obtain ⟨hm, hc, hpc⟩ := hl1
    have h0 : (SBool.cmp .ult .W64 runSym (.lit 268435457)).eval
        (entry.envAt k (gE c r sp base len) c.m0) = false := hc.1
    rw [runLt_eval hg.fp hg.bs hg.len hfp hb hl] at h0
    have hgt : maxCells < c.fp + base + len := by
      have := of_decide_eq_false h0
      omega
    exact (run_err hp hE H hh hm hpc).monoR fun _ h ↦
      h.elim (fun h ↦ .inr (.inr (.inl ⟨h.1, hgt, h.2⟩))) fun h ↦ .inr (.inr (.inr h))

end

#guard_axioms spec

end ProverX64V3Clmul.Execute.SegWalk.WitnessStack
