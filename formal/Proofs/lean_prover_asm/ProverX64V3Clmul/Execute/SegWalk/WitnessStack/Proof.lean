module

public import ProverX64V3Clmul.Execute.SegWalk.HintCert
public import ProverX64V3Clmul.Execute.SegWalk.WitnessStack.PopCuts
import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `WitnessStack` handler (x86-64): the contract proved

`to_chk`: from the entry (`entry_at`), the entry walk's two leaves: `b + len > MAX_CELLS`
(`run_err`), else `chk` (`chk_at`). `spec`: then the pop (`pop_run`: the stream's bounds panic, the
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
open FrameAddress (Out NoH)

public section

variable [Host] {ρ : RunCfg} {k : Nat} {c : HCtx} {rd : BitVec 64 → Prop} {r : Run} {sp : BitVec 64}
  {es : Nat → BitVec 64 × Nat} {base len : Nat}

/-- **To the pop**: from the entry, `b + len ≤ MAX_CELLS`, the pop's `chk`; else the error exit 9593. Any `R` that both give. -/
theorem to_chk (hp : WOn ρ k c rd sp) (hE : ExecErrorNewE ρ c.rt c.S) (H : WitnessPre c rd r sp es) (hh : HintAt c.m0.dmem c.q base len)
    {R : MachineState → Prop} (hOut : maxCells < c.fp + base + len → ∀ st, SpecPost ρ k c r sp es base len st → R st) (hStop : ∀ st, ρ.Stp st → R st)
    (hPop : ∀ g st, len < 2 ^ 32 → At2 k c.m0 8 (Out c) NoH popCode.chk (PC c r sp (c.fp + base) len c.s) g st → Eventually ρ.tr R st) :
    Eventually ρ.tr R ⟨c.m0, Host.addrOf (k + 886)⟩ := by
  have hA := entry_at (k := k) H hh
  have hg := gE_gh (r := r) (sp := sp) (base := base) (len := len) H.toHandlerPre
  obtain ⟨hfp, hb, hl⟩ := nums H hh
  refine hp.walk hA (hp.cut3 hg.toGhR rfl rfl _) wEntry ⟨trivial, rfl, trivial⟩ ⟨fun st1 hl1 ↦ ?_, fun st1 hl1 ↦ ?_, trivial⟩
  · obtain ⟨hm, hc, hpc⟩ := hl1
    exact hPop _ _ hl (chk_at H hh hm hpc hc.1)
  · obtain ⟨hm, hc, hpc⟩ := hl1
    have h0 : (SBool.cmp .ult .W64 runSym (.lit 268435457)).eval
        (entry.envAt k (gE c r sp base len) c.m0) = false := hc.1
    rw [runLt_eval hg.fp hg.bs hg.len hfp hb hl] at h0
    have hgt : maxCells < c.fp + base + len := by
      have := of_decide_eq_false h0
      omega
    exact (run_err hp hE H hh hm hpc).monoR fun _ h ↦ h.elim (fun h ↦ hOut hgt _ (.inr (.inr (.inl ⟨h.1, hgt, h.2⟩)))) (hStop _)

/-- **From the pop's end to the contract's ends**: a failed pop goes on to the error exit 9849. -/
theorem end_of_pop (hp : WOn ρ k c rd sp) (H : WitnessPre c rd r sp es) {st : MachineState}
    (h : PopEnd ρ k c r sp es (c.fp + base) len c.s popCode (fw c) st) : Eventually ρ.tr (SpecPost ρ k c r sp es base len) st := by
  rcases h with h | ⟨hsid, hrun, f, hmod, _, hA4⟩ | h
  · exact .done _ (.inl h)
  · exact (pop_exit hp H hsid hA4).monoR fun _ h ↦ .inr (.inl ⟨h.1, hrun, f, hmod, h.2⟩)
  · exact .done _ (.inr (.inr (.inr h)))

/-- **`WitnessStack`'s contract** (`Spec`), its code placed at `k`. -/
theorem spec (hp : WOn ρ k c rd sp) (hE : ExecErrorNewE ρ c.rt c.S) (hO : OverE ρ c.rt c.S)
    (hG : GrowOneE ρ ProverAsm.Statement.RawVec.eventGrowOneSym 32 8
      c.rt c.S) (hSp : SpreadE ρ c.rt c.S)
    (hpop : PopE ρ) (hps : Pop.popFrame + 8 ≤ c.S) (hfail : PopFailE ρ c.rt c.S)
    (H : WitnessPre c rd r sp es) (hsid : c.sid < r.streams.size) (hh : HintAt c.m0.dmem c.q base len) :
    Spec ρ k c r sp es base len :=
  to_chk hp hE H hh (fun _ _ h ↦ h) (fun _ h ↦ .inr (.inr (.inr h))) fun _ _ hl hA ↦
    (pop_run hp hE hO hG hSp hpop hps hfail H hsid popCode loopCode rfl (.refl _) hp.hin.room hl
      (F := fw c) (fun _ h ↦ h) (fun _ _ _ hsid hg h hp ↦ dirty_fw H rfl (Or.inr ⟨rfl, hsid⟩) rfl hg h hp) hA).bindR fun _ h2 ↦ end_of_pop hp H h2

end

#guard_axioms spec

end ProverX64V3Clmul.Execute.SegWalk.WitnessStack
