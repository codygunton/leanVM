module

public import ProverX64V3Clmul.Execute.SegWalk.HintCert
public import ProverX64V3Clmul.Execute.SegWalk.WitnessStack.Next

/-!
# `walk::<Segment>`'s witness hints (x86-64): from the pop's `chk` to the hint's end

`pop_run`: over a `PopCode` and its values' loop `L`, from `chk` with `PC` (the run `b + len`
within `MAX_CELLS`, the machine stepped from the entry to `s0`), `chk`'s walk's leaves: the
stream's bounds panic (excluded, its id is within the count), or the call of `Stream::pop`.
The model's pop succeeding: `pop_ok`, then `ok_next` to the next hint (250). Failing: `pop_fail`,
then `fail_err` to `errP` with the error stored. Each handler takes `errP` to its error exit.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.WitnessStack

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverAsm.Model.Execute (maxCells Run popStream)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open FrameAddress (Out NoH ult_ofNat)
open Witness (putRunSeg)

public section

variable [Host] {ρ : RunCfg} {k : Nat} {c : HCtx} {rd : BitVec 64 → Prop} {r : Run} {sp : BitVec 64}
  {es : Nat → BitVec 64 × Nat} {len b : Nat} {s0 : SegMem GPow}

/-- **`chk`'s bounds test**: the stream's id is past the count. -/
theorem bnd_eval (H : WitnessPre c rd r sp es) {g : Nat → BitVec 64} (hg : GhP c r sp b len g)
    {E : Env} (h41 : E.vars 41 = g 41) (h43 : E.vars 43 = g 43) :
    bndC.eval E = decide (r.streams.size ≤ c.sid) := by
  have hcnt : r.streams.size < 2 ^ 64 := by
    have := FrameAddress.wordAt_lt H.streams.count; simpa using this
  have hsid32 : c.sid < 2 ^ 32 := by
    rw [← H.sidR]; exact BitVec.isLt _
  show (CmpOp.apply .ult .W64 (E.vars 41) (E.vars 43) ||
    CmpOp.apply .eq .W64 (E.vars 41) (E.vars 43)) = _
  rw [h41, h43, hg.cnt, hg.sid, ult_ofNat hcnt (by omega), Arith.Put.eq64 hcnt (by omega), Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  omega

/-- **From a pop's `chk` to the hint's end**: the next hint (250) with `WitnessNext`; the pop
failing, at `errP` with the error of its fault stored (`PErr`); or a stop entry. -/
theorem pop_run (hp : WOn ρ k c rd sp) (hE : ExecErrorNewE ρ c.rt c.S) (hO : OverE ρ c.rt c.S)
    (hG : GrowOneE ρ ProverAsm.Statement.RawVec.eventGrowOneSym 32 8
      c.rt c.S) (hSp : SpreadE ρ c.rt c.S)
    (hpop : PopE ρ) (hps : Pop.popFrame + 8 ≤ c.S) (hfail : PopFailE ρ c.rt c.S)
    (H : WitnessPre c rd r sp es) (hsid : c.sid < r.streams.size) (Q : PopCode) (L : LoopCode) (hLi : L.i = Q.hd)
    (hsr : SegMem.SameRanges c.s s0) (hroom : Room ρ s0 1 1) (hl : len < 2 ^ 32) {F : BitVec 64 → Prop}
    (hF : ∀ p, fw c p → F p)
    (hD : ∀ g d p, c.sid < r.streams.size → GhR c sp g →
      InLim (Q.popRet.envAt k g d) Q.popRet.dirty p →
      InRange (frameReg c.R).1 (frameReg c.R).2 p → F p)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH Q.chk (PC c r sp b len s0) g st) :
    Eventually ρ.tr (fun st' ↦ (st'.pc = Host.addrOf (k + 250) ∧
      b + len ≤ maxCells ∧ ∃ vs st0, popStream r.streams c.sid len = .ok (vs, st0) ∧
        WitnessNext c F kept (putRunSeg s0 b vs) sp st0 es st'.data) ∨
      (c.sid < r.streams.size ∧ b + len ≤ maxCells ∧ ∃ f, popStream r.streams c.sid len = .error f ∧
        ∃ g', At2 k c.m0 8 (Out c) NoH Q.errP (PErr c s0 (faultTag f) (GhP c r sp b len)) g' st') ∨
      ρ.Stp st') st := by
  have ho := hsr.1
  obtain ⟨hg, -⟩ := hA.p
  obtain ⟨cs, lv, hw, hlv⟩ := Q.chkW
  refine hp.walk hA (hp.cut3 hg.toGhR rfl rfl _) hw (allOf_of_forall fun lf hlf ↦ ?_)
    (allOf_of_forall fun lf hlf st2 ⟨hm2, hcd, hpc2⟩ ↦ ?_)
  · rcases hlv lf hlf with ⟨hs, -⟩ | ⟨hs, -⟩ <;> rw [hs] <;> trivial
  rcases hlv lf hlf with ⟨-, hc⟩ | ⟨hs, -, hL⟩
  · -- the stream's bounds panic: not so
    have h0 := PutKit.allOf_mem (P := fun p : SBool × Bool ↦ p.1.eval (Q.chk.envAt k g st.data) = p.2) hcd hc
    rw [bnd_eval H hg rfl rfl, decide_eq_true_eq] at h0
    exact absurd hsid (Nat.not_lt.2 h0)
  -- `Stream::pop`
  rw [hs] at hpc2
  obtain ⟨res, hmod⟩ : ∃ res, popStream r.streams c.sid len = res := ⟨_, rfl⟩
  cases res with
  | ok p =>
    obtain ⟨vs, st0⟩ := p
    exact (pop_ok hp hpop hps H Q ho hl hA hmod hm2 hL hpc2).bindR fun st3 h3 ↦ h3.elim
      (fun hA3 ↦ (ok_next hp hO hG hSp H Q L hLi hsr hroom hl hF (fun g d p hg ↦ hD g d p hsid hg)
        hA3).monoR fun _ h ↦ h.elim .inl fun h ↦ .inr (.inr h))
      fun h ↦ .done _ (.inr (.inr h))
  | error f =>
    exact (pop_fail hp hfail H Q hl hA hsid hmod hm2 hL hpc2 ho).bindR fun st3 h3 ↦ h3.elim
      (fun hA3 ↦ (fail_err hp hE H Q ho hsid hA3).monoR fun _ h ↦
        h.elim (fun ⟨hrun, f, hmod, hA4⟩ ↦ .inr (.inl ⟨hsid, hrun, f, hmod, _, hA4⟩))
          fun h ↦ .inr (.inr h))
      fun h ↦ .done _ (.inr (.inr h))

end

end ProverX64V3Clmul.Execute.SegWalk.WitnessStack
