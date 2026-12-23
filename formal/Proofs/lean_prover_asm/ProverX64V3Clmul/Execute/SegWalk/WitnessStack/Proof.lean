module

public import ProverX64V3Clmul.Execute.SegWalk.WitnessStack.Next
import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `WitnessStack` handler (x86-64): the contract proved

`spec`: from the entry (`entry_at`), the entry walk's two leaves: `b + len > MAX_CELLS`
(`run_err`), else `chk` (`chk_at`), whose walk's leaves are the stream's bounds panic (`stop1701`)
and the call of `Stream::pop`: the model's pop succeeding (`pop_ok`, then `ok_next`) or failing
(`pop_fail`, then `fail_exit`). The callees' contracts are hypotheses: `ExecError::new`, the
values' `put`'s (`over`, `grow_one<Event>`, `spread`), `Stream::pop`'s success (`Pop.pop_spec`'s
contract, `Stream::pop`'s frame within the callees' stack) and its failure (`PopFailOk`, an open
step).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.WitnessStack

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverAsm.Model.Execute (maxCells Run popStream)
open FrameAddress (ult_ofNat)

public section

variable [Host] {k : Nat} {c : HCtx} {rd : BitVec 64 → Prop} {r : Run} {sp : BitVec 64}
  {es : Nat → BitVec 64 × Nat} {base len : Nat}

/-- **`WitnessStack`'s contract** (`Spec`), its code placed at `k`. -/
theorem spec (hp : Placed code k) (hE : ExecErrorNewSpec c.rt c.S) (hO : OverSpec c.rt c.S)
    (hG : ProverAsm.Statement.RawVec.GrowOneSpecFor ProverAsm.Statement.RawVec.eventGrowOneSym 32 8
      c.rt c.S) (hSp : SpreadSpec c.rt c.S)
    (hpop : NativeRustcX64.Spec (Kraken.label! ProverX64V3Clmul.Execute.StreamPop.entryLabel)
      Pop.PopPre Pop.PopPost) (hps : Pop.popFrame + 8 ≤ c.S) (hfail : PopFailOk c.rt c.S)
    (H : WitnessPre c rd r sp es) (hh : HintAt c.m0.dmem c.q base len) :
    Spec k c r sp es base len := by
  have hA := entry_at (k := k) H hh
  have hg := gE_gh (r := r) (sp := sp) (base := base) (len := len) H.toHandlerPre
  obtain ⟨hfp, hb, hl⟩ := nums H hh
  refine hA.walk hp wEntry ⟨trivial, rfl, trivial⟩ ⟨fun st1 hl1 ↦ ?_, fun st1 hl1 ↦ ?_, trivial⟩
  · -- `b + len ≤ MAX_CELLS`: `chk`
    obtain ⟨hm, hc, hpc⟩ := hl1
    have hA2 := chk_at H hh hm hpc hc.1
    obtain ⟨⟨hg2, -, -⟩, -⟩ := hA2.p
    refine hA2.walk hp wChk ⟨trivial, rfl, trivial⟩
      ⟨fun st2 hl2 ↦ ?_, fun st2 hl2 ↦ ?_, trivial⟩
    · -- the stream's bounds panic
      obtain ⟨hm2, -, hpc2⟩ := hl2
      have hr : rspOf st2.data = c.R := by
        show st2.data.regs.get64 .rsp = _
        rw [hm2.regs .rsp _ ok_chkPanic]
        show (chk.envAt k _ st1.data).base 0 + BitVec.ofInt 64 8 = c.R
        rw [(base_gh (k := k) (B := chk) rfl hg2).1]
        exact BitVec.sub_add_cancel _ _
      have hst : st2 = ⟨st2.data, Host.addrOf (k + 10663)⟩ := by rw [← hpc2]
      rw [hst]
      have hmF : Mapped c.m0.dmem (c.R - 8#64) 2808 := H.frame.mapped
      have hnF : NoWrap (c.R - 8#64) 2808 := H.frame.noWrap
      have hk2 : Kept c.m0.dmem st2.data.dmem := hA2.kept.trans (hm2.kept_ro hA2.wf)
      refine (stop1701 hp (by rw [hr]; exact fun i hi ↦ hk2 _ (hmF i hi))
        (by rw [hr]; exact hnF)).mono fun _ h ↦ .inr (.inr (.inr h))
    · -- `Stream::pop`
      obtain ⟨hm2, hc2, hpc2⟩ := hl2
      have hcnt : r.streams.size < 2 ^ 64 := by
        have := FrameAddress.wordAt_lt H.streams.count; simpa using this
      have hsid32 : c.sid < 2 ^ 32 := by
        rw [← H.sidR]; exact BitVec.isLt _
      have h0 : ((SBool.cmp .ult .W64 (.var 41) (.var 43)).or
          (SBool.cmp .eq .W64 (.var 41) (.var 43))).eval (chk.envAt k _ st1.data) = false := hc2.1
      have hsid : c.sid < r.streams.size := by
        change (CmpOp.apply .ult .W64 _ _ || CmpOp.apply .eq .W64 _ _) = false at h0
        have e41 : Sym.eval (chk.envAt k (gOf [] (entry.envAt k (gE c r sp base len) c.m0))
            st1.data) (.var 41) = BitVec.ofNat 64 r.streams.size := hg2.cnt
        have e43 : Sym.eval (chk.envAt k (gOf [] (entry.envAt k (gE c r sp base len) c.m0))
            st1.data) (.var 43) = BitVec.ofNat 64 c.sid := hg2.sid
        rw [e41, e43, ult_ofNat hcnt (by omega),
          Arith.Put.eq64 hcnt (by omega)] at h0
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at h0
        omega
      obtain ⟨res, hmod⟩ : ∃ res, popStream r.streams c.sid len = res := ⟨_, rfl⟩
      cases res with
      | ok p =>
        obtain ⟨vs, st0⟩ := p
        exact (pop_ok hpop hps H hh hA2 hmod hm2 hpc2).bind fun st3 h3 ↦ h3.elim
          (fun hA3 ↦ (ok_next hp hO hG hSp H hh hA3).mono fun _ h ↦
            h.elim .inl fun h ↦ .inr (.inr (.inr h)))
          fun h ↦ .done _ (.inr (.inr (.inr h)))
      | error f =>
        exact (pop_fail hfail H hh hA2 hsid hmod hm2 hpc2).bind fun st3 h3 ↦ h3.elim
          (fun hA3 ↦ (fail_exit hp hE H hA3).mono fun _ h ↦
            h.elim (fun h ↦ .inr (.inl h)) fun h ↦ .inr (.inr (.inr h)))
          fun h ↦ .done _ (.inr (.inr (.inr h)))
  · -- `b + len > MAX_CELLS`
    obtain ⟨hm, hc, hpc⟩ := hl1
    have h0 : (SBool.cmp .ult .W64 runSym (.lit 268435457)).eval
        (entry.envAt k (gE c r sp base len) c.m0) = false := hc.1
    rw [runLt_eval hg.fp hg.bs hg.len hfp hb hl] at h0
    have hgt : maxCells < c.fp + base + len := by
      have := of_decide_eq_false h0
      omega
    exact (run_err hp hE H hh hm hpc).mono fun _ h ↦
      h.elim (fun h ↦ .inr (.inr (.inl ⟨h.1, hgt, h.2⟩))) fun h ↦ .inr (.inr (.inr h))

end

#guard_axioms spec

end ProverX64V3Clmul.Execute.SegWalk.WitnessStack
