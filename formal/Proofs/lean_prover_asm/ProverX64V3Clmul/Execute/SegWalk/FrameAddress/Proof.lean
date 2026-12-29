module

public import ProverX64V3Clmul.Execute.SegWalk.FrameAddress.Ins
public import ProverX64V3Clmul.Execute.SegWalk.FrameAddress.Err
import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `FrameAddress` handler (x86-64): the contract proved

`spec`: from the entry (`entry_at`), the entry walk's three leaves: the table not covering `k`
(`abandon_next`), the product (`cov_at`, then the cache insert `ins_at`), `k ≥ MAX_CELLS`
(`err_at`). The callees' contracts are hypotheses: the cache's `insert` (`CacheInsertE`) and
`ExecError::new` (`ExecErrorNewE`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.FrameAddress

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverAsm.Model.Execute (maxCells)

public section

/-- **`FrameAddress`'s contract** (`Spec`), its code placed at `k`, under the run `E`. -/
theorem spec [Host] {E : RunCfg} {k : Nat} {c : HCtx} {o : Nat} (hp : Placed code k) (hR : E.Ok) (hF : E.Full)
    (hI : HIn E c) (hq : Reads E (InRange c.q hintBytes)) (hC : CacheInsertE E c.rt c.S) (hcs : CacheSound c.s) (hE : ExecErrorNewE E c.rt c.S) (H : HandlerPre c)
    (hh : HintAt c.m0.dmem c.q o) : Spec E k c o := by
  have hA := entry_at (k := k) H hh
  obtain ⟨h30, h33, -⟩ := E0_vars (k := k) (o := o) H
  obtain ⟨hfp, ho, -⟩ := nums H hh
  refine At2.walkE hR hp hA (cut_rs (B := entry) hR hI hq rfl rfl hA.p.1 _) wEntry ⟨trivial, trivial, rfl, trivial⟩
    ⟨fun st' hl ↦ ?_, fun st' hl ↦ ?_, fun st' hl ↦ ?_, trivial⟩
  · -- the table does not cover `k`: the segment gives up
    obtain ⟨hm, hc, hpc⟩ := hl
    have h0 : (!(SBool.cmp .ult .W64 kHi (.var 34)).eval (E0 k c o)) = true := hc.1
    have hc1 : (SBool.cmp .ult .W64 kHi (.var 34)).eval (E0 k c o) = false := by simpa using h0
    obtain ⟨hlt, hN⟩ := abandon_next H hh hm hc1 hc.2.1
    exact .done _ (.inl ⟨hpc, hlt, hN⟩)
  · -- the product, the cache insert
    obtain ⟨hm, hc, hpc⟩ := hl
    have h0 : (!(SBool.cmp .ult .W64 kHi (.var 34)).eval (E0 k c o)) = false := hc.1
    have hc1 : (SBool.cmp .ult .W64 kHi (.var 34)).eval (E0 k c o) = true := by simpa using h0
    obtain ⟨hj, hk, hA1⟩ := cov_at H hh hm hpc hc1 hc.2.1
    exact (ins_at hp hR hF hI hq hC hcs H hh hk hj hA1).monoR fun _ h ↦ h.elim
      (fun h ↦ .inl ⟨h.1, by unfold maxCells; omega, h.2⟩) (fun h ↦ .inr (.inr h))
  · -- `k ≥ MAX_CELLS`: `ExecError::new`
    obtain ⟨hm, hc, hpc⟩ := hl
    have h0 : (SBool.cmp .ult .W64 kSum (.lit 268435456)).eval (E0 k c o) = false := hc.1
    rw [kLt_eval h30 h33 hfp ho] at h0
    have hge : maxCells ≤ c.fp + o := by
      have := of_decide_eq_false h0
      unfold maxCells
      omega
    exact (err_at hp hR hF hI hq hE H hh hm hpc).monoR fun _ h ↦ h.elim
      (fun h ↦ .inr (.inl ⟨h.1, hge, h.2⟩)) (fun h ↦ .inr (.inr h))

end

#guard_axioms spec

end ProverX64V3Clmul.Execute.SegWalk.FrameAddress
