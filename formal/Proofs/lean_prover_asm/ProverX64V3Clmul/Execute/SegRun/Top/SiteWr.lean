module

public import ProverX64V3Clmul.Execute.SegRun.Top.SiteAfter
public import ProverX64V3Clmul.Execute.SegRun.Top.Rebase
import ProverAsm.Contract.Prove.ReadyState

/-!
# What a dispatch may change stays what the call may write (x86-64)

`siteW_move`, `PoolHeld.step`, `PoolHeld.reach`: `PoolHeld` at a later point of the call. The pool's places are the same; a thread that started since has its record where the runtime's
state names it, and a scratch's new line is memory that came from the runtime (`rtMem_env`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.Runtime
open ProverAsm.Contract.Prove.EntryImage
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.Pool.FinishCall (RtReach SiteG)

public section

variable [Host] {c : Ctx} {P : PoolPlace} {σ σ' : RtState} {l l' : Nat → BitVec 64 × Nat} {lv : List Region} {tb : Option GPowHdr} {d d' : DataMem}

omit [Host] in
/-- A quiet byte is none of what a dispatch may change. -/
theorem quiet_siteW [Kraken.Labels] {F : SiteG} {q : BitVec 64} (h : F.Still q) : ¬ SiteW F q := by
  rintro (hq | ⟨hT, hq | hq⟩ | ⟨i, hi, hq⟩)
  · exact h.it hq
  · exact (h.pool hT).1 hq
  · exact (h.pool hT).2 hq
  · exact h.off.2.2 i hi hq

/-- **Memory of the runtime, or a scratch's line**, is what the call may write. -/
theorem rtMem_env (so : Sofar c σ lv tb d) (h : ∀ q, SiteW (site c P σ l d) q → EnvW c q) {q : BitVec 64} (hq : RtMem σ c.threads l d q) : EnvW c q := by
  rcases hq with hq | hq | ⟨i, hi, hq⟩
  · exact .inr (so.free_src (.inl hq))
  · exact .inr (so.free_src (.inr hq))
  · exact h q (.inr (.inr ⟨i, hi, .inr hq⟩))

/-- **`PoolHeld.wr` later in the call.** `st`: a thread that has started had started before, or its record is the runtime's; `ln`: the scratches' lines. -/
theorem siteW_move (thr : SameThreads σ σ') (st : 2 ≤ c.threads → ∀ i < c.threads, WordAt d' (onceAddr P.wp i) 4 0 →
      (WordAt d (onceAddr P.wp i) 4 0 ∧ threadOf d' P.wp i = threadOf d P.wp i) ∨ (0 < i ∧ threadOf d' P.wp i = σ.thr i))
    (ln : ∀ i < c.threads, ∀ q, InRange (lineBlock (l' i)).1 (lineBlock (l' i)).2 q → EnvW c q) (h : ∀ q, SiteW (site c P σ l d) q → EnvW c q) :
    ∀ q, SiteW (site c P σ' l' d') q → EnvW c q := by
  rintro q (hq | ⟨hT, ⟨-, hq | hq | ⟨i, hi, ho, hq⟩⟩ | hq⟩ | ⟨i, hi, hq | hq⟩)
  · exact h q (.inl hq)
  · exact h q (.inr (.inl ⟨hT, .inl ⟨hT, .inl hq⟩⟩))
  · exact h q (.inr (.inl ⟨hT, .inl ⟨hT, .inr (.inl hq)⟩⟩))
  · have hq : InRange (threadOf d' P.wp i + BitVec.ofNat 64 threadParker) 4 q := hq
    rcases st hT i hi ho with ⟨h1, h2⟩ | ⟨h0, h2⟩
    · rw [h2] at hq
      exact h q (.inr (.inl ⟨hT, .inl ⟨hT, .inr (.inr ⟨i, hi, h1, hq⟩)⟩⟩))
    · rw [h2] at hq
      exact h q (.inr (.inl ⟨hT, .inr (lateMem_iff.2 (.inl (.inl ⟨i, h0, hi, .inl (BarFix.sub hq (show threadParker + 4 ≤ threadBytes by decide)
        (show threadBytes ≤ 2 ^ 32 by decide))⟩)))⟩))
  · refine h q (.inr (.inl ⟨hT, .inr ?_⟩))
    rw [lateMem_iff] at hq ⊢
    unfold LateOwn at hq ⊢
    rwa [show (site c P σ' l' d').σ.thr = σ.thr from thr.2] at hq
  · exact h q (.inr (.inr ⟨i, hi, .inl hq⟩))
  · exact ln i hi q hq

/-- **Across a step between two dispatches.** -/
theorem PoolHeld.step {rs : List Region} (h : PoolHeld c P σ l d) (A : PoolSite c P σ l tb lv d) (so : Sofar c σ lv tb d) (H : SiteStep c σ tb lv rs d σ' d') :
    PoolHeld c P σ' l d' :=
  ⟨h.fit, siteW_move H.threads (fun hT ↦ (H.since A so hT).started) (fun i hi q hq ↦ h.wr q (.inr (.inr ⟨i, hi, .inr hq⟩))) h.wr, h.named⟩

/-- **Across a dispatch.** -/
theorem PoolHeld.reach (h : PoolHeld c P σ l d) (so : Sofar c σ lv tb d) (hr : RtReach c.threads P.p P.wp σ l d σ' l' d') : PoolHeld c P σ' l' d' :=
  ⟨h.fit, siteW_move hr.threads (fun hT ↦ (hr.pool hT).1.started) (fun i hi q hq ↦ rtMem_env so h.wr (hr.newLines i hi q hq)) h.wr, h.named⟩

end

end ProverX64V3Clmul.Execute.SegRun.Top

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.siteW_move
