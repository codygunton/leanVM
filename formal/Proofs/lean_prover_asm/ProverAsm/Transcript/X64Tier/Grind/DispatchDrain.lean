module

public import ProverAsm.Transcript.X64Tier.Grind.DispatchJob
import ProverAsm.Heavy

/-!
# `drain` on `grind`'s window job

`grind_drain`: `DrainSpecRaceFree` gives `drain`'s return on the job (`DrainPost`), with every side condition
discharged.
-/

namespace ProverAsm.Transcript.X64Tier.Grind

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Transcript
  ProverAsm.Statement.TranscriptTier
open ProverAsm.Statement.Keccak LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open ProverX64V3Clmul.Runtime (inRange_add not_inRange_of_apart StackOk.mono rtStep_of_offRt)

public section

variable [Host]

/-- **`drain` on a window's job**: under the pool's contract for race-free jobs and the closure's,
with `best` 8-aligned, the job's bytes off the dispatcher's `WORKER_ID`, `drain` entered as
`DrainPre` with the job's invariant, the runtime's state and the scratches in place, the job's
bytes and the stack off the runtime's state, and the stack apart from the job's bytes, returns with
`DrainPost` or stops. -/
theorem grind_drain {rt : Runtime} {S off : Nat} {cell : BitVec 64}
    (hd : DrainSpecRaceFree rt S cell off) (hcl : GrindClaimSpec) (hS : grindClaimStack ≤ S)
    {T w0 : Nat} {data : BitVec 64} {e : GrindEnv} {tmpl : KeccakState} {pos bits w : Nat}
    (hal : e.best.toNat % 8 = 0) (hcell : ∀ i < 8, ¬ GrindJ e data (cell + BitVec.ofNat 64 i))
    {σ : RtState} {tbs : Nat → BitVec 64} {lines : Nat → BitVec 64 × Nat}
    (hcg : CellsGot T tbs off) :
    SpecOrStop (Kraken.label! drainLabel)
      (fun m ↦ DrainPre S T (grindJob data) cell 0 w0 m ∧ GrindInv data e tmpl pos bits w m.dmem ∧
        RtAt rt σ m.dmem ∧ TlsScratch σ T tbs off lines m.dmem ∧
        (∀ p, GrindJ e data p ∨ scratchRet m (S + drainFrame) p → OffRt σ T tbs off lines p) ∧
        ∀ p, scratchRet m (S + drainFrame) p → ¬ GrindJ e data p)
      (DrainPost S T (grindJob data) 0 (grindEff (windowPred tmpl pos bits w) e.best) Eq
        (fun _ ↦ False) rt σ tbs off lines (fun _ ↦ [])
        (KeepsLiveJob rt S T tbs off (grindJob data) cell (GrindInv data e tmpl pos bits w) (GrindJ e data)
          (fun _ _ ↦ True) (grindEff (windowPred tmpl pos bits w) e.best) Eq (fun _ ↦ []))) := by
  intro m ⟨hpre, hinv, hrt, htls, hoff, hJ⟩
  have hbJ : ∀ q, InRange e.best 8 q → GrindJ e data q := fun q hq ↦ ⟨_, List.mem_cons_self .., hq⟩
  refine hd T (grindJob data) 0 w0 _ Eq _ _ (grindW e.best) (fun _ ↦ GrindJ e data)
    (InRange e.best 8) _ _ (fun _ _ ↦ True) (fun _ ↦ False) σ tbs lines (fun _ ↦ []) (fun _ ↦ True)
    (upToBlocks_eq _) ((grind_jobSpec hcl hS T tbs off cell data e tmpl pos bits w).in (fun _ ↦ rfl) _)
    (fun _ _ _ ↦ rfl)
    ⟨fun c d ↦ sameOutside_grindEff _ _ c d, fun c d d' hdd q hq ↦ ?_,
      fun c i hi ↦ ⟨fun h ↦ hcell i hi (hbJ _ h), hcell i hi⟩⟩
    grindInv_frame (readyFrame_true _) (invSame_eq _) (readySame_eq _) (freeFrame_none _ _ _)
    (fun c c' _ q hq _ ↦ hq)
    (fun q hq ↦ ⟨e.best, hal, hq, fun i hi ↦ inRange_add (by decide) hi⟩)
    (grindEff_commute _ _).upTo hcg m
    ⟨hpre, hinv, allReady_true _ _ _ _, heapPre_nil, hrt, htls, hoff, hJ, fun _ _ ↦ trivial⟩
  rw [get?_grindEff_in _ _ _ _ hq, get?_grindEff_in _ _ _ _ hq,
    wordOf_congr (d' := d') fun i hi ↦ hdd _ (.inr (inRange_add (by decide) hi))]

end

#guard_axioms grind_drain

end ProverAsm.Transcript.X64Tier.Grind
