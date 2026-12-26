module

public import ProverX64V3Clmul.Ntt.Transform.ValKitLin

/-!
# The kit's `drain` for a job with a heap, on both routes, with `HeapOld`

The hand-over's end needs, of `drain`'s one run, the claims' memory, the job's heap in place and the heap's gain
(`HeapOld`): `JobValOld`. Both routes give it from the runtime's contracts as they are (`ValKitRFDrain`).

- `kit_drain_lin_ok`: the linearizable route (`DrainSpecLinearizable`). `HeapOld` comes from the guarded heap
  (`Runtime/HeapGhost`), for a trampoline whose code keeps the machine's heap `HeapOk` (`StepsRealizedOk`, a fact of
  the prover's own code, not of `drain`).
- `kit_drain_rf`: the race-free route (`DrainSpecRaceFree`), `HeapOld` from the guarded heap too.

`JobValOld` does not bound the new live blocks by the heap (`NewLiveIn` with `H m'`): `DrainSpecRaceFree` gives that
only for a job that keeps the live blocks (`KeepsLiveJob`). So `transform`'s post states contents only for the new
blocks of the final heap (`TransformPostAt`).
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.DispKit

@[expose] public section

/-! ## The kit's facts with `HeapOld` of the same run -/

section
variable [Kraken.Labels]

/-- **What a job's dispatch did, with its heap's gain** (`DispPost`'s `Val`): the claims' memory as `JobValLin` states
it, the job's heap in place, and `HeapOld`, all of the same run (`σ'`, `lines'`, `m'`). -/
def JobValOld (T n : Nat) (eff : Claim → DataMem → DataMem) (Same : DataMem → DataMem → Prop)
    (Stk : MachineData → BitVec 64 → Prop) (Free : BitVec 64 → Prop) (tbs : Nat → BitVec 64) (off : Nat)
    (H : DataMem → List (BitVec 64 × Nat)) (σ : RtState) (lines : Nat → BitVec 64 × Nat) (σ' : RtState)
    (lines' : Nat → BitVec 64 × Nat) (m m' : MachineData) : Prop :=
  (∃ cs π d, Tiles T 0 n cs ∧ π.Perm cs ∧ Same d (runClaims eff π m.dmem) ∧
    SameOutside d m'.dmem (fun q ↦ Stk m q ∨ Free q ∨ (RtMem σ T lines m.dmem q ∧ ¬ NewLive σ σ' T lines lines' q))) ∧
  JobHeap σ' T tbs off lines' H m'.dmem ∧ HeapOld H σ T lines lines' m m'

/-- `JobValOld` with more of the call's own bytes. -/
theorem JobValOld.mono_stk {T n : Nat} {eff : Claim → DataMem → DataMem} {Same : DataMem → DataMem → Prop}
    {Stk Stk' : MachineData → BitVec 64 → Prop} {Free : BitVec 64 → Prop} {tbs : Nat → BitVec 64} {off : Nat}
    {H : DataMem → List (BitVec 64 × Nat)} {σ σ' : RtState} {lines lines' : Nat → BitVec 64 × Nat}
    {m m' : MachineData} (h : JobValOld T n eff Same Stk Free tbs off H σ lines σ' lines' m m')
    (hS : ∀ q, Stk m q → Stk' m q) : JobValOld T n eff Same Stk' Free tbs off H σ lines σ' lines' m m' :=
  let ⟨⟨cs, π, d, ht, hp, hs, hso⟩, h2⟩ := h
  ⟨⟨cs, π, d, ht, hp, hs, fun q hq ↦ hso q fun h' ↦ hq (h'.imp_left (hS q))⟩, h2⟩

omit [Kraken.Labels] in
/-- **`drain`'s memory frame in the kit's form**: from a post's run (`Same d (runClaims eff π m)`, `d` the end's
memory off `drain`'s own bytes, `Free` and the runtime's memory but for blocks new and kept), for claims that
write, outside the output's bytes `Bf` and the memory the runtime could change, nothing: the end's memory is the
start's off `drain`'s stack, the counter, `Bf` and `RtMem` (`DispPost`'s frame), and `d` off `drainStk` (the
frame `JobValLin` states). -/
theorem drain_frame {Sd T : Nat} {eff : Claim → DataMem → DataMem} {Same : DataMem → DataMem → Prop}
    {B : DataMem → BitVec 64 → Prop} {P : BitVec 64 → Prop} {W : Claim → BitVec 64 → Prop}
    {Free Bf : BitVec 64 → Prop} {σ σ' : RtState} {lines lines' : Nat → BitVec 64 × Nat}
    {m m' : MachineData} {π : List Claim} {d : DataMem}
    (hu : UpToBlocks eff Same B P) (hw : ∀ cl d, SameOutside d (eff cl d) (fun p ↦ W cl p ∨ B (eff cl d) p))
    (hBf : ∀ q, ¬ Bf q → ¬ σ.own q → (∀ i < T, ¬ InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 q) →
      (∀ c, ¬ W c q) ∧ ¬ Free q ∧ (∀ d, ¬ B d q) ∧ ¬ P q)
    (hs : Same d (runClaims eff π m.dmem))
    (hso : SameOutside d m'.dmem (fun q ↦ scratch m (Sd + drainFrame) q ∨
      InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8 q ∨ Free q ∨
      (RtMem σ T lines m.dmem q ∧ ¬ NewLive σ σ' T lines lines' q))) :
    SameOutside m.dmem m'.dmem (fun q ↦ scratch m (Sd + drainFrame) q ∨
      InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8 q ∨ Bf q ∨ RtMem σ T lines m.dmem q) ∧
    SameOutside d m'.dmem (fun q ↦ drainStk Sd m q ∨ Free q ∨
      (RtMem σ T lines m.dmem q ∧ ¬ NewLive σ σ' T lines lines' q)) := by
  refine ⟨fun q hq ↦ ?_, fun q hq ↦ hso q fun h ↦ hq ?_⟩
  · obtain ⟨hW, hF, hB, hP'⟩ := hBf q (fun h ↦ hq (.inr (.inr (.inl h)))) (fun h ↦ hq (.inr (.inr (.inr (.inl h)))))
      fun i hi h ↦ hq (.inr (.inr (.inr (.inr (.inr ⟨i, hi, h⟩)))))
    rw [hso q fun h ↦ ?_, hu.agree _ _ hs q (hB _) (hB _) hP']
    · exact ProverX64V3Clmul.Runtime.runClaims_get?_of (W := fun c p ↦ W c p ∨ ∃ d, B d p)
        (fun c d p hp ↦ hw c d p fun h ↦ hp (h.imp_right fun h ↦ ⟨_, h⟩))
        (fun c h ↦ h.elim (hW c) fun ⟨d, h⟩ ↦ hB d h) π m.dmem
    · rcases h with h | h | h | h
      · exact hq (.inl h)
      · exact hq (.inr (.inl h))
      · exact hF h
      · exact hq (.inr (.inr (.inr h.1)))
  · rcases h with h | h | h | h
    · exact .inl (.inl h)
    · exact .inl (.inr h)
    · exact .inr (.inl h)
    · exact .inr (.inr h)

end

section
variable [Host]

/-- **`drain`'s precondition beyond `DrainPre` for a race-free job with a heap**: `DrainIn` (the job's heap in
place and off `drain`'s stack) and the memory the runtime could hand out among `Fresh`. -/
def DrainInRF (rt : Runtime) (Sd T : Nat) (tbs : Nat → BitVec 64) (off : Nat) (job : Job)
    (Inv : DataMem → Prop) (J : BitVec 64 → Prop) (Ready : Claim → DataMem → Prop)
    (H : DataMem → List (BitVec 64 × Nat)) (Fresh Bf : BitVec 64 → Prop) (σ : RtState)
    (lines : Nat → BitVec 64 × Nat) (m : MachineData) : Prop :=
  DrainIn rt Sd T tbs off job Inv J Ready H Bf σ lines m ∧ ∀ p, RtMem σ T lines m.dmem p → Fresh p

end

end

end ProverX64V3Clmul.Ntt.Transform
