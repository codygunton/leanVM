module

public import ProverAsm.Commit.X64.Keep.RunLink
public import ProverAsm.Runtime.OncePhase
import ProverAsm.Heavy

/-!
# The phase of the `Once` word is the model's

`Linked`, `RunRep.phase`: at a state of the machine whose claims have `OnLink` (`Keep/RunLink.lean`), the word has the
phase of `Runtime/OncePhase.lean`: `1` if and only if a claim is the opener.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverAsm.Runtime.MerkleInst
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Model.Merkle ProverAsm.Contract.Commit.Merkle

@[expose] public section

/-- **The machine's open calls are the model's openers**: each running claim has `OnLink`, and each opener runs. -/
structure Linked (m0 : MachineData) (C : Conf) (s : DataMem × (Claim → RLoc)) : Prop where
  run : ∀ w r, C.thr w = some r → r.c.worker = w ∧ OnLink m0 s r.c r.once
  open_ : ∀ c, Opens s c → ∃ w r, C.thr w = some r ∧ r.c = c

section
variable [Host] {rt : Runtime} {σ0 : RtState} {T : Nat} {sc : Scratches} {m0 : MachineData} {lanes : Nat} {pin : JPins}
  {cx : Ctx} {a : BitVec 64} {w : Nat} {γ : Ghost} {s : DataMem × (Claim → RLoc)}

/-- **The word's phase on the machine is the model's**: `1` if and only if a claim is the opener. -/
theorem RunRep.phase {C : Conf} (h : RunRep rt cx σ0 T sc lanes m0 pin a w C.mem γ s) (hl : Linked m0 C s) :
    ∃ n, OncePhase (lockWord m0) C n ∧ (n = 1 ↔ ∃ c, Opens s c) := by
  have hopen : ∀ v, CallOpen C (lockWord m0) v → ∃ c, Opens s c ∧ c.worker = v := by
    rintro v ⟨r, o, hr, ho, -⟩
    obtain ⟨hv, hlr⟩ := hl.run v r hr
    rw [ho] at hlr
    exact ⟨r.c, hlr.opens, hv⟩
  rcases h.2 with hC | ⟨c, M0, hO⟩
  · have no : ∀ v, ¬CallOpen C (lockWord m0) v := fun v hv ↦ by
      obtain ⟨c, hc, -⟩ := hopen v hv
      exact hC.idle c hc
    have hno : ¬∃ c, Opens s c := fun ⟨c, hc⟩ ↦ hC.idle c hc
    rcases hC.word with hw | hw
    · exact ⟨0, .fresh hw no, fun e ↦ absurd e (by decide), fun e ↦ absurd e hno⟩
    · exact ⟨2, .done hw no, fun e ↦ absurd e (by decide), fun e ↦ absurd e hno⟩
  · have hc : Opens s c := (hO.one c).mpr rfl
    obtain ⟨v, r, hr, rfl⟩ := hl.open_ c hc
    obtain ⟨hv, hlr⟩ := hl.run v r hr
    refine ⟨1, .run hO.run ⟨v, fun u ↦ ⟨fun hu ↦ ?_, fun e ↦ ?_⟩⟩, fun _ ↦ ⟨r.c, hc⟩, fun _ ↦ rfl⟩
    · obtain ⟨c', hc', rfl⟩ := hopen u hu
      rw [(hO.one c').mp hc', hv]
    · subst e
      cases ho : r.once with
      | none => exact absurd ho (hlr.flag.mp hc)
      | some o => exact ⟨r, o, hr, ho, hlr.word o ho⟩

end

end

#guard_axioms RunRep.phase

end ProverAsm.Commit.X64.Keep
