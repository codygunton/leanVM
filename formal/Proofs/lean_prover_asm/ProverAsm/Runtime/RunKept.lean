module

public import Elf.X64.Sym.Cfg.Step1
public import ProverAsm.Runtime.OnceOwner
public import Elf.X64.Frame
import ProverAsm.Heavy

/-!
# A run inside a segment unmaps no memory

`run_writes` (`Runtime/OnceOwner.lean`) says that a run of the machine's steps inside a segment changes only the claim's
write set. This module adds that each byte of data memory stays data memory: an instruction stores only to data memory
(`step1_frame_dmem`), and the contracts of `memcpy` and its kind say it.

- `step1_kept`: one instruction. `step1_and`: two facts of the same step.
- `run_kept`: a run under `RunStepIn`, with both facts.
-/

namespace ProverAsm.Runtime

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- A step's confined accesses, and another fact of the same step, together. -/
theorem allIn_and {Rd Wr : BitVec 64 → Prop} {P Q : MachineState → Prop} {e : Effects} (h : AllIn Rd Wr P e)
    (hq : e.All Q) : AllIn Rd Wr (fun s ↦ P s ∧ Q s) e := by
  induction e with
  | done a => exact ⟨h, hq⟩
  | undefined _ ih => exact fun v ↦ ih v (h v) (hq v)
  | require_read_access _ _ ih => exact ⟨h.1, ih _ h.2 hq⟩
  | require_write_access _ _ ih => exact ⟨h.1, ih _ h.2 hq⟩
  | require_exec_access _ _ ih => exact ih _ h hq
  | _ => exact h.elim

/-- Two facts of the same effects, together. -/
theorem all_and {P Q : MachineState → Prop} {e : Effects} (h : e.All P) (hq : e.All Q) :
    e.All (fun s ↦ P s ∧ Q s) := by
  induction e with
  | done a => exact ⟨h, hq⟩
  | undefined _ ih => exact fun v ↦ ih v (h v) (hq v)
  | require_read_access _ _ ih => exact ih _ h hq
  | require_write_access _ _ ih => exact ih _ h hq
  | require_exec_access _ _ ih => exact ih _ h hq
  | _ => exact h.elim

section
variable [Host] {rt : Runtime} {Rd Wr : BitVec 64 → Prop} {st : MachineState} {P Q : MachineState → Prop}

/-- Two facts of the same step, together. -/
theorem step1_and {R : MachineState → (MachineState → Prop) → Prop} [i : StepRel Host.exe R] (h : R st P) (hq : R st Q) : R st fun s ↦ P s ∧ Q s :=
  i.iff.2 fun hg ↦ all_and (i.iff.1 h hg) (i.iff.1 hq hg)

/-- **An instruction keeps data memory**: each byte that was data memory is data memory after it. -/
theorem step1_kept {R : MachineState → (MachineState → Prop) → Prop} [i : StepRel Host.exe R] (h : R st P) : R st fun s' ↦ Kept st.data.dmem s'.data.dmem :=
  i.iff.2 fun hg ↦ raw_frame_dmem (m := st.data) (pc := st.pc) (d₂ := st.data.dmem)
    (NativeRustc.MemFrame.init (NativeRustc.MemSub.refl _)) (i.iff.1 h hg) fun m₁ d' _ hf _ q hq ↦ by
      have hq : (st.data.dmem.get? q).isSome := hq
      show (d'.get? q).isSome
      cases he : m₁.dmem.get? q with
      | none =>
        rw [(hf.dom q).mp he] at hq
        cases hq
      | some b =>
        rw [hf.sub q b he]
        rfl

/-- **A step inside a segment** changes only the claim's write set, and keeps data memory. -/
theorem runStepIn_kept (h : RunStepIn Host.exe rt Rd Wr st P) : RunStepIn Host.exe rt Rd Wr st fun s' ↦
    P s' ∧ SameOutside st.data.dmem s'.data.dmem Wr ∧ Kept st.data.dmem s'.data.dmem := by
  rcases runStepIn_writes h with h | ⟨S, hb, h1, h2, h3, h4, h5, h6, h7⟩ | ⟨S, hb, h1, h2, h3, h4, h5, h6⟩ |
    ⟨S, hb, h1, h2, h3, h4, h5, h6, h7⟩ | ⟨S, hb, h1, h2, h3, h4, h5, h6⟩
  · have h1 : _root_.step1 Host.exe st _ := Kraken.Effects.AllAcc.all (step1Acc_iff.mpr h)
    exact .inl (allIn_mono (fun _ hq ↦ hq) (fun _ hq ↦ hq) (fun _ hs ↦ ⟨hs.1.1, hs.1.2, hs.2⟩) _
      (allIn_and h (step1_kept h1)))
  · exact .inr (.inl ⟨S, hb, h1, h2, h3, h4, h5, h6, fun s' hr ↦ ⟨(h7 s' hr).1, (h7 s' hr).2, hr.2.2.1.2⟩⟩)
  · exact .inr (.inr (.inl ⟨S, hb, h1, h2, h3, h4, h5, fun s' hr ↦ ⟨(h6 s' hr).1, (h6 s' hr).2, hr.2.2.1.2⟩⟩))
  · exact .inr (.inr (.inr (.inl ⟨S, hb, h1, h2, h3, h4, h5, h6, fun s' hr ↦
      ⟨(h7 s' hr).1, (h7 s' hr).2, hr.2.2.1.2⟩⟩)))
  · exact .inr (.inr (.inr (.inr ⟨S, hb, h1, h2, h3, h4, h5, fun s' hr ↦
      ⟨(h6 s' hr).1, (h6 s' hr).2, hr.2.2.1.2.2.2⟩⟩)))

/-- **A run inside a segment** changes only the claim's write set, and keeps data memory. -/
theorem run_kept (h : Eventually (RunStepIn Host.exe rt Rd Wr) P st) : Eventually (RunStepIn Host.exe rt Rd Wr)
    (fun s' ↦ P s' ∧ SameOutside st.data.dmem s'.data.dmem Wr ∧ Kept st.data.dmem s'.data.dmem) st := by
  induction h with
  | done s h => exact .done _ ⟨h, fun _ _ ↦ rfl, fun _ hq ↦ hq⟩
  | step s mid h _ ih =>
    exact .step _ _ (runStepIn_kept h) fun s1 ⟨hm, hs, hk⟩ ↦ (ih s1 hm).monoR fun s2 ⟨hp, hs', hk'⟩ ↦
      ⟨hp, fun q hq ↦ (hs' q hq).trans (hs q hq), fun q hq ↦ hk' q (hk q hq)⟩

end

end

#guard_axioms step1_kept
#guard_axioms run_kept

end ProverAsm.Runtime
