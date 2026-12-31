module

import Bridge.ProverAsm.Statement.Runtime
import ProverX64V3Clmul.Runtime.SetupStopDef

/-!
# Review control: `__tls_get_addr`'s contract at two blocks

Kraken's `MachineData` has no thread pointer, so `TlsGetAddrSpec rt S tb` (`Statement/Runtime/Libc.lean`) fixes one block
`tb` for every caller. `Contracts` takes it at the dispatcher's block. A premise that takes it at a worker's block `tb'`
as well asks two answers of one run.

`tls_two_blocks`: the two contracts at one stack give `tb = tb'`, from one state that meets the precondition and whose
return point is not reached again with another RAX (`hone`). The side condition is needed: `Eventually` asks only that
a run comes to a state, so a run that returns twice could meet both. A review control; nothing depends on it.
-/

namespace ProverX64V3Clmul.Runtime.Review.TlsTwoBlocks

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime

/-- An effect surely ends in no empty set. -/
theorem all_false {e : Effects} (h : e.All fun _ ↦ False) : False := by
  induction e with
  | undefined _ ih => exact ih (Kraken.NondetSupportingType.from_hash 0) (h _)
  | require_read_access _ _ ih => exact ih () h
  | require_write_access _ _ ih => exact ih () h
  | require_exec_access _ _ ih => exact ih () h
  | _ => exact h

/-- A run surely ends in no empty set. -/
theorem no_end [Host] {s : MachineState} (h : Eventually (step1 Host.exe) (fun _ ↦ False) s) : False := by
  induction h with
  | done _ h => exact h
  | step _ _ hs _ ih => exact all_false (all_mono ih hs)

/-- Of two sure ends one is met first, and from there the run surely comes to the other. -/
theorem met_first [Host] {P Q : MachineState → Prop} {s : MachineState} (h : Eventually (step1 Host.exe) P s)
    (h' : Eventually (step1 Host.exe) Q s) :
    ∃ x, (P x ∧ Eventually (step1 Host.exe) Q x) ∨ (Q x ∧ Eventually (step1 Host.exe) P x) := by
  by_contra hx
  have hx : ∀ x, ¬ ((P x ∧ Eventually (step1 Host.exe) Q x) ∨ (Q x ∧ Eventually (step1 Host.exe) P x)) :=
    fun x h ↦ hx ⟨x, h⟩
  have none : Eventually (step1 Host.exe) (fun _ ↦ False) s := by
    induction h with
    | done s hp => exact (hx s (.inl ⟨hp, h'⟩)).elim
    | step s mid hs hm ih =>
      refine .step s (fun x ↦ mid x ∧ ∀ R : MachineState → Prop, step1 Host.exe s R → R x)
        (ProverX64V3Clmul.DispKit.all_meet hs) fun x ⟨h1, h2⟩ ↦ ih x h1 ?_
      cases h' with
      | done _ hq => exact (hx s (.inr ⟨hq, .step s mid hs hm⟩)).elim
      | step _ mid' hs' hm' => exact hm' x (h2 _ hs')
  exact no_end none

theorem add_ne {a b w : BitVec 64} (h : a ≠ b) : a + w ≠ b + w := fun e ↦
  h (by have := congrArg (· - w) e; simpa using this)

/-- **`__tls_get_addr`'s contract at two blocks names one block**, given one state of its precondition whose return
point is not reached again with another RAX. -/
theorem tls_two_blocks [Host] {rt : Runtime} {S : Nat} {tb tb' : BitVec 64}
    (h : TlsGetAddrSpec rt S tb) (h' : TlsGetAddrSpec rt S tb') {σ : RtState} {m : MachineData}
    (hpre : RtPre rt S σ m ∧ Mapped m.dmem (reg m .rdi) 16 ∧ NoWrap (reg m .rdi) 16 ∧ m.df = false)
    (hone : ∀ st : MachineState, st.pc = retOf m →
      ¬ Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf m ∧ reg st'.data .rax ≠ reg st.data .rax) st) :
    tb = tb' := by
  by_contra hne
  obtain ⟨x, hx⟩ := met_first (h σ m hpre) (h' σ m hpre)
  rcases hx with ⟨⟨hpc, _, ⟨⟨_, _, _, hr, _⟩, _⟩⟩, hq⟩ | ⟨⟨hpc, _, ⟨⟨_, _, _, hr, _⟩, _⟩⟩, hq⟩
  · refine hone x hpc (hq.mono fun st hst ↦ ?_)
    obtain ⟨hpc', _, ⟨⟨_, _, _, hr', _⟩, _⟩⟩ := hst
    exact ⟨hpc', by rw [hr', hr]; exact add_ne (Ne.symm hne)⟩
  · refine hone x hpc (hq.mono fun st hst ↦ ?_)
    obtain ⟨hpc', _, ⟨⟨_, _, _, hr', _⟩, _⟩⟩ := hst
    exact ⟨hpc', by rw [hr', hr]; exact add_ne hne⟩

#guard_axioms tls_two_blocks

end ProverX64V3Clmul.Runtime.Review.TlsTwoBlocks
