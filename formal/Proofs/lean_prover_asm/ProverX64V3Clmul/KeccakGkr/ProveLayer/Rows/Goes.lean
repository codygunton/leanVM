module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Kit
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.RowText
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Step
public import ProverAsm.Runtime.X64.NullFrom
import ProverAsm.Heavy

/-!
# Stretches of `prove_layer` that may stop at a refused allocation (x86-64)

- `Goes k s0 N st`: if a run from the call's entry `s0` comes to `st`, it comes to `N`, or an allocation was refused (`LayerRefused`);
- `Goes.bind`, `Goes.of`: one after the other; a run that cannot stop;
- `refused_sub`: a callee's end at its refused allocation; `refused_lib`: the function's own, after the answer `0`.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Contract.Prove.Cut (allocOf RefusedExit)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.KeccakGkr.ProveLayer.Row (LayerRefused layerCode)

set_option Elab.async false

@[expose] public section

/-- **A stretch** from `st` to `N`, for a call entered at `s0`. -/
def Goes [Host] (k : Nat) (s0 : MachineState) (N : MachineState → Prop) (st : MachineState) : Prop :=
  Reaches s0 st → Eventually (step1 Host.exe) (fun st' ↦ Reaches s0 st' ∧ (N st' ∨ LayerRefused k s0 st')) st

end

public section

variable [Host] {k : Nat} {s0 st : MachineState} {N M : MachineState → Prop}

theorem Goes.done (h : N st) : Goes k s0 N st := fun hr ↦ .done _ ⟨hr, .inl h⟩

theorem Goes.bind (h : Goes k s0 N st) (h' : ∀ st', N st' → Goes k s0 M st') : Goes k s0 M st := fun hr ↦
  (h hr).bind fun _ ⟨hr', hn⟩ ↦ hn.elim (fun hn ↦ h' _ hn hr') fun hn ↦ .done _ ⟨hr', .inr hn⟩

theorem Goes.mono (h : Goes k s0 N st) (h' : ∀ st', N st' → M st') : Goes k s0 M st := h.bind fun _ hn ↦ .done (h' _ hn)

/-- A run that comes to `N`. -/
theorem Goes.of (h : Eventually (step1 Host.exe) N st) : Goes k s0 N st := fun hr ↦ (eventually_reaches h).mono fun _ ⟨hn, hr'⟩ ↦ ⟨hr.trans hr', .inl hn⟩

/-- **A stretch in continuation form.** -/
theorem Goes.cps {P : MachineState → Prop} (h : ∀ R, (∀ s, P s → Eventually (step1 Host.exe) R s) → Eventually (step1 Host.exe) R st) (h' : ∀ s, P s → Goes k s0 M s) : Goes k s0 M st :=
  (Goes.of (h P fun s hs ↦ .done s hs)).bind h'

/-- … with the run from the call's entry and to the return. -/
theorem Goes.cpsR {P : MachineState → Prop} (h : ∀ R, (∀ s, P s → Eventually (step1 Host.exe) R s) → Eventually (step1 Host.exe) R st)
    (h' : ∀ s, P s → Reaches st s → Reaches s0 st → Goes k s0 M s) : Goes k s0 M st := fun hr ↦
  (eventually_reaches (h P fun s hs ↦ .done s hs)).bind fun s ⟨h1, h2⟩ ↦ h' s h1 h2 hr (hr.trans h2)

/-- **A stretch in continuation form with a callee's stop.** -/
theorem Goes.cpsStop {P Stp : MachineState → Prop} (h : ∀ R, (∀ s, Stp s → Reaches st s → R s) → (∀ s, P s → Eventually (step1 Host.exe) R s) → Eventually (step1 Host.exe) R st)
    (hs : ∀ s, Stp s → Reaches s0 st → Reaches st s → LayerRefused k s0 s) (h' : ∀ s, P s → Goes k s0 M s) : Goes k s0 M st := fun hr ↦ by
  refine (eventually_reaches (h (fun s ↦ P s ∨ Stp s ∧ Reaches st s) (fun s h1 h2 ↦ .inr ⟨h1, h2⟩) fun s hs ↦ .done s (.inl hs))).bind fun s ⟨h1, h2⟩ ↦ ?_
  rcases h1 with h1 | ⟨h1, h3⟩
  · exact h' s h1 (hr.trans h2)
  · exact .done _ ⟨hr.trans h3, .inr (hs s h1 hr h3)⟩

/-! ## The stops -/

/-- **A callee's refused allocation.** -/
theorem refused_sub {i : Nat} {l : Label} (hi : (i, some l) ∈ callsIn layerCode 0 layerCode.length) (hl : l ∉ stopEntries ∧ '@' ∉ l.toList) {st st' : MachineState} (h0 : Reaches s0 st)
    (hpc : st.pc = Kraken.label! l) (hab : AllocAbort st') (hr : Reaches st st') : LayerRefused k s0 st' := .inl (stop_sub (mem_subs hi hl) h0 hpc hr hab)

/-- **The function's own refused allocation**: `r` is at the return of the call at `i`, with `0`, and goes on to the exit `st'`. -/
theorem refused_lib {i : Nat} {l f : Label} (hi : (i, some l) ∈ callsIn layerCode 0 layerCode.length) (hf : allocOf.lookup l = some (f, (· = 0))) {r st' : MachineState}
    (hn : NullFrom s0 f r) (hpc : r.pc = Host.addrOf (k + (i + 1))) (hr : Reaches r st') (he : RefusedExit st') : LayerRefused k s0 st' :=
  .inl (hn.stop (exit := RefusedExit) (by rw [hpc]; exact mem_libs hi hf) hr he)

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.refused_lib
#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.refused_sub
