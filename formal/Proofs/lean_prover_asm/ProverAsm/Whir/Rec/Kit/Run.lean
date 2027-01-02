module

public import ProverAsm.Whir.Rec.Kit.Frame
public import ProverAsm.Runtime.X64.Reach
public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverAsm.Runtime.X64.OnceState
import ProverAsm.Heavy

/-!
# The steps of a stretch

A stretch is a chain of walks and calls from a state `s0`. Each step keeps that a possible run goes from `s0` to the present state (`Reaches`), which the named stops ask for.

`walk_step`: a walk. `call_step_or`: a call of a function that returns or stops. `call_step`: the same, where the stop is a refused allocation.
-/

namespace ProverAsm.Whir.Rec.Kit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Runtime (SpecOrAbort AllocAbort)

set_option linter.unusedSectionVars false

public section

variable [Host] {k : Nat} {s0 st : MachineState} {R : MachineState → Prop}

/-- **A walk of a stretch.** -/
theorem walk_step {code : List Directive} {A : Cut2} {g : Nat → BitVec 64} (hp : Placed code k) {jt : List (Nat × Nat)} {cuts : List Nat} {lv : List Leaf} (hw : run code jt cuts A.i A.S = some lv)
    (hpc : st.pc = Host.addrOf (k + A.i)) (hwf : (A.envAt k g st.data).WFRo) (hm : Match (A.envAt k g st.data) A.S st.data) (hret : AllOf (fun lf ↦ lf.stop.RetOk (A.envAt k g st.data) k) lv)
    (hr : Reaches s0 st) (cont : AllOf (fun lf ↦ ∀ st', lf.Holds (A.envAt k g st.data) k st' → Reaches s0 st' → Eventually (step1 Host.exe) R st') lv) : Eventually (step1 Host.exe) R st := by
  have h := walk_from (R := fun st' ↦ ∃ lf ∈ lv, lf.Holds (A.envAt k g st.data) k st') hp hw hpc hwf hm hret
    (allOf_of_forall fun lf hlf st' h ↦ .done _ ⟨lf, hlf, h⟩)
  exact (eventually_reaches h).bind fun st' ⟨⟨lf, hlf, h⟩, hr'⟩ ↦ mem_of_allOf cont hlf st' h (hr.trans hr')

/-- **A call of a stretch**: the callee returns, or the process ends inside it at a stop of `Stp`. -/
theorem call_step_or {Stp : MachineState → Prop} {l : Label} {P : MachineData → Prop} {Q : MachineData → MachineData → Prop} (h : SpecOr Stp (Kraken.label! l) P Q) (hpc : st.pc = Kraken.label! l) (hP : P st.data)
    (hr : Reaches s0 st) (cont : ∀ st', st'.pc = retOf st.data → rspOf st'.data = rspOf st.data + 8#64 → Q st.data st'.data → Reaches s0 st' → Eventually (step1 Host.exe) R st')
    (stop : ∀ st', Reaches st st' → Stp st' → R st') : Eventually (step1 Host.exe) R st := by
  have h := h _ hP
  rw [← hpc] at h
  exact (eventually_reaches h).bind fun st' ⟨h, hr'⟩ ↦ h.elim (fun h ↦ cont st' h.1 h.2.1 h.2.2 (hr.trans hr')) fun h ↦ .done _ (stop st' hr' h)

/-- **A call of a stretch** whose callee returns or ends the process at a refused allocation. -/
theorem call_step {l : Label} {P : MachineData → Prop} {Q : MachineData → MachineData → Prop} (h : SpecOrAbort (Kraken.label! l) P Q) (hpc : st.pc = Kraken.label! l) (hP : P st.data) (hr : Reaches s0 st)
    (cont : ∀ st', st'.pc = retOf st.data → rspOf st'.data = rspOf st.data + 8#64 → Q st.data st'.data → Reaches s0 st' → Eventually (step1 Host.exe) R st')
    (stop : ∀ st', Reaches st st' → AllocAbort st' → R st') : Eventually (step1 Host.exe) R st := call_step_or h hpc hP hr cont stop

end

end ProverAsm.Whir.Rec.Kit
