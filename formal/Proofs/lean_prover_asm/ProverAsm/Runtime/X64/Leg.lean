module

public import Elf.X64.Sym.Cfg.At2Reach
public import Elf.X64.Sym.Cfg.Acc
import ProverAsm.Heavy

/-!
# A function's walks and calls under any step relation (x86-64)

A proof about a stretch of a function uses the machine in two ways: it walks through the function's own directives, and it calls. With these two as premises the proof is the same for the machine's step and for a finer relation.

- **`Walks tr code k jt cuts A`**: from a state at the cut `A` of `code` placed at `k`, the leaves that the executor finds are reached by steps of `tr`;
- **`CallsBy tc tr e a Stp`**: a call of the function at `e` with return address `a` that returns, or ends in `Stp`, by steps of `tc`, is a run of `tr` with the same ends. **`CallsIn tr e a Stp`**: the same for the machine's steps;
- `WalksAt`: the same where the environment has a further fact, which may exclude a leaf;
- `walks_exe`, `callsIn_exe`: both hold for the machine's step;
- `ReturnsBy tc Stp e P Q`: a callee's contract, by steps of `tc`.
-/

namespace NativeRustcX64

open Sym Sym.Cfg

@[expose] public section

variable [Host]

/-- **From a state at the cut `A` the walk's leaves are reached by steps of `tr`**, where the environment has `C`. -/
def WalksAt (tr : MachineState → (MachineState → Prop) → Prop) (C : Env → Prop) (code : List Directive) (k : Nat) (jt : List (Nat × Nat)) (cuts : List Nat) (A : Cut2) : Prop :=
  ∀ ⦃env : Env⦄ ⦃lv : List Leaf⦄ ⦃st : MachineState⦄, C env → run code jt cuts A.i A.S = some lv → env.WFRo → (∀ lf ∈ lv, lf.stop.RetOk env k) → st.pc = Host.addrOf (k + A.i) → Match env A.S st.data →
    Eventually tr (fun st' ↦ ∃ lf ∈ lv, lf.Holds env k st') st

/-- `WalksAt` in each environment. -/
abbrev Walks (tr : MachineState → (MachineState → Prop) → Prop) (code : List Directive) (k : Nat) (jt : List (Nat × Nat)) (cuts : List Nat) (A : Cut2) : Prop := WalksAt tr (fun _ ↦ True) code k jt cuts A

/-- **A call of the function at `e` with return address `a`** that returns, or ends in a part of `Stp`, by steps of `tc`, is a run of `tr` with the same ends. -/
def CallsBy (tc tr : MachineState → (MachineState → Prop) → Prop) (e a : Int64) (Stp : MachineState → Prop) : Prop :=
  ∀ (T : MachineState → Prop), (∀ st, T st → Stp st) → ∀ (s : MachineState) (P : MachineState → Prop), s.pc = e → retOf s.data = a →
    Eventually tc (fun q ↦ (q.pc = retOf s.data ∧ rspOf q.data = rspOf s.data + 8#64 ∧ P q) ∨ T q) s →
    Eventually tr (fun q ↦ (q.pc = retOf s.data ∧ rspOf q.data = rspOf s.data + 8#64 ∧ P q) ∨ T q) s

/-- `CallsBy` for the machine's steps. -/
abbrev CallsIn (tr : MachineState → (MachineState → Prop) → Prop) (e a : Int64) (Stp : MachineState → Prop) : Prop := CallsBy (step1 Host.exe) tr e a Stp

/-- **A callee's contract by steps of `tc`**: from its entry `e` with `P`, the call returns with `Q`, or ends in `Stp`. -/
def ReturnsBy (tc : MachineState → (MachineState → Prop) → Prop) (Stp : MachineState → Prop) (e : Int64) (P : MachineData → Prop) (Q : MachineData → MachineData → Prop) : Prop :=
  ∀ m, P m → Eventually tc (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Q m st.data) ∨ Stp st) ⟨m, e⟩

end

public section

variable [Host] {tc tr : MachineState → (MachineState → Prop) → Prop} {code : List Directive} {k : Nat} {jt : List (Nat × Nat)} {cuts : List Nat} {A : Cut2} {e a : Int64} {Stp : MachineState → Prop}

theorem walks_exe {C : Env → Prop} (hp : Placed code k) : WalksAt (step1 Host.exe) C code k jt cuts A := fun _ _ st _ hw hwf hret hpc hm ↦ by
  obtain ⟨d, pc⟩ := st
  obtain rfl : pc = _ := hpc
  exact run_reaches hp hw hwf hret hm

/-- The walks by the steps of `tr` are walks by those of `tr'`, if each step of `tr` is one. -/
theorem WalksAt.imp {tr' : MachineState → (MachineState → Prop) → Prop} {C : Env → Prop} (h : WalksAt tr C code k jt cuts A) (hi : ∀ s P, tr s P → tr' s P) : WalksAt tr' C code k jt cuts A :=
  fun _ _ _ hc hw hwf hret hpc hm ↦ (h hc hw hwf hret hpc hm).of_imp hi

theorem callsIn_exe : CallsIn (step1 Host.exe) e a Stp := fun _ _ _ _ _ _ h ↦ h

omit [Host] in
/-- A contract with stops, at the calls with return address `a`. -/
theorem CallsBy.stops (h : CallsBy tc tr e a Stp) {Pc : MachineData → Prop} {Qc : MachineData → MachineData → Prop}
    (hs : ∀ m, Pc m → Eventually tc (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Qc m st.data) ∨ Stp st) ⟨m, e⟩) (m : MachineData) (hm : Pc m ∧ retOf m = a) :
    Eventually tr (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Qc m st.data) ∨ Stp st) ⟨m, e⟩ :=
  h Stp (fun _ h ↦ h) ⟨m, e⟩ _ rfl hm.2 (hs m hm.1)

omit [Host] in
/-- A contract without stops, at the calls with return address `a`. -/
theorem CallsBy.spec (h : CallsBy tc tr e a Stp) {Pc : MachineData → Prop} {Qc : MachineData → MachineData → Prop} (hs : SpecR tc e Pc Qc) : SpecR tr e (fun m ↦ Pc m ∧ retOf m = a) Qc := fun m hm ↦
  Eventually.monoR (h (fun _ ↦ False) (fun _ h ↦ h.elim) ⟨m, e⟩ (fun st ↦ Qc m st.data) rfl hm.2 (Eventually.monoR (hs m hm.1) fun _ ↦ .inl)) fun _ h ↦ h.resolve_right id

/-- **`At2.walk` under `tr`**, with a fact on the environment. -/
theorem Sym.Cfg.At2.walkAt {m0 : MachineData} {fsz : Nat} {rel : Option (BitVec 64 → Prop)} {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} {C : Env → Prop} (hW : WalksAt tr C code k jt cuts A) (hA : At2 k m0 fsz Out H A P g st rel) (hC : C (A.envAt k g st.data)) {lv : List Leaf} (hw : run code jt cuts A.i A.S = some lv)
    (hret : AllOf (fun lf ↦ lf.stop.RetOk (A.envAt k g st.data) k) lv) {R : MachineState → Prop} (cont : AllOf (fun lf ↦ ∀ st', lf.Holds (A.envAt k g st.data) k st' → Eventually tr R st') lv) : Eventually tr R st :=
  Eventually.bindR (hW hC hw hA.wf (fun _ h ↦ mem_of_allOf hret h) hA.pc hA.m) fun st' ⟨_, hlf, h⟩ ↦ mem_of_allOf cont hlf st' h

/-- **`At2.walk` under `tr`.** -/
theorem Sym.Cfg.At2.walkW {m0 : MachineData} {fsz : Nat} {rel : Option (BitVec 64 → Prop)} {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hW : Walks tr code k jt cuts A) (hA : At2 k m0 fsz Out H A P g st rel) {lv : List Leaf} (hw : run code jt cuts A.i A.S = some lv)
    (hret : AllOf (fun lf ↦ lf.stop.RetOk (A.envAt k g st.data) k) lv) {R : MachineState → Prop} (cont : AllOf (fun lf ↦ ∀ st', lf.Holds (A.envAt k g st.data) k st' → Eventually tr R st') lv) : Eventually tr R st :=
  At2.walkAt hW hA trivial hw hret cont

end

#guard_axioms Sym.Cfg.At2.walkW

end NativeRustcX64
