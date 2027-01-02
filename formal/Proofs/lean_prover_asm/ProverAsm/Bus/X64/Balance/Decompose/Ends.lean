module

public import ProverAsm.Bus.X64.Balance.Edge
public import ProverAsm.Runtime.X64.Reach

/-!
# `prove_balance`'s sides loop: the calls' ends

A callee's contract is taken at a call on a run from `s0`, the entry of `prove_balance`: it returns, or the run is at a stop `Stp` (`CallTo`). So a stop inside the callee can be named as the refused allocation of a call
that a run from `s0` makes. `At2.callTo` is `At2.callStep` with such a contract.
-/

namespace ProverAsm.Bus.X64.Balance.Decompose

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

@[expose] public section

/-- **The contract of the function at `entry`, for a call on a run from `s0`**: from a state that meets `P`, it returns as `Q` says, or the run is at a stop `Stp`. -/
def CallTo [Host] (s0 : MachineState) (Stp : MachineState → Prop) (entry : Int64) (P : MachineData → Prop) (Q : MachineData → MachineData → Prop) : Prop :=
  ∀ m, P m → Reaches s0 ⟨m, entry⟩ → Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Q m st.data) ∨ Stp st) ⟨m, entry⟩

section
variable [Host] {k : Nat} {m0 : MachineData} {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
  {rel : Option (BitVec 64 → Prop)}

/-- A call leaf enters its callee at `callEntry`. -/
theorem callEntry_pc {lf : Leaf} {c : CallB} (hok : leafOk A (.callTo c) lf = true) {st1 : MachineState} (hl : lf.Holds (A.envAt k g st.data) k st1) {e : Int64} (he : callEntry (A.envAt k g st.data) lf.stop = some e) :
    st1.pc = e := by
  unfold leafOk at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨hstop, -⟩, -⟩, -⟩, -⟩ := hok
  obtain ⟨-, -, hpc⟩ := hl
  generalize lf.stop = s at hstop hpc he
  cases s with
  | call l i =>
    simp only [callEntry, Option.some.injEq] at he
    exact hpc.1.trans he
  | callAt t i =>
    simp only [callEntry, Option.some.injEq] at he
    exact hpc.1.trans he
  | _ => exact absurd hstop Bool.false_ne_true

/-- **The premise of `At2.callStep` from a contract on a run from `s0`**, at a call leaf's state. -/
theorem CallTo.at {s0 : MachineState} {Stp : MachineState → Prop} {e : Int64} {Pc : MachineData → Prop} {Qc : MachineData → MachineData → Prop} (h : CallTo s0 Stp e Pc Qc) {lf : Leaf} {c : CallB}
    (hok : leafOk A (.callTo c) lf = true) {st1 : MachineState} (hl : lf.Holds (A.envAt k g st.data) k st1) (he : callEntry (A.envAt k g st.data) lf.stop = some e) (hP : Pc st1.data) (hr : Reaches s0 st1) :
    ∀ m, m = st1.data → Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Qc m st.data) ∨ Stp st) ⟨m, e⟩ := fun m hm ↦ by
  subst hm
  refine h _ hP ?_
  rw [← callEntry_pc hok hl he]
  exact hr

/-- **A call that returned, with its answer.** -/
theorem answered_of_leaf {env : Env} {lf : Leaf} {st1 st2 : MachineState} {l : Label} {i : Nat} (hl : lf.Holds env k st1) (hstop : lf.stop = .call l i) (hr : Reaches st1 st2)
    (hpc : st2.pc = Host.addrOf (k + i)) (hsp : rspOf st2.data = rspOf st1.data + 8#64) : CallAnswered l st1 st2 (reg st2.data .rax) := by
  obtain ⟨-, -, h⟩ := hl
  rw [hstop] at h
  exact ⟨st1, .refl _, h.1, h.2.trans hpc.symm, hr, hsp, rfl⟩

end

end

end ProverAsm.Bus.X64.Balance.Decompose
