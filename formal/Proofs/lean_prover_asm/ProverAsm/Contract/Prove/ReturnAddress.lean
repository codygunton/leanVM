module

public import Elf.X64.Sym.Walk
public import Bridge.ProverX64V3Clmul.Code.Prove.LeanvmProverProve
public import Bridge.ProverX64V3Clmul.Code.Prove.CpuProve
public import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution
import Elf.X64.Sym.Cfg.Step1
import ProverAsm.Heavy
public meta import Bridge.ProverX64V3Clmul.Code.Prove.CpuProve
public meta import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution
public meta import Bridge.ProverX64V3Clmul.Code.Prove.LeanvmProverProve

/-!
# The return address of `cpu::prove`'s call in Prove

It is directive 75 of Prove. **`return_off`**: that address is none of the named exits in `cpu::prove` and `prove_execution`.

**Not here:** that the return address of the actual call is this one. The entry's walk knows it, but `AtSlots` does not give it.
-/

namespace ProverAsm.Contract.Prove

open NativeRustcX64

@[expose] public section

/-- The directive `d` is not the instruction at `e` in `F`, or after the label there. -/
def exitOff (d : Directive) (F : List Directive) (e : Nat) : Bool :=
  match F[e]? with
  | some (.instr i) => decide (d ≠ .instr i)
  | some (.label _) => match F[e + 1]? with
    | some (.instr i) => decide (d ≠ .instr i)
    | _ => false
  | _ => false

end

public section

variable [Host]

/-- An instruction's address is not that of a later directive. -/
private theorem addrOf_lt {a b : Nat} {i : Instr} (ha : Host.prog[a]? = some (.instr i)) (h : a < b) : Host.addrOf a ≠ Host.addrOf b := fun e ↦ by
  have hz := Sym.instr_size_pos ha
  have hc : Host.exe.program[a]? = some {directive := .instr i, size := Host.layout.size a} := by rw [Host.exe_getElem?, ha]; rfl
  have h1 := Host.sizeBefore_eq_of_addrOf_eq e
  have h2 := Host.exe.sizeBefore_mono (Nat.le_succ a)
  have h3 := Host.exe.sizeBefore_mono (Nat.succ_le_of_lt h)
  have h4 : Host.exe.sizeBefore (a + 1) = Host.exe.sizeBefore a := by simp only [Nat.succ_eq_add_one] at h2 h3; omega
  grind

private theorem addrOf_ne {a b : Nat} {i j : Instr} (ha : Host.prog[a]? = some (.instr i)) (hb : Host.prog[b]? = some (.instr j))
    (h : (.instr i : Directive) ≠ .instr j) : Host.addrOf a ≠ Host.addrOf b := fun e ↦ by
  rcases Nat.lt_trichotomy a b with h1 | rfl | h1
  · exact addrOf_lt ha h1 e
  · exact h (Option.some.inj (ha.symm.trans hb))
  · exact addrOf_lt hb h1 e.symm

private theorem at_index {F : List Directive} {k e : Nat} {d : Directive} (hp : Placed F k) (h : F[e]? = some d) : Host.prog[k + e]? = some d := by
  obtain ⟨he, rfl⟩ := List.getElem?_eq_some_iff.1 h
  exact List.isInfixAt_iff_getElem?.1 hp.1 e he

/-- An instruction that is not the one at `e` in the placed `F` has another address. -/
theorem addrOf_exit {F : List Directive} {k e a : Nat} {i : Instr} (hp : Placed F k) (ha : Host.prog[a]? = some (.instr i)) (h : exitOff (.instr i) F e = true) :
    Host.addrOf a ≠ Host.addrOf (k + e) := by
  unfold exitOff at h
  split at h
  · next j hj => exact addrOf_ne ha (at_index hp hj) (of_decide_eq_true h)
  · next l hl =>
    split at h
    · next j hj =>
      have h0 : Host.layout.size (k + e) = 0 := by simp only [Kraken.Layout.size, at_index hp hl]
      have h1 := Host.addrOf_succ (at_index hp hl)
      rw [h0] at h1
      have h2 : Host.addrOf (k + (e + 1)) = Host.addrOf (k + e) := h1.trans (by simp)
      exact h2 ▸ addrOf_ne ha (at_index hp hj) (of_decide_eq_true h)
    · cases h
  · cases h

/-- **An address that is directive 75 of Prove is none of the named exits**: 23 and 67 of `cpu::prove`; 69, 112 and 118 of `prove_execution`. -/
theorem return_off {a : Int64} {kb kp ke : Nat} (h : a = Host.addrOf (kb + 75)) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code kb)
    (hk : Placed ProverX64V3Clmul.Prove.CpuProve.code kp) (he : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code ke) :
    a ∉ [Host.addrOf (kp + 23), Host.addrOf (kp + 67), Host.addrOf (ke + 69), Host.addrOf (ke + 112), Host.addrOf (ke + 118)] := by
  obtain ⟨i, h0, h1⟩ : ∃ i, ProverX64V3Clmul.Prove.LeanvmProverProve.code[75]? = some (.instr i) ∧
      ([23, 67].all (exitOff (.instr i) ProverX64V3Clmul.Prove.CpuProve.code) && [69, 112, 118].all (exitOff (.instr i) ProverX64V3Clmul.Prove.CpuProveExecution.code)) = true :=
    ⟨_, rfl, by heavy_decide⟩
  have ha := at_index hp h0
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h1
  obtain ⟨⟨a1, a2⟩, a3, a4, a5⟩ := h1
  rw [h]
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
  exact ⟨addrOf_exit hk ha a1, addrOf_exit hk ha a2, addrOf_exit he ha a3, addrOf_exit he ha a4, addrOf_exit he ha a5⟩

end

#guard_axioms return_off

end ProverAsm.Contract.Prove
