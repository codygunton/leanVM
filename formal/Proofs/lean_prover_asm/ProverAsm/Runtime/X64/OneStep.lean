module

public import Elf.X64.Sym.Sound
import all Kraken.X64.Semantics
import all Kraken.X64.OmniSemantics
import ProverAsm.Heavy

/-!
# One instruction is one step

`exec_sound` gives a run of the machine. A statement that names the state before one instruction and the one after it needs the step itself: `step1_op`, and `step1_at` for a directive of placed code. An instruction has at least one byte, so at its address the
machine runs it and not the next one.
-/

namespace NativeRustcX64.Sym

open Kraken.X64 (Operation)

public section

/-- **A scalar instruction that the symbolic executor runs is one step of the machine.** -/
theorem step1_op [Host] {env : Env} {S S' : SState} {x : Exit} {m : MachineData} {w : Width} {op : Operation w} {k : Nat}
    (hd : Host.prog[k]? = some (.instr (.regular .W64 w op))) (hwf : env.WFRo) (hm : Match env S m)
    (h : stepOp op S = some (S', x)) (hret : ∀ l, x = .call l → env.ret = (Host.addrOf (k + 1)).toBitVec) :
    step1 Host.exe ⟨m, Host.addrOf k⟩ (fun st => Match env S' st.data ∧ PcOk env x (Host.addrOf (k + 1)) st) := by
  have hz : 0 < Host.layout.size k := by
    have := Host.layout.instrSize_pos k
    simpa [Kraken.Layout.size, hd] using this
  have hsucc := Host.addrOf_succ hd
  have hs := (stepOp_ok op S S' x m ⟨Host.addrOf k, Host.addrOf (k + 1)⟩ hwf hm h hret).all
  unfold step1 Executable.step
  dsimp only
  rw [show Host.exe = Host.prog.toExecutable from rfl,
    Directives.interp_directivesAtAddress_of_zeroSizePrefix (p := Host.prog) (Host.directivesAtAddress_addrOf hd hz)]
  simp only [Directives.interp, hsucc] at hs ⊢
  exact hs

/-- The symbolic executor on directive `i` of `F`, where it is a scalar instruction. -/
@[expose] def stepAt (F : List Directive) (i : Nat) (S : SState) : Option (SState × Exit) :=
  match F[i]? with
  | some (.instr (.regular .W64 _ op)) => stepOp op S
  | _ => none

/-- **Directive `i` of placed code is one step of the machine** (`step1_op`). -/
theorem step1_at [Host] {F : List Directive} {k i : Nat} (hp : Placed F k) {env : Env} {S S' : SState} {x : Exit}
    {st : MachineState} (hwf : env.WFRo) (hm : Match env S st.data) (hpc : st.pc = Host.addrOf (k + i)) (h : stepAt F i S = some (S', x))
    (hret : ∀ l, x = .call l → env.ret = (Host.addrOf (k + i + 1)).toBitVec) :
    step1 Host.exe st (fun e => Match env S' e.data ∧ PcOk env x (Host.addrOf (k + i + 1)) e) := by
  obtain ⟨m, pc⟩ := st
  change pc = _ at hpc
  subst hpc
  unfold stepAt at h
  split at h
  · rename_i w op hd
    have hi := (List.getElem?_eq_some_iff.mp hd).1
    exact step1_op ((List.isInfixAt_iff_getElem?.mp hp.1 i hi).trans (hd ▸ (List.getElem?_eq_getElem hi).symm)) hwf hm h hret
  · cases h

end

end NativeRustcX64.Sym

#guard_axioms NativeRustcX64.Sym.step1_at
