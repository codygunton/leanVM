module

public import Elf.X64.Sym.Cfg.Div
import all Kraken.X64.Semantics
import all Kraken.X64.OmniSemantics

open Kraken.X64 (Operation)

/-!
# Two instructions that the symbolic executor does not follow

- `step_tzcnt`: `tzcntq %rdx, %r12` with its zero flag, which the executor leaves unknown: it is set when the count is
  zero. The branch of a division by zero reads it.
- `step_divb_var`: `divb`, as `step_divb`, with RAX a variable of the environment.
-/

namespace NativeRustcX64.Sym

@[expose] public section

/-- `tzcntq %rdx, %r12`. -/
abbrev tzcntDir : Directive := .instr (.regular .W64 .W64 (.tzcnt (.low .r12 .W64) (.reg (.low .rdx .W64))))

/-- The state after it, for RDX the value `v`. -/
def afterTzcnt (v : Sym) (S : SState) : SState :=
  (S.setFlags ⟨none, some (.cmp .eq .W64 (.un .ctz .W64 v) (.lit 0)), none, none⟩).setReg .r12
    (some (.un .ctz .W64 v))

/-- The state after `divb`: RAX the variable `i`, the flags unknown. -/
def afterDivb (i : Nat) (S : SState) : SState := (S.setReg .rax (some (.var i))).setFlags unknownFlags

/-- RAX after `divb` of AX by the byte `b`: the remainder, then the quotient, over its low 16 bits. -/
def divbRax (rax : BitVec 64) (b : BitVec 8) : BitVec 64 :=
  rax.replaceLow (BitVec.ofNat 8 ((low .W16 rax).toNat % b.toNat) ++ BitVec.ofNat 8 ((low .W16 rax).toNat / b.toNat))

end

public section

variable [Host] {env : Env} {S : SState} {m : MachineData}

/-- **`tzcntq %rdx, %r12`.** -/
theorem step_tzcnt {k : Nat} (hk : [tzcntDir].IsInfixAt Host.prog k) (hm : Match env S m) {v : Sym}
    (hv : S.reg .rdx = some v) :
    Eventually (step1 Host.exe) (fun st => st.pc = Host.addrOf (k + 1) ∧ Match env (afterTzcnt v S) st.data)
      ⟨m, Host.addrOf k⟩ := by
  apply Host.eventually_of_interp hk
  have hr := hm.regs .rdx v hv
  simp only [Directive.interp, Instr.interp, Operation.interp, RegOrMem.interp, Kraken.Effects.All, get_low]
  intro st
  have hc : (Sym.un .ctz .W64 v).eval env = ext .W64 (low .W64 (m.regs.get64 .rdx)).ctz := by
    simp only [Sym.eval, UnOp.apply, hr]
  have h0 : ∀ y : BitVec Width.W64.bits, (low .W64 (ext .W64 y) == low .W64 (Sym.eval env (.lit 0))) = (y == 0) :=
    fun y => by simp only [low_W64, ext_W64, Sym.eval]; rfl
  generalize (low .W64 (m.regs.get64 .rdx)).ctz = y at hc ⊢
  generalize (low .W64 (m.regs.get64 .rdx) == 0) = cf
  have hS : (S.setFlags ⟨none, some (.cmp .eq .W64 (.un .ctz .W64 v) (.lit 0)), none, none⟩).setR (.low .r12 .W64)
      (.un .ctz .W64 v) = some (afterTzcnt v S) := rfl
  refine ⟨trivial, (hm.setFlags (st := ⟨cf, st.pf, st.af, y == 0, st.sf, st.of⟩) _ ?_).setR hS hc⟩
  refine ⟨(fun _ h => nomatch h), fun b h => ?_, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  cases h
  simp only [SBool.eval, CmpOp.apply, hc]
  exact (h0 y).symm

/-- **`divb r8`**, the divisor nonzero and the quotient of AX by it below `256`: RAX the variable `i`. -/
theorem step_divb_var {r : Reg64} {k : Nat} (hk : [divbDir r].IsInfixAt Host.prog k) (hm : Match env S m)
    (hb : low .W8 (m.regs.get64 r) ≠ 0)
    (hq : (low .W16 (m.regs.get64 .rax)).toNat / (low .W8 (m.regs.get64 r)).toNat < 256) {i : Nat}
    (hi : env.vars i = divbRax (m.regs.get64 .rax) (low .W8 (m.regs.get64 r))) :
    Eventually (step1 Host.exe) (fun st => st.pc = Host.addrOf (k + 1) ∧ Match env (afterDivb i S) st.data)
      ⟨m, Host.addrOf k⟩ := by
  apply Host.eventually_of_interp hk
  simp only [Directive.interp, Instr.interp, Operation.interp, RegOrMem.interp, Kraken.Effects.All, get_low]
  have hc : (low .W8 (m.regs.get64 r) == 0 ||
      (BitVec.ofNat Width.W8.bits ((low .W16 (m.regs.get64 .rax)).toNat / (low .W8 (m.regs.get64 r)).toNat)).toNat !=
      (low .W16 (m.regs.get64 .rax)).toNat / (low .W8 (m.regs.get64 r)).toNat) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq]
    exact ⟨hb, by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hq⟩
  rw [hc]
  intro st
  exact ⟨rfl, (hm.set64 .rax fun u hu ↦ by cases hu; rw [Sym.eval, hi]; rfl).setFlags _ (flagsOk_unknown st)⟩

end

end NativeRustcX64.Sym
