module

public import Elf.X64.Sym.Div
public import Elf.X64.Sym.WalkAcc
import all Kraken.X64.Semantics
import all Kraken.X64.OmniSemantics
import ProverAsm.Heavy

open Kraken.X64 (Operation)

/-!
# Unsigned division by a word of memory, with the bytes that it reads

`step_divRMAcc` is `step_divRM` (`Elf/X64/Sym/Div.lean`) within sets `Rd` and `Wr` of bytes, as `step_divAcc` is
`step_div`. A division by a word of the frame (`divq 16(%rsp)`) is a step of a claim's segment with it.
-/

namespace NativeRustcX64.Sym

public section

variable [Host] {env : Env} {S : SState} {m : MachineData}

/-- **`div` by an operand that the executor reads as `v`**, the high half of the dividend zero and the divisor nonzero:
RAX and RDX are the quotient and the remainder, variables `i` and `j` of the environment. The step reads only bytes of
the environment's regions. -/
theorem step_divRMAcc {Rd Wr : BitVec 64 → Prop} {w : Width} (hw : w = .W32 ∨ w = .W64) {o : RegOrMem w} {k : Nat}
    (hk : [(.instr (.regular .W64 w (.div o)) : Directive)].IsInfixAt Host.prog k) (hm : Match env S m)
    (hwf : env.WFRo) {v : Sym} (hv : S.readRM o = some v)
    (hRd : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) → ∀ i < n,
      Rd (b + BitVec.ofNat 64 i))
    (hWr : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) →
      r ∉ env.roRegions → ∀ i < n, Wr (b + BitVec.ofNat 64 i))
    (hrdx : low w (m.regs.get64 .rdx) = 0) (hb : low w (v.eval env) ≠ 0) {i j : Nat}
    (hq : env.vars i = udivW w (m.regs.get64 .rax) (v.eval env))
    (hrm : env.vars j = umodW w (m.regs.get64 .rax) (v.eval env)) :
    Eventually (step1Acc Rd Wr Host.exe) (fun st => st.pc = Host.addrOf (k + 1) ∧ Match env (afterDiv i j S) st.data)
      ⟨m, Host.addrOf k⟩ := by
  refine Eventually.accMono (Rd := env.Rd) (Wr := env.Wr) (Env.rd_sub hRd) (Env.wr_sub hWr) ?_
  apply Host.eventually_of_interpE hk
  have key : ∀ (q rm : BitVec 64) (st : StatusFlags),
      q = udivW w (m.regs.get64 .rax) (v.eval env) →
      rm = umodW w (m.regs.get64 .rax) (v.eval env) →
      Match env (afterDiv i j S) { m with regs := (m.regs.set64 .rax q).set64 .rdx rm, status := st } := by
    intro q rm st hq' hrm'
    exact ((hm.set64 .rax (x := q) fun u hu ↦ by cases hu; rw [Sym.eval, hq, hq']).set64 .rdx
      (x := rm) fun u hu ↦ by cases hu; rw [Sym.eval, hrm, hrm']).setFlags _ (flagsOk_unknown st)
  have hn : (low w (m.regs.get64 .rax)).toNat / (low w (v.eval env)).toNat < 2 ^ w.bits :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (low w (m.regs.get64 .rax)).isLt
  have hA := (low w (m.regs.get64 .rax)).isLt
  have hmod := Nat.lt_of_le_of_lt (Nat.mod_le _ (low w (v.eval env)).toNat) hA
  rcases hw with rfl | rfl <;>
    simp only [Directive.interp, Instr.interp, Operation.interp] <;>
    refine hm.readRM hwf hv _ ?_ <;>
    simp only [get_low, hrdx]
  all_goals
    rw [ite_eq_right (by simp; exact ⟨hb, by simpa [Width.bits] using hn⟩)]
    intro st
    refine ⟨rfl, key _ _ st ?_ ?_⟩
  all_goals
    apply BitVec.eq_of_toNat_eq
    simp [udivW, umodW, Width.bits] at hn hA hmod ⊢
    first | rw [Nat.mod_eq_of_lt hn] | rw [Nat.mod_eq_of_lt hmod] | skip

end

#guard_axioms step_divRMAcc

end NativeRustcX64.Sym
