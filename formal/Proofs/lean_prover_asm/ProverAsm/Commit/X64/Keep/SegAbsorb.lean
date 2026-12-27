module

public import ProverAsm.Commit.X64.Absorb.ASpec
public import ProverAsm.Commit.X64.Keep.Sink
public import ProverAsm.Commit.X64.Keep.SegComplete
public import Elf.X64.Sym.Cfg.InstrAt

/-!
# The sink call's atomic accesses


The atomic accesses of a sink call (the pool's `AtomicAt`): at `absorb`'s `cX` the instruction is an `xchg` of a byte
with memory at the flag (`xchg_atomic`, region `3`, ghost `29`), at `complete`'s `cX` a `lock`-prefixed
read-modify-write of a word at the counter (`xadd_atomic`, region `3`, ghost `39`).
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Keccak
open ProverAsm.Model.Merkle ProverAsm.Contract.Commit.Merkle
open ProverAsm.Commit.X64.Absorb (AbsorbPreW Xa Xn PX PS PC IntoComplete)
open ProverAsm.Commit.X64.Finish (AtF)
open LeanVM.Parameters

@[expose] public section

section
variable [Host] {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {s : MachineState}

/-- **`absorb`'s claim is an atomic access to the block's flag**: at `cX`, `absorb` placed at `ka`, the machine is
at an `xchg` of a byte with the memory at the flag (ghost `29`). -/
theorem xchg_atomic {ka : Nat} (hpa : Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    {rel : Option (BitVec 64 → Prop)}
    (hA : At2 ka m0 fsz Out H Absorb.cX P g s rel) :
    ∃ k' sz e r, Host.exe.program[k']? =
        some { directive := .instr (.regular .W64 .W8 (.xchg (.mem e) r)), size := sz } ∧ 0 < sz ∧
      Host.exe.addrOf k' = s.pc ∧
      (e.interp (address_size := ⟨.W64⟩) s.data.regs ⟨Host.exe.addrOf k', Host.exe.addrOf (k' + 1)⟩).zeroExtend 64 =
        g 29 := by
  obtain ⟨e, r, hi, hx⟩ : ∃ e r, ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code[Absorb.cX.i]? =
      some (.instr (.regular .W64 .W8 (.xchg (.mem e) r))) ∧
      Absorb.cX.S.addr e = some (.bin .add .W64 (.var 26) (.var 27)) := ⟨_, _, rfl, rfl⟩
  obtain ⟨k', sz, h1, h2, h3, h4⟩ := hA.instrAddr hpa hi hx
  refine ⟨k', sz, e, r, h1, h2, h3, h4.trans ?_⟩
  have hal := hA.m.aliases (.bin .add .W64 (.var 26) (.var 27)) 3 0 rfl
  rw [Env.base_eq (show (Absorb.cX.envAt ka g s.data).regions[3]? = some (g 29, 1) from rfl),
    show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] at hal
  exact hal

/-- **`complete`'s arrival is an atomic access to the unit's counter**: at `cX`, `complete` placed at `kq`, the
machine is at a `lock`-prefixed read-modify-write of the word at the counter (ghost `39`). -/
theorem xadd_atomic {kq : Nat} (hpq : Placed ProverX64V3Clmul.Commit.MerkleBuilderComplete.code kq)
    (hA : At2 kq m0 fsz Out H Complete.cX P g s) :
    ∃ k' sz o e, Host.exe.program[k']? =
        some { directive := .instr (.regular .W64 .W64 (.lock o e)), size := sz } ∧ 0 < sz ∧
      Host.exe.addrOf k' = s.pc ∧
      (e.interp (address_size := ⟨.W64⟩) s.data.regs ⟨Host.exe.addrOf k', Host.exe.addrOf (k' + 1)⟩).zeroExtend 64 =
        g 39 := by
  obtain ⟨o, e, hi, hx⟩ : ∃ o e, ProverX64V3Clmul.Commit.MerkleBuilderComplete.code[Complete.cX.i]? =
      some (.instr (.regular .W64 .W64 (.lock o e))) ∧
      Complete.cX.S.addr e = some (.bin .add .W64 (.var 37) (.bin .mul .W64 (.var 40) (.lit 8))) :=
    ⟨_, _, rfl, rfl⟩
  obtain ⟨k', sz, h1, h2, h3, h4⟩ := hA.instrAddr hpq hi hx
  refine ⟨k', sz, o, e, h1, h2, h3, h4.trans ?_⟩
  have hal := hA.m.aliases (.bin .add .W64 (.var 37) (.bin .mul .W64 (.var 40) (.lit 8))) 3 0 rfl
  rw [Env.base_eq (show (Complete.cX.envAt kq g s.data).regions[3]? = some (g 39, 8) from rfl),
    show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] at hal
  exact hal

end

end

#guard_axioms xchg_atomic
#guard_axioms xadd_atomic

end ProverAsm.Commit.X64.Keep
