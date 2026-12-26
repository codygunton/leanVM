module

public import ProverAsm.Runtime.X64.Topology.Str.Kit
public meta import ProverAsm.Runtime.X64.Topology.Str.Kit
public import Bridge.ProverAsm.Statement.Runtime.Libc
public import Bridge.ProverX64V3Clmul.Code.Runtime.IsInterrupted
public meta import Bridge.ProverX64V3Clmul.Code.Runtime.IsInterrupted
public import Elf.X64.Sym.ReplaceLow
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
import all Kraken.X64.Semantics

/-!
# `is_interrupted`, as std's read loops call it

std repeats a read that fails with `EINTR`. It asks `std::sys::io::error::unix::is_interrupted` through the table in
`OS_FUNCTIONS`. `intr_ok`: AL is whether EDI is `4`, and the call changes nothing else. `zero8`: the test of AL.
-/

namespace ProverAsm.Runtime.Topo.Read

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open NativeRustcX64.Sym hiding toNat_sub_of_le

set_option Elab.async false

sym_walk wIntr := run ProverX64V3Clmul.Runtime.IsInterrupted.code
  ProverX64V3Clmul.Runtime.IsInterrupted.jumpTargets [] 0 (roCut [8] [(.rsp, .ptr 0 0)])

public section

/-- A byte test, `test %al, %al`. -/
theorem zero8 [Kraken.Labels] {env : Env} {a : Sym} : (SBool.cmp .eq .W8 (.bin .and .W8 a a) (.lit 0)).eval env =
    decide ((a.eval env).setWidth 8 = 0#8) := by
  have h : (((a.eval env).setWidth 8 &&& (a.eval env).setWidth 8).setWidth 64).setWidth 8 =
      (a.eval env).setWidth 8 := by
    rw [BitVec.and_self]
    exact BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_setWidth]; omega)
  have h' : (SBool.cmp .eq .W8 (.bin .and .W8 a a) (.lit 0)).eval env =
      (((((a.eval env).setWidth 8 &&& (a.eval env).setWidth 8).setWidth 64).setWidth 8) == (0#64).setWidth 8) := rfl
  rw [h', h, Bool.eq_iff_iff]
  simp

/-- A register's low half, sign-extended, kept and cut again. -/
theorem low_sext (x : BitVec 64) :
    ((((((x.setWidth 32).signExtend 64).setWidth 64).setWidth 32).setWidth 64).setWidth 32) = x.setWidth 32 := by
  rw [BitVec.setWidth_eq]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, hi, decide_true, Bool.true_and,
    show i < 64 by omega, ite_true]

/-- **`is_interrupted`**: AL is whether EDI is `EINTR`; it changes no memory and no other register but the flags. -/
theorem intr_ok [Host] {k : Nat} (hp : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.IsInterrupted.code k) {st : MachineState}
    (hpc : st.pc = Kraken.label! hrkIsInterrupted) (hs : StackOk st.data 0) {Q : MachineState → Prop}
    (cont : ∀ st', st'.pc = retOf st.data → rspOf st'.data = rspOf st.data + 8#64 → st'.data.dmem = st.data.dmem →
      (∀ r, r ≠ .rsp → r ≠ .rax → reg st'.data r = reg st.data r) → st'.data.df = st.data.df →
      ((reg st'.data .rax).setWidth 8 = 0#8 ↔ (reg st.data .rdi).setWidth 32 ≠ 4#32) →
      Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  obtain ⟨hmap, hw⟩ := ret_word hs
  refine ro_walk (rs := [(rspOf st.data, 8)]) hp wIntr (fun r hr ↦ ?_)
    (ro_match rfl ⟨(BitVec.add_zero _).symm, trivial⟩ trivial trivial trivial fun _ h ↦ nomatch h)
    (hpc.trans (hp.label (j := 0) rfl)) rfl ⟨fun st' hm _ hpc' hd ↦ ?_, trivial⟩
  · rw [List.mem_singleton] at hr
    subst hr
    exact ⟨hmap, hs.2.1⟩
  refine cont st' (ret_pc (Rs := []) (o := 0) (n := 8) (b := rspOf st.data) ?_ hpc') (hm.regs .rsp _ rfl) hd
    (fun r h1 h2 ↦ ?_) hm.df ?_
  · rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact hw
  · cases r <;> first
      | exact absurd rfl h1
      | exact absurd rfl h2
      | exact regK hm _
  · have e : reg st'.data .rax = (reg st.data .rax).replaceLow
        ((if ((reg st.data .rdi).setWidth 32 == 4#32) = true then 1#64 else 0#64).setWidth 8 : BitVec 8) :=
      hm.regs .rax _ rfl
    rw [e, setWidth_replaceLow]
    split
    · next hd => exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd (beq_iff_eq.mp hd) h⟩
    · next hd => exact ⟨fun _ h ↦ hd (beq_iff_eq.mpr h), fun _ ↦ rfl⟩

end

end ProverAsm.Runtime.Topo.Read
