module

public import ProverX64V3Clmul.KeccakGkr.DropSkipBlock
public meta import ProverX64V3Clmul.KeccakGkr.DropSkipBlock
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecutePlanPlan
public meta import Bridge.ProverX64V3Clmul.Code.Execute.ExecutePlanPlan

/-!
# The drop of a `Plan` (x86-64)

`core::ptr::drop_glue::<cpu::execute::Plan>`, ingested as `ProverX64V3Clmul.Execute.ExecutePlanPlan`.
`Plan`'s owning fields (`execute.rs`) are its three `Vec`s, `at`, `lists` and `streams`, which
rustc places end to end at byte `0`; its other fields are a reference and a `bool`. Its drop is the
three vectors' (`KeccakGkr.DropSkipBlock`) at offset `0`: `planCode`, and `plan_drop_spec`.
-/

namespace ProverX64V3Clmul.Execute.DropPlan

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Execute.ExecutePlanPlan ProverX64V3Clmul.KeccakGkr.DropSkipBlock

set_option Elab.async false

sym_part p0 := exec b0 (entryS 0)
sym_part p1 := exec b1 (midS 0)
sym_part p2 := exec b2 (midS 0)
sym_part p3 := exec b3 (midS 0)
sym_part p4 := exec b4 (midS 0)
sym_part p5 := exec b5 (midS 0)
sym_part p6 := exec b6 (midS 0)

public section

theorem p0_exit : p0.exit = .cond (capZero 0) label_2 := by decide +kernel
theorem p0_mem : p0.out.mem = [⟨0, 8, 8, .reg .rbx⟩] := by decide +kernel
theorem p0_regs : p0.out.reg .rsp = some (.ptr 0 8) ∧ p0.out.reg .rbx = some (.ptr 1 (-((0 : Nat) : Int))) ∧
    ∀ r ∈ [Reg64.rbp, .r12, .r13, .r14, .r15], p0.out.reg r = some (.reg r) := by decide +kernel

theorem p1_exit : p1.exit = .call "free" := by decide +kernel
theorem p1_mem : p1.out.mem = [⟨0, 0, 8, .retAddr⟩] := by decide +kernel
theorem p1_regs : p1.out.reg .rsp = some (.ptr 0 0) ∧ p1.out.reg .rdi = some (.load 1 8 8) :=
  by decide +kernel
theorem p1_keeps : keeps (midS 0) p1.out = true := by decide +kernel

theorem p2_exit : p2.exit = .cond (capZero 24) label_4 := by decide +kernel
theorem p2_mem : p2.out.mem = [] := by decide +kernel
theorem p2_rsp : p2.out.reg .rsp = some (.ptr 0 8) := by decide +kernel
theorem p2_keeps : keeps (midS 0) p2.out = true := by decide +kernel

theorem p3_exit : p3.exit = .call "free" := by decide +kernel
theorem p3_mem : p3.out.mem = [⟨0, 0, 8, .retAddr⟩] := by decide +kernel
theorem p3_regs : p3.out.reg .rsp = some (.ptr 0 0) ∧ p3.out.reg .rdi = some (.load 1 32 8) :=
  by decide +kernel
theorem p3_keeps : keeps (midS 0) p3.out = true := by decide +kernel

theorem p4_exit : p4.exit = .cond (capZero 48) label_5 := by decide +kernel
theorem p4_mem : p4.out.mem = [] := by decide +kernel
theorem p4_rsp : p4.out.reg .rsp = some (.ptr 0 8) := by decide +kernel
theorem p4_keeps : keeps (midS 0) p4.out = true := by decide +kernel

theorem p5_exit : p5.exit = .jump "free" := by decide +kernel
theorem p5_mem : p5.out.mem = [] := by decide +kernel
theorem p5_regs : p5.out.reg .rsp = some (.ptr 0 ((16 + 0 : Nat) : Int)) ∧
    p5.out.reg .rdi = some (.load 1 56 8) ∧ p5.out.reg .rbx = some (.load 0 8 8) ∧
    ∀ r ∈ [Reg64.rbp, .r12, .r13, .r14, .r15], p5.out.reg r = some (.reg r) := by decide +kernel

theorem p6_exit : p6.exit = .ret (.load 0 16 8) := by decide +kernel
theorem p6_mem : p6.out.mem = [] := by decide +kernel
theorem p6_regs : p6.out.reg .rsp = some (.ptr 0 ((16 + 8 : Nat) : Int)) ∧
    p6.out.reg .rbx = some (.load 0 8 8) ∧
    ∀ r ∈ [Reg64.rbp, .r12, .r13, .r14, .r15], p6.out.reg r = some (.reg r) := by decide +kernel

theorem entry_eq : entryOffset = b0Offset := by decide +kernel
theorem label_2_eq : label_2Offset = b2Offset := by decide +kernel
theorem label_4_eq : label_4Offset = b4Offset := by decide +kernel
theorem label_5_eq : label_5Offset = b6Offset := by decide +kernel

/-- `Plan`'s drop, its vectors at byte `0`. -/
def planCode : Code 0 where
  code := code
  entry := entryLabel
  l2 := label_2
  l4 := label_4
  l5 := label_5
  b0 := b0
  b1 := b1
  b2 := b2
  b3 := b3
  b4 := b4
  b5 := b5
  b6 := b6
  o0 := b0Offset
  o1 := b1Offset
  o2 := b2Offset
  o3 := b3Offset
  o4 := b4Offset
  o5 := b5Offset
  o6 := b6Offset
  in0 := b0_in_code
  in1 := b1_in_code
  in2 := b2_in_code
  in3 := b3_in_code
  in4 := b4_in_code
  in5 := b5_in_code
  in6 := b6_in_code
  ne0 := List.cons_ne_nil _ _
  ne1 := List.cons_ne_nil _ _
  ne2 := List.cons_ne_nil _ _
  ne3 := List.cons_ne_nil _ _
  ne4 := List.cons_ne_nil _ _
  ne5 := List.cons_ne_nil _ _
  ne6 := List.cons_ne_nil _ _
  n0 := b0_next
  n1 := b1_next
  n2 := b2_next
  n3 := b3_next
  n4 := b4_next
  entry_at := entry_eq ▸ entry_at
  l2_at := label_2_eq ▸ label_2_at
  l4_at := label_4_eq ▸ label_4_at
  l5_at := label_5_eq ▸ label_5_at
  s0 := p0.out
  s1 := p1.out
  s2 := p2.out
  s3 := p3.out
  s4 := p4.out
  s5 := p5.out
  s6 := p6.out
  x0 := p0_exit ▸ p0.run
  x1 := p1_exit ▸ p1.run
  x2 := p2_exit ▸ p2.run
  x3 := p3_exit ▸ p3.run
  x4 := p4_exit ▸ p4.run
  x5 := p5_exit ▸ p5.run
  x6 := p6_exit ▸ p6.run
  mem0 := p0_mem
  regs0 := p0_regs
  mem1 := p1_mem
  regs1 := p1_regs
  keeps1 := p1_keeps
  mem2 := p2_mem
  rsp2 := p2_rsp
  keeps2 := p2_keeps
  mem3 := p3_mem
  regs3 := p3_regs
  keeps3 := p3_keeps
  mem4 := p4_mem
  rsp4 := p4_rsp
  keeps4 := p4_keeps
  mem5 := p5_mem
  regs5 := p5_regs
  mem6 := p6_mem
  regs6 := p6_regs

/-- **The drop of a `Plan` meets its contract**, using `free`'s (`FreeSpec`): its three vectors at
byte `0`. -/
theorem plan_drop_spec [Host] {k : Nat} {rt : Runtime} {S : Nat} {v1 v2 v3 : VecBuf}
    (hp : Placed code k) (hdk : DfKept) (hfree : FreeSpec rt S) (σ : RtState) :
    Spec (Kraken.label! entryLabel) (DropPre 0 rt S σ v1 v2 v3) (DropPost rt S σ v1 v2 v3) :=
  drop_spec planCode hp hdk hfree σ

end

/-- info: 'ProverX64V3Clmul.Execute.DropPlan.plan_drop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms plan_drop_spec

end ProverX64V3Clmul.Execute.DropPlan
