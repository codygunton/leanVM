module

public import ProverX64V3Clmul.Execute.Pop
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteWalkNext
public meta import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteWalkNext
public meta import Elf.X64.Sym.WalkCmd

/-!
# `walk`'s cells of a range (x86-64)

`<GenericShunt<Map<Range<u32>, walk::<Mem>::{closure#22}>, Result<Infallible, ExecError>> as
Iterator>::next`, ingested as `ProverX64V3Clmul.Execute.ExecuteWalkNext`: the next cell of a run
of cells from a base cell, which `walk` collects. The closure maps `i` to the cell `base + i`, an
error when it lies past the address space (`MAX_CELLS`, `2^28` cells); the shunt stores an error
in its residual and ends.

The iterator at RDI is 32 bytes: the closure's two captured references at `0` and `8` (`8`: the
base cell, a `u32`), the range's start and end (`u32`s at `16` and `20`), and the residual's
reference at `24`. The result is an `Option<u32>`: its tag in EAX, the cell in EDX.

The contract is the success path, which the executor takes on a valid input: the next cell, if
the range has one, lies in the address space (`NextPre.inSpace`). The error path builds the error
through `ExecError::new` (and `alloc::fmt::format_inner`); the walk shows it unreachable from the
precondition. `next_spec`: an exhausted range gives `None`; otherwise `Some (base + start)`, and
the start advances (`NextPost`).
-/

namespace ProverX64V3Clmul.Execute.WalkNext

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Calib
open ProverX64V3Clmul.Execute.ExecuteWalkNext ProverX64V3Clmul.Execute.Word
open ProverX64V3Clmul.Execute.Pop (wordAt_of_write)

@[expose] public section

/-- The function's frame: four pushes and 184 bytes of locals. -/
def nextFrame : Nat := 216

/-- The number of cells, `MAX_CELLS` (`execute.rs`). -/
def maxCells : Nat := 268435456

/-- The base cell's address: the closure's second capture. -/
def baseAddr (m : MachineData) : BitVec 64 := BitVec.ofNat 64 (wordOf m.dmem (reg m .rdi + 8#64) 8)

/-- The base cell. -/
def baseOf (m : MachineData) : Nat := wordOf m.dmem (baseAddr m) 4

/-- The range's start. -/
def startOf (m : MachineData) : Nat := wordOf m.dmem (reg m .rdi + 16#64) 4

/-- The range's end. -/
def endOf (m : MachineData) : Nat := wordOf m.dmem (reg m .rdi + 20#64) 4

/-- **The precondition, its success path**: the stack of the frame and the return address; the
iterator's 32 bytes and the base cell's 4 data memory that does not wrap, apart from each other and
from the frame; the next cell, if the range has one, in the address space. -/
structure NextPre (m : MachineData) : Prop where
  stack : StackOk m nextFrame
  self : Mapped m.dmem (reg m .rdi) 32
  selfNoWrap : NoWrap (reg m .rdi) 32
  base : Mapped m.dmem (baseAddr m) 4
  baseNoWrap : NoWrap (baseAddr m) 4
  selfFrame : Apart (reg m .rdi) 32 (stackBelow m nextFrame) (nextFrame + 8)
  baseFrame : Apart (baseAddr m) 4 (stackBelow m nextFrame) (nextFrame + 8)
  selfBase : Apart (reg m .rdi) 32 (baseAddr m) 4
  inSpace : startOf m < endOf m → baseOf m + startOf m < maxCells

/-- **The postcondition**: `None` (RAX `0`) for an exhausted range; otherwise `Some` (RAX `1`) of the
cell `base + start` (RDX), and the start one more; memory otherwise the same but the frame; the
callee-saved registers kept. -/
def NextPost (m m' : MachineData) : Prop :=
  (endOf m ≤ startOf m → reg m' .rax = 0#64) ∧
    (startOf m < endOf m → reg m' .rax = 1#64 ∧
      reg m' .rdx = BitVec.ofNat 64 (baseOf m + startOf m) ∧
      WordAt m'.dmem (reg m .rdi + 16#64) 4 (startOf m + 1)) ∧
    SameOutside m.dmem m'.dmem (fun p ↦ InRange (stackBelow m nextFrame) nextFrame p ∨
      InRange (reg m .rdi + 16#64) 4 p) ∧
    Saved m m'

/-- The entry: region 0 the frame and the return address, 1 the iterator, 2 the base cell,
read-only. -/
def nextS : SState :=
  initRo [2] [224, 32, 4] [(.rsp, .ptr 0 216), (.rdi, .ptr 1 0)] [] [] [(.load 1 8 8, 2, 0)]

end

set_option Elab.async false

sym_walk wNext := run code (jumpTable code) [] 0 nextS

public section

/-! ## The walk's leaves -/

theorem none_regs : wNext.S0.mem = [] ∧ wNext.S0.reg .rsp = some (.ptr 0 ((nextFrame + 8 : Nat) : Int)) ∧
    wNext.S0.reg .rax = some (.lit 0) := by decide +kernel
theorem none_keeps : keeps nextS wNext.S0 = true := by decide +kernel

/-- The success leaf's writes: the start, and the pushes. -/
theorem some_mem : wNext.S2.mem =
    [⟨1, 16, 4, .un .trunc .W32 (.bin .add .W64 (.load 1 16 4) (.lit 1))⟩, ⟨0, 184, 8, .reg .rbx⟩,
      ⟨0, 192, 8, .reg .r12⟩, ⟨0, 200, 8, .reg .r14⟩, ⟨0, 208, 8, .reg .r15⟩] := by decide +kernel
theorem some_regs : wNext.S2.reg .rsp = some (.ptr 0 ((nextFrame + 8 : Nat) : Int)) ∧
    wNext.S2.reg .rax = some (.lit 1) ∧
    wNext.S2.reg .rdx = some (.bin .add .W64 (.load 1 16 4) (.load 2 0 4)) := by decide +kernel
theorem some_keeps : keeps nextS wNext.S2 = true := by decide +kernel

/-- A 32-bit truncation of a number below `2 ^ 32`. -/
theorem trunc32_ofNat {x : Nat} (hx : x < 2 ^ 32) :
    UnOp.apply .trunc .W32 (BitVec.ofNat 64 x) = BitVec.ofNat 64 x := by
  apply BitVec.eq_of_toNat_eq
  have h64 : x < 2 ^ 64 := by omega
  simp only [UnOp.apply, ext, low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt h64, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt h64]

/-- A 4-byte word is below `2 ^ 32`. -/
theorem wordOf4_lt (d : DataMem) (a : BitVec 64) : wordOf d a 4 < 2 ^ 32 := by
  rw [ProverAsm.Runtime.LibcWitness.wordOf_eq_ofBytes]
  have := natOfBytes_lt
    ((List.range 4).map fun i => (d.get? (a + BitVec.ofNat 64 i)).getD 0)
  simpa using this

end

/-! ## The contract -/

section
variable [Host] {k : Nat}

/-- **The next cell** of the range, on the success path. -/
public theorem next_spec (hp : Placed code k) : Spec (Kraken.label! entryLabel) NextPre NextPost := by
  intro m h
  rw [hp.label entry_at, show entryOffset = 0 by decide +kernel]
  let env : Env := { frameEnv m m nextFrame [(reg m .rdi, 32), (baseAddr m, 4)] with roRegions := [2] }
  have hwf : env.WFRo := by
    refine (Env.wf_of (env := env) ⟨⟨h.stack.2.2, frame_noWrap h.stack⟩, ⟨h.self, h.selfNoWrap⟩,
      ⟨h.base, h.baseNoWrap⟩, trivial⟩ ?_).toWFRo
    simp only [env, frameEnv, Env.ofMachine, List.pairwise_cons, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, false_imp_iff,
      implies_true]
    exact ⟨⟨h.selfFrame.symm, h.baseFrame.symm⟩, h.selfBase⟩
  have hs : env.load 1 16 4 = BitVec.ofNat 64 (startOf m) := ProverX64V3Clmul.Pool.load_eq_wordOf env 1 16
  have he : env.load 1 20 4 = BitVec.ofNat 64 (endOf m) := ProverX64V3Clmul.Pool.load_eq_wordOf env 1 20
  have hb : env.load 2 0 4 = BitVec.ofNat 64 (baseOf m) := by
    rw [ProverX64V3Clmul.Pool.load_eq_wordOf]
    show BitVec.ofNat 64 (wordOf m.dmem (baseAddr m + BitVec.ofNat 64 0) 4) = _
    rw [add_ofNat_zero']
    rfl
  have hslt := wordOf4_lt m.dmem (reg m .rdi + 16#64)
  have helt := wordOf4_lt m.dmem (reg m .rdi + 20#64)
  have hblt := wordOf4_lt m.dmem (baseAddr m)
  change startOf m < 2 ^ 32 at hslt
  change endOf m < 2 ^ 32 at helt
  change baseOf m < 2 ^ 32 at hblt
  have hm0 : Match env nextS m := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨?_, (add_ofInt_zero' _).symm, trivial⟩ trivial
      trivial ⟨?_, trivial⟩
    · exact ((frame_rsp (m0 := m) (m := m) nextFrame 0).trans (BitVec.add_zero _)).symm
    · show env.load 1 8 8 = baseAddr m + BitVec.ofInt 64 0
      rw [ProverX64V3Clmul.Pool.load_eq_wordOf, add_ofInt_zero']
      rfl
  -- The range's test: `start < end`, in 32 bits.
  have hlt : (SBool.cmp .ult .W32 (.load 1 16 4) (.load 1 20 4)).eval env = decide (startOf m < endOf m) := by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, hs, he, BitVec.ult, low, Width.bits,
      BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show startOf m < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show endOf m < 2 ^ 64 by omega), Nat.mod_eq_of_lt hslt, Nat.mod_eq_of_lt helt]
  have hnlt : (SBool.cmp .ult .W32 (.load 1 16 4) (.load 1 20 4)).not.eval env =
      !decide (startOf m < endOf m) := by
    show (!_) = _
    rw [hlt]
  -- The cell.
  have hcell : (Sym.bin .add .W64 (.load 1 16 4) (.load 2 0 4)).eval env =
      BitVec.ofNat 64 (baseOf m + startOf m) := by
    simp only [Sym.eval, hs, hb, add64_eval]
    rw [← BitVec.ofNat_add, Nat.add_comm]
  have hcl : baseOf m + startOf m < 2 ^ 64 := by omega
  refine walk_then hp wNext hwf ⟨trivial, trivial, trivial, trivial⟩ rfl hm0 ⟨?_, ?_, ?_, trivial⟩
  · -- The range exhausted: `None`.
    rintro st ⟨hm, ⟨hc, -⟩, hpc⟩
    obtain ⟨hmem, hrsp, hrax⟩ := none_regs
    have hc : ¬ startOf m < endOf m := by
      rw [hnlt] at hc
      simpa using hc
    obtain ⟨hret, hrsp'⟩ := ret_done h.stack hm hrsp hpc
    have hd : st.data.dmem = m.dmem := hm.dmem_eq_ro hwf hmem
    refine .done _ ⟨hret, hrsp', fun _ ↦ hm.regs .rax _ hrax, fun h' ↦ absurd h' hc,
      fun p _ ↦ by rw [hd], saved_ro hm0 hm hwf rfl none_keeps⟩
  · -- Past the address space: unreachable.
    rintro st ⟨-, ⟨hc, hc', -⟩, -⟩
    exfalso
    have hc' : startOf m < endOf m := by
      rw [hnlt] at hc'
      simpa using hc'
    have := h.inSpace hc'
    have hu : (SBool.cmp .ult .W64 (.bin .add .W64 (.load 1 16 4) (.load 2 0 4)) (.lit 268435455)).eval env =
        decide (baseOf m + startOf m < 268435455) := by
      show (BitVec.ult (BitVec.setWidth 64 _) (BitVec.setWidth 64 _)) = _
      rw [hcell, BitVec.setWidth_eq, BitVec.setWidth_eq, Bool.eq_iff_iff, BitVec.ult,
        decide_eq_true_iff, decide_eq_true_iff]
      show (BitVec.ofNat 64 (baseOf m + startOf m)).toNat < (BitVec.ofNat 64 268435455).toNat ↔ _
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcl, Nat.mod_eq_of_lt (by norm_num)]
    have hq : (SBool.cmp .eq .W64 (.bin .add .W64 (.load 1 16 4) (.load 2 0 4)) (.lit 268435455)).eval env =
        decide (baseOf m + startOf m = 268435455) := by
      show (BitVec.setWidth 64 _ == BitVec.setWidth 64 _) = _
      rw [hcell, BitVec.setWidth_eq, BitVec.setWidth_eq, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
      exact ofNat_inj hcl (by norm_num)
    have hc2 : (!decide (baseOf m + startOf m < 268435455) && !decide (baseOf m + startOf m = 268435455)) =
        true := by
      rw [← hu, ← hq]
      exact hc
    unfold maxCells at this
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hc2
    omega
  · -- The next cell.
    rintro st ⟨hm, ⟨-, hc, -⟩, hpc⟩
    have hc : startOf m < endOf m := by
      rw [hnlt] at hc
      simpa using hc
    obtain ⟨hrsp, hrax, hrdx⟩ := some_regs
    obtain ⟨hret, hrsp'⟩ := ret_done h.stack hm hrsp hpc
    have hs1 : startOf m + 1 < 2 ^ 32 := by omega
    have hadd : (Sym.bin .add .W64 (.load 1 16 4) (.lit 1)).eval env = BitVec.ofNat 64 (startOf m + 1) := by
      show BinOp.apply .add .W64 (env.load 1 16 4) (BitVec.ofNat 64 1) = _
      rw [hs, add64_eval, ← BitVec.ofNat_add]
    have htr : (Sym.un .trunc .W32 (.bin .add .W64 (.load 1 16 4) (.lit 1))).eval env =
        BitVec.ofNat 64 (startOf m + 1) := by
      show UnOp.apply .trunc .W32 ((Sym.bin .add .W64 (.load 1 16 4) (.lit 1)).eval env) = _
      rw [hadd]
      exact trunc32_ofNat hs1
    refine .done _ ⟨hret, hrsp', fun h' ↦ absurd hc (by omega), fun _ ↦
      ⟨hm.regs .rax _ hrax, (hm.regs .rdx _ hrdx).trans hcell, ?_⟩, ?_,
      saved_ro hm0 hm hwf rfl some_keeps⟩
    · have := hm.bytesAt_write (r := 1) (o := 16) (n := 4)
        (v := .un .trunc .W32 (.bin .add .W64 (.load 1 16 4) (.lit 1))) rfl (by decide) fun i hi ↦ by
          rw [some_mem]; interval_cases i <;> rfl
      rw [htr] at this
      have hw := wordAt_of_write this (by rw [BitVec.toNat_ofNat]; omega)
      rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hw
    · intro p hp
      refine hm.get?_mem0_ro hwf fun hwr ↦ hp ?_
      obtain ⟨w, hwm, b, sz, hb', h1, h2⟩ := hwr
      have hfr := frame_noWrap h.stack
      have hsn := h.selfNoWrap
      unfold NoWrap at hfr hsn
      rw [some_mem] at hwm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hwm
      rcases hwm with rfl | rfl | rfl | rfl | rfl <;>
        simp only [env, frameEnv, Env.ofMachine, List.getElem?_cons_succ,
          List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb' <;>
        obtain ⟨rfl, rfl⟩ := hb' <;> dsimp only at h1 h2
      · refine .inr ((inRange_iff ?_).2 ⟨?_, ?_⟩) <;>
          rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
            toNat_add_ofNat _ _ (by omega)] <;> omega
      all_goals
        unfold nextFrame at h1 h2 hfr ⊢
        exact .inl ((inRange_iff (by omega)).2 ⟨by omega, by omega⟩)

end

/-- info: 'ProverX64V3Clmul.Execute.WalkNext.next_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms next_spec

end ProverX64V3Clmul.Execute.WalkNext
