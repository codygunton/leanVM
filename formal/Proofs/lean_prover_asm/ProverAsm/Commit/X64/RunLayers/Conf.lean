module

public import ProverAsm.Commit.X64.RunLayers.Kit
public import Elf.X64.Sym.Cfg.Acc

/-!
# What the closures of `run_layers` share: the bytes that a closure uses

The closures' proofs hold for each step relation `tr` that has the steps within the closure's bytes. `Conf` says which
bytes these are: the closure may read and write its block and the stack, and read its read-only regions and the source's
block. `TwR` and `McR` are the contracts of the two functions that a closure calls, for `tr`, from a state whose
arguments and stack are bytes of the closure.

`step1` is such a relation (`Conf.all`, `twR_all`, `mcR_all`).
-/

namespace ProverAsm.Commit.X64.RunLayers

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit

set_option Elab.async false

@[expose] public section

/-- A byte of `[a, a + n)`, by its offset. -/
theorem offset_of_inRange {a q : BitVec 64} {n : Nat} (h : InRange a n q) : ∃ i < n, q = a + BitVec.ofNat 64 i :=
  ⟨(q - a).toNat, h, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]⟩

/-- A byte of the scratch stack is one of the stack with the return address. -/
theorem scratchRet_of {m : MachineData} {S : Nat} {q : BitVec 64} (h : scratch m S q) : scratchRet m S q :=
  Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)

/-- The byte `q` is one of the `n` bytes that a closure reads from the source `src`, from its word `start`. -/
def SrcB (src : Option (BitVec 64 × Nat)) (start n : Nat) (q : BitVec 64) : Prop :=
  ∃ s ∈ src, InRange (s.1 + BitVec.ofNat 64 (8 * start)) n q

section
variable [Host]

/-- **The bytes that a closure uses**, from its entry `m0` with `S` bytes of stack: a step that reads only `Rd` and
writes only `Wr` is a step of `tr`. The stack and the block, `n` bytes at `blk`, are in both. `Rd` has the read-only
regions `os` and the source's bytes `Sr` too. -/
structure Conf (tr : MachineState → (MachineState → Prop) → Prop) (Rd Wr : BitVec 64 → Prop) (S : Nat)
    (m0 : MachineData) (blk : BitVec 64) (n : Nat) (os : List (BitVec 64 × Nat)) (Sr : BitVec 64 → Prop) : Prop where
  lift : ∀ s P, step1Acc Rd Wr Host.exe s P → tr s P
  stack : ∀ q, scratchRet m0 S q → Rd q ∧ Wr q
  block : ∀ q, InRange blk n q → Rd q ∧ Wr q
  ro : ∀ x ∈ os, ∀ q, InRange x.1 x.2 q → Rd q
  src : ∀ q, Sr q → Rd q

/-- **`twiddle`'s contract for `tr`**, for the table of `standard(N)` at `self`, from a state of a closure. -/
def TwR (tr : MachineState → (MachineState → Prop) → Prop) (S : Nat) (m0 : MachineData) (blk : BitVec 64) (n : Nat)
    (self : BitVec 64) (N : Nat) : Prop :=
  ∀ Lr b, SpecR tr (Kraken.Labels.label! twiddleLabelL)
    (fun d ↦ TwiddlePreT N Lr b d ∧ reg d .rdi = self ∧ CutBase S blk n m0 d ∧
      ∀ q, scratchRet d twiddleStackL q → scratchRet m0 S q)
    (TwiddlePostL N Lr b)

/-- **`memcpy`'s contract for `tr`**, from a state whose arguments and `S` bytes of stack are in `Rd` and `Wr`. -/
def McR (tr : MachineState → (MachineState → Prop) → Prop) (Rd Wr : BitVec 64 → Prop) (S : Nat) : Prop :=
  SpecR tr (Kraken.Labels.label! "memcpy")
    (fun m ↦ (MemcpyPre m ∧ StackOk m S ∧ m.df = false) ∧
      (∀ q, InRange (reg m .rsi) (reg m .rdx).toNat q ∨ scratchRet m S q → Rd q) ∧
      ∀ q, InRange (reg m .rdi) (reg m .rdx).toNat q ∨ scratch m S q → Wr q)
    (fun m m' ↦ UpToScratch S MemcpyPost m m' ∧ m'.df = false)

/-- A step that uses any bytes is a step. -/
theorem lift_all : ∀ s P, step1Acc (fun _ => True) (fun _ => True) Host.exe s P → step1 Host.exe s P :=
  fun _ _ h => Kraken.Effects.AllAcc.step1 h

/-- Under `step1` a closure may use all bytes. -/
theorem Conf.all {S : Nat} {m0 : MachineData} {blk : BitVec 64} {n : Nat} {os : List (BitVec 64 × Nat)}
    {Sr : BitVec 64 → Prop} : Conf (step1 Host.exe) (fun _ => True) (fun _ => True) S m0 blk n os Sr where
  lift := lift_all
  stack _ _ := ⟨trivial, trivial⟩
  block _ _ := ⟨trivial, trivial⟩
  ro _ _ _ _ := trivial
  src _ _ := trivial

theorem twR_all (htw : TwiddleSpecT) {S : Nat} {m0 : MachineData} {blk : BitVec 64} {n : Nat} {self : BitVec 64}
    {N : Nat} : TwR (step1 Host.exe) S m0 blk n self N :=
  fun Lr b m h => htw N Lr b m h.1

theorem mcR_all {S : Nat} (hmc : MemcpySpecDf S) :
    McR (step1 Host.exe) (fun _ => True) (fun _ => True) S :=
  fun m h => hmc m h.1

end

end

end ProverAsm.Commit.X64.RunLayers
