module

public import ProverAsm.Bus.X64.BalanceCallees.PushTerms.AddTerm.Facts

/-!
# `leaf::add_term`: the cuts' facts

Over the ghosts of `Cuts.lean`, with the entry's runtime `σ0`, memory `m0`, terms `ts` in the buffer `tp`
of `cap` entries and the term `t`:

- `Before`: before the buffer is written or the `Vec` grown: the runtime at `σ0`, only the frame
  written (`Same0`), the `Vec`'s and the coefficient's ghosts;
- `PLoop src`: a loop's head, the element `j` read next (ghosts 26 to 28), no term before it of `t`'s
  source, `t`'s source of the loop's kind `src`;
- `PPush`: no term of `t`'s source; `PFound`: the first, `j`;
- `PGrown`, `PSlot`: the `Vec` after `grow_one`, the slot after its elements;
- `PZero`: the sum at `j` zero, the removal's last element `last`.
-/

namespace ProverAsm.Bus.X64.BalanceCallees.PushTerms.AddTerm

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Commit.X64.Finish ProverAsm.Contract.Bus.Callees
open ProverAsm.Model.Bus.Leaves (Term Source addTerm swapRemove)

@[expose] public section

/-- A source's tag word: `Col` `0`, `Prod` `1`, `Index` `2`. -/
def tagOf : Source → Nat
  | .col _ => 0
  | .prod _ _ => 1
  | .index => 2

/-- The source's fields, ghosts 24 and 25, as its loop reads them. -/
def SrcG (t : Term) (g : Nat → BitVec 64) : Prop :=
  match t.1 with
  | .col i => g 24 = BitVec.ofNat 64 i
  | .prod i j => g 24 = BitVec.ofNat 64 i ∧ g 25 = BitVec.ofNat 64 j
  | .index => True

section
variable [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (ts : Array Term) (t : Term)
  (tp : BitVec 64) (cap : Nat)

/-- Before the buffer is written or the `Vec` grown. -/
def Before (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ RtIn rt σ0 m0 (Xb tp cap) σ0 d ∧ Same0 m0 d ∧ VecG ts tp cap g ∧ CoefG t g

/-- At a loop's head, of the kind of the tag `tag`: the element `j`. -/
def PLoop (tag : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Before rt σ0 m0 ts t tp cap g d ∧ tagOf t.1 = tag ∧ SrcG t g ∧
    ∃ j < ts.size, g 26 = BitVec.ofNat 64 j ∧ g 27 = BitVec.ofNat 64 (48 * j) ∧
      g 28 = tp + BitVec.ofNat 64 (48 * j) ∧ g 29 = BitVec.ofNat 64 (48 * ts.size) ∧ NoneBefore ts t j

/-- At `push`: no term of `t`'s source. -/
def PPush (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Before rt σ0 m0 ts t tp cap g d ∧ NoneBefore ts t ts.size

/-- At `found`: the first term of `t`'s source, `j`. -/
def PFound (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Before rt σ0 m0 ts t tp cap g d ∧ ∃ j, ∃ hj : j < ts.size, g 26 = BitVec.ofNat 64 j ∧
    g 28 = tp + BitVec.ofNat 64 (48 * j) ∧ ts[j].1 = t.1 ∧ NoneBefore ts t j

end

end

end ProverAsm.Bus.X64.BalanceCallees.PushTerms.AddTerm
