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

/-- A buffer of `cap'` entries at `tp'` for the runtime at `σ` in `d`, with `S` bytes of stack: room for
one more term after the `ts.size` it holds, live, below `2^63` bytes, the `Vec`'s capacity and pointer;
the entry's live blocks but its buffer kept; the entry's buffer, or one handed out during the call. -/
def BufOk (S : Nat) (σ : RtState) (d : MachineData) (tp' : BitVec 64) (cap' : Nat) : Prop :=
  ts.size < cap' ∧ (tp', 48 * cap') ∈ σ.live ∧ 48 * cap' < 2 ^ 63 ∧ tp' ≠ 0 ∧ tp'.toNat % 8 = 0 ∧
    UsizeAt d.dmem (reg m0 .rdi) cap' ∧ UsizeAt d.dmem (off (reg m0 .rdi) 8) tp'.toNat ∧
    (∀ i (hi : i < ts.size), TermAt d.dmem (off tp' (48 * i)) ts[i]) ∧
    (∀ b ∈ σ0.live, b ≠ (tp, 48 * cap) → b ∈ σ.live) ∧
    ((tp' = tp ∧ cap' = cap) ∨ Handed S σ0 σ (InRange tp (48 * cap)) m0 d tp' (48 * cap'))

/-- At `grown`: `grow_one` returned, its buffer at ghost 31 of ghost 30 entries. -/
def PGrown (S : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ g 19 = BitVec.ofNat 64 ts.size ∧ NoneBefore ts t ts.size ∧ TermAt d.dmem (reg m0 .rsi) t ∧
    ∃ σ, RtIn rt σ0 m0 (Xb tp cap) σ d ∧ BufOk σ0 m0 ts tp cap S σ d (g 31) (g 30).toNat

/-- At `slot`: the buffer at ghost 18, room for the term. -/
def PSlot (S : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ g 19 = BitVec.ofNat 64 ts.size ∧ NoneBefore ts t ts.size ∧ TermAt d.dmem (reg m0 .rsi) t ∧
    ∃ σ cap', RtIn rt σ0 m0 (Xb tp cap) σ d ∧ BufOk σ0 m0 ts tp cap S σ d (g 18) cap'

/-- At the removal (98): the sum at `j` zero, written over the coefficient's 24 bytes; `Q j g` the
case's. -/
def PZero (Q : Nat → (Nat → BitVec 64) → Prop) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ RtIn rt σ0 m0 (Xb tp cap) σ0 d ∧ VecG ts tp cap g ∧
    ∃ j, ∃ hj : j < ts.size, g 26 = BitVec.ofNat 64 j ∧ g 28 = tp + BitVec.ofNat 64 (48 * j) ∧
      ts[j].1 = t.1 ∧ NoneBefore ts t j ∧ ts[j].2 + t.2 = 0 ∧ Q j g ∧
      SameOutside m0.dmem d.dmem (fun a => InRange (rspOf m0 - BitVec.ofNat 64 32) 40 a ∨
        InRange (tp + BitVec.ofNat 64 (48 * j + 24)) 24 a)

/-- At `zl`: the last term elsewhere, at ghost 33. -/
abbrev PZl : (Nat → BitVec 64) → MachineData → Prop :=
  PZero rt σ0 m0 ts t tp cap fun j g => j + 1 < ts.size ∧ g 33 = tp + BitVec.ofNat 64 (48 * (ts.size - 1))

/-- At `ze`: the term at `j` the last. -/
abbrev PZe : (Nat → BitVec 64) → MachineData → Prop :=
  PZero rt σ0 m0 ts t tp cap fun j _ => j + 1 = ts.size

/-- The cuts' facts, by `node`'s numbering. -/
def fact (S : Nat) : Nat → (Nat → BitVec 64) → MachineData → Prop
  | 0 => PLoop rt σ0 m0 ts t tp cap 2
  | 1 => PLoop rt σ0 m0 ts t tp cap 1
  | 2 => PLoop rt σ0 m0 ts t tp cap 0
  | 3 => PPush rt σ0 m0 ts t tp cap
  | 4 => PGrown rt σ0 m0 ts t tp cap S
  | 5 => PSlot rt σ0 m0 ts t tp cap S
  | 6 => PFound rt σ0 m0 ts t tp cap
  | 7 => PZl rt σ0 m0 ts t tp cap
  | _ => PZe rt σ0 m0 ts t tp cap

end

/-- The cuts: the loops (`Index`, `Prod`, `Col`), `push`, `grown`, `slot`, `found`, the removals. -/
def node : Nat → Cut2
  | 0 => li | 1 => lp | 2 => lc | 3 => push | 4 => grown | 5 => slot | 6 => found | 7 => zl | _ => ze

/-- The measure: a loop's elements left, then the path to a return. -/
def μ (n : Nat) : Nat → (Nat → BitVec 64) → MachineData → Nat
  | 0, g, _ | 1, g, _ | 2, g, _ => n - (g 26).toNat + 5
  | 3, _, _ => 4
  | 4, _, _ | 6, _, _ => 3
  | _, _, _ => 1

end

end ProverAsm.Bus.X64.BalanceCallees.PushTerms.AddTerm
