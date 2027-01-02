module

public import ProverAsm.Bus.X64.Balance.Trees.Head
import ProverAsm.Heavy

/-!
# The scan for a side's ranges: the states, and the cases of a block (x86-64)

`AtSome` is the head of the scan (3231) when a range is found: the first `j` blocks give the ranges `acc l j` in the buffer `b`. `AtFound` is its end (3272).
-/

namespace ProverAsm.Bus.X64.Balance.Trees

open LeanVM.Parameters LeanVM.Prover
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows ProverAsm.Bus.X64.Balance.CutState ProverAsm.Bus.X64.Balance.Leaves ProverAsm.Bus.X64.Balance.Serial ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Open
open ProverAsm.Model.Bus.Leaves (LeafBlock)
open ProverAsm.Model.Bus.Stages (BusState)
open LeanVM.Protocol.Compile (Sponge)
open ProverX64V3Clmul.Bus.LeafProveBalance (code)

set_option Elab.async false

@[expose] public section

/-- The words that keep side `l`'s `Vec`s from its first range on. -/
def savW (c : Call) (V : Lev) (s : BusState) (l : Nat) : List (Nat × Nat) :=
  [(136, (V 0 l).toNat), (184, (V 1 l).toNat), (96, capT c s 0 l), (112, capT c s 1 l), (48, capT c s 2 l)] ++ scanW c V s l

/-- **The ranges `rs` of side `l` in the buffer `b`**, and its `Vec`s in the frame. -/
structure Rng [Host] (c : Call) (F : Fix) (B : Blk) (V : Lev) (G : Grp) (ts : BitVec 64 × Nat) (s : BusState) (sp : Sponge) (lines : Nat → BitVec 64 × Nat) (O : Nat → BitVec 64 × Nat) (l : Nat) (rs : List (Nat × Nat)) (b : BitVec 64 × Nat) (m : MachineData) : Prop where
  tr : ∃ σ', Tr c F B V G ts s sp O l (vb 16 b) σ' lines m
  cap : 4 ≤ b.2 ∧ 16 * b.2 < 2 ^ 63
  ptr : PtrOk b.1
  len : 0 < rs.length ∧ rs.length ≤ b.2
  ranges : RangesAt m.dmem b.1 rs
  sav : AllOf (fun p : Nat × Nat ↦ FW c m p.1 p.2) (savW c V s l)
  wCap : FW c m 2080 b.2
  wPtr : FW c m 2088 b.1.toNat
  wLen : FW c m 144 rs.length

/-- **In the scan for more ranges**, before block `j`. -/
structure AtSome [Host] (k : Nat) (c : Call) (F : Fix) (B : Blk) (V : Lev) (G : Grp) (ts : BitVec 64 × Nat) (s : BusState) (sp : Sponge) (lines : Nat → BitVec 64 × Nat) (O : Nat → BitVec 64 × Nat) (l j : Nat) (b : BitVec 64 × Nat) (st : MachineState) : Prop where
  rng : Rng c F B V G ts s sp lines O l (acc c.a s l j) b st.data
  pc : st.pc = Host.addrOf (k + 3231)
  more : j < (lbsOf c.a s).length
  rbp : reg st.data .rbp = N l
  r12 : reg st.data .r12 = N (3 * l)
  r14 : reg st.data .r14 = off B.buf.1 (88 * j)
  rdx : reg st.data .rdx = off B.buf.1 (88 * (lbsOf c.a s).length)
  ptr : FW c st.data 16 b.1.toNat

/-- **All ranges of side `l` are found.** -/
structure AtFound [Host] (k : Nat) (c : Call) (F : Fix) (B : Blk) (V : Lev) (G : Grp) (ts : BitVec 64 × Nat) (s : BusState) (sp : Sponge) (lines : Nat → BitVec 64 × Nat) (O : Nat → BitVec 64 × Nat) (l : Nat) (b : BitVec 64 × Nat) (st : MachineState) : Prop where
  rng : Rng c F B V G ts s sp lines O l (acc c.a s l (lbsOf c.a s).length) b st.data
  pc : st.pc = Host.addrOf (k + 3272)
  r12 : reg st.data .r12 = N (3 * l)


end

public section

section
variable {l : Nat} {x : LeafBlock}

theorem isOne_side (h : x.side ≠ l) : isOne l x = false := by unfold isOne; rw [decide_eq_false h, Bool.false_and]
theorem isOne_small (h : x.kappa < 4) : isOne l x = false := by unfold isOne; rw [decide_eq_false (show ¬ 4 ≤ x.kappa by omega), Bool.false_and, Bool.and_false]
theorem isOne_full (h : 2 ^ x.kappa ≤ x.rows) : isOne l x = false := by unfold isOne; rw [decide_eq_false (show ¬ x.rows < 2 ^ x.kappa by omega), Bool.and_false, Bool.and_false]
theorem isOne_yes (h1 : x.side = l) (h2 : 4 ≤ x.kappa) (h3 : x.rows < 2 ^ x.kappa) : isOne l x = true := by unfold isOne; rw [decide_eq_true h1, decide_eq_true h2, decide_eq_true h3]; rfl

end

#guard_axioms isOne_yes

end

end ProverAsm.Bus.X64.Balance.Trees
