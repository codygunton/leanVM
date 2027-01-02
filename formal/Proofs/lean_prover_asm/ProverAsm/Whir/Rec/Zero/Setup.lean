module

public import ProverAsm.Whir.Rec.Zero.SetupKit
public import ProverAsm.Whir.Rec.Zero.SetupWalks
public import ProverAsm.Contract.Whir.RecCut
import ProverAsm.Whir.Rec.Kit.Cuts
import ProverAsm.Heavy

/-!
# The setup before the levels (x86-64)

`setup_first`: from the last free of the rounds of level `0` (directive 2123, `AtSetup`) to the end of that level's rounds (directive 2453, `AtFirst`): the code writes the sizes, the words of the committed witness
and the vector constants that the levels read.
-/

namespace ProverAsm.Whir.Rec.Zero

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64 ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Commit ProverAsm.Whir.Rec.Weights
open ProverAsm.Model.Transcript (Holds)
open ProverAsm.Model.Whir.Recursive (LevelState)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Prover

set_option linter.unusedSectionVars false

@[expose] public section

/-- The logarithm of the rows of the stack's codeword. -/
def rowsLog (a : RecArgs) : Nat := (a.levels.map (·.logInvRate)).headD 0 + a.μ - (a.levels.map (·.fold)).headD 0

/-- The words of the frame that the setup finds: the offset, the value. -/
def setupWords [Kraken.Labels] (a : RecArgs) (tb : BitVec 64) (s : LevelState) : List (Nat × Nat) :=
  [(928, a.levels.length), (680, rowsLog a), (160, a.nLanes - 1), (544, a.data.toNat), (2072, a.config.toNat), (7824, a.ps.toNat), (2064, a.levels.length), (88, 2 ^ s.mu), (368, a.nLanes), (736, 64),
    (536, (2 ^ 63 - 1) / 24), (2080, a.configBufs.folds.toNat), (2648, a.configBufs.rates.toNat), (8, (tb + addrOf inTaskDtpoffLabel).toNat)]

/-- **Directive 2123: the rounds of level `0` are done and their buffers freed**, in the state `s`; the level began in `before`. R12 is the folded polynomial's buffer, word 464 the weight's, R14 the number of lanes, RBP
the number of the scalars. -/
structure AtSetup [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : RecArgs) (m0 : MachineData) (σ' : RtState) (own : List (BitVec 64 × Nat))
    (level : Whir.Level) (before s : LevelState) (m : MachineData) : Prop where
  kept : RecKept rt S σ T pool wp tb cell sc a m0 σ' own m
  lanes : reg m .r14 = BitVec.ofNat 64 a.nLanes
  r15 : reg m .r15 = BitVec.ofNat 64 64
  rbx : reg m .rbx = off a.data 8
  size : reg m .rbp = BitVec.ofNat 64 (2 ^ s.mu)
  words : ∀ w ∈ setupWords a tb s, FrWord m0 w.1 w.2 m
  poly : EsAt m.dmem (reg m .r12) s.p.toList ∧ Held own (reg m .r12) (24 * s.p.size) ∧ reg m .r12 ≠ 0 ∧ (reg m .r12).toNat % 8 = 0
  weight : ∃ ptr : BitVec 64, FrWord m0 464 ptr.toNat m ∧ EsAt m.dmem ptr s.w.toList ∧ Held own ptr (24 * s.w.size)
  rs : VecHeld own m.dmem (fr m0 688) s.rs
  transcript : ∃ sp pb, Holds s.ps.fs sp ∧ ProverStateAt m.dmem a.ps sp s.ps.proof s.ps.openings pb ∧ (∀ b ∈ pb.blocks, b ∈ own) ∧
    (([BitVec.ofNat 64 (wordOf m.dmem (fr m0 464) 8)] ++ [reg m .r12] ++ frBuf m0 688 696 m) ++ openedBufs a m0 0 m ++ pb.blocks.map (·.1)).Nodup ∧
    ∀ q ∈ ([BitVec.ofNat 64 (wordOf m.dmem (fr m0 464) 8)] ++ [reg m .r12] ++ frBuf m0 688 696 m) ++ openedBufs a m0 0 m, ∃ n, (q, n) ∈ own
  opened : RecOpened a m0 own 0 level before (2 ^ (s.mu + level.logInvRate)) m

/-- The words that the last part of the walk writes, in the frame. -/
def limE : List (Nat × Nat × Nat) := (wE.S0.mem.filter fun w ↦ w.r == 0 && !(atE.S.mem.contains w)).map fun w ↦ (0, w.off, w.off + w.n)
def limS : List (Nat × Nat × Nat) := (wS.S0.mem.filter fun w ↦ w.r == 0 && !(atS.S.mem.contains w)).map fun w ↦ (0, w.off, w.off + w.n)

end

end ProverAsm.Whir.Rec.Zero
