module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.ZeroFacts
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.AddCall
import ProverX64V3Clmul.Pool.FillEq.Task
import ProverAsm.Heavy
public meta import ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd.Contract
public meta import ProverAsm.Contract.Prove.ImageObjects
public meta import ProverAsm.Contract.Prove.ImageProjectDef

/-!
# The call of `Round::add` with one row four times (x86-64)

`zArgs`: the arguments where the coordinate is zero; `srcs_ok`: the callee's constants are in the file; `ZKeep.addData`, `ZKeep.addReads`: what `LRun.add` asks.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.Round

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.Commit
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions)
open ProverAsm.Contract.Prove.EntryImage (proveImageAll)
open ProverAsm.Model.KeccakGkr.Stage (LayerState packLog)
open ProverAsm.Model.KeccakGkr.Callees
open ProverAsm.Model.KeccakGkr.Power
open ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd (Args AddPre srcLabels srcWords WordsAt)
open ProverX64V3Clmul.Field.Powers (F192At)
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt scratchBlocks)
open ToRound
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover LeanVM.Prover.KeccakGkr
open Row (lf LayerArgs)

@[expose] public section

/-- The arguments, the row at `p`. -/
def zArgs (a : LayerArgs) (m0 : MachineData) (P : Ptrs3) (p : BitVec 64) : Args :=
  ⟨lf m0 1136, P.split, P.consts, lf m0 1552, P.basis, lf m0 11456, lf m0 49856, fun _ ↦ p, lf m0 5312⟩

/-- Constant `i` is in the file's table `t`, with its alignment. -/
def srcChk (i : Nat) (t : Label × List UInt8) : Bool := decide (t.1 = srcLabels.getD i "") && decide (t.2.length = 32) && decide (ProverAsm.Statement.tableAlign t.1 = 32) &&
  (List.range 4).all fun j ↦ (List.range 8).all fun b ↦ decide (t.2.getD (8 * j + b) 0 = NativeRustcX64.Sym.byteOf (BitVec.ofNat 64 ((srcWords.getD i []).getD j 0)) b)

end

public section

meta section
end
theorem srcChk_ok : ((List.range 12).all fun i ↦ proveImageAll.tables.any (srcChk i)) = true := by heavy_decide
theorem srcWords_lt : ((List.range 12).all fun i ↦ (List.range 4).all fun j ↦ decide ((srcWords.getD i []).getD j 0 < 2 ^ 64)) = true := by decide +kernel


#eval (List.range 12).map fun i => (proveImageAll.tables.filter fun t => t.1 = srcLabels.getD i "").map fun t => (t.1, t.2.length, ProverAsm.Statement.tableAlign t.1)
end
end ProverX64V3Clmul.KeccakGkr.ProveLayer.Round