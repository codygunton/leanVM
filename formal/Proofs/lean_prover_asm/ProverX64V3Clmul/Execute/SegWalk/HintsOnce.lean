module

public import ProverX64V3Clmul.Execute.SegWalk.Callee.Dlog.Run
public import ProverX64V3Clmul.Execute.SegWalk.BitDecomposeExp.Lift
public import ProverX64V3Clmul.Execute.SegWalk.DigitDecomposeExp.Lift

/-!
# `walk::<Segment>`'s hints that take a logarithm, in a claim that shares `TABLE` (x86-64)

`bitDecomposeExp_once`, `digitDecomposeExp_once`: hints `10` and `11` meet the loop's obligation under a claim's run `onceCfg tableCell`, without a premise on
`bounded_dlog`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk

open NativeRustcX64 ProverAsm.Runtime
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.Loop
open ProverAsm.Model.Hints (GPow)

open ProverAsm.Statement.TranscriptTier (Region)

public section

variable [Host] {K : WalkKit GPow} {LK : LoopKit} {F : List Region} {rt : Runtime} {S0 S : Nat} {tb : BitVec 64} {R W Z : BitVec 64 → Prop} {m0 : MachineData}
  {d0 : DataMem}

local notation "CC" => onceCfg (tableCellZ Z) F rt S0 tb R W m0

/-- **`BitDecomposeExp` in a claim's run** (`BitDecomposeExp.hintOk`), its `bounded_dlog` proved (`once_dlog_E`). -/
theorem bitDecomposeExp_once (P : DlogPlaced) (h : ClaimTable F S0 R W Z m0 d0)
    (hS : rt.budget + 3168 ≤ S - (walkFrame + 8)) (hE : ExecErrorNewE (CC) (CC).rt (S - (walkFrame + 8)))
    (hO : OverE (CC) (CC).rt (S - (walkFrame + 8))) (hG : GrowOneE (CC) ProverAsm.Statement.RawVec.eventGrowOneSym 32 8 (CC).rt (S - (walkFrame + 8)))
    (hSp : SpreadE (CC) (CC).rt (S - (walkFrame + 8))) (hHB : HeapBaseE (CC) (CC).rt (S - (walkFrame + 8))) : Loop.HintOk (CC) K LK (CC).rt S 10 :=
  BitDecomposeExp.hintOk h.ok once_full hE hO hG hSp hHB (once_dlog_E P h hS)

/-- **`DigitDecomposeExp` in a claim's run** (`DigitDecomposeExp.hintOk`), its `bounded_dlog` proved (`once_dlog_E`). -/
theorem digitDecomposeExp_once (P : DlogPlaced) (h : ClaimTable F S0 R W Z m0 d0)
    (hS : rt.budget + 3168 ≤ S - (walkFrame + 8)) (hE : ExecErrorNewE (CC) (CC).rt (S - (walkFrame + 8)))
    (hO : OverE (CC) (CC).rt (S - (walkFrame + 8))) (hG : GrowOneE (CC) ProverAsm.Statement.RawVec.eventGrowOneSym 32 8 (CC).rt (S - (walkFrame + 8)))
    (hSp : SpreadE (CC) (CC).rt (S - (walkFrame + 8))) (hHB : HeapBaseE (CC) (CC).rt (S - (walkFrame + 8))) : Loop.HintOk (CC) K LK (CC).rt S 11 :=
  DigitDecomposeExp.hintOk h.ok once_full hE hO hG hSp hHB (once_dlog_E P h hS)

end

#guard_axioms bitDecomposeExp_once
#guard_axioms digitDecomposeExp_once

end ProverX64V3Clmul.Execute.SegWalk
