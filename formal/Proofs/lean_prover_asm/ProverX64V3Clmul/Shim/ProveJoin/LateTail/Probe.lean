import ProverX64V3Clmul.Shim.ProveJoin.LateTail.Cuts
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.BodyKit
open ProverX64V3Clmul.Shim.ProveJoin.BusTables ProverX64V3Clmul.Shim.ProveJoin.LateTail
def showL (A : Cut2) (rs : List Reg64) (ws : List (Nat × Nat)) : String := match run peCode tailJumps tailCuts A.i A.S with
  | none => "none"
  | some lv => String.intercalate "\n" (lv.map fun l ↦ s!"{repr l.stop} | {repr l.conds} | {repr (rs.map fun r ↦ l.S.reg r)} | {repr (ws.map fun w ↦ findWrite w.1 w.2 (l.S.mem ++ l.S.known))}")
def okL (A : Cut2) (es : List Exp) : List (List Bool) := match run peCode tailJumps tailCuts A.i A.S with
  | none => []
  | some lv => (lv.zip es).map fun (lf, e) ↦ [decide (lf.stop = e.stop), decide (lf.S.reg .rsp = some (.ptr 0 (e.o : Int))), writesWithin lf.S e.lim, e.conds.all (fun c ↦ decide (c ∈ lf.conds)), e.regs.all (fun r ↦ decide (lf.S.reg r.1 = some r.2)),
    e.words.all (fun w ↦ Nat.beq w.n 8 && Nat.blt w.r A.rs.length && hasWord A lf.S w.r w.off w.v)]
#eval showL (lRing true).snd [.r15, .r14] []
#eval showL cTurn [.rbx, .r14, .r15, .rbp] [(1, 0)]
#eval showL cCopy [.rbx, .rdi, .rsi, .rdx, .rbp] []
#eval showL cStored [.rbx, .r14, .r15, .rbp] [(1, 0), (1, 8), (1,16),(1,24),(1,96)]
#eval okL cTurn eTurn
#eval okL cInto eInto
#eval okL cStored eStored
#eval ([false, true].map fun b ↦ ([oRing b, oClaims b, oInst b, oWeights b, oBlocks b, oTables b, oPoint b, oOwner b 0, oOwner b 1, oOwner b 2].map fun o ↦ okL o.cut o.exps))
#eval [oBytes, oOpenings].map fun o ↦ okL o.cut o.exps
#eval [false, true].map fun b ↦ [okL (cForms b) (eForms b), okL (cSpans b) (eSpans b), okL cPair ePair, okL cLayout eLayout]
#eval ([false, true].map fun b ↦ ([tClaims b, tTables b, tOpenings].map fun o ↦ okL o.cut o.exps))
#eval ([false, true].map fun b ↦ ([lRing b, lClaims b, lTables b, lOpenings].map fun o ↦ [okL o.fst o.fstE, okL o.snd o.sndE, okL o.nxt o.nxtE]))
#eval showL (lClaims true).snd [.r15, .r14] []
#eval showL (lClaims true).nxt [.r15, .r14] []
#eval showL (tClaims true).cut [.r15, .r14] []
