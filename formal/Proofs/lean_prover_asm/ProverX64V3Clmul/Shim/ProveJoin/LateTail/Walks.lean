module

public import ProverX64V3Clmul.Shim.ProveJoin.LateTail.Cuts
import ProverAsm.Heavy

/-!
# From the return of `pcs::open` to the return of `prove_execution`: the walks, by the kernel
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.LateTail

open ProverX64V3Clmul.Shim.ProveJoin.BusTables

set_option Elab.async false
set_option maxRecDepth 100000

public section

/-- The walk of a drop of one `Vec`. -/
@[expose] def One.Ok (o : One) : Prop := walkOkJ tailJumps tailCuts o.cut o.exps = true
@[expose] def Tst.Ok (t : Tst) : Prop := walkOkJ tailJumps tailCuts t.cut t.exps = true
/-- The walks of a loop: from its head, if that is another directive, from `mid`, and from the return. -/
@[expose] def Lp.Ok (l : Lp) : Prop := (l.head = l.mid ∨ walkOkJ tailJumps tailCuts l.fst l.fstE = true) ∧ walkOkJ tailJumps tailCuts l.snd l.sndE = true ∧ walkOkJ tailJumps tailCuts l.nxt l.nxtE = true

instance (o : One) : Decidable o.Ok := by unfold One.Ok; infer_instance
instance (t : Tst) : Decidable t.Ok := by unfold Tst.Ok; infer_instance
instance (l : Lp) : Decidable l.Ok := by unfold Lp.Ok; infer_instance

theorem okTurn : walkOkJ tailJumps tailCuts cTurn eTurn = true := by decide +kernel
theorem okCopy : walkOkJ tailJumps tailCuts cCopy eCopy = true := by decide +kernel
theorem okInto : walkOkJ tailJumps tailCuts cInto eInto = true := by decide +kernel
theorem okStored : walkOkJ tailJumps tailCuts cStored eStored = true := by decide +kernel
theorem okOnes : ∀ b, ∀ o ∈ [oRing b, oClaims b, oInst b, oWeights b, oBlocks b, oTables b, oPoint b, oOwner b 0, oOwner b 1, oOwner b 2, oBytes, oOpenings], o.Ok := by decide +kernel
theorem okTests : ∀ b, ∀ t ∈ [tClaims b, tTables b, tOpenings], t.Ok := by decide +kernel
theorem okLoops : ∀ b, ∀ l ∈ [lRing b, lClaims b, lTables b, lOpenings], l.Ok := by decide +kernel
theorem okForms : ∀ b, walkOkJ tailJumps tailCuts (cForms b) (eForms b) = true := by decide +kernel
theorem okSpans : ∀ b, walkOkJ tailJumps tailCuts (cSpans b) (eSpans b) = true := by decide +kernel
theorem okPair : walkOkJ tailJumps tailCuts cPair ePair = true := by decide +kernel
theorem okLayout : walkOkJ tailJumps tailCuts cLayout eLayout = true := by decide +kernel

end

end ProverX64V3Clmul.Shim.ProveJoin.LateTail
