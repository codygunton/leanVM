module

public import ProverX64V3Clmul.Shim.ProveJoin.BusTables.Cuts
import ProverAsm.Heavy

/-!
# From the bus to the table sumcheck: the walks, by the kernel

Each walk from a template of `Cuts.lean` has the leaves that are written there.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.BusTables

set_option Elab.async false
set_option maxRecDepth 100000

public section

theorem okXi : walkOk cuts cXi eXi = true := by heavy_decide
theorem okPow : walkOk cuts cPow ePow = true := by heavy_decide
theorem okArr : walkOk cuts cArr eArr = true := by heavy_decide
theorem okPre : walkOk cuts cPre ePre = true := by heavy_decide
theorem okJmp : walkOk cuts cJmp eJmp = true := by heavy_decide
theorem okEnd : walkOk cuts cEnd eEnd = true := by heavy_decide
theorem okCall : walkOk cuts cCall eCall = true := by heavy_decide
theorem okHead : ∀ t < 6, walkOk cuts (cHead t) (eHead t) = true := by heavy_decide
theorem okFst : ∀ t < 6, walkOk cuts (cFst t) (eFst t) = true := by heavy_decide
theorem okThd : ∀ t < 6, walkOk cuts (cThd t) (eThd t) = true := by heavy_decide
theorem okStore : ∀ t < 6, walkOk cutsS (cStore t) (eStore t) = true := by heavy_decide
theorem okSum : ∀ b, walkOk cuts (cSum b) (eSum b) = true := by heavy_decide
theorem okQuad : ∀ b, walkOk cuts (cQuad b) (eQuad b) = true := by heavy_decide
theorem okRest : ∀ b, walkOk cuts (cRest b) (eRest b) = true := by heavy_decide
theorem okOne : ∀ b, walkOk cuts (cOne b) (eOne b) = true := by heavy_decide
theorem okFree : ∀ b, walkOk cuts (cFree b) (eFree b) = true := by heavy_decide
theorem okBack : ∀ b, walkOk cuts (cBack b) (eBack b) = true := by heavy_decide
theorem okRoom : ∀ b, walkOk cuts (cRoom b) (eRoom b) = true := by heavy_decide
theorem okGrow : ∀ b, walkOk cuts (cGrow b) (eGrow b) = true := by heavy_decide
theorem okGrown : ∀ b, walkOk cuts (cGrown b) (eGrown b) = true := by heavy_decide
theorem okProds : ∀ b, walkOk cuts (cProds b) (eProds b) = true := by heavy_decide

end

#guard_axioms okRoom

end ProverX64V3Clmul.Shim.ProveJoin.BusTables
