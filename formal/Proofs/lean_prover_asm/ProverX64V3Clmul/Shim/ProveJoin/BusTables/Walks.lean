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

theorem okXi : walkOk cuts cXi eXi = true := by decide +kernel
theorem okPow : walkOk cuts cPow ePow = true := by decide +kernel
theorem okArr : walkOk cuts cArr eArr = true := by decide +kernel
theorem okPre : walkOk cuts cPre ePre = true := by decide +kernel
theorem okJmp : walkOk cuts cJmp eJmp = true := by decide +kernel
theorem okEnd : walkOk cuts cEnd eEnd = true := by decide +kernel
theorem okCall : walkOk cuts cCall eCall = true := by decide +kernel
theorem okHead : ∀ t < 6, walkOk cuts (cHead t) (eHead t) = true := by decide +kernel
theorem okFst : ∀ t < 6, walkOk cuts (cFst t) (eFst t) = true := by decide +kernel
theorem okThd : ∀ t < 6, walkOk cuts (cThd t) (eThd t) = true := by decide +kernel
theorem okStore : ∀ t < 6, walkOk cutsS (cStore t) (eStore t) = true := by decide +kernel
theorem okSum : ∀ b, walkOk cuts (cSum b) (eSum b) = true := by decide +kernel
theorem okQuad : ∀ b, walkOk cuts (cQuad b) (eQuad b) = true := by decide +kernel
theorem okRest : ∀ b, walkOk cuts (cRest b) (eRest b) = true := by decide +kernel
theorem okOne : ∀ b, walkOk cuts (cOne b) (eOne b) = true := by decide +kernel
theorem okFree : ∀ b, walkOk cuts (cFree b) (eFree b) = true := by decide +kernel
theorem okBack : ∀ b, walkOk cuts (cBack b) (eBack b) = true := by decide +kernel
theorem okRoom : ∀ b, walkOk cuts (cRoom b) (eRoom b) = true := by decide +kernel
theorem okGrow : ∀ b, walkOk cuts (cGrow b) (eGrow b) = true := by decide +kernel
theorem okGrown : ∀ b, walkOk cuts (cGrown b) (eGrown b) = true := by decide +kernel
theorem okProds : ∀ b, walkOk cuts (cProds b) (eProds b) = true := by decide +kernel

end

#guard_axioms okRoom

end ProverX64V3Clmul.Shim.ProveJoin.BusTables
