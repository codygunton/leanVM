module

public import ProverX64V3Clmul.Trace.Append.Body.Copy
public import ProverX64V3Clmul.Trace.Append.Mul

/-!
# The `MUL` table's copy's walks, in the body's form (x86-64)

`tab_copyOk`: a table's main-branch copy walks (`Tab.CopyOk`) at `mulCuts`; `mul_copyOk : CopyOk mulTab mulCuts`: the `MUL`
table's copy is at the `SET` table's directives (`mulCuts`: `dst` 55, its return
60, the loops 113, 152, 162, 175, 190, the job 203), so `CopyCuts.map mulCuts` is the identity and each leaf is the `SET`
table's unmoved (`leafAt_mulCuts`). The body's walks are then the main branch's (`mulTab_copyOk`, `Mul.lean`), field by field,
with no walk run again. `dst`'s failed allocation goes out to `mulTab.lFail2`, `.LRowSetAppend_697`.

`mulCopy_labels`: the cuts are the pinned code's labels: `.LRowSetAppend_122` (`dst`), `_136`, `_139`, `_140`, `_142`, `_145`
(the loops), `_146` (the job).
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- The `MUL` table's copy's directives in `mulTab.seg`: the `SET` table's. -/
def mulCuts : CopyCuts := ⟨55, 60, 113, 152, 162, 175, 190, 203⟩

theorem mulCuts_map (i : Nat) : mulCuts.map i = i := by
  unfold CopyCuts.map
  split_ifs <;> simp_all [mulCuts]

theorem stopTo_id {f : Nat → Nat} (hf : ∀ i, f i = i) (s : Stop) : stopTo f s = s := by
  cases s <;> simp [stopTo, hf]

/-- Each leaf stays where it is. -/
theorem leafAt_mulCuts : leafAt mulCuts.map = id := by
  funext lf
  unfold leafAt
  rw [stopTo_id mulCuts_map]
  rfl

theorem mulCuts_cuts : mulCuts.cuts = cutsC := rfl

/-- **A table's copy's walks at the `SET` table's directives** (`mulCuts`), from the main branch's (`Tab.CopyOk`). -/
theorem tab_copyOk {T : Tab} (hC : T.CopyOk) : CopyOk T mulCuts where
  dst := hC.dst.trans (by rw [leafAt_mulCuts, List.map_id])
  dstPost := hC.dstPost.trans (by rw [leafAt_mulCuts, List.map_id]; rfl)
  v16 := hC.v16.trans (by rw [leafAt_mulCuts, List.map_id])
  v4 := hC.v4.trans (by rw [leafAt_mulCuts, List.map_id])
  rem := hC.rem.trans (by rw [leafAt_mulCuts, List.map_id])
  s1 := hC.s1.trans (by rw [leafAt_mulCuts, List.map_id])
  s4 := hC.s4.trans (by rw [leafAt_mulCuts, List.map_id])
  fail2 := hC.fail2
  lFail2 := hC.lFail2

/-- **The `MUL` table's copy's walks**, from the main branch's. -/
theorem mul_copyOk : CopyOk mulTab mulCuts := tab_copyOk mulTab_copyOk

/-- `dst`'s failed allocation's label. -/
theorem mulFail2_label : mulTab.lFail2 = ".LRowSetAppend_697" := rfl

/-- **The copy's cuts are the pinned code's labels.** -/
theorem mulCopy_labels :
    mulTab.seg[mulCuts.dst]? = some (.label ".LRowSetAppend_122") ∧
    mulTab.seg[mulCuts.v16]? = some (.label ".LRowSetAppend_136") ∧
    mulTab.seg[mulCuts.v4]? = some (.label ".LRowSetAppend_139") ∧
    mulTab.seg[mulCuts.rem]? = some (.label ".LRowSetAppend_140") ∧
    mulTab.seg[mulCuts.s1]? = some (.label ".LRowSetAppend_142") ∧
    mulTab.seg[mulCuts.s4]? = some (.label ".LRowSetAppend_145") ∧
    mulTab.seg[mulCuts.job]? = some (.label ".LRowSetAppend_146") := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rfl

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.tab_copyOk
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.mul_copyOk
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.mulCopy_labels
