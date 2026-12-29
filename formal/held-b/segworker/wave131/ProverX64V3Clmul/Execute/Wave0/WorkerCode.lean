import ProverX64V3Clmul.Execute.ExtraPlaced
import ProverX64V3Clmul.Execute.Wave0.Execution
import ProverX64V3Clmul.Execute.SegRun.Top.Prep.Callees

/-!
# P.06, clause 3: the placed code of a claim's callees (x86-64)

`workerPlaced_of`: `WorkerPlaced` from `PinnedCalleePlacement fns workerCode`, the alignment of `place_value`'s constant, and `ExtraPlaced`: the placed functions
that the frozen lists do not name.
-/

namespace Wave0.Execution

open NativeRustcX64 ProverAsm.Runtime
open ProverX64V3Clmul ProverX64V3Clmul.Execute
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (WorkerPlaced)

/-- A code is in `workerCode`. -/
local macro "wcode" : tactic => `(tactic| simp only [dispatchCode, errorFormatCode, mergeCode, walkCode, workerCode, List.mem_append, List.mem_cons, true_or, or_true])

/-- A code is in `extraCode`. -/
local macro "mcode" : tactic => `(tactic| simp only [extraCode, List.mem_cons, true_or, or_true])

/-- **The placed code of a claim's callees.** -/
theorem workerPlaced_of [Host] {fns : List (Kraken.Label × List Directive)} (h : PinnedCalleePlacement fns workerCode) (hal : (addrOf ".LCPI195_0").toNat % 32 = 0)
    (hx : ExtraPlaced) : WorkerPlaced := by
  have P : ∀ {b : List Directive}, b ∈ workerCode → ∃ k, NativeRustcX64.Placed b k := fun hb ↦ by
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 (h.1 hb)
    exact h.2 g hg
  exact {
    walk := P (by wcode), rowSet := P (by wcode), args := P (by wcode), argsRehash := P (by wcode), own := P (by wcode), outDrop := P (by wcode), segDrop := P (by wcode)
    callees := {
      errNew := P (by wcode),
      over := P (by wcode),
      overRehash := P (by wcode),
      spread := P (by wcode),
      cacheInsert := hx _ (by mcode),
      cacheRehash := hx _ (by mcode),
      find := P (by wcode),
      readK := hx _ (by mcode),
      link := P (by wcode),
      linksRehash := P (by wcode),
      heapBase := hx _ (by mcode),
      pop := P (by wcode),
      alloc := P (by wcode),
      inv := P (by wcode),
      frobenius := P (by wcode),
      finishGrow := P (by wcode),
      pend := hx _ (by mcode),
      event := P (by wcode),
      fixup := P (by wcode),
      chunks := P (by wcode),
      lanes := P (by wcode),
      u32 := P (by wcode)
      format := ⟨P (by wcode), P (by wcode), P (by wcode), P (by wcode), P (by wcode), P (by wcode), P (by wcode), P (by wcode), P (by wcode), P (by wcode), P (by wcode), P (by wcode), P (by wcode)⟩
      keccak := ⟨P (by wcode), P (by wcode), P (by wcode), P (by wcode), P (by wcode)⟩
      align := hal }
    dlog := {
      closure := P (by wcode), gpowNew := P (by wcode), extend := P (by wcode), indexNew := P (by wcode), insert := P (by wcode), growOne := P (by wcode)
      finishGrow := P (by wcode), inv := P (by wcode), frobenius := P (by wcode), dlog := P (by wcode), init := P (by wcode) } }

end Wave0.Execution

#guard_axioms Wave0.Execution.workerPlaced_of
