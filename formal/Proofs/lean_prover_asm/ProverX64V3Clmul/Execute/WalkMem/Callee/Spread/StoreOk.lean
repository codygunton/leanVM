module

public import ProverX64V3Clmul.Runtime.GrowOneAbort
public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.StoreOkLinked

/-!
# `Mem::spread` (x86-64): a store that succeeds

`store_ok`: `StoreOk`, from a cell of a pass `p`: covered (`ensure_step`, `Mem::grow` when
`used ≤ p`), looked up and stored (`look_step`; the conflict excluded by the store's success), the
cell pushed when it was linked (`linked_step`), at the next cell (`next_step`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.Spread

open ProverX64V3Clmul.Runtime (GrowOneAbortFor GrowFits)
open ProverX64V3Clmul.Runtime (AllocAbort)
open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (Mem Cell)
open ProverAsm.Model.Hints (GPow)

public section

variable [Host] {c : SCtx} {k : Nat}

omit [Host] in
/-- **The store, when it succeeds**: the cell not written with another word, the result its
store in the covered `Mem`, linked when the cell was. -/
theorem store_ok_eq {x x' : Mem GPow} {p : Nat} {v : LeanVM.Parameters.E} {b : Bool}
    (h : x.store p v = .ok (b, x')) :
    ¬ (((x.ensure p).cells p).state = .written ∧ ((x.ensure p).cells p).word ≠ v) ∧
      b = decide (((x.ensure p).cells p).state = .linked) ∧
      x' = (x.ensure p).setCell p { (x.ensure p).cells p with word := v, state := .written } := by
  unfold Mem.store at h
  simp only at h
  by_cases hn : ((x.ensure p).cells p).state = .written ∧ ((x.ensure p).cells p).word ≠ v
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hn)] at h
    cases h
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hn)] at h
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨hn, ?_, rfl⟩
    cases ((x.ensure p).cells p).state <;> rfl

/-- **A store that succeeds.** -/
theorem store_ok (hP : c.Pre) (hp : Placed ProverX64V3Clmul.Execute.MemSpread.code k)
    (hg : MemGrowSpec c.rt c.S) (hgo : GrowOneAbortFor u32GrowOneLabel 4 4 c.rt c.S) :
    StoreOk c k := by
  intro x todo p ps b x' st hs hlen h
  obtain ⟨hnc, hb, hx'⟩ := store_ok_eq hs
  have hstop : ∀ st', AllocAbort st' → Eventually (step1 Host.exe)
      (fun st'' ↦ ElemAt c k x' (if b then p :: todo else todo) ps st'' ∨ AllocAbort st'') st' :=
    fun st' h' ↦ .done _ (.inr h')
  subst hb hx'
  refine (ensure_step hP hp hg x todo p ps st h).bind fun st1 h1 ↦
    h1.elim (fun h1 ↦ ?_) (hstop st1)
  have hlt : p < (x.ensure p).used := by rw [Mem.used_ensure]; omega
  refine look_step hP hp _ todo p ps st1 h1 hlt (fun _ _ hw hne ↦ absurd ⟨hw, hne⟩ hnc)
    fun st2 _ h2 ↦ ?_
  refine (linked_step hP hp hgo _ todo p ps _ st2 hlen h2).bind fun st3 h3 ↦
    h3.elim (fun h3 ↦ next_step hP hp _ _ p ps st3 h3) (hstop st3)

end

end ProverX64V3Clmul.Execute.WalkMem.Spread
