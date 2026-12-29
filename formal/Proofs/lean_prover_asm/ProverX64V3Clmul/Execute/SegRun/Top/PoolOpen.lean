module

public import ProverX64V3Clmul.Execute.SegRun.Top.PoolStart
public import ProverAsm.Contract.Prove.TableShared

/-!
# The shared state at `segments::run`'s call (x86-64)

`execute_once` runs with the runtime `sharedRt`, which owns the pool, the scratches and `TABLE`, so that no step of its walk has to speak of them.
`ready_open` gives back, at the call of `segments::run`, the real runtime and the two states: the pool's (`ReadySharedAt`, for `pool_start`) and
`TABLE`'s.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Contract.Prove.EntryImage
open ProverX64V3Clmul.Hints (GPowHdr TableMem DlogTableAt)

public section

variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σs : RtState} {tb cell : BitVec 64} {off : Nat} {m ms : MachineData}

/-- **The shared state at a call**, from the callee's precondition at the shared runtime: the real runtime at `r`, with its precondition; the pool's ready
state and `TABLE`, both off the call's stack; and what is none of the shared runtime's own is none of theirs. -/
theorem ready_open (h : RtPre (sharedRt rt (readyVocab tb cell off σs ms).Sh (fun _ ↦ False) (fun _ ↦ True)) S σ m) :
    ∃ (r : RtState) (H H₁ : BitVec 64 → Prop) (tbl : Option GPowHdr), σ = view r H (fun _ ↦ False) ∧ RtPre rt S r m ∧
      ReadySharedAt tb cell off σs ms r m.dmem H₁ ∧ DlogTableAt r m.dmem tbl ∧
      (∀ q, H₁ q ∨ TableMem tbl q → ¬ scratchRet m S q) ∧ ∀ q, ¬ σ.own q → ¬ r.own q ∧ ¬ H₁ q ∧ ¬ TableMem tbl q := by
  obtain ⟨r, H, rfl, hr, ⟨H₁, H₂, h1, ⟨tbl, h2, hH₂, -⟩, -, hH⟩, -, hoff⟩ := rtPre_unview h
  have sub : ∀ {q}, H₁ q ∨ TableMem tbl q → HeldMem r H q := fun hq ↦ .inl ((hH _).2 (hq.imp_right (hH₂ _).2))
  exact ⟨r, H, H₁, tbl, rfl, hr, h1, h2, fun q hq ↦ hoff q (.inl (sub hq)), fun q hq ↦
    ⟨fun ho ↦ hq (.inl ho), fun hx ↦ hq (.inr (.inl (sub (.inl hx)))), fun hx ↦ hq (.inr (.inl (sub (.inr hx))))⟩⟩

end

end ProverX64V3Clmul.Execute.SegRun.Top

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.ready_open
