module

public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverX64V3Clmul.Hints.Closure.Ret
public import ProverX64V3Clmul.Hints.TableRun

/-!
# `TABLE`'s closure meets its contract

`closure_spec`: `call_once_force`'s closure for `bounded_dlog`'s `TABLE`
(`ProverX64V3Clmul.Execute.HintsGPowClosure02`) meets `TableClosureSpec`, given the contracts of the
functions it calls: `GPow::new`, `Index::insert`, `memcpy` and `F64::inv`. `U` is the stack
`GPow::new` takes below the frame's base; `Index::insert` takes `U + 1232`, `memcpy` `U + 1312`.

- `Closure/Blocks`: the blocks, run symbolically.
- `Closure/Model`: `tAt j`, the table after the exponents below `j`; `tAt 131072 = babyTable`.
- `Closure/Run`, `Closure/Calls`: what the run keeps (`CCarry`), the calls from the frame's base.
- `Closure/Entry`: the pushes, the slot taken, `GPow::new`, on to the loop with `j = 0`.
- `Closure/Turn`, `Prod`, `Head`, `Probe`, `Loop`: `GPow::note(j)` for `j < 2^17`.
- `Closure/Inv`: the copy, `g^(2^17 - 1) · g` and its inverse.
- `Closure/Ret`: the table to `TABLE`, the giant step at `TABLE + 648`, the return.
-/

namespace ProverX64V3Clmul.Hints

open ProverX64V3Clmul.Runtime (AllocAbort)
open NativeRustcX64 ProverAsm.Runtime ClosureProof
open ProverX64V3Clmul.Execute.HintsGPowClosure02

public section

variable [Host] {k : Nat}

/-- **`TABLE`'s closure under the run `C`**, given `GPow::new`'s, `Index::insert`'s and `F64::inv`'s runs there, the data
word, the slot, `TABLE`'s value and the constants among the run's bytes: it returns `TABLE` built, or stops on an allocation
failure. -/
theorem closure_run {C : RunCfg} (hC : C.OkW) (hp : Placed code k) {U : Nat} (hU : C.rt.budget ≤ U) (hnew : NewIn C U)
    (hins : ExtendProof.InsertIn C AllocAbort (U + 1232)) (hinv : InvAcc) : ClosureIn C (U + 1312) := by
  intro hlink σ slot m ⟨hpre, hself, hdat, hrd⟩ hstk
  let c : CCall := ⟨C, U, σ, slot, m⟩
  have X : CCtx c := ⟨hpre, hC, hU, hstk, hself, hdat, hrd⟩
  rw [show tableClosureLabel = entryLabel from rfl, hp.label entry_at, entry_eq]
  refine (entry_step hp X hlink hnew (st := ⟨m, _⟩) rfl rfl).bindR fun st h ↦ ?_
  rcases h with h | h
  · exact .done _ (.inr h)
  refine (loop_step hp X hins _ 0 st rfl (by decide) h).bindR fun st h ↦ ?_
  rcases h with h | h
  · exact .done _ (.inr h)
  refine (inv_step hp X hinv h).bindR fun st h ↦ ?_
  rcases h with h | h
  · exact .done _ (.inr h)
  exact ret_step hp X h

/-- **`TABLE`'s closure meets its contract** in the program's own run. -/
theorem closure_spec {rt : Runtime} (hC : (seqCfg rt).OkW) (hp : Placed code k) {U : Nat} (hU : rt.budget ≤ U)
    (hnew : GPowNewAllocSpec rt U) (hins : InsertAllocSpec rt (U + 1232)) (hinv : InvAcc) :
    TableClosureSpec rt (U + 1312) := fun hlink σ slot m hpre ↦
  closure_run hC hp hU (fun σ m hm _ ↦ hnew σ m hm.1) (fun σ h t h58 m hm _ ↦ hins σ h t h58 m hm.1) hinv hlink σ slot m
    ⟨hpre, fun _ _ _ ↦ ⟨trivial, trivial⟩, fun _ _ _ ↦ trivial, fun _ _ _ ↦ trivial⟩ fun _ _ ↦ trivial

end

#guard_axioms closure_run
#guard_axioms closure_spec

end ProverX64V3Clmul.Hints
