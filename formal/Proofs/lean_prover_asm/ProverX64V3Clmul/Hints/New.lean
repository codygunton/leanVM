module

public import ProverX64V3Clmul.Hints.AllocContract
public import ProverX64V3Clmul.Hints.New.Ret

/-!
# `GPow::new` meets its contract

`gpow_new_spec`: `GPow::new(out, upto)` (`ProverX64V3Clmul.Execute.GPowNew`) meets `GPowNewSpec`,
given the contracts of the functions it calls: `malloc`, `Index::new`, `Index::insert`,
`GPow::extend` and `memcpy`; `gpow_new_alloc_spec`: below `MAX_INDEX`, it stops
only on an allocation failure. `T` is the stack `GPow::extend` takes below its frame; the others
take theirs inside it.

- `New/Blocks`: the blocks, run symbolically.
- `New/First`: the powers' loop, `g^0` to `g^63` by the bits of the index.
- `New/Run`: what the run keeps (`NCarry`), the callees' preconditions.
- `New/Copy`: the table before it grows, sound; copies of an `Index` and a `GPow`.
- `New/Entry`: the pushes, `malloc`, the loop.
- `New/Calls`: `Index::new`, `memcpy` from the frame's base.
- `New/Tail`: the two indices, the header, `insert(coarse, 1, 0)`.
- `New/Fin`: `extend`, if `upto / 64 ≥ 1`.
- `New/Ret`: the copy to `out` and the return.
-/

namespace ProverX64V3Clmul.Hints

open ProverAsm.Statement (AtAllocFailure)
open NativeRustcX64 ProverAsm.Runtime NewProof
open ProverX64V3Clmul.Execute.GPowNew

public section

variable [Host] {k : Nat}

/-- **`GPow::new`'s run**: a stop in `Stp`, which holds the allocation failures and `extend`'s stops, or the return. -/
theorem new_run (hp : Placed code k) {c : NCall} (C : NCtx c) {Stp : MachineState → Prop}
    (hal : ∀ st, AtAllocFailure st → Stp st) (hidx : IndexNewIn c.run (c.T + 80))
    (hins : ExtendProof.InsertIn c.run AtAllocFailure (c.T + 32)) (hext : ExtendIn c.run Stp c.T (reg c.m0 .rsi).toNat) :
    Eventually c.run.tr (fun st ↦ Stp st ∨ Done c st) ⟨c.m0, Host.addrOf (k + b0Offset)⟩ := by
  refine (entry_step hp C (st := ⟨c.m0, _⟩) rfl rfl).bindR fun st h ↦ ?_
  rcases h with h | h
  · exact .done _ (.inl (hal _ h))
  refine (tail_step hp C hidx hins h).bindR fun st h ↦ ?_
  rcases h with h | h
  · exact .done _ (.inl (hal _ h))
  refine (grow_step hp C hext h).bindR fun st h ↦ ?_
  rcases h with h | h
  · exact .done _ (.inl h)
  exact (copy_ret hp C h).monoR fun _ h ↦ .inr h

/-- **`GPow::new` under the run `C`**, given `Index::new`'s, `Index::insert`'s and `GPow::extend`'s runs there, `out` and the
constants among the run's bytes: it returns, or stops in `Stp`. -/
theorem gpow_new_run {C : RunCfg} (hC : C.OkW) (hp : Placed code k) {T : Nat} (hT : 48 ≤ T) (hTb : C.rt.budget ≤ T)
    {Stp : MachineState → Prop} (hal : ∀ st, AtAllocFailure st → Stp st) (hidx : IndexNewIn C (T + 80))
    (hins : ExtendProof.InsertIn C AtAllocFailure (T + 32)) (U : Nat → Prop) (hext : ∀ n, U n → ExtendIn C Stp T n) (σ : RtState) :
    C.FnS Stp (T + extendFrame + gpowNewFrame) (Kraken.label! gpowNewLabel)
      (fun m ↦ (GPowNewPre C.rt (T + extendFrame) σ m ∧ U (reg m .rsi).toNat) ∧
        (∀ q, InRange (reg m .rdi) gpowBytes q → C.Mine q) ∧ ∀ q, ConstByte q → ∀ d, C.Rd d q)
      (GPowNewPost C.rt (T + extendFrame) σ) := by
  intro m ⟨⟨hpre, hu⟩, hself, hrd⟩ hstk
  let c : NCall := ⟨C, T, σ, m⟩
  have X : NCtx c := ⟨hpre, hT, hC, hTb, hstk, hself, hrd⟩
  rw [show gpowNewLabel = entryLabel from rfl, hp.label entry_at, entry_eq]
  exact (new_run hp X hal hidx hins (hext _ hu)).monoR fun _ h ↦ h.symm

/-- **`GPow::new` meets its contract** in the program's own run, given `Index::new`'s, `Index::insert`'s and
`GPow::extend`'s. -/
theorem gpow_new_spec {rt : Runtime} (hC : (seqCfg rt).OkW) (hp : Placed code k) {T : Nat} (hT : 48 ≤ T) (hTb : rt.budget ≤ T)
    (hidx : IndexNewSpec rt (T + 80)) (hins : InsertAllocSpec rt (T + 32)) (hext : ExtendSpec rt T) :
    GPowNewSpec rt (T + extendFrame) := fun σ m hpre ↦
  gpow_new_run hC hp hT hTb (Stp := AtStop) (fun _ ↦ ProverX64V3Clmul.Shim.atStop_of_atAllocFailure)
    (fun σ m hm _ ↦ hidx σ m hm.1) (fun σ h t h58 m hm _ ↦ hins σ h t h58 m hm.1) (fun _ ↦ True)
    (fun _ _ σ h t m hm _ ↦ hext σ h t m hm.1.1) σ m ⟨⟨hpre, trivial⟩, fun _ _ _ ↦ ⟨trivial, trivial⟩, fun _ _ _ ↦ trivial⟩
    fun _ _ ↦ trivial

/-- **`GPow::new` below `MAX_INDEX` stops only on an allocation failure** (`GPowNewAllocSpec`), in the program's own run. -/
theorem gpow_new_alloc_spec {rt : Runtime} (hC : (seqCfg rt).OkW) (hp : Placed code k) {T : Nat} (hT : 48 ≤ T)
    (hTb : rt.budget ≤ T) (hidx : IndexNewSpec rt (T + 80)) (hins : InsertAllocSpec rt (T + 32)) (hext : ExtendAllocSpec rt T) :
    GPowNewAllocSpec rt (T + extendFrame) := fun σ m hpre ↦
  gpow_new_run hC hp hT hTb (fun _ h ↦ h) (fun σ m hm _ ↦ hidx σ m hm.1) (fun σ h t h58 m hm _ ↦ hins σ h t h58 m hm.1)
    (· < 2 ^ 30) (fun _ hn σ h t m hm _ ↦ hext σ h t m ⟨hm.1.1, by rw [hm.1.2]; exact hn⟩) σ m
    ⟨hpre, fun _ _ _ ↦ ⟨trivial, trivial⟩, fun _ _ _ ↦ trivial⟩ fun _ _ ↦ trivial

end

#guard_axioms gpow_new_run
#guard_axioms gpow_new_spec
#guard_axioms gpow_new_alloc_spec

end ProverX64V3Clmul.Hints
