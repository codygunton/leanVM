module

public import Bridge.ProverAsm.Statement.Layout
public import Bridge.ProverAsm.Statement.Runtime
import ProverAsm.Heavy

/-!
# The two print paths of the executor (draft for a review)

The shim turns a hint record of kind `15` into `RHint::Print` (`rustc_prover/shim/src/lib.rs`), and the executor prints
for it. `Encodes`, the part of `InputAt` that relates the records to the input, gives each record the kind of a `Hint`
(`hintKind`), and each of these is below `15`. So a call on a legal input reaches no print by a hint (`no_print`).

The other path is the environment. `execute_once` looks up `DBG_PROF` and prints a profile when it is set. No premise of
the end statements excludes it, and `Contracts` has no contract for the lookup (`TCB-runtime.md` says so too).
`DbgProfUnset` is the missing clause, as a proposal. No theorem uses it.
-/

namespace ProverAsm.Contract.Prove

open ProverAsm.Statement NativeRustcX64 ProverAsm.Runtime
open LeanVM LeanVM.Semantics LeanVM.Arithmetization LeanVM.Prover.Exec

@[expose] public section

/-- No hint has the kind `15`. -/
theorem hintKind_lt (h : Hint) : hintKind h < 15 := by
  cases h <;> exact Nat.le_of_ble_eq_true rfl

/-- **Each hint record of a legal input has a kind below `15`**, the kind of `RHint::Print`. -/
theorem no_print {x : Input} {A : Areas} (h : Encodes x A) : ∀ r ∈ A.hints, ∃ k, r[1]? = some k ∧ k < 15 := by
  obtain ⟨-, ⟨hs, -, -, ⟨hlen, hp⟩, -⟩, -⟩ := h
  intro r hr
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
  have hi' : i < (hintList hs).length := by rw [← hlen]; exact hi
  obtain ⟨p, -, -, -, e⟩ := hp i hi hi'
  exact ⟨hintKind (hintList hs)[i].2, (congrArg (·[1]?) e).trans rfl, hintKind_lt _⟩

/-! ## The missing clause on the environment -/

/-- `std::env::var::inner`, which looks up a variable. It is not ingested. -/
def varInnerLabel : Label := "_RNvNvNtCs8ZKwes1zzDd_3std3env3var5inner"

/-- The key `DBG_PROF`, 8 bytes of read-only data. -/
def dbgProfLabel : Label := ".Lanon.fa7bb112913a791c48da4d7d7df50f96.456"
def dbgProfKey : List UInt8 := [68, 66, 71, 95, 80, 82, 79, 70]

/-- **`DBG_PROF` is not set**: the lookup of this key returns "not present", the words `1` and `2 ^ 64 - 1` at RDI. It
is called with the result's 32 bytes at RDI and the key at RSI, `ENV_LOCK` free. It writes the result and `ENV_LOCK`,
which is free again, and takes nothing for the runtime. -/
def DbgProfUnset [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, SpecOrStop (Kraken.label! varInnerLabel)
    (fun m ↦ RtPre rt S σ m ∧ reg m .rsi = addrOf dbgProfLabel ∧ reg m .rdx = 8#64 ∧
      BytesAt m.dmem (addrOf dbgProfLabel) dbgProfKey ∧ Mapped m.dmem (reg m .rdi) 32 ∧ NoWrap (reg m .rdi) 32 ∧
      GotApart (reg m .rdi) 32 ∧ (∀ p, InRange (reg m .rdi) 32 p → ¬ scratchRet m S p ∧ ¬ σ.own p) ∧
      StaticsReady S σ [(addrOf envLockLabel, 12)] (InRange (reg m .rdi) 32) m ∧
      ProverAsm.Runtime.WordAt m.dmem (addrOf envLockLabel) 4 0 ∧ m.df = false ∧ (rspOf m).toNat % 16 = 8)
    (fun m m' ↦ ∃ σ', RtPost rt S σ σ'
        (fun p ↦ InRange (reg m .rdi) 32 p ∨ InRange (addrOf envLockLabel) 12 p) m m' ∧
      NoGift σ σ' m ∧ KeepsLive σ σ' ∧ HoleKept m m' ∧ ProverAsm.Runtime.WordAt m'.dmem (reg m .rdi) 8 1 ∧
      ProverAsm.Runtime.WordAt m'.dmem (reg m .rdi + 8#64) 8 (2 ^ 64 - 1) ∧
      ProverAsm.Runtime.WordAt m'.dmem (addrOf envLockLabel) 4 0)

end

#guard_axioms no_print

end ProverAsm.Contract.Prove
