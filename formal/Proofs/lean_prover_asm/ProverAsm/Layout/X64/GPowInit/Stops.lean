module

public import ProverAsm.Contract.Layout.GPowInit
public import ProverAsm.Layout.X64.GPowInit.ReserveFail

/-!
# Where `TABLES`' initializer stops

The contracts of the initializer's functions with the states `Stp` in which a run may stop. The proofs are for any `Stp` that has a failed allocation (`FailStop`). With
`AtStop` they give `FromIterSpec`, `GClosureSpec` and `GPowInitSpec`; with `FailStop` they give `GPowInitFailSpec`.

- `GrowTo`: `isa`'s `do_reserve_and_handle`, as `spec_from_iter` calls it for `n` terms. `GrowTo.of_spec`, `GrowTo.of_fail`: from its two contracts.
- `FromIterTo`: `spec_from_iter` for `n` terms.
- `GPowInitTo`: `OnceLock::initialize` for `TABLES`. It also stops at `unwrap_failed` when `TABLES` is at address `0`, where the closure takes the address for `None`.
-/

namespace ProverAsm.Layout.X64.GPowInit

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverAsm.Statement.RawVec
open ProverAsm.Contract.Layout.GPowInit
open ProverAsm.Runtime.X64.ReserveIsa (isaReserveSym)
open ProverAsm.Statement.Build.X64 (gPowTablesLabel)

@[expose] public section

variable [Host]

/-- **`do_reserve_and_handle` at `spec_from_iter`'s call for `n` terms**: for at most `2 ^ 16` terms, the capacity is at most `2 ^ 16` and at most two more are asked. -/
def GrowTo (Stp : MachineState → Prop) (n : Nat) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ h m, ReservePreFor 8 8 true rt S σ h m ∧ (n ≤ 2 ^ 16 → h.cap.toNat ≤ 2 ^ 16 ∧ (reg m .rdx).toNat ≤ 2) →
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
      ReservePostFor 8 8 rt S σ h m st.data) ∨ Stp st) ⟨m, Kraken.label! isaReserveSym⟩

/-- **`spec_from_iter` for `n` terms**, its stops in `Stp`. -/
def FromIterTo (Stp : MachineState → Prop) (n : Nat) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ x s ps m, FromIterPre rt S σ x s ps n m →
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
      FromIterPost rt S σ x s n m st.data) ∨ Stp st) ⟨m, Kraken.label! gPowFromIterLabel⟩

/-- **`OnceLock::initialize` for `TABLES`**, its stops in `Stp`, or at a stop entry when `TABLES` is at address `0`. -/
def GPowInitTo (Stp : MachineState → Prop) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ m, GPowInitPre rt S σ m →
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ GPowInitPost rt S σ m st.data) ∨
      (addrOf gPowTablesLabel = 0 ∧ AtStop st) ∨ Stp st) ⟨m, Kraken.label! gPowInitializeLabel⟩

/-- **`GPowInitSpec` whose run stops only at a failed allocation.** -/
def GPowInitFailSpec (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, SpecOrFail (Kraken.label! gPowInitializeLabel) (GPowInitPre rt S σ) (GPowInitPost rt S σ)

end

public section

variable [Host] {rt : Runtime} {S n : Nat}

theorem GrowTo.of_spec (h : ReserveSpecFor isaReserveSym 8 8 true rt S) : GrowTo AtStop n rt S := fun σ v m hm ↦ h σ v m hm.1

theorem GrowTo.of_fail (hn : n ≤ 2 ^ 16) (h : KReserveSpec rt S) : GrowTo FailStop n rt S := fun σ v m hm ↦
  h σ v m ⟨hm.1, hm.2 hn⟩

/-- The contract of `Contract/Layout/GPowInit.lean`. -/
theorem GPowInitTo.spec (h : GPowInitTo AtStop rt S) : GPowInitSpec rt S := fun σ m hm ↦
  (h σ m hm).mono fun _ hs ↦ hs.imp_right fun hs ↦ hs.elim And.right id

/-- With `TABLES` not at address `0`, only a failed allocation stops the run. -/
theorem GPowInitTo.fail (h : GPowInitTo FailStop rt S) (h0 : addrOf gPowTablesLabel ≠ 0) : GPowInitFailSpec rt S := fun σ m hm ↦
  (h σ m hm).mono fun _ hs ↦ hs.imp_right fun hs ↦ hs.resolve_left fun hz ↦ h0 hz.1

/-- The contract of `Contract/Layout/GPowInit.lean`. -/
theorem GPowInitFailSpec.spec (h : GPowInitFailSpec rt S) : GPowInitSpec rt S := fun σ ↦ (h σ).orStop

end

end ProverAsm.Layout.X64.GPowInit
