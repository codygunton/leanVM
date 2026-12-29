module

public import ProverX64V3Clmul.Shim.ProgramNew.Post
public import ProverAsm.Runtime.X64.StopSite

/-!
# Where `Program::new` stops

`Program::new` and its callees stop at a failed allocation (`AllocStop`), with one exception: when `TABLES` is at address `0`, its initializer takes the address for `None`
and stops at `unwrap_failed`. `PnStop` keeps the two apart.

- `PnSpec`: a contract whose run stops in `PnStop`. `GPowTo`: `GPowSpec` with it. `ProgramNewTo`: `ProgramNewSpec` with it and with `TABLES`' history
  at the return (`ProgramNewPostTab`).
- `ProgramNewAllocSpec`: `ProgramNewTo` whose run stops only at a failed allocation. `ProgramNewTo.alloc` gives it for `TABLES` not at address `0`, `ProgramNewTo.spec` gives
  `ProgramNewSpec`.
- `DriftsortBcFail`: `DriftsortBcSpec` with the argument of `handle_error`.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.Build.X64
open ProverAsm.Model.Execute (Op RHint)

@[expose] public section

/-- **`Program::new`'s stops**: a failed allocation, or a stop entry when `TABLES` is at address `0`. -/
def PnStop [Kraken.Labels] (st : MachineState) : Prop := AllocStop st ∨ (addrOf gPowTablesLabel = 0 ∧ AtStop st)

/-- **A contract whose run may stop in `PnStop`.** -/
def PnSpec [Host] (entry : Int64) (P : MachineData → Prop) (Q : MachineData → MachineData → Prop) : Prop :=
  ∀ m, P m → Eventually (step1 Host.exe)
    (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Q m st.data) ∨ PnStop st) ⟨m, entry⟩

/-- **`g_pow`'s contract**, its stops in `PnStop`. -/
def GPowTo [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ e, PnSpec (Kraken.label! gPowLabel) (GPowPre rt S σ e) (GPowPost rt S σ e)

/-- **`Program::new`'s contract**, its stops in `PnStop`. -/
def ProgramNewTo [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ cbs prog hints cbl, PnSpec (Kraken.label! programNewLabel)
    (ProgramNewPre rt S σ cbs prog hints cbl) (ProgramNewPostTab rt S σ cbs prog cbl)

/-- **`Program::new`'s contract**, its stops only failed allocations. -/
def ProgramNewAllocSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ cbs prog hints cbl m, ProgramNewPre rt S σ cbs prog hints cbl m → Eventually (step1 Host.exe)
    (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ ProgramNewPostTab rt S σ cbs prog cbl m st.data) ∨
      AllocStop st) ⟨m, Kraken.label! programNewLabel⟩

/-- **`driftsort_main`'s contract** on `Bytecode::new`'s blocks: it stops only at `handle_error`, with a failed allocation. -/
def DriftsortBcFail [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ es, SpecOrFail (Kraken.label! driftsortBcLabel) (DriftsortBcPre rt S σ es) (DriftsortBcPost rt S σ es)

end

public section

section
variable [Kraken.Labels] {st : MachineState}

theorem PnStop.of_alloc (h : AllocStop st) : PnStop st := .inl h

theorem PnStop.of_fail (h : FailStop st) : PnStop st := .inl h.alloc

theorem PnStop.atStop (h : PnStop st) : AtStop st := h.elim AllocStop.atStop And.right

/-- A register that a leaf leaves at a literal is not `0`. -/
theorem lit_ne {env : Env} {Sy : SState} {d : MachineData} (hm : Match env Sy d) {r : Reg64} {n : Nat}
    (h : Sy.reg r = some (.lit n)) (hn : BitVec.ofNat 64 n ≠ 0) : reg d r ≠ 0 := by
  rw [show reg d r = _ from hm.regs r _ h]
  exact hn

end

section
variable [Host] {rt : Runtime} {S : Nat}

theorem PnSpec.orStop {entry : Int64} {P : MachineData → Prop} {Q : MachineData → MachineData → Prop} (h : PnSpec entry P Q) :
    SpecOrStop entry P Q := fun m hm ↦ (h m hm).mono fun _ h ↦ h.imp_right PnStop.atStop

/-- The contract of `Contract.lean`. -/
theorem GPowTo.spec (h : GPowTo rt S) : GPowSpec rt S := fun σ e ↦ (h σ e).orStop

/-- The contract of `Contract.lean`. -/
theorem ProgramNewTo.spec (h : ProgramNewTo rt S) : ProgramNewSpec rt S := fun σ cbs prog hints cbl m hm ↦
  (h σ cbs prog hints cbl m hm).mono fun _ h ↦ h.imp (fun h ↦ ⟨h.1, h.2.1, h.2.2.post⟩) PnStop.atStop

/-- With `TABLES` not at address `0`, only a failed allocation stops the run. -/
theorem ProgramNewTo.alloc (h : ProgramNewTo rt S) (h0 : addrOf gPowTablesLabel ≠ 0) : ProgramNewAllocSpec rt S :=
  fun σ cbs prog hints cbl m hm ↦ (h σ cbs prog hints cbl m hm).mono fun _ h ↦ h.imp_right fun h ↦ h.resolve_right fun hz ↦ h0 hz.1

/-- The contract of `Contract.lean`. -/
theorem DriftsortBcFail.spec (h : DriftsortBcFail rt S) : DriftsortBcSpec rt S := fun σ es m hm ↦
  (h σ es m hm).mono fun _ h ↦ h.imp_right fun h ↦ h.failure.1

end

end

end ProverX64V3Clmul.Shim.ProgramNew
