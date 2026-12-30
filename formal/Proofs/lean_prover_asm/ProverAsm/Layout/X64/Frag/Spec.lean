module

public import ProverAsm.Layout.X64.Frag.Exit
public import ProverAsm.Heavy

/-!
# `layout_of` and the `mu` check inlined into `cpu::prove_execution`: the fragment's contract

`layoutOfFrag_spec`: with `prove_execution`'s code placed at `k`, the fragment of `proveLayoutOfLoc` from
directive 69 meets `LayoutOfFragSpec`, its exits directive 118 (`Ok`) and 112 (`Err`), under `layout_of`'s
contract (`LayoutOfSpec`). The fragment does not dispatch: its exits state `FragRt` (the runtime after
`layout_of`), with no pool obligation. `layoutOfFrag_in` is the same for any stop set `Stp`, from `layout_of`'s contract
at the fragment's one call.

The proof: `start_at` (`c0`), `start_call` (the walk to `layout_of`'s call, its contract, `cL`), `cL_exit` (the
`mu` check, the `Err` writes).
-/

namespace ProverAsm.Layout.X64.Frag

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Contract.Layout ProverAsm.Contract.Bus.Callees
open ProverX64V3Clmul.Prove.CpuProveExecution

@[expose] public section

/-- **`layoutOfFrag_in` for any step relation** `tr` with the stretch's two walks and its one call. -/
theorem layoutOfFrag_leg [Host] {k : Nat} (hp : Placed code k) {tr : MachineState → (MachineState → Prop) → Prop} {Stp : MachineState → Prop} {m : MachineData} (hW : WalksAt tr (LengthsIn m) code k jt cuts c0) (hW' : Walks tr code k jt cuts cL) (hcall : CallsIn tr (Kraken.label! ProverAsm.Contract.Bus.Callees.layoutOfLabel) (Host.addrOf (k + 104)) Stp) {rt : Runtime} {S Sl : Nat}
    (hSl : Sl + 8 ≤ S) {σ : RtState} (h : LayoutOfFragPre rt S σ proveLayoutOfLoc m)
    (hlo : ∀ m', LayoutOfPre rt Sl σ (proveLayoutOfLoc.progLen m).log2 (proveLayoutOfLoc.memLen m).log2
        (proveLayoutOfLoc.rows m) m' ∧ LayoutCalled k m m' →
      Eventually (step1 Host.exe) (fun st => (st.pc = retOf m' ∧ rspOf st.data = rspOf m' + 8#64 ∧
        LayoutOfPost rt Sl σ (proveLayoutOfLoc.progLen m).log2 (proveLayoutOfLoc.memLen m).log2
          (proveLayoutOfLoc.rows m) m' st.data) ∨ Stp st) ⟨m', Kraken.label! layoutOfLabel⟩)
    (hstop : ¬ PowLens m → ∀ st, Eventually (step1 Host.exe) AtStop st → Eventually tr Stp st) :
    Eventually tr (fun st =>
      (st.pc = Host.addrOf (k + 118) ∧ LayoutOfFragOk rt S σ proveLayoutOfLoc m st.data) ∨
      (st.pc = Host.addrOf (k + 112) ∧ LayoutOfFragErr rt S σ proveLayoutOfLoc m st.data) ∨ Stp st)
      ⟨m, Host.addrOf (k + 69)⟩ := by
  have hS8 : 8 ≤ S := by omega
  have h0 := start_at (k := k) h hS8 (Out := OutL S σ m) (H := fun _ _ => False) (P := P0 m) (fun _ hp => hp.2) rfl
  exact Eventually.bindR (start_call_in hp hW hcall h hSl hlo hstop h0.toRel) fun st hst =>
    hst.elim (fun ⟨_, hA⟩ => Eventually.monoR (cL_exit_in hW' h hS8 hA) fun _ hs => hs.imp_right .inl)
      fun hs => .done _ (.inr (.inr hs))

/-- **From directive 69 to directive 118 or 112** of `prove_execution`'s code placed at `k`, or to a state in `Stp`.
`hlo`: `layout_of`'s contract at the fragment's call (`LayoutCalled`), with its stops in `Stp`; `hstop`: with a length
that is no power of two, each stop is in `Stp`. -/
theorem layoutOfFrag_in [Host] {k : Nat} (hp : Placed code k) {Stp : MachineState → Prop} {rt : Runtime} {S Sl : Nat}
    (hSl : Sl + 8 ≤ S) {σ : RtState} {m : MachineData} (h : LayoutOfFragPre rt S σ proveLayoutOfLoc m)
    (hlo : ∀ m', LayoutOfPre rt Sl σ (proveLayoutOfLoc.progLen m).log2 (proveLayoutOfLoc.memLen m).log2
        (proveLayoutOfLoc.rows m) m' ∧ LayoutCalled k m m' →
      Eventually (step1 Host.exe) (fun st => (st.pc = retOf m' ∧ rspOf st.data = rspOf m' + 8#64 ∧
        LayoutOfPost rt Sl σ (proveLayoutOfLoc.progLen m).log2 (proveLayoutOfLoc.memLen m).log2
          (proveLayoutOfLoc.rows m) m' st.data) ∨ Stp st) ⟨m', Kraken.label! layoutOfLabel⟩)
    (hstop : ¬ PowLens m → ∀ st, AtStop st → Stp st) :
    Eventually (step1 Host.exe) (fun st =>
      (st.pc = Host.addrOf (k + 118) ∧ LayoutOfFragOk rt S σ proveLayoutOfLoc m st.data) ∨
      (st.pc = Host.addrOf (k + 112) ∧ LayoutOfFragErr rt S σ proveLayoutOfLoc m st.data) ∨ Stp st)
      ⟨m, Host.addrOf (k + 69)⟩ :=
  layoutOfFrag_leg hp (walks_exe hp) (walks_exe hp) callsIn_exe hSl h hlo fun h _ hs => hs.mono (hstop h)

/-- **The `layout_of` fragment's contract** (`Contract.Layout.LayoutOfFragSpec`), from directive 69 to directive
118 or 112 of `prove_execution`'s code placed at `k`. -/
theorem layoutOfFrag_spec [Host] {k : Nat} (hp : Placed code k) (rt : Runtime) (S Sl : Nat) :
    LayoutOfFragSpec rt S Sl (Host.addrOf (k + 69)) (Host.addrOf (k + 118)) (Host.addrOf (k + 112))
      proveLayoutOfLoc := fun hSl hlo σ _ h =>
  layoutOfFrag_in hp hSl h (fun m' hm => hlo σ _ _ _ m' hm.1) fun _ _ hs => hs

#guard_axioms layoutOfFrag_in
#guard_axioms layoutOfFrag_spec

end

end ProverAsm.Layout.X64.Frag
