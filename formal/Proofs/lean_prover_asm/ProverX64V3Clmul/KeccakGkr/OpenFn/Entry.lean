import ProverX64V3Clmul.KeccakGkr.OpenFn.Contract
import ProverX64V3Clmul.KeccakGkr.Rows.Open

/-!
# `open::open`'s entry, from the row's (x86-64)

`OpenCall.toCall` is the call of a row as the proof's `OCall`, and `OpenEntry.entry` gives the proof's entry from the row's. So an example of the row's entry is one of the contract's.
-/

namespace ProverX64V3Clmul.KeccakGkr.OpenFn

open NativeRustcX64 ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.Rows (OpenCall OpenEntry)
open ProverAsm.Model.KeccakGkr.Stage (packLog packLog_spec)

/-- The call of a row, entered at `m`. -/
def _root_.ProverX64V3Clmul.KeccakGkr.Rows.OpenCall.toCall (a : OpenCall) (rt : Runtime) (S : Nat) (m : MachineData) : OCall :=
  ⟨rt, S, a.σ, a.X, a.lines, a.Rd, packLog a.steps, a.col, a.claim, a.committedW, a.blockW, a.pb, a.wb, a.moved, a.ca, a.ea, a.ia, a.sponge, a.proof, a.openings, a.heap, m⟩

variable [Kraken.Labels] {rt : Runtime} {S : Nat} {tb cell : BitVec 64} {off : Nat} {a : OpenCall} {m : MachineData}

/-- **The row's entry is the contract's.** -/
theorem _root_.ProverX64V3Clmul.KeccakGkr.Rows.OpenEntry.entry (h : OpenEntry rt S tb cell off a m) {S0 : Nat} (hS : Rows.openStack S0 ≤ S) : OEntry (a.toCall rt S m) where
  pre := h.pre
  image := h.image
  facts :=
    { link := h.link
      index := h.index
      threads := by
        show ∀ i < a.X.T, ∀ q, ProverAsm.Statement.Commit.X64.TlsByte ⟨a.X.tbs, a.X.off, a.lines⟩ i q → _
        rw [h.thread.2.2]
        exact h.threads
      steps := (packLog_spec a.steps).1
      column := h.column
      point := h.point
      weights := h.weights
      mu := h.mu
      eq := by
        show a.moved.eq.size = _
        rw [h.eq, ProverAsm.Model.KeccakGkr.size_eqTable, h.inst]
        rfl
      inst := by
        have e := h.instance_
        show ProverAsm.Model.KeccakGkr.Stage.InstanceAt ⟨_, _, _, a.moved.eq, _, _⟩ _
        rw [h.eq]
        exact e
      proof := h.proof
      room := (show 8520 ≤ 8520 + 32 + S0 by omega).trans hS
      ready := h.ready
      inTask := by rw [show (a.toCall rt S m).X.tbs 0 = tb from h.thread.1]; exact h.inTask
      argsTop := h.argsTop
      args := h.args }

#guard_axioms ProverX64V3Clmul.KeccakGkr.Rows.OpenEntry.entry

end ProverX64V3Clmul.KeccakGkr.OpenFn
