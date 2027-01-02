import ProverX64V3Clmul.Runtime.Witness.Joint.States.OpenTwo
import ProverX64V3Clmul.Runtime.Witness.Joint.States.LayerSkipTwo
import ProverX64V3Clmul.KeccakGkr.OpenFn.Entry
import ProverX64V3Clmul.KeccakGkr.OpenFn.Join
import ProverAsm.Heavy

/-!
# The premises of `open`'s contract hold together, with two threads

`open_row_two`: on the model host `ColdLib.host2` with its one model library `holeLib`, all premises of the rows C9.16 and C9.17, with the library whose states have no data in the hole (`HoleOff`), hold at one call of `open::open` with a
ready pool of two threads and the stack `openStack`. `open_ctx_two`: so `OpenCtx` holds there, the premise of `openAbort_of`'s stretches.

The call is that of `OpenTwo.lean`, for a library that also owns the hole. The state is built: no run is shown to reach it. Nothing uses where the library's code is.
-/

namespace ProverAsm.Witness.OpenTwo

open NativeRustcX64 hiding rcAddr
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Runtime.LibcWitness (wrt)
open ProverAsm.Runtime.LibcWitness.Two (End tbE)
open ProverAsm.Witness.TwoState ProverAsm.Witness.WarmProve ProverAsm.Witness.EntryProve ProverAsm.Witness.KeccakValues
open ProverAsm.Witness.PlaceCells (startOf)
open ProverAsm.Witness.Place.All (cellsAt)
open ProverX64V3Clmul.KeccakGkr

/-- The call `a` whose library also owns the bytes `U`. -/
def ownArgs (a : Rows.OpenCall) (U : BitVec 64 → Prop) : Rows.OpenCall := { a with σ := a.σ.addOwn U }

/-- **The entry for a library that also owns bytes `U` that are not mapped.** -/
theorem open_addOwn [Kraken.Labels] {rt : Runtime} {S S0 off : Nat} {tb cell : BitVec 64} {a : Rows.OpenCall} {m : MachineData} {U : BitVec 64 → Prop} (hS : Rows.openStack S0 ≤ S) (h : Rows.OpenEntry rt S tb cell off a m)
    (hRd : ∀ p, a.Rd p → (m.dmem.get? p).isSome) (hU : NoneOf U m.dmem) : Rows.OpenEntry (rt.unmapped U) S tb cell off (ownArgs a U) m := by
  obtain ⟨t, p1, p2, p3, p4, p5, p6, p7, rd, p8⟩ := h.pre
  obtain ⟨t, ready⟩ := LayerTwo.tcall_addOwn t h.ready hU
  have off' : ∀ {q : BitVec 64}, (m.dmem.get? q).isSome → ¬a.σ.own q → ¬(a.σ.addOwn U).own q := fun hm ho h' ↦ h'.elim ho (hU.absurd hm)
  exact {
    pre := ⟨t, p1, p2, p3, p4, p5, p6, p7, fun p hp ↦ ⟨off' (hRd p hp) (rd p hp).1, (rd p hp).2⟩, p8⟩
    image := ⟨h.image.1, fun q hq ↦ have ⟨a1, a2, a3⟩ := h.image.2 q hq; ⟨a1, off' a1 a2, a3⟩⟩
    link := h.link
    index := h.index
    threads := h.threads
    column := h.column
    point := h.point
    weights := h.weights
    mu := h.mu
    inst := h.inst
    eq := h.eq
    instance_ := h.instance_
    proof := h.proof
    ready := ready
    inTask := h.inTask
    thread := h.thread
    argsTop := h.argsTop
    args := fun p hp ↦ ⟨off' ((h.entry hS).args_mapped hp) (h.args p hp).1, (h.args p hp).2⟩ }

/-! ## On the host -/

open ProverAsm.Witness.ColdLib

attribute [local instance high] host2
attribute [local instance high] instLabelsOfHost

/-- **All premises of C9.16 and C9.17 hold together**, with two threads: the placed code of the prover, the contracts of the library, no data in the hole, the stack and the entry. There is a round over the step. -/
theorem open_row_two : ∃ (rt : Runtime) (S0 Sw : Nat) (tb cell : BitVec 64) (off k S : Nat), ProverAsm.Contract.Bus.Rows.BusCalls rt S0 Sw tb cell off ∧ HoleOff rt ∧ Placed Rows.openCode k ∧ Rows.openStack S0 ≤ S ∧
    rt.budget = S0 ∧ ∃ (a : Rows.OpenCall) (m : MachineData), a.X.T = 2 ∧ 0 < a.rounds ∧ Rows.OpenEntry rt S tb cell off a m := by
  obtain ⟨_⟩ := end_exists
  have hB := States.busCalls_two (startOf cellsAt scratchDtpoffLabel)
  obtain ⟨k, hk⟩ := ProveLayer.ToSkip.placed_in hB.list 6 11 rfl rfl
  obtain ⟨col, hs, -⟩ := column_exists 5 #[(default : KeccakState)]
  obtain ⟨cl, hp, hw, hmu⟩ := claim_exists
  refine ⟨_, _, _, _, _, _, k, Rows.openStack States.holeLib.budget, hB, States.holeOff_lib, hk, Nat.le_refl _, rfl, ?_⟩
  obtain ⟨a, m, h1, -, -, -, -, -, h, h7, h8⟩ := open_entry_two (B := States.libBudget) (S := Rows.openStack States.holeLib.budget) hostFacts2 ColdFill.threads2 (by decide) hs hp hw hmu (inst := List.replicate 9 1) rfl cl
    (bw := Array.replicate 4096 1) Array.size_replicate
  have h2 := open_addOwn (S0 := States.holeLib.budget) (Nat.le_refl _) h h7 h8
  rw [show cellW = tbP + addrOf workerIdDtpoffLabel from by rw [tb_eq]; rfl] at h2
  exact ⟨ownArgs a InHole, m, h1, Nat.succ_pos _, h2⟩

/-- **The premises at one call of `open`** (`OpenCtx`) hold there. -/
theorem open_ctx_two : ∃ (S0 Sw : Nat) (tb cell : BitVec 64) (off k : Nat) (c : OpenFn.OCall), c.X.T = 2 ∧ OpenFn.OpenCtx S0 Sw tb cell off k c := by
  obtain ⟨rt, S0, Sw, tb, cell, off, k, S, hB, hO, hk, hS, hb, a, m, hT, -, h⟩ := open_row_two
  exact ⟨S0, Sw, tb, cell, off, k, a.toCall rt S m, hT, hB, hO, hk, hS, hb, h.thread, h.entry hS⟩

#guard_axioms open_row_two
#guard_axioms open_ctx_two

end ProverAsm.Witness.OpenTwo
