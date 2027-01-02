import ProverAsm.Contract.Prove.WarmStart
import ProverAsm.Contract.Prove.ReferenceStack
import ProverAsm.Model.End.WitnessFits
import ProverAsm.Model.OrchA.Pcs
import ProverAsm.Heavy

/-!
# The specification's witness of the build

**`witness_of_start`**: the specification has a witness `W` for the run that the build starts from, as the code found the stack's log-size admitted, and the stack that the build makes is `W`'s without the zeros at its end, with the layout's sizes.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.BusInputs

open NativeRustcX64 LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Extraction LeanVM.Protocol.Verifier
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Model.End (ReplayFacts)

variable [Host] {cold : Option Nat} {rt : Runtime} {S : Nat} {σ : RtState} {tb : BitVec 64} {off : Nat} {prog : LeanIsaProgram} {input : PublicInput} {t : Execution prog} {a : BuildArgs} {T : Nat} {pool wp : BitVec 64}
  {sc : Scratches} {m : MachineData}

/-- **The specification has a witness for the run of the build.** -/
theorem witness_of_start (R : ReplayFacts prog input t) (F : WarmStartAt cold rt S σ tb off prog t.memory R.steps a T pool wp sc m) (hlog : prog.logSize < 30) : ∃ W, witness? prog input t = some W := by
  obtain ⟨L, hL, hs, hbc⟩ := F.rows.layout F.layout
  have h : L.stackLog ≤ Whir.maxLogStack := Nat.le_trans (Nat.le_of_eq (congrArg ProverAsm.Model.Witness.Columns.StackLayout.mu hs).symm) F.admitted
  refine Option.isSome_iff_exists.1 ((ProverAsm.Model.End.witness?_isSome_iff hlog R.boundary R.replay R.size R.rows).2 ?_)
  rw [R.rows] at hL
  unfold buildLayout at hL
  split at hL
  · cases hL
  split_ifs at hL
  obtain rfl := Option.some.inj hL
  rw [← show _ = prog.logSize from hbc]
  exact h

/-- **The stack that the build makes is the witness's**, and the layout's sizes are its sizes. -/
theorem stack_of_start (R : ReplayFacts prog input t) (F : WarmStartAt cold rt S σ tb off prog t.memory R.steps a T pool wp sc m) {W : LeanVM.Prover.Witness} (hW : witness? prog input t = some W) {chunk : Nat} {w : ProverAsm.Model.Witness.Columns.StackWitness}
    (hc : 0 < chunk) (hb : ProverAsm.Model.Witness.Columns.build chunk a.fill a.run a.stackLayout = some w) (hn : w.q.size = a.layout.shape.nLanes * 2 ^ (a.layout.shape.mu - 6)) (hl : a.layout.shape.nLanes ≤ 64) :
    ProverAsm.Model.OrchA.StackCut w.q W.stack W.layout.stackLog ∧ a.layout.shape.mu = W.layout.stackLog ∧ W.layout.logMemory = a.mem.len.log2 ∧ W.rows = a.layout.rows.toList := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := F.rows.reference F.layout R.replay hW hc hb
  refine ⟨⟨_, hl, by rw [hn, h3], fun i ↦ ?_⟩, h3, h4, h5⟩
  rw [h1]
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_append]
  by_cases hi : i < w.q.size
  · rw [ite_eq_left hi]
  · rw [ite_eq_right hi, Array.getElem?_eq_none (show w.q.size ≤ i by omega), Array.getElem?_replicate]
    split_ifs <;> rfl

#guard_axioms witness_of_start
#guard_axioms stack_of_start

end ProverX64V3Clmul.Shim.ProveJoin.BusInputs
