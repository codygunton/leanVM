module

public import ProverAsm.Contract.Layout.Build
public import ProverAsm.Contract.Prove.TranscriptAnnounce
public import ProverAsm.Model.Witness.Columns.Values
public import Bridge.ProverAsm.Statement.Commit.X64
import ProverAsm.Commit.X64.Ood.Point
import ProverAsm.Commit.X64.Absorb.ASink
import ProverAsm.Transcript.X64Tier.Init.Spec
import ProverAsm.Model.Witness.Columns.NoWitness
import ProverAsm.Heavy

/-!
# The commitment's message is not at address 0

`commit_keeping` takes `proveCommitLoc.msg m0 ≠ 0` at its start `m0` (3267): the gathered pass's closure tests the
pointer of the lane-major message. `CommitPre` does not say it. The message is the stacked witness, a `Vec` that
`layout::build` leaves at `1824(%rsp)`, with its buffer's address at `1832(%rsp)`. The layout's statement
(`Stages.WitnessAt`) says that a `Vec`'s buffer is not at address 0.

- `witness_msgNe`: the fact at a state that holds the `Witness`.
-/

namespace ProverAsm.Contract.Prove

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open LeanVM.Parameters ProverAsm.Contract.Layout

public section

section
variable {m m0 : MachineData}

/-- **The buffer of a `Vec` at `1824(%rsp)`** is not at address 0. -/
theorem vec_msgNe {α : Type} {R : BitVec 64 → Prop} {size align : Nat} {elem : DataMem → BitVec 64 → α → Prop}
    {xs : List α} (h : ProverAsm.Statement.VecAt R size align elem m.dmem (frameAt m 1824) xs) :
    proveCommitLoc.msg m ≠ 0 := by
  obtain ⟨_, ptr, -, ⟨hlt, hb, -⟩, -, -, -, hne, -⟩ := h
  have hlt : ptr < 2 ^ 64 := hlt
  have e : ptr.toUInt64.toNat = ptr := by
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt]
  have hu : UsizeAt m.dmem (frameAt m 1832) ptr := by
    refine ⟨hlt, ?_⟩
    rw [← ProverAsm.Commit.X64.Ood.leBytes_lane, e]
    have ha : frameAt m 1832 = ProverAsm.Statement.at' (frameAt m 1824) 8 := by
      show rspOf m + BitVec.ofNat 64 1832 = rspOf m + BitVec.ofNat 64 1824 + BitVec.ofNat 64 8
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [ha]
    exact hb
  have hw : frameWord m 1832 = ptr := ProverAsm.Commit.X64.Absorb.usizeAt_wordOf hu
  show BitVec.ofNat 64 (frameWord m 1832) ≠ 0
  rw [hw]
  intro h0
  have := congrArg BitVec.toNat h0
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this
  exact hne this

/-- **The stacked witness is not at address 0**, at a state that holds the `Witness`. -/
theorem witness_msgNe {R : BitVec 64 → Prop} {q : List K} {virtOut virtIn : List (List K)}
    {layout : DataMem → BitVec 64 → Prop} {logMem nLog depth steps : Nat}
    (h : ProverAsm.Statement.WitnessAt R m.dmem (frameAt m 1824) q virtOut virtIn layout logMem nLog depth
      steps) :
    proveCommitLoc.msg m ≠ 0 :=
  vec_msgNe h.1

end

end

#guard_axioms witness_msgNe

end ProverAsm.Contract.Prove
