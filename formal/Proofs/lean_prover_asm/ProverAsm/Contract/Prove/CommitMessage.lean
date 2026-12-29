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
- `build_msgNe`: at the commitment's start, from `BuildPost32` and from the word at `1832(%rsp)` kept since the build's
  end (2656). In the pinned code one store names the word, at 2603, before the build's end.
- `run_msgNe`: the same with the build's result proved, for a run at the verifier's layout (`build_isSome`).
- `start_msgNe`: the transcript's start (2950 to 3267) keeps the fact, from its postcondition `StartPost`.

**Open.** The code from 2656 to 2950 has no contract here: `build_msgNe`'s premise on the word is the caller's for it.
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

/-- **The message's address at the commitment's start `m0`**, from the build's end `m`: the build has a witness, and the
code between the two keeps the word at `1832(%rsp)`. -/
theorem build_msgNe [Kraken.Labels] {rt : Runtime} {S T : Nat} {σ : RtState} {pool wp cell tb : BitVec 64}
    {sc : Scratches} {a : BuildArgs} {m1 : MachineData} (h : BuildPostRt32 rt S σ T pool wp cell tb sc proveBuildLoc a
        m1 m)
    (hw : ∀ chunk, 0 < chunk →
      (ProverAsm.Model.Witness.Columns.build chunk a.fill a.run a.stackLayout).isSome)
    (hk : frameWord m0 1832 = frameWord m 1832) : proveCommitLoc.msg m0 ≠ 0 := by
  obtain ⟨_, chunk, hc, hrsp, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hW⟩ := h
  obtain ⟨w, e⟩ := Option.isSome_iff_exists.mp (hw chunk hc)
  have hW := hW w e
  have hf : proveBuildLoc.witness m1 = frameAt m 1824 := by
    show off (rspOf m1) 1824 = off (rspOf m) 1824
    rw [hrsp]
  rw [hf] at hW
  show BitVec.ofNat 64 (frameWord m0 1832) ≠ 0
  rw [hk]
  exact witness_msgNe hW

/-- **The message's address at the commitment's start `m0`** for an execution's run: the arguments agree with the rows
`acc`, their layout is the verifier's of the rows' sizes, and the code after the build keeps the word at
`1832(%rsp)`. -/
theorem run_msgNe [Kraken.Labels] {rt : Runtime} {S T : Nat} {σ : RtState} {pool wp cell tb : BitVec 64}
    {sc : Scratches} {a : BuildArgs} {m1 : MachineData} (h : BuildPostRt32 rt S σ T pool wp cell tb sc proveBuildLoc a
        m1 m)
    {κ : Nat} {img : LeanVM.Semantics.MemoryImage κ} {acc : LeanVM.Prover.Rows} {bytecode : List K}
    {L : LeanVM.Protocol.Verifier.Layout}
    (hL : LeanVM.Protocol.Verifier.buildLayout bytecode κ (acc.tabs.toList.map (·.size)) = some L)
    (hl : a.stackLayout = ProverAsm.Model.Witness.Columns.StackLayout.ofLayout L) (hmem : acc.mem.size = 2 ^ κ)
    (hbc : acc.bc.size = 2 ^ L.logBytecode) (hr : ProverAsm.Model.Witness.Columns.RunAgrees img acc a.run)
    (hfill : ProverAsm.Model.Witness.Columns.FillsTables acc L.tableLogHeights a.fill)
    (hk : frameWord m0 1832 = frameWord m 1832) : proveCommitLoc.msg m0 ≠ 0 :=
  build_msgNe h (fun chunk hc => by
    rw [hl]
    exact ProverAsm.Model.Witness.Columns.build_isSome hL hmem hbc hr hfill hc) hk

/-- **The transcript's start keeps the message's address**: it writes no byte of the word at `1832(%rsp)`. -/
theorem start_msgNe [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σ' : RtState} {iv pi : LeanVM.Protocol.Digest256}
    {pv : ProverAsm.Statement.TranscriptTier.VecHdr} (hF : ProverAsm.Contract.Transcript.ProveFrame rt S σ m)
    (h : ProverAsm.Contract.Transcript.StartPost rt S σ iv pi m m0 σ' pv) (hm : proveCommitLoc.msg m ≠ 0) :
    proveCommitLoc.msg m0 ≠ 0 := by
  have hnw : (rspOf m).toNat + 2888 ≤ 2 ^ 64 := hF.noWrap
  have hS : S ≤ (rspOf m).toNat := hF.rtPre.1.1
  have hs : (rspOf m - BitVec.ofNat 64 S).toNat = (rspOf m).toNat - S := ProverAsm.Commit.X64.toNat_sub_ofNat hS
  have w : WordAt m.dmem (frameAt m 1832) 8 (frameWord m 1832) :=
    ⟨fun i hi => by
      show (m.dmem.get? (rspOf m + BitVec.ofNat 64 1832 + BitVec.ofNat 64 i)).isSome
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hF.frame _ (by omega), rfl⟩
  have w0 : WordAt m0.dmem (frameAt m 1832) 8 (frameWord m 1832) := by
    refine w.of_agree fun i hi => h.post.same _ fun hx => ?_
    have e : frameAt m 1832 + BitVec.ofNat 64 i = frameAt m (1832 + i) := by
      show rspOf m + BitVec.ofNat 64 1832 + BitVec.ofNat 64 i = rspOf m + BitVec.ofNat 64 (1832 + i)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have en : (frameAt m (1832 + i)).toNat = (rspOf m).toNat + (1832 + i) := by
      show (rspOf m + BitVec.ofNat 64 (1832 + i)).toNat = _
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 1832 + i < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (by omega)]
    rw [e] at hx
    rcases hx with hx | hx | hx | ⟨r, hr, hx⟩
    · exact hF.own _ (by omega) hx
    · have := hF.frame (1832 + i) (by omega)
      have hx : (m.dmem.get? (rspOf m + BitVec.ofNat 64 (1832 + i))).isNone := hx
      rw [Option.isNone_iff_eq_none.mp hx] at this
      cases this
    · unfold scratch at hx
      rw [NativeRustcX64.Sym.inRange_iff (by rw [hs]; omega), hs, en] at hx
      omega
    · obtain ⟨s, hsm, rfl⟩ := List.mem_map.mp hr
      have hd : ∀ s ∈ ProverAsm.Contract.Transcript.initSlots ++ ProverAsm.Contract.Transcript.announceSlots,
          0 < s.2 ∧ s.1 + s.2 ≤ 2888 ∧ (s.1 + s.2 ≤ 1832 ∨ 1840 ≤ s.1) := by decide
      obtain ⟨h1, h2, h3⟩ := hd s hsm
      have hx := (ProverAsm.Transcript.X64Tier.Init.slot_inRange hF.noWrap h1 h2).mp hx
      rw [en] at hx
      omega
  have hw : frameWord m0 1832 = frameWord m 1832 := by
    show wordOf m0.dmem (off (rspOf m0) 1832) 8 = _
    rw [h.post.rsp]
    exact w0.2
  show BitVec.ofNat 64 (frameWord m0 1832) ≠ 0
  rw [hw]
  exact hm

end

end

#guard_axioms witness_msgNe
#guard_axioms build_msgNe
#guard_axioms run_msgNe
#guard_axioms start_msgNe

end ProverAsm.Contract.Prove
