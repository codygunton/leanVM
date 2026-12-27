module

public import ProverAsm.Witness.CommitMerkle
public import ProverAsm.Contract.Commit.TransformOnce
public import ProverAsm.Runtime.DispatchRt

/-!
# `transform`'s preconditions off the hole hold with the Merkle sink

`transform_preOnce_merkle`: `TransformPreOnce InHole` at the window of `transform_pre_merkle`. So its clauses hold
together: `transform`'s stack is off the hole and off the job's `Fresh`, the job's bytes are off what the pool's code
uses (there is one thread, the job's heap is empty at the entry, and `Fresh` is not data memory), and the clauses of
`TransformPre` hold at the sink's stack `2 ^ 64`.

Two hypotheses stay. `hmodel` is the trusted steps at the stack `2 ^ 64`, where they are facts of the model
(`sinkStepsRealized_model`). `hsink` is the sink's code (`SinkAdmissibleOnce`). For the job of `commit_keeping`,
`pubRealized` and `runWinAdmissible` prove these. The model's flags are at `aM` here, below the hole.
-/

@[expose] public section

namespace ProverAsm.Witness.CommitMerkle

open NativeRustcX64 LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.KeccakHash XmssAsm.Witness
  ProverAsm.Runtime ProverAsm.Runtime.MerkleInst ProverAsm.Statement ProverAsm.Statement.Commit
  ProverAsm.Statement.Commit.X64 ProverAsm.Model.Merkle ProverAsm.Contract.Commit
  ProverAsm.Contract.Commit.Merkle ProverAsm.Witness.Commit

/-- The witness's stack is below the hole. -/
theorem sTr_off_hole : ∀ q, scratchRet sTr 0 q → ¬ InHole q := fun q hq hh ↦ by
  have hs : (rspOf sTr - BitVec.ofNat 64 0).toNat + (0 + 8) ≤ 2 ^ 62 := by decide +kernel
  have := ((inRange_iff (by omega)).mp hq).2
  unfold InHole at hh
  omega

/-- **The Merkle sink's job meets `transform`'s preconditions off the hole**, in a program `exe` whose sink code
realizes the claims' steps for the calls whose stacks are off the hole (`hsink`). -/
theorem transform_preOnce_merkle (exe : Executable) (Ss : Nat) (L : DataMem → List (BitVec 64 × Nat))
    (O : List (BitVec 64 × Nat)) (hLa : ∀ d, AlignedWords (L d)) (hOa : AlignedWords O)
    (hmodel : SinkStepsRealized exe rt (2 ^ 64) aTr.sink jM JM HM 1 2 aTr.firstRow (aTr.blockLog 1) blkM L O
      (Ctx.mStepsL (cstep cxW pM wBase wUptr 2 0 ArenaM (fun _ ↦ aM)) 0) l0
      (jM.Ready aTr.firstRow aTr.windowRows (aTr.blockLog 1) blkM) (MerkleSame pM ArenaM FreeM))
    (hsink : SinkAdmissibleOnce InHole (dispatchRo 1) exe rt Ss 1 aTr jM JM HM) :
    TransformPreOnce InHole exe rt 0 Ss σ 1 0x4000 0x5000 0x6000 scr aTr jM JM HM sTr := by
  have hpre := transform_pre_merkle exe (2 ^ 64) L O hLa hOa hmodel
  have hs : StackOk sTr 0 := hpre.2.2.1.1
  have hvt : VtablesAt dm transformVtables := by
    obtain ⟨-, -, -, -, -, -, -, -, -, hvt, -⟩ := id hpre
    exact hvt
  have hHM : HM sTr.dmem = [] := by
    show HM dm = []
    unfold HM merkleHeap
    split
    · exact absurd ‹_› not_once
    · rfl
  refine ⟨fun q hq ↦ ⟨sTr_off_hole q hq, fun hf ↦ ?_⟩, fun _ _ h ↦ absurd h.1 (by decide), fun q ⟨b, hb, _⟩ ↦ ?_,
    fun q ha ↦ ⟨fun hc ↦ arena_none ha (PoolReady.reads_mapped hpre.2.2.2.1 (.inl hc)), ?_,
      fun h ↦ absurd h.1 (by decide)⟩, fun d d' hs q hj hf hc ↦ ?_, ⟨fun q hq hs ↦ ?_, fun h ↦ absurd h (by decide)⟩,
    fun h ↦ absurd h (by decide), ⟨2 ^ 64, hpre⟩, hsink⟩
  · have hm := hs.2.2 _ (show (q - (rspOf sTr - BitVec.ofNat 64 0)).toNat < 0 + 8 from hq)
    rw [← ProverAsm.Runtime.eq_add_of_inRange (show InRange (rspOf sTr - BitVec.ofNat 64 0) (0 + 8) q from hq)] at hm
    exact arena_none hf hm
  · rw [hHM] at hb
    cases hb
  · rintro (⟨h, -⟩ | ⟨v, hv, hin⟩)
    · exact absurd h (by decide)
    · exact arena_none ha (mapped_inRange (hvt v hv).1.1 hin)
  · exact (show MerkleSame pM ArenaM FreeM d d' from hs).outside q hf hc fun hp ↦ hj (.inl (.inl hp))
  · exact regionsApart_of (scr.regions 1) [(rspOf sTr - BitVec.ofNat 64 0, 0 + 8)] (by decide +kernel) q hq
      ⟨_, List.mem_cons_self, hs⟩

end ProverAsm.Witness.CommitMerkle

#guard_axioms ProverAsm.Witness.CommitMerkle.transform_preOnce_merkle
