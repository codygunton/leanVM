import ProverAsm.Commit.X64.Keep.End
import ProverAsm.Heavy

/-!
# C5.05: two ways to finish a commitment agree

`FinishRoutesAgree` compares two ends of `commit_keeping`. It is a corollary of the landed end `CommitEnd`, which names the root, the cut tree and
the codeword as functions of the message and the sizes.
-/

namespace Deployment.C5.Target

open NativeRustcX64 ProverAsm.Runtime LeanVM.Parameters
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Commit.X64.Keep (CommitEnd)

/-- **C5.05, both ways to finish agree.** Two commitments of the same message at the same sizes, whatever each keeps of the codeword (all of it, the
part before the deep layers, or nothing), end with the same root, the same cut tree and a codeword record of the same rows.

The premises are two ends `CommitEnd` with equal message, `log_n` and rate. The threads, the runtimes, the scratches and the starts may differ. That
the pinned code reaches `CommitEnd` on each way is `keep_spec`, with its own premises. No pair of real runs is shown here. -/
def FinishRoutesAgree [Kraken.Labels] : Prop :=
  ∀ (rt rt' : Runtime) (S S' : Nat) (σ σ' : RtState) (T T' : Nat) (pool wp cell pool' wp' cell' : BitVec 64)
    (sc sc' : Scratches) (msg : List K) (m0 d m0' d' : MachineData),
    CommitEnd rt S σ T pool wp cell sc msg m0 d → CommitEnd rt' S' σ' T' pool' wp' cell' sc' msg m0' d' →
    proveCommitLoc.logN m0 = proveCommitLoc.logN m0' → proveCommitLoc.rate m0 = proveCommitLoc.rate m0' →
    let logN := proveCommitLoc.logN m0
    let ρ := proveCommitLoc.rate m0
    let N := logN - 6 + ρ
    let nLanes := msg.length / 2 ^ (logN - 6)
    let rw := rowWordsOf nLanes
    let word := committedWord logN ρ msg
    let lane := laneMsg msg nLanes rw (2 ^ (logN - 6))
    (∃ root, DigestsAt d.dmem (proveCommitLoc.root m0) [root] ∧
      DigestsAt d'.dmem (proveCommitLoc.root m0') [root]) ∧
    (∃ np np', CutTreeAt d.dmem (proveCommitLoc.tree m0) np N (cutOf N) word ∧
      CutTreeAt d'.dmem (proveCommitLoc.tree m0') np' N (cutOf N) word) ∧
    CodewordAt d.dmem (proveCommitLoc.codeword m0) N ρ rw lane msg ∧
    CodewordAt d'.dmem (proveCommitLoc.codeword m0') N ρ rw lane msg

theorem FinishRoutesAgree_holds [Kraken.Labels] : FinishRoutesAgree := by
  rintro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ msg m0 d m0' d' ⟨_, _, _, _, np, h, -⟩ ⟨_, _, _, _, np', h', -⟩ hn hr
  obtain ⟨-, -, -, -, -, -, root, -, -, -, word, -, -, tree, -⟩ := h
  obtain ⟨-, -, -, -, -, -, root', -, -, -, word', -, -, tree', -⟩ := h'
  rw [← hn, ← hr] at root' word' tree'
  exact ⟨⟨_, root, root'⟩, ⟨np, np', tree, tree'⟩, word, word'⟩

#guard_axioms FinishRoutesAgree_holds

end Deployment.C5.Target
