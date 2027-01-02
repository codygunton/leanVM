module

public import Spec.Verifier.Parameters
import ProverAsm.Heavy

/-!
# Every later commitment has sixteen lanes

`ladder_fold`: in the ladder of each admissible size and rate, every level after the first one folds four variables, the last one too. So the commitment that it opens has `2 ^ 4` lanes, as
`OpenPre` asks of a `LigeroWitness`.
-/

namespace ProverX64V3Clmul.Whir.Open

open LeanVM.Parameters.Whir

public section

theorem ladder_fold {μ r : Nat} {ls : List Level} (h : ladder μ r = some ls) : ∀ l ∈ ls.tail, 2 ^ l.fold = 16 := by
  have key : ∀ μ ≤ maxLogStack, ∀ r ≤ 4, ∀ ls, ladder μ r = some ls → ∀ l ∈ ls.tail, 2 ^ l.fold = 16 := by
    have : ∀ μ < maxLogStack + 1, ∀ r < 5, ((ladder μ r).getD []).tail.all (fun l ↦ 2 ^ l.fold == 16) = true := by decide +kernel
    intro μ hμ r hr ls h l hl
    have := this μ (by omega) r (by omega)
    rw [h] at this
    exact beq_iff_eq.mp (List.all_eq_true.mp this l hl)
  have hA : Admissible μ r := by
    unfold ladder at h
    split at h
    · assumption
    · cases h
  exact key μ hA.2.1 r hA.2.2.2 ls h

end

#guard_axioms ladder_fold

end ProverX64V3Clmul.Whir.Open
