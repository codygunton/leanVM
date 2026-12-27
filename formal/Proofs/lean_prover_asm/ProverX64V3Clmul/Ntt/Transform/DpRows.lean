module

public import ProverAsm.Contract.Commit.TransformJobs
import ProverAsm.Contract.Commit.Equiv
import ProverAsm.Model.Ntt.Drivers.Transform
import ProverAsm.Heavy

/-!
# The deep pass's rows are the codeword's

`blockRows_deep`: a task of the deep pass runs the layers from `deep_start` on its own rows. If the window's rows are
the codeword's before these layers (`beforeDeepAt`), the task's rows after them are the codeword's (`blockRows`). So the
sink's block of the pass is the block of the statement.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open LeanVM.Parameters ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Model.Ntt
open ProverAsm.Contract.Commit ProverAsm.Contract.Commit.TransformJobs ProverAsm.Contract.Commit.Equiv

public section

/-- **Task `k`'s rows after the deep layers**, on a window of whole blocks of `2^lt` rows that holds the codeword before
these layers. -/
theorem blockRows_deep (p : Plan) {start lt first held k : Nat} {lane : Nat → Array K} {f : Buf}
    (hs : start ≤ p.deepStart) (hd : p.deepStart ≤ p.logD) (hN : p.logD ≤ 63) (hsub : p.logD - p.deepStart ≤ lt)
    (h1 : 2 ^ lt ∣ first) (h2 : 2 ^ lt ∣ held) (hdom : first + held ≤ 2 ^ p.logD) (hk : first ≤ k * 2 ^ lt)
    (hk' : k * 2 ^ lt + 2 ^ lt ≤ first + held)
    (hf : ∀ q, first ≤ q → q < first + held → ∀ l < p.numNtts, f q l = beforeDeepAt p.logD start p.deepStart lane q l) :
    blockRows p.logD start p.numNtts lt lane (k * 2 ^ lt) = deepRows p lt k f := by
  unfold blockRows deepRows
  refine List.map_congr_left fun x hx => ?_
  have hx := List.mem_range.mp hx
  have hn : 0 < p.numNtts := Nat.pos_of_ne_zero fun h => by rw [h, Nat.mul_zero] at hx; omega
  have hr : x / p.numNtts < 2 ^ lt := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hx)
  have hl : x % p.numNtts < p.numNtts := Nat.mod_lt _ hn
  generalize x / p.numNtts = r at hr
  generalize x % p.numNtts = l at hl
  have hw : InWin first held (k * 2 ^ lt + r) := ⟨by omega, by omega⟩
  rw [codewordAt_eq p.logD start (Nat.le_trans hs hd) hN lane _ l (by omega)]
  have e := layers_add (AdditiveNtt.standard p.logD).twiddle p.logD (p.deepStart - start) (p.logD - p.deepStart) start
    fun q l => (lane l).getD (q % 2 ^ (p.logD - start)) 0
  rw [show start + (p.deepStart - start) = p.deepStart by omega,
    show p.deepStart - start + (p.logD - p.deepStart) = p.logD - start by omega] at e
  rw [e]
  refine layers_congr _ p.logD (p.logD - p.deepStart) p.deepStart _ f _ l (by omega) fun q hq => ?_
  have hq := hw.of_sameBlock h1 h2 hsub hq
  rw [hf q hq.1 hq.2 l hl, beforeDeepAt_eq p.logD start p.deepStart hs hd hN lane q l (Nat.lt_of_lt_of_le hq.2 hdom)]

end

#guard_axioms blockRows_deep

end ProverX64V3Clmul.Ntt.Transform
