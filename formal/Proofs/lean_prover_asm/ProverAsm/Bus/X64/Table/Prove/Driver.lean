module

public import ProverAsm.Contract.Bus.Equiv
public import ProverAsm.Model.Bus.Stages
import ProverAsm.Heavy

/-!
# The model's table sumcheck at the places where the machine's proof is cut

`table_sumcheck::prove` in the model (`Model/Table/Prove.lean`), cut where the proof of the machine code is cut:

- `driverAt a r`: the driver after `r` rounds; the next round binds `varAt a r`;
- `drawnAt a r`: in the round after them, its three scalars sent and its challenge drawn; `driverAt_succ`: the driver after the round;
- `sentAt a i`: after the rounds, the values of the first `i` tables' columns sent.

`driverAt_run`: **the driver after `r` rounds is the specification's state after `r` rounds** (`tableAt`): a run of the one is a run of the other, with the same sponge and bytes, and any function of the driver
that the relation `Rel` fixes has its value from the specification's state. `driverAt_chi` and `driverAt_eqr` are the cases that a row names: the point so far, and the weights of the next round.
-/

namespace ProverAsm.Bus.X64.Table.Prove

open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Contract.Bus ProverAsm.Model.Table
open ProverAsm.Model.Bus.Stages (tableAt sumcheck_split)
open ProverAsm.Model.Gkr (script_bind_assoc script_ret_bind)

@[expose] public section

/-- The driver at the start: the six tables with their forms, no state yet. -/
def driver0 (a : TableArgs) : Driver := ⟨initTables (a.ts.map toInput), eqTable (a.zeta.take (a.n - 1)), List.replicate a.n 0, 1, 0, 0⟩

/-- The variable that the round after `r` rounds binds. -/
def varAt (a : TableArgs) (r : Nat) : Nat := a.n - 1 - r

/-- **The model's driver after `r` rounds.** -/
def driverAt (a : TableArgs) : Nat → Script Driver
  | 0 => .ret (driver0 a)
  | r + 1 => (driverAt a r).bind (round a.zeta (varAt a r))

/-- **In the round after `r` rounds**, the three scalars are sent and the challenge is drawn: the driver before the round, and the challenge. -/
def drawnAt (a : TableArgs) (r : Nat) : Script (Driver × E) :=
  (driverAt a r).bind fun d ↦ (Script.sendList ((roundPoly a.zeta (varAt a r) d).eraseIdx 1)).bind fun _ ↦ Script.sampleE.bind fun rk ↦ .ret (d, rk)

/-- **After all rounds**, the values of the first `i` tables' columns are sent, and the first `j` of the next table's. -/
def sentAt (a : TableArgs) (i j : Nat) : Script Driver :=
  (driverAt a a.n).bind fun d ↦ (Script.sendList ((d.tables.take i).flatMap (evalsOf d.chi) ++ (evalsOf d.chi (d.tables.getD i default)).take j)).bind fun _ ↦ .ret d

/-- The specification's prover after `r` rounds on the call's tables: the challenges in the order received, and the tables folded at them. -/
abbrev specAt (a : TableArgs) (r : Nat) : Script (List E × TableState) := tableAt a.zeta (a.ts.map (·.tau)) (a.ts.map busFormTerms).toArray (tableColsA a.ts) r

end

public section

theorem driverAt_succ (a : TableArgs) (r : Nat) : driverAt a (r + 1) = (drawnAt a r).bind fun x ↦ .ret (nextDriver a.zeta (varAt a r) x.1 x.2) := by
  simp only [driverAt, drawnAt, script_bind_assoc, script_ret_bind]
  rfl

/-- **The driver's rounds are the specification's**, for continuations that agree on related states. -/
theorem driverAt_bind (a : TableArgs) (hS : (setupOf a.zeta a.ts).Ok) (hI : InputsOf (setupOf a.zeta a.ts) (a.ts.map toInput)) {γ : Type} :
    ∀ r, r ≤ a.n → ∀ (K : Driver → Script γ) (K' : List E × TableState → Script γ),
      (∀ d st cs, Rel (setupOf a.zeta a.ts) (a.n - r) d st → d.chi = List.replicate (a.n - r) 0 ++ cs.reverse → K d = K' (cs, st)) →
      (driverAt a r).bind K = (specAt a r).bind K'
  | 0, _, K, K', hK => hK _ _ [] (rel_init hS hI) (by simp [driver0])
  | r + 1, hr, K, K', hK => by
    rw [driverAt, script_bind_assoc, specAt, tableAt, List.replicate_succ', sumcheck_split, script_bind_assoc]
    refine driverAt_bind a hS hI r (by omega) _ _ fun d st cs hR hc ↦ ?_
    obtain ⟨m, hm⟩ : ∃ m, a.n - r = m + 1 := ⟨a.n - r - 1, by omega⟩
    have hv : varAt a r = m := by unfold varAt; omega
    have hn : a.n - (r + 1) = m := by omega
    rw [hm] at hR hc
    obtain ⟨hwire, hnext⟩ := round_step hS hR
    rw [hv, round_eq]
    change (Script.bind (Script.bind (Script.sendList ((roundPoly (setupOf a.zeta a.ts).zeta m d).eraseIdx 1)) _) K) = _
    simp only [sumcheckBy, script_bind_assoc, hwire]
    refine congrArg _ (funext fun _ ↦ congrArg Script.sample (funext fun rk ↦ ?_))
    refine hK _ _ (cs ++ [rk]) (by rw [hn]; exact hnext rk) ?_
    show d.chi.set m rk = _
    rw [hc, set_replicate, hn, List.reverse_append]
    rfl

section
variable {a : TableArgs} (hlen : a.ts.length = 6)
  (hshape : ∀ t ∈ a.ts, (∀ c ∈ t.cols, c.length = 2 ^ t.tau) ∧ ∀ p ∈ t.prods, p.1 < t.coeffs.length ∧ p.2.1 < t.coeffs.length) (hn : a.n ≤ a.zeta.length)
include hlen hshape hn

/-- **A run of the driver is a run of the specification**, to a state that is related to the driver. -/
theorem driverAt_run {r : Nat} (hr : r ≤ a.n) {sp sp' : Sponge} {d : Driver} {bytes : List UInt8} (h : transcriptRun (driverAt a r) sp = some (d, sp', bytes))
    {γ : Type} (f : Driver → γ) (g : List E × TableState → γ)
    (hfg : ∀ d st cs, Rel (setupOf a.zeta a.ts) (a.n - r) d st → d.chi = List.replicate (a.n - r) 0 ++ cs.reverse → f d = g (cs, st)) :
    ∃ x, transcriptRun (specAt a r) sp = some (x, sp', bytes) ∧ f d = g x := by
  obtain ⟨hS, hI⟩ := setupOf_ok a.zeta a.ts hlen hshape hn
  have key := congrArg (transcriptRun · sp) (driverAt_bind a hS hI r hr (fun d ↦ .ret (f d)) (fun x ↦ .ret (g x)) fun d st cs hR hc ↦ congrArg _ (hfg d st cs hR hc))
  simp only [transcriptRun_bind, h] at key
  rcases hs : transcriptRun (specAt a r) sp with _ | ⟨x, sp1, b1⟩
  · rw [hs] at key; cases key
  rw [hs] at key
  simp only [transcriptRun, Option.bind_some, Option.map_some, List.append_nil, Option.some.injEq, Prod.mk.injEq] at key
  obtain ⟨k1, rfl, rfl⟩ := key
  exact ⟨x, rfl, k1⟩

/-- **The point so far**: the challenges, the last coordinate first, and zeros. -/
theorem driverAt_chi {r : Nat} (hr : r ≤ a.n) {sp sp' : Sponge} {d : Driver} {bytes : List UInt8} (h : transcriptRun (driverAt a r) sp = some (d, sp', bytes)) :
    ∃ x, transcriptRun (specAt a r) sp = some (x, sp', bytes) ∧ d.chi = List.replicate (a.n - r) 0 ++ x.1.reverse :=
  driverAt_run hlen hshape hn hr h (·.chi) (fun x ↦ List.replicate (a.n - r) 0 ++ x.1.reverse) fun _ _ _ _ hc ↦ hc

/-- **The relation itself**, at the driver that the run gives. -/
theorem driverAt_rel {r : Nat} (hr : r ≤ a.n) {sp sp' : Sponge} {d : Driver} {bytes : List UInt8} (h : transcriptRun (driverAt a r) sp = some (d, sp', bytes)) :
    ∃ st, Rel (setupOf a.zeta a.ts) (a.n - r) d st := by
  obtain ⟨_, _, h⟩ := driverAt_run hlen hshape hn hr h (fun d ↦ ∃ st, Rel (setupOf a.zeta a.ts) (a.n - r) d st) (fun _ ↦ True) fun d st cs hR _ ↦ eq_true ⟨st, hR⟩
  exact of_eq_true h

/-- **The weights of the next round.** -/
theorem driverAt_eqr {r : Nat} (hr : r < a.n) {sp sp' : Sponge} {d : Driver} {bytes : List UInt8} (h : transcriptRun (driverAt a r) sp = some (d, sp', bytes)) :
    d.eqr = eqTable (a.zeta.take (varAt a r)) := by
  obtain ⟨st, hR⟩ := driverAt_rel hlen hshape hn hr.le h
  rw [hR.eqr (by omega), show a.n - r - 1 = varAt a r by unfold varAt; omega]
  rfl

end

#guard_axioms driverAt_run

end

end ProverAsm.Bus.X64.Table.Prove
