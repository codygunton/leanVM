module

public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next.StepAny
import ProverAsm.Heavy

/-!
# `next` (x86-64): the contract

- `μ_at`, `μ_ge`, `node_ge`, `fact_ge`: the measure at the cuts of the calls. `need`: the segment ends that the walk needs.
- `next_go`: the whole walk, by the measure of the cut.
- `next_fn`: **`next`'s contract** (`NextFn`), from `grow_one`'s and `reserve_rehash`'s.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (RHint)
open ProverAsm.Model.End (StrRefAt ReadsIn)
open ProverAsm.Runtime.HashTable (RawTable)
open ProverX64V3Clmul.Execute.ExecutePlanNext (code)

public section

theorem μ_at (g : Nat → BitVec 64) (d : MachineData) : μ 13 g d = 4 * T + 4 ∧ μ 14 g d = 4 * T + 3 ∧ μ 15 g d = 4 * T + 1 ∧
    μ 16 g d = 4 * T := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (unfold μ; simp only)

theorem μ_ge (j : Nat) (g : Nat → BitVec 64) (d : MachineData) : μ (j + 24) g d = 4 * T + 2 := by
  unfold μ
  split <;> first | (exfalso; omega) | rfl

theorem node_ge (j : Nat) : node (j + 24) = node 24 := by
  unfold node
  split <;> first | (exfalso; omega) | rfl

theorem fact_ge (c : NC) (cur : List Region) (j : Nat) [Kraken.Labels] : fact c cur (j + 24) = fact c cur 24 := by
  unfold fact
  split <;> first | (exfalso; omega) | rfl

/-- The segment ends that the walk needs from a cut of measure `v`. -/
def need (v : Nat) : Nat := if v < 4 * T + 2 then 0 else if v < 4 * T + 4 then 1 else 3

theorem need_mono {v w : Nat} (h : v ≤ w) : need v ≤ need w := by
  unfold need
  split <;> split <;> (try split) <;> (try split) <;> omega

section
variable [Host] {c : NC} {K : Nat} {rt : Runtime} {tb : BitVec 64} {stop : MachineState → Prop} {cur : List Region}
  {g : Nat → BitVec 64} {st : MachineState}

/-- **The whole walk**, from each cut. -/
theorem next_go (he : c.Entry) (hbud : rt.budget ≤ c.S) (hp : Placed code K) (hG : GrowOneFn rt c.S tb stop) (hR : StrRehashFn rt c.S tb stop) :
    ∀ (n k : Nat) (cur : List Region) (j : Nat) (g : Nat → BitVec 64) (st : MachineState), μ j g st.data < n → need (μ j g st.data) ≤ k →
      c.x.At K cur (node j) (fact c cur j) g st → GO rt tb stop c k cur st
  | 0, _, _, _, _, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, k, cur, j, g, st, hn, hk, hA => by
    by_cases h13 : j = 13
    · subst h13
      rw [(μ_at _ _).1] at hn hk
      have h3 : 3 ≤ k := Nat.le_trans (by unfold need; rw [ite_eq_right (by omega), ite_eq_right (by omega)]) hk
      obtain ⟨k, rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
      refine go_absent he hp hR hA (fun cur' g' st2 h ↦ ?_) fun j g' st2 hj h ↦ ?_
      · have e := (μ_at g' st2.data).2.1
        exact next_go he hbud hp hG hR n k cur' 14 g' st2 (by rw [e]; omega) (by
          rw [e]; unfold need; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; omega) h
      · rcases hj with rfl | rfl
        · have e := (μ_at g' st2.data).2.2.2
          exact next_go he hbud hp hG hR n _ cur 16 g' st2 (by rw [e]; omega) (by
            rw [e]; unfold need; rw [ite_eq_left (by omega)]; omega) h
        · have e := μ_ge 0 g' st2.data
          exact next_go he hbud hp hG hR n _ cur 24 g' st2 (by rw [e]; omega) (by
            rw [e]; unfold need; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; omega) h
    · by_cases h24 : j < 24
      · exact go_goal he (step_any he hbud hp h24 h13 hA) fun j' g' st' h1 h2 ↦
          next_go he hbud hp hG hR n k cur j' g' st' (by omega) (Nat.le_trans (need_mono (Nat.le_of_lt h2)) hk) h1
      · obtain ⟨j, rfl⟩ : ∃ j', j = j' + 24 := ⟨j - 24, by omega⟩
        rw [μ_ge] at hn hk
        rw [node_ge, fact_ge] at hA
        have h1 : 1 ≤ k := Nat.le_trans (by unfold need; rw [ite_eq_right (by omega), ite_eq_left (by omega)]) hk
        obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        refine go_grow he hp hG hA fun cur' g' st2 h ↦ ?_
        have e := (μ_at g' st2.data).2.2.1
        exact next_go he hbud hp hG hR n k cur' 15 g' st2 (by rw [e]; omega) (by
          rw [e]; unfold need; rw [ite_eq_left (by omega)]; omega) h

/-- **`next`'s contract in a claim**, with `S` bytes of stack for its callees and `frameSize` for it. -/
theorem next_fn {S : Nat} (hbud : rt.budget ≤ S) (hent : Kraken.label! ProverX64V3Clmul.Execute.ExecutePlanNext.entryLabel = Host.addrOf K)
    (hp : Placed code K) (hG : GrowOneFn rt S tb stop) (hR : StrRehashFn rt S tb stop) : NextFn rt (S + frameSize) tb stop := by
  intro y R W cs m hP
  obtain rfl := hP.block
  rw [hent]
  exact next_go (c := ⟨y, S, R, W, m⟩) hP hbud hp hG hR _ 3 _ 0 _ _ (Nat.lt_succ_self _) (by unfold need; split <;> (try split) <;> omega)
    (entry_at (c := ⟨y, S, R, W, m⟩) hP)

end

end

#guard_axioms next_fn

end ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next
