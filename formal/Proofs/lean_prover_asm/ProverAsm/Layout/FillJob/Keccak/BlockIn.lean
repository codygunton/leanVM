module

public import ProverAsm.Layout.FillJob.Keccak.RowRun
public import ProverAsm.Layout.FillJob.Keccak.StepsStart
public import ProverAsm.Layout.FillJob.Keccak.StepsCopy
public import ProverAsm.Layout.FillJob.Keccak.StepsPerm
public import ProverAsm.Layout.FillJob.Keccak.StepsScatter
public import ProverAsm.Layout.FillJob.Keccak.StepsKeccakF
public import ProverAsm.Keccak.X64.Scalar
public import ProverAsm.Heavy

/-!
# `KECCAK`'s block closure meets its contract

`keccakBlockIn`: `KeccakBlockIn` of the placed code: the start, the gather, the groups' permutations and the last
states' (`StepsStart` to `StepsKeccakF`), then the rows (`RowRun`). Its one stop is every stop entry (`StopsTo.all`):
`rows_run` takes the stop as a parameter, for a caller whose rows' `pc`s are in the program and name `KECCAK`s.
-/

namespace ProverAsm.Layout.FillJob.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Layout.FillJob.Block ProverAsm.Contract.Layout.FillJobKeccak
open ProverAsm.Model.Witness.Tables (runRows)

@[expose] public section

/-- **The cuts' facts**: before the rows (`preFact`), at the rows' head, at the end; no run is at another cut of a row,
since `rows_run` goes from the head to the end. -/
def factB [Kraken.Labels] (J : Job) (n : Nat) : (Nat → BitVec 64) → MachineData → Prop :=
  if n < 102 then preFact J n else if n = 102 then fun g m => ∃ j, RowH J j g m
  else if n < nE then fun _ _ => False else EAt J

end

public section

section
variable [Host] {k : Nat} {J : Job}

omit [Host] in
theorem factB_ok [Kraken.Labels] : FactOk factB := fun J n hn => by simp only [factB, hn, ↓reduceIte]

/-- At the rows' head on entry, of a smaller measure. -/
theorem to_head {j n : Nat} {g g' : Nat → BitVec 64} {d : MachineData} {st' : MachineState}
    (h : At2 k J.m0 8 J.Out H0 cW (RowH J j) g' st') (hμ : 256 * 33 < μ n g d) :
    Q k J st' ∨ ∃ n' g', At2 k J.m0 8 J.Out H0 (node n') (factB J n') g' st' ∧ μ n' g' st'.data < μ n g d := by
  refine .inr ⟨102, g', ?_, Nat.lt_of_le_of_lt ?_ hμ⟩
  · rw [show node 102 = cW from rfl]
    exact { h with p := by simp only [factB, show ¬ (102 : Nat) < 102 by decide, ↓reduceIte]; exact ⟨j, h.p⟩ }
  · simp only [μ, preCuts_length, show ¬ (102 : Nat) < 100 by decide, show ¬ (102 : Nat) = 100 by decide,
      show ¬ (102 : Nat) = 101 by decide, show 102 < nE by decide +kernel, rowSpan, ↓reduceIte]
    omega

/-- At the call of `keccak_f`, of a smaller measure. -/
theorem to_loop {n : Nat} {g g' : Nat → BitVec 64} {d : MachineData} {st' : MachineState}
    (h : At2 k J.m0 8 J.Out H0 cK (KAt J false) g' st') (hμ : μ 100 g' st'.data < μ n g d) :
    Q k J st' ∨ ∃ n' g', At2 k J.m0 8 J.Out H0 (node n') (factB J n') g' st' ∧ μ n' g' st'.data < μ n g d :=
  .inr ⟨100, g', by
    rw [show node 100 = cK from rfl, factB_ok J 100 (by decide), preFact_cK]
    exact h, hμ⟩

/-- **`cR`'s step**: to the rows' head, or to `keccak_f`'s loop. -/
theorem step_cR (hJ : Start J) (hp : Placed code k) : StepOk factB k J 99 := by
  intro g st hA
  rw [show node 99 = cR from rfl, factB_ok J 99 (by decide), preFact_cR] at hA
  have hO := hA.p.1
  have hn32 := (Job.n_bounds hJ hO.1.2.1).2.1
  have hrr : runRows = 32 := rfl
  have hc4 := rCond_eval (E := cR.envAt k g st.data) (n := J.n) (by omega) hO.1.2.2.1.1
  refine walkK hp hJ (by kc) hA wR ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · have hn4 : J.n % 4 = 0 := of_decide_eq_true (hc4.symm.trans hc.1)
    exact .done _ (to_head (step_cR_cW hJ hA hm hpc hn4) (by
      simp only [μ, preCuts_length, rowSpan, show (99 : Nat) < 100 by decide, ↓reduceIte]
      omega))
  · have hn4 : J.n % 4 ≠ 0 := of_decide_eq_false (hc4.symm.trans hc.1)
    refine .done _ (to_loop (step_cR_cK hJ hA hm hpc hn4) ?_)
    simp only [μ, preCuts_length, show ¬ (100 : Nat) < 100 by decide, show (99 : Nat) < 100 by decide, ↓reduceIte]
    omega

/-- **`cKr`'s step**: another state, or the rows' head. -/
theorem step_cKr (hJ : Start J) (hp : Placed code k) : StepOk factB k J 101 := by
  intro g st hA
  rw [show node 101 = cKr from rfl, factB_ok J 101 (by decide), preFact_cKr] at hA
  obtain ⟨s, hs1, hsn, h101, hO, -⟩ := id hA.p
  have hs4 : J.n % 4 < 4 := Nat.mod_lt _ (by decide)
  have hcs := krCond_eval (E := cKr.envAt k g st.data) hs1 (by omega) h101
  have hle : J.n % 4 ≤ J.n := Nat.mod_le _ _
  have ht : (g 101).toNat / 200 = s := by
    rw [h101, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  refine walkK hp hJ (by kc) hA wKr ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · have hs : s ≠ 1 := by simpa using hcs.symm.trans hc.1
    obtain ⟨h, e⟩ := step_cKr_cK hJ hA hm hpc hs1 hsn h101 hs
    refine .done _ (to_loop h ?_)
    have : 200 * (s - 1) / 200 = s - 1 := by omega
    simp only [μ, preCuts_length, show ¬ (100 : Nat) < 100 by decide, show ¬ (101 : Nat) < 100 by decide,
      show ¬ (101 : Nat) = 100 by decide, ↓reduceIte, e, ht]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), this]
    omega
  · have hs : s = 1 := by simpa using hcs.symm.trans hc.1
    subst hs
    simp only [↓reduceIte, Nat.sub_add_cancel (show 1 ≤ J.n by omega)] at hO
    refine .done _ (to_head (step_cKr_cW hJ hA hO hm hpc) ?_)
    simp only [μ, preCuts_length, show ¬ (101 : Nat) < 100 by decide, show ¬ (101 : Nat) = 100 by decide, ↓reduceIte,
        ht,
      rowSpan]
    omega

/-- **The rows**, from their head to the end. -/
theorem step_rows {Sm : Nat} (hcl : J.Clmul shape 48) (hSc : 48 + 8 ≤ J.S) (hmc : J.rt.budget ≤ Sm)
    (hSm : Sm + 8 ≤ J.S) (hp : Placed code k) (hJ : Start J) : StepOk factB k J 102 := by
  intro g st hA
  rw [show node 102 = cW from rfl] at hA
  have hp' : ∃ j, RowH J j g st.data := by
    have := hA.p
    simp only [factB, show ¬ (102 : Nat) < 102 by decide, ↓reduceIte] at this
    exact this
  obtain ⟨j, hj⟩ := hp'
  refine (rows_run hcl hSc hmc hSm hp hJ (StopsTo.all J) _ j rfl g st { hA with p := hj }).monoR fun s h => .inl ?_
  rcases h with h | ⟨g', h⟩
  · exact .inr h
  · exact e_done hJ h

/-- **Every cut's step.** -/
theorem steps {Sm : Nat} (hcl : J.Clmul shape 48) (hSc : 48 + 8 ≤ J.S) (hmc : J.rt.budget ≤ Sm) (hSm : Sm + 8 ≤ J.S)
    (hkf : ProverAsm.Keccak.X64.Scalar.KeccakFSpecIn) (hSk : ProverAsm.Statement.Keccak.keccakFStack + 8 ≤ J.S)
    (hp : Placed code k) (hJ : Start J) {n : Nat} (hn : n < nE) : StepOk factB k J n := by
  have hf := factB_ok
  by_cases h0 : n = 0
  · exact h0 ▸ step_c0 hp hJ hmc hSm hf
  by_cases h1 : n = 1
  · exact h1 ▸ step_cM0 hJ hp hf
  by_cases h66 : n < 66
  · rcases Nat.even_or_odd' n with ⟨q, rfl | rfl⟩
    · have := steps_cG hJ hp hf (q - 1) (by omega)
      rwa [show 2 + 2 * (q - 1) = 2 * q by omega] at this
    · have := steps_cL hJ hp hmc hSm hf (q - 1) (by omega)
      rwa [show 3 + 2 * (q - 1) = 2 * q + 1 by omega] at this
  by_cases h66' : n = 66
  · exact h66' ▸ step_cC1 hJ hp hf
  by_cases h99 : n < 99
  · obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ n = 67 + r + 4 * q := ⟨(n - 67) / 4, (n - 67) % 4, Nat.mod_lt _ (by decide),
      by omega⟩
    have hq : q < 8 := by omega
    interval_cases r
    · exact steps_cGr hJ hp hmc hSm hf q hq
    · exact steps_cM1 hJ hp hf q hq
    · exact step_cP hf hq
    · exact steps_cA hJ hp hf q hq
  by_cases h99' : n = 99
  · exact h99' ▸ step_cR hJ hp
  by_cases h100 : n = 100
  · exact h100 ▸ step_cK hJ hp hkf hSk hf
  by_cases h101 : n = 101
  · exact h101 ▸ step_cKr hJ hp
  by_cases h102 : n = 102
  · exact h102 ▸ step_rows hcl hSc hmc hSm hp hJ
  · intro g st hA
    have := hA.p
    simp only [factB, show ¬ n < 102 by omega, h102, hn, ↓reduceIte] at this

end

/-- **`KECCAK`'s block closure's contract**, `clmul` and the scalar `keccak_f` placed, with room for a C call
(`rt.budget + 8`), `clmul`'s 56 bytes and `keccak_f`'s stack below the piece's frame. -/
theorem keccakBlockIn [Host] {rt : Runtime} {S kc kf : Nat} (hc : Placed ProverX64V3Clmul.Verifier.FieldClmul.code kc)
    (hf : Placed ProverX64V3Clmul.Keccak.Keccak256KeccakF.code kf) (hm : rt.budget + 8 ≤ S) (h56 : 56 ≤ S)
    (hk : ProverAsm.Statement.Keccak.keccakFStack + 8 ≤ S) : KeccakBlockIn rt S := by
  refine keccakBlockIn_of (by omega) factB (fun J _ => ?_) (fun J n hn g m h => ?_) fun k hp J hrt hS hJ n hn => ?_
  · simp [factB, preFact]
  · have h102 : 102 < nE := by decide +kernel
    simpa only [factB, show ¬ n < 102 by omega, show ¬ n = 102 by omega, show ¬ n < nE by omega, ↓reduceIte] using h
  · exact steps (ProverAsm.Bus.X64.LayoutTables.Clmul.clmul_specR (J.lift shape) hc le_rfl) (by omega)
      (Sm := rt.budget) (by rw [hrt]) (by omega) (ProverAsm.Keccak.X64.Scalar.keccakF_specIn hf) (by omega) hp hJ hn

end

#guard_axioms keccakBlockIn

end ProverAsm.Layout.FillJob.Keccak
