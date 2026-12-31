module

public import ProverX64V3Clmul.Pool.MleEvalPar.Local
import ProverAsm.Heavy

/-!
# The pooled reduction of `mle_eval_par` reduces each live row exactly once

`mle_eval_par`'s pooled path publishes a job of `y.rows` tasks, one per live row of the table, and calls `drain`
(`MleDrain`, what the site uses of `drain`'s contract). After the site's wait, memory is the claims of a tiling of the rows
run from the call's memory (`DrainEnd.run`). So:

- `Tiles.existsUnique_claim`: in a tiling of the tasks `c ..< n`, each task is in exactly one claim;
- `mle_rows_once`: at the pooled reduction call, if the run does not stop, it reaches the wait's end with a list of claims
  in which every live row `j < y.rows` is reduced by exactly one claim, each claim run by one of the `y.T` workers, and the
  memory is those claims' reductions (`mleEff`) from the call's, outside `drain`'s frame and what the pool's threads write.

**The premises on the call** (`DispatchAt`, `MleInv`, the cell and job facts) are those that `pool_path`
(`Mle/EvalPar/PoolJoin.lean`) establishes at the real call, inside its proof; no theorem exports them, so here they are
premises (open). `MleDrain` comes from `drain`'s contract (`mleDrain_of`); `Runtime/Witness/Joint/RowsOnce.lean` has it on
the joint host.
-/

namespace ProverX64V3Clmul.Mle.EvalPar

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Pool.MleEvalPar

@[expose] public section

/-- **In a tiling, each task is in exactly one claim**: for a tiling `cs` of `c ..< n`, each `j` in that range has one and
only one claim of `cs` that runs it. -/
theorem Tiles.existsUnique_claim {T : Nat} : ∀ {cs : List Claim} {c n : Nat}, Tiles T c n cs → ∀ j, c ≤ j → j < n →
    ∃ k ∈ cs, k.start ≤ j ∧ j < k.stop ∧ ∀ k' ∈ cs, k'.start ≤ j → j < k'.stop → k' = k
  | [], c, n, h, j, h1, h2 => by
    have h : n ≤ c := h
    omega
  | k :: ks, c, n, ⟨h0, _, _, _, h⟩, j, h1, h2 => by
    have hle := Tiles.start_le h
    by_cases e : j < k.stop
    · refine ⟨k, List.mem_cons_self, by omega, e, fun k' hk' h3 _ ↦ ?_⟩
      rcases List.mem_cons.mp hk' with rfl | m
      · rfl
      · have := hle k' m
        omega
    · obtain ⟨k', hk', h3, h4, hu⟩ := Tiles.existsUnique_claim h j (by omega) h2
      refine ⟨k', List.mem_cons_of_mem _ hk', h3, h4, fun k'' hk'' h5 h6 ↦ ?_⟩
      rcases List.mem_cons.mp hk'' with rfl | m
      · omega
      · exact hu k'' m h5 h6

/-- Each claim of a tiling is run by one of the `T` workers. -/
theorem Tiles.worker_lt {T : Nat} : ∀ {cs : List Claim} {c n : Nat}, Tiles T c n cs → ∀ k ∈ cs, k.worker < T
  | [], _, _, _, _, hk => absurd hk List.not_mem_nil
  | _ :: _, _, _, ⟨_, _, _, hw, h⟩, k, hk => by
    rcases List.mem_cons.mp hk with rfl | m
    · exact hw
    · exact Tiles.worker_lt h k m

variable [Host] {rt : Runtime} {S : Nat} {cell : BitVec 64} {off : Nat}

/-- **The pooled reduction of `mle_eval_par` reduces each live row exactly once.** At the site's call of `drain` with the
job of `y` (`DispatchAt` and the job's facts, as `MleDrain` asks them), the run stops or reaches the end `out` of the
site's wait, where there is a list `cs` of claims with: every live row `j < y.rows` reduced by exactly one claim of `cs`;
every claim run by one of the `y.T` workers; and memory equal to `cs`'s reductions from the call's memory, outside `drain`'s
frame and the bytes the pool's threads may write (`LateFree`). -/
theorem mle_rows_once (hd : MleDrain rt S cell off) {y : MleLayout} {σ : RtState} {tbs : Nat → BitVec 64}
    {lines : Nat → BitVec 64 × Nat} {vt wp : BitVec 64} {o : MachineState} {m : MachineData}
    {slot priv : BitVec 64 → Prop} {out : Int64} {J₀ I stop : MachineState → Prop}
    (hrows : 0 < y.rows) (hD : DispatchAt rt S y.T tbs off (mleJob y vt) cell σ lines wp o m slot priv out J₀ I stop)
    (hinv : MleInv y m.dmem) (hcell : ∀ i < 8, ¬ y.Slots (cell + BitVec.ofNat 64 i) ∧ ¬ MleR y (cell + BitVec.ofNat 64 i))
    (hjob : ∀ stk mem, JobOk (dispOf rt S y.T tbs off (mleJob y vt) cell σ lines 0 m slot priv stop stk mem) (MleJob y)
      (fun _ ↦ MleR y) (slotW (mleV y)))
    (hnw : ∀ w < y.T, NoWrap (tbs w + addrOf workerIdDtpoffLabel) 8) :
    Eventually (step1 Host.exe) (fun st ↦ stop st ∨ st.pc = out ∧ ∃ cs : List Claim,
      (∀ j < y.rows, ∃ k ∈ cs, k.start ≤ j ∧ j < k.stop ∧ ∀ k' ∈ cs, k'.start ≤ j → j < k'.stop → k' = k) ∧
      (∀ k ∈ cs, k.worker < y.T) ∧
      SameOutside (runClaims (mleEff (mleEv y) y) cs m.dmem) st.data.dmem
        (fun q ↦ DrainFrame S σ y.T lines m q ∨ LateFree σ wp y.T tbs q)) o :=
  (hd y σ tbs lines vt wp o m slot priv out J₀ I stop hrows hD hinv hcell hjob hnw).mono fun st h ↦
    h.imp_right fun ⟨hpc, _, _, ⟨_, _, hend⟩, _⟩ ↦
      let ⟨cs, ht, hso⟩ := hend.run
      ⟨hpc, cs, fun j hj ↦ Tiles.existsUnique_claim ht j (Nat.zero_le _) hj, Tiles.worker_lt ht,
        fun q hq ↦ hso q fun h ↦ hq (by
          rcases h with h | h | h | ⟨h, -⟩
          · exact .inl (.inl h)
          · exact .inl (.inr (.inl h))
          · exact .inr h
          · exact .inl (.inr (.inr h)))⟩

end

#guard_axioms Tiles.existsUnique_claim
#guard_axioms mle_rows_once

end ProverX64V3Clmul.Mle.EvalPar
