module

public import ProverAsm.Bus.X64.Balance.Decompose.KJobsLoop
public import ProverAsm.Bus.X64.Balance.Decompose.KCall
public import ProverAsm.Bus.X64.Balance.Decompose.JobsModel

/-!
# `prove_balance`'s jobs loop: a job's value sent

After `mle_eval_par` (5273) the code observes the job's value and sends it (5274 to 5284). At `cJs s` (5284) the value is in the transcript: `PJs s j` is the facts of the first `j` jobs (`JmF`) with `sentJ`, the
script's transcript with job `j`'s value observed and its bytes appended. The call of `mle_eval_par` dispatches, so the walks end at it and start again at `cJs s`.
-/

namespace ProverAsm.Bus.X64.Balance.Decompose

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance ProverAsm.Bus.X64.Balance.Forms
open ProverAsm.Model.Bus.Balance LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.Transcript ProverAsm.Transcript.X64Tier
open ProverX64V3Clmul.Bus.LeafProveBalance

@[expose] public section

/-- **Job `j`'s value** on the claims `cs` after the first `j` jobs: its column's multilinear at `ζ`'s first `κ`,
the side having started from the claims but the last `j`. -/
def jobVal (a : BalanceArgs) (s j : Nat) (r : List E × E × List E) (cs : List ColumnClaim) : E :=
  mleK (a.colsA.getD (jobOf a r s (cs.take (cs.length - j)) j).1 #[])
    (r.2.2.take (jobOf a r s (cs.take (cs.length - j)) j).2)

/-- Job `j`'s value is its column's multilinear, the side started from `cs0`. -/
theorem jobVal_eq {a : BalanceArgs} {s j : Nat} {r : List E × E × List E} {cs cs0 : List ColumnClaim}
    (h : cs = cs0 ++ jobClaims a.colsA r.2.2 ((sideJobs a r s cs0).take j)) (hj : j < (sideJobs a r s cs0).length) :
    jobVal a s j r cs = mleK (a.colsA.getD (jobOf a r s cs0 j).1 #[]) (r.2.2.take (jobOf a r s cs0 j).2) := by
  have hl : (jobClaims a.colsA r.2.2 ((sideJobs a r s cs0).take j)).length = j := by
    simp only [jobClaims, List.length_map, List.length_take]
    omega
  have ht : cs.take (cs.length - j) = cs0 := by
    subst h
    rw [List.length_append, hl, Nat.add_sub_cancel]
    exact List.take_left' rfl
  simp only [jobVal, ht]

/-- **Job `j`'s value observed and sent.** -/
abbrev sentJ (a : BalanceArgs) (s j : Nat) : TrMod :=
  fun r cs x => (observed x.1 (jobVal a s j r cs), x.2 ++ (jobVal a s j r cs).toBytes)

section
variable [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (a : BalanceArgs) (o : Origin)

/-- **After `send`** (`cJs s`): `PJm s j`'s facts, job `j`'s value observed and sent. -/
def PJs (s j : Nat) : (Nat → BitVec 64) → MachineData → Prop :=
  PSideG rt S σ0 m0 a o s (fun r => jobsRun a r s j) claimsW jobsW (sentJ a s j) (JmF m0 a s j)

end

/-- `JmF` in a memory that agrees on the jobs' and claims' blocks and `L`. -/
theorem JmF.frame [Kraken.Labels] {m0 : MachineData} {a : BalanceArgs} {s j : Nat} {r : List E × E × List E}
    {cs : List ColumnClaim} {L : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {d d' : MachineData}
    (hnw : ∀ x ∈ jobsW g ++ claimsW g ++ L, NoWrap x.1 x.2)
    (hag : ∀ q, InBlk (jobsW g ++ claimsW g ++ L) q → d'.dmem.get? q = d.dmem.get? q)
    (h : JmF m0 a s j r cs L g d) : JmF m0 a s j r cs L g d' := by
  obtain ⟨cs0, ⟨⟨hcs, hj, hF, hJ, h143, hmu, hv0⟩, h142, h141, hc, hk, h148⟩, hv⟩ := h
  have hnwL : ∀ x ∈ L, NoWrap x.1 x.2 := fun x hx => hnw x (List.mem_append_right _ hx)
  exact ⟨cs0, ⟨⟨hcs, hj, hF.keep hnwL fun q hq => hag q hq.right, JobsAt.keep hnw hag
    (fun x hx => List.mem_append_left _ (List.mem_append_left _ hx)) hJ, h143, hmu, hv0⟩, h142, h141, hc, hk, h148⟩, hv⟩

/-- **Two ranges apart**: every byte of the first has `P`, none of the second's. -/
theorem apart_of_split {b b' : BitVec 64} {n n' : Nat} (hn : 0 < n) (hn' : 0 < n') {P : BitVec 64 → Prop}
    (h1 : ∀ i < n, P (b + BitVec.ofNat 64 i)) (h2 : ∀ j < n', ¬P (b' + BitVec.ofNat 64 j)) : Apart b n b' n' :=
  Classical.byContradiction fun hap => by
    obtain ⟨q, ⟨q1, q2⟩, q3, q4⟩ := common_of_not_apart hn hn' hap
    obtain ⟨i, hi, rfl⟩ := addr_of_range q1 q2
    obtain ⟨j, hj, hj'⟩ := addr_of_range q3 q4
    exact h2 j hj (hj' ▸ h1 i hi)

end

end ProverAsm.Bus.X64.Balance.Decompose
