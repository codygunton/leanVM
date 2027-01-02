module

public import ProverAsm.Whir.Rec.Last.Enter
public import ProverAsm.Whir.Rec.Last.Stretch
import ProverAsm.Whir.Rec.Grind.Levels
import ProverAsm.Heavy

/-!
# The last level from the end of its rounds to its queries (x86-64)

`commit_last`: from directive 2456, where every level's rounds end (`AtCommit`), through block `_1292` to the return of the query sampler (7712).
-/

namespace ProverAsm.Whir.Rec.Last

open NativeRustcX64
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Grind
open ProverAsm.Statement.TranscriptTier (grindStack addScalarStack)
open ProverAsm.Transcript.X64Tier.Callees (GrindAllocOffSpec)
open ProverAsm.Transcript.X64Tier.SampleQueries (CallSpec)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover
open ProverAsm.Model.Whir.Recursive (LevelState roundsAt)

public section

variable [Host] {rt : Runtime} {S Sr Sg Ns : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E} {m0 : MachineData}
  {own : List (BitVec 64 × Nat)} {k i : Nat} {level : Whir.Level} {before s : LevelState} {s0 st : MachineState}

/-- **From the end of the last level's rounds (2456) to its queries (7712).** Conditions not shown together: no example state is given here. -/
theorem commit_last (hp : Placed recCode k) (hadd : ScalarSpec rt Sr) (hG : GrindAllocOffSpec rt Sg tb cell sc.off) (hSa : CallSpec rt Ns) (hnA : addScalarStack Sr + (recFrame + 8) ≤ S)
    (hnG : grindStack Sg + (recFrame + 8) ≤ S) (hnS : Ns + (recFrame + 8) ≤ S) (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb)
    (hv : a.levels[i]? = some level) (hi : 1 ≤ i) (hlast : i + 1 = a.levels.length) (hc : roundsAt keccakF1600 a.levels (recStart a W) i = some s) (hsz : s.p.size = 2 ^ s.mu) (hlen : s.ps.proof.length < 2 ^ 60 + 2 ^ 20)
    (h : AtCommit rt S σ T pool wp tb cell sc a m0 σ' own i level before s st.data) (hpc : st.pc = Host.addrOf (k + 2456)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ LastQueried k rt S σ T pool wp tb cell sc a W m0 i level before st' ∨ NoNonceLast k rt S σ T pool wp tb cell sc a W m0 i level before st' ∨
      StageStop (recStage k) s0 st') st := by
  have hl : Whir.ladder a.μ a.ρ = some a.levels := hE.pre.2.2.2.2.2.2.2.1
  obtain ⟨-, m2, -, -, -, r1, -⟩ := roundsAt_sizes hc hl hv
  exact (enter_last hp (by omega) hE hI htb hi hlast hsz (by omega) r1 h hpc hr).bind fun st1 ⟨h1, h2, h3⟩ ↦
    last_queried hp hadd hG hSa hnA hnG hnS hE hI htb hv hc hsz hlen h2 h1 h3

end

#guard_axioms commit_last

end ProverAsm.Whir.Rec.Last
