module

public import ProverAsm.Whir.Rec.Grind.EdgeGrind
public import ProverAsm.Whir.Rec.Grind.EdgeSample
public import ProverAsm.Whir.Rec.Grind.EdgeLambda
public import ProverAsm.Whir.Rec.Grind.EdgePowers
import ProverAsm.Whir.Rec.Grind.Levels
import ProverAsm.Whir.Rec.Grind.Model
import ProverAsm.Bus.X64.TableInputs.Powers
import ProverAsm.Heavy

/-!
# The grind, the queries and `λ` of a level that is not the last (x86-64)

`grind_queried`: from the call of `grind` (directive 3209, `AtGrind`) each run comes to the return of `powers` (directive 3244, `AtQueried`), in the model's state after the level's queries; or, where the
search finds no nonce and the model has no state, to the no-nonce return (directive 7890); or the process ends at a refused allocation inside `grind`, the sampler or `powers`.
-/

namespace ProverAsm.Whir.Rec.Grind

open NativeRustcX64
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Whir.Rec.Kit
open ProverAsm.Statement.TranscriptTier (grindStack DuplexSpec duplexStack)
open ProverAsm.Transcript.X64Tier.Callees (GrindAllocOffSpec)
open ProverAsm.Transcript.X64Tier.SampleQueries (CallSpec)
open ProverAsm.Contract.Bus.TableInputs (PowersSpec)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover
open ProverAsm.Model.Transcript (Holds)
open ProverAsm.Model.Whir.Recursive (LevelState commitAt queriesAt)

@[expose] public section

variable [Host] (k : Nat) (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : RecArgs) (W : Array E) (m0 : MachineData) (i : Nat)
  (level next : Whir.Level) (before s : LevelState) (z : List E) (st : MachineState)

/-- **The queries of level `i` are drawn**: the machine is at the return of `powers`, in the model's state. -/
def Queried : Prop :=
  st.pc = Host.addrOf (k + 3244) ∧ ∃ σ' own s' qs lam, queriesAt keccakF1600 a.levels (recStart a W) i = some (s', z, qs, lam) ∧
    AtQueried rt S σ T pool wp tb cell sc a m0 σ' own i level next before s' z qs lam st.data

/-- **Level `i` finds no nonce**: the model has no state, and the machine is at the no-nonce return, with all that the level holds and the model's transcript `s.ps` where it calls `grind`. -/
def NoNonceAt : Prop :=
  st.pc = Host.addrOf (k + 7890) ∧ queriesAt keccakF1600 a.levels (recStart a W) i = none ∧ s.ps.grind keccakF1600 Whir.queryGrindingBits = none ∧ ∃ σ' own,
    RecBase rt S σ T pool wp tb cell sc a m0 σ' own (openedBufs a m0 i st.data ++ freshBufs m0 st.data) i s st.data ∧ Carry a m0 own i level next before s z st.data

end

public section

variable [Host] {rt : Runtime} {S Sg Ns Np : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E} {m0 : MachineData}
  {own : List (BitVec 64 × Nat)} {k i : Nat} {level next : Whir.Level} {before s : LevelState} {z : List E} {s0 st : MachineState}

/-- **From the grind of a level that is not the last to its queries.** Conditions not shown together: no example state is given here. -/
theorem grind_queried (hp : Placed recCode k) (hG : GrindAllocOffSpec rt Sg tb cell sc.off) (hSa : CallSpec rt Ns) (hDu : DuplexSpec) (hPo : PowersSpec rt Np) (hnG : grindStack Sg + (recFrame + 8) ≤ S)
    (hnS : Ns + (recFrame + 8) ≤ S) (hnD : duplexStack + (recFrame + 8) ≤ S) (hnP : Np + (recFrame + 8) ≤ S) (hE : RecEntry rt S σ T pool wp tb cell sc a W m0)
    (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hv : a.levels[i]? = some level) (hnx : a.levels[i + 1]? = some next)
    (hc : commitAt keccakF1600 a.levels (recStart a W) i = some (s, z)) (hlen : s.ps.proof.length < 2 ^ 61) (h : AtGrind rt S σ T pool wp tb cell sc a m0 σ' own i level next before s z st.data)
    (hpc : st.pc = Host.addrOf (k + 3209)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ Queried k rt S σ T pool wp tb cell sc a W m0 i level next before z st' ∨ NoNonceAt k rt S σ T pool wp tb cell sc a W m0 i level next before s z st' ∨
      StageStop (recStage k) s0 st') st := by
  have hl : Whir.ladder a.μ a.ρ = some a.levels := hE.pre.2.2.2.2.2.2.2.1
  obtain ⟨m1, m2, q0, q1, r1, r2⟩ := commitAt_sizes hc hl hv
  have r3 : 1 ≤ next.logInvRate := (ProverAsm.Model.Whir.Recursive.level_ok hl (by omega) hnx).2.1
  have hll : a.levels.length ≤ 64 := ProverAsm.Model.Whir.Recursive.ladder_length hl
  refine edge_grind hp hG hnG hE hI htb r1 r3 hlen (commitAt_ground hc m1) h hpc hr (fun st1 σ1 own1 sp hsp hpc1 hr14 hr1 hres ↦ ?_) fun st' hs ↦ .inr (.inr hs)
  rcases hres with ⟨hf, hal, hP⟩ | ⟨x, hf, hal, hP⟩
  · -- no nonce
    exact edge_exit hp (by omega) hE hI htb hv hnx (by omega) (by omega) (by omega) hP.carry.sizes.domain hP hpc1 r1 r3 hal hr1 fun st2 hpc2 _ hP2 _ ↦ by
      have hB := hP2.base.base (ps := s.ps) hsp rfl rfl
      rw [List.append_nil] at hB
      exact .done _ (.inr (.inl ⟨hpc2, queriesAt_none hv hc hsp hf, grind_none hsp hf, σ1, own1, hB, hP2.carry⟩))
  refine edge_sample hp hSa hnS hE hI htb hv hnx q0 (by omega) (by omega) (by omega) (by omega) hP.carry.sizes.domain hP hpc1 r1 r3 hal hr1 (fun st2 σ2 own2 qs sp1 ptr hd hql hpc2 h14 hP2 hvq hhq hr2 ↦ ?_)
    fun st' hs ↦ .inr (.inr hs)
  refine edge_lambda hp hDu hnD hE hI htb r1 r3 hP2 (sampled_after q0 hd) hvq hhq hpc2 hr2 (fun st3 hpc3 h14' h2568 hlam hP3 hvq3 hr3 ↦ ?_) fun st' hs ↦ .inr (.inr hs)
  refine edge_powers hp hPo hnP hE hI htb r1 r3 hP3 (by omega) (by omega) hvq3 hhq hlam h14' h2568 hpc3 hr3 (fun st4 σ4 own4 pp hpc4 hbp h0 hlam4 hP4 hvq4 hhq4 hv4 hhp hr4 ↦ ?_)
    fun st' hs ↦ .inr (.inr hs)
  obtain ⟨ps, hqs, hh, hpf, hop⟩ := queriesAt_of hv hc hsp hf (by omega) hd
  have hqb : queryBufs m0 st4.data = [ptr, pp] := by
    unfold queryBufs frBuf
    rw [show fr m0 1864 = off (fr m0 1856) 8 from fr_off 1856 8, show fr m0 2160 = off (fr m0 2152) 8 from fr_off 2152 8, bufAt_vec (by omega) hvq4.1,
      bufAt_vec (by rw [ProverAsm.Bus.X64.TableInputs.powers_length]; omega) hv4.1]
    rfl
  refine .done _ (.inl ⟨hpc4, σ4, own4, _, qs, _, hqs, ?_⟩)
  have hB := hP4.base.base hh hpf hop
  rw [← hqb] at hB
  exact ⟨hB, hP4.carry.opened, ⟨hP4.carry.sizes.size, hP4.carry.sizes.log, hP4.carry.sizes.lz, hP4.carry.sizes.domain, hP4.carry.sizes.next⟩,
    ⟨⟨ptr, hvq4, hhq4⟩, hlam4, ⟨pp, hv4, by rw [ProverAsm.Bus.X64.TableInputs.powers_length]; exact hhp⟩, hP4.carry.eq, hP4.carry.fresh⟩, hP4.carry.freshRows, by rw [h14, hr14] at h0; exact h0, hP4.carry.value1,
    hP4.value2, hbp, hP4.one, hP4.rbx, hP4.r15, hP4.carry.index⟩

end

#guard_axioms grind_queried

end ProverAsm.Whir.Rec.Grind
