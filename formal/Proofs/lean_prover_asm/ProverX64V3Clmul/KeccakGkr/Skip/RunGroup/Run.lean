module

public import ProverX64V3Clmul.KeccakGkr.Skip.RunGroup.WalkEnd0
public import ProverX64V3Clmul.KeccakGkr.Skip.RunGroup.WalkEnd1
public import ProverX64V3Clmul.KeccakGkr.Skip.RunGroup.CofStep

/-!
# `run_group`'s machine run (x86-64)

`runGroup_run`: from the prologue `b90` (`.LBB236_113`) at the template `T90 half`, the machine
reaches `b124` at the template `Tend half`, the regions where they were and the memory outside them
kept. The run is three pieces:

1. the walk of the prologue to the cofactor loop (`chain91`);
2. the cofactor loop (`cof_loop`), whose result is the template `T92 half`: the cofactors the
   model's on the group's packs and the row's weights, as the symbolic `cofWords` (`cof_step`);
3. the walks of the two passes (`chainEnd0`, `chainEnd1`), through the jump tables (`JtOk`).
-/

namespace ProverX64V3Clmul.KeccakGkr.Skip

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.SkipClmulSkipBlockClosure1
open ProverAsm.Model.KeccakGkr.Clmul
open ProverAsm.Runtime (WordAt)

@[expose] public section

/-- The template at `b124`, group `half`. -/
def Tend (half : Nat) : CutT := if half = 0 then TendG0 else TendG1

end

public section

theorem chainEnd (half : Nat) (hh : half < 2) :
    chainRG (T92 half) b92Offset plan = some (Tend half, b124Offset) := by
  interval_cases half
  exacts [chainEnd0, chainEnd1]

section
variable [Host] {V : Nat → BitVec 64} {half k : Nat}

/-- The plan's jumps go where the tables say. -/
theorem jumps_plan (hJ : JtOk V) : JumpsOk V plan := by
  intro s hs
  rcases plan_steps s hs with rfl | ⟨t, ht, j, hj, rfl⟩
  · trivial
  · exact hJ t ht j hj

/-- **`run_group`'s machine run**: from `b90` at `T90 half` to `b124` at `Tend half`, the regions
where they were and the memory outside them kept. -/
theorem runGroup_run (hp : Placed code k) (hh : half < 2) (hJ : JtOk V) (st : MachineState)
    (hpc : st.pc = Host.addrOf (k + b90Offset)) (hA : AtCut lay (T90 half) V st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + b124Offset) ∧
      AtCut lay (Tend half) V st'.data ∧ Keeps lay V st.data st'.data) st := by
  refine (chain_ok hp [.at] _ _ st (chain91 half hh) (fun s hs ↦ by
    simp only [List.mem_singleton] at hs; subst hs; trivial) hpc hA).bind
    fun st1 ⟨hpc1, hA1, hk1⟩ ↦ ?_
  refine (cof_step hp hh st1 hpc1 hA1).bind fun st2 ⟨hpc2, hA2, hk2⟩ ↦ ?_
  exact (chain_ok hp plan _ _ st2 (chainEnd half hh) (jumps_plan hJ) hpc2 hA2).mono
    fun st3 ⟨h1, h2, hk3⟩ ↦ ⟨h1, h2, (hk1.trans hk2).trans hk3⟩

end

end

end ProverX64V3Clmul.KeccakGkr.Skip
