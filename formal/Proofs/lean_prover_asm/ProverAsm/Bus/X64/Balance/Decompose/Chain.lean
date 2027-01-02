module

public import ProverAsm.Bus.X64.Balance.Decompose.JobSeam
public import ProverAsm.Bus.X64.Balance.Decompose.SideStep
public import ProverAsm.Bus.X64.Balance.Decompose.LoopCallees
public import ProverAsm.Bus.X64.Balance.Decompose.Jump
import ProverAsm.Bus.X64.Kit
import ProverAsm.Bus.X64.Balance.Length
import ProverAsm.Heavy

/-!
# The sides' loop, all of it

`sides_walk`: from the loop's head at side 0 (`cD 0`, 4805) through each side's blocks and its jobs to the loop's end (`cX`, 5321), or to a refused allocation. The entry of the walks is the function's state at the head, and after each job the
state after its value is sent (`Over`, `jobSeam`). A side has at most 48 jobs, so the jobs' loop ends.
-/

namespace ProverAsm.Bus.X64.Balance.CutState

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Bus ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance
open ProverAsm.Bus.X64.Balance.Decompose hiding sideW Held jobsW
open LeanVM.Parameters LeanVM.Prover

public section

variable [Host] {k S0 Sw : Nat} {offS : Nat} {c : Call} {s0 st : MachineState} {o : Origin} {s j : Nat}

/-- A job is one of at most 48. -/
theorem job_lt (hs : s < 3) (h : Over k c (cJb s) (fun σ m a ↦ PJb c.rt c.S σ m a o s j) st) : j < 48 := by
  obtain ⟨m1, σ1, lines, R, pv, sp1, bytes1, -, -, g, hA⟩ := h
  obtain ⟨-, -, -, σ, -, -, w, beta, zeta, sp, bytes, -, -, -, fs, cs, sp', bytes', L, -, -, -, -, -, -, -, cs0, -, hj, -⟩ := hA.p
  have l3 := blocksRun_len (a := sentArgs c.a pv sp1 bytes1) (r := (w, beta, zeta)) (cs0 := cs0) hs _ (Nat.le_refl _)
  have hj : j < (blocksRun (sentArgs c.a pv sp1 bytes1) (w, beta, zeta) s cs0 (sideBlks (sentArgs c.a pv sp1 bytes1) s).length).2.length := hj
  omega

/-- **A side's jobs**, from job `j` to the side's end. -/
theorem jobs_walk (hB : BusCalls c.rt S0 Sw c.tb c.cell offS) (hS : busStack S0 ≤ c.S) (hbud : c.rt.budget = S0) (ho : c.sc.off = offS) (hE : AtEntry c) (hp : Placed balanceCode k) (hO : LoopFrom c o) (hs : s < 3) :
    ∀ (e j : Nat), 48 - j < e → ∀ {st : MachineState}, Reaches s0 st → Over k c (cJb s) (fun σ m a ↦ PJb c.rt c.S σ m a o s j) st →
      Eventually (step1 Host.exe) (fun st' ↦ Over k c (cEnd s) (fun σ m a ↦ PDec c.rt c.S σ m a o (s + 1)) st' ∨ BalanceRefused k s0 st') st := by
  have hS1 : S0 + 73728 ≤ c.S := hS
  have hfz : fsz = 2464 := rfl
  intro e
  induction e with
  | zero => intro j he; omega
  | succ e ih =>
    intro j he st hr h
    have hj := job_lt hs h
    obtain ⟨m1, σ1, lines, R, pv, sp1, bytes1, hb1, hs1, hA⟩ := h
    refine (eventually_reaches (job_head hp (hb1.enter hE hs1 (Counts.all hb1)) (by omega) hs hA)).bind fun st2 ⟨h2, hr2⟩ ↦ ?_
    refine (eventually_reaches (jobSeam hB hS hbud ho hE hp hO hs (hr.trans hr2) ⟨m1, σ1, lines, R, pv, sp1, bytes1, hb1, hs1, h2⟩)).bind fun st3 ⟨h3, hr3⟩ ↦ ?_
    rcases h3 with ⟨m3, σ3, lines3, R3, pv3, sp3, bytes3, hb3, hs3, h3⟩ | h3
    swap
    · exact .done _ (.inr h3)
    have C := loopCallees (k := k) (s0 := s0) hB
    have hr' := (hr.trans hr2).trans hr3
    refine (eventually_reaches (job_tail (s0 := s0) (Stp := BalanceRefused k s0) (Sr := S0 + 128) hp (hb3.enter hE hs3 (Counts.all hb3)) (by omega) C.alloc C.copy C.free C.claims hs hr' h3)).bind fun st4 ⟨h4, hr4⟩ ↦ ?_
    rcases h4 with h4 | h4 | h4 | h4
    · exact ih (j + 1) (by omega) (hr'.trans hr4) ⟨m3, σ3, lines3, R3, pv3, sp3, bytes3, hb3, hs3, h4⟩
    · exact .done _ (.inl ⟨m3, σ3, lines3, R3, pv3, sp3, bytes3, hb3, hs3, h4⟩)
    · exact .done _ (.inr (AllocRef.refused hB point_call h4))
    · exact .done _ (.inr h4)

/-- **One side.** -/
theorem side_walk (hB : BusCalls c.rt S0 Sw c.tb c.cell offS) (hS : busStack S0 ≤ c.S) (hbud : c.rt.budget = S0) (ho : c.sc.off = offS) (hE : AtEntry c) (hp : Placed balanceCode k) (hO : LoopFrom c o) (hs : s < 3) (hr : Reaches s0 st)
    (h : Over k c (cD s) (fun σ m a ↦ PDec c.rt c.S σ m a o s) st) :
    Eventually (step1 Host.exe) (fun st' ↦ Over k c (if s < 2 then cD (s + 1) else cX) (fun σ m a ↦ PDec c.rt c.S σ m a o (s + 1)) st' ∨ BalanceRefused k s0 st') st := by
  have hS1 : S0 + 73728 ≤ c.S := hS
  have hfz : fsz = 2464 := rfl
  have C := loopCallees (k := k) (s0 := s0) hB
  have next : ∀ {st : MachineState}, Over k c (cEnd s) (fun σ m a ↦ PDec c.rt c.S σ m a o (s + 1)) st →
      Eventually (step1 Host.exe) (fun st' ↦ Over k c (if s < 2 then cD (s + 1) else cX) (fun σ m a ↦ PDec c.rt c.S σ m a o (s + 1)) st' ∨ BalanceRefused k s0 st') st := fun ⟨m1, σ1, lines, R, pv, sp1, bytes1, hb1, hs1, g, hA⟩ ↦
    (side_next hp (hb1.enter hE hs1 (Counts.all hb1)) (by omega) hs hA).mono fun _ hx ↦ .inl ⟨m1, σ1, lines, R, pv, sp1, bytes1, hb1, hs1, g, hx⟩
  obtain ⟨m1, σ1, lines, R, pv, sp1, bytes1, hb1, hs1, g, hA⟩ := h
  have hin := hb1.enter hE hs1 (Counts.all hb1)
  refine (eventually_reaches (cO_step hp hin (by omega) hs hA)).bind fun st2 ⟨h2, hr2⟩ ↦ ?_
  refine (eventually_reaches (blocks_walk (s0 := s0) (Stp := BalanceRefused k s0) (Sr := S0 + 128) (Sa := S0 + 208) hp hin (by omega) (by omega) C.alloc C.free C.eq (hb1.jumpOk hE) C.form C.pairs hs (hr.trans hr2) ⟨g, h2⟩)).bind fun st3 ⟨h3, hr3⟩ ↦ ?_
  rcases h3 with h3 | h3 | h3 | h3
  · exact next ⟨m1, σ1, lines, R, pv, sp1, bytes1, hb1, hs1, h3⟩
  · refine (jobs_walk hB hS hbud ho hE hp hO hs _ 0 (Nat.lt_succ_self _) ((hr.trans hr2).trans hr3) ⟨m1, σ1, lines, R, pv, sp1, bytes1, hb1, hs1, h3⟩).bind fun st4 h4 ↦ ?_
    rcases h4 with h4 | h4
    · exact next h4
    · exact .done _ (.inr h4)
  · exact .done _ (.inr (AllocRef.refused hB bits_call h3))
  · exact .done _ (.inr h3)

/-- **The three sides.** -/
theorem sides_walk (hB : BusCalls c.rt S0 Sw c.tb c.cell offS) (hS : busStack S0 ≤ c.S) (hbud : c.rt.budget = S0) (ho : c.sc.off = offS) (hE : AtEntry c) (hp : Placed balanceCode k) (hO : LoopFrom c o) (hr : Reaches s0 st)
    (h : Over k c (cD 0) (fun σ m a ↦ PDec c.rt c.S σ m a o 0) st) :
    Eventually (step1 Host.exe) (fun st' ↦ Over k c cX (fun σ m a ↦ PDec c.rt c.S σ m a o 3) st' ∨ BalanceRefused k s0 st') st := by
  refine (eventually_reaches (side_walk hB hS hbud ho hE hp hO (by decide) hr h)).bind fun st1 ⟨h1, hr1⟩ ↦ ?_
  rcases h1 with h1 | h1
  swap
  · exact .done _ (.inr h1)
  refine (eventually_reaches (side_walk (s := 1) hB hS hbud ho hE hp hO (by decide) (hr.trans hr1) h1)).bind fun st2 ⟨h2, hr2⟩ ↦ ?_
  rcases h2 with h2 | h2
  swap
  · exact .done _ (.inr h2)
  exact side_walk (s := 2) hB hS hbud ho hE hp hO (by decide) ((hr.trans hr1).trans hr2) h2

end

#guard_axioms sides_walk

end ProverAsm.Bus.X64.Balance.CutState
