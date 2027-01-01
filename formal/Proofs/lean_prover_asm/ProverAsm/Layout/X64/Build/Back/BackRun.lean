module

public import ProverAsm.Layout.X64.Build.Back.MemSite
public import ProverAsm.Layout.X64.Build.Back.At2624

/-!
# The build's back part, 2126 to 2656 (x86-64)

From the tables' fills' end to the build's result, or to a stop in `Stp`: `back_2624` with the state at 2624 kept,
`back_run`
without.
-/

namespace ProverAsm.Layout.X64.Build.Back

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Layout.X64.Build.T
open ProverX64V3Clmul.Prove.CpuProveExecution (code)

set_option Elab.async false

public section

variable [Host] {Q : BitVec 64 × BitVec 64} {rt₀ rt : Runtime} {S Sd Sr Sm : Nat} {σ0 : RtState} {T : Nat}
    {pool wp cell tb : BitVec 64}
    {sc : Scratches} {a : BuildArgs}
    {cd kc km κ : Nat}
  {m0 : MachineData} {g : Nat → BitVec 64} {st : MachineState}

/-- **2126 to 2624, and from there to 2656**: the memory's columns, the bytecode counters and the build's own frees,
for a memory
of `2^κ` cells and every thread count. At 2624 the execution is not moved yet. -/
theorem back_2624 {Stp : MachineState → Prop} [PanicOk Stp a] (hp : PlacedBut 2656 code cd)
    (hpM : Placed ProverX64V3Clmul.Witness.Closure5Closure2.code km)
    (hpC : Placed ProverX64V3Clmul.Witness.Closure5Closure3Closure0.code kc) (h : BuildPreAt .none rt₀ S σ0 T pool wp
    cell tb sc
    proveBuildLoc a m0)
    (hd : DrainSpecMachine rt Sd cell sc.off) (hSd480 : rt.budget + 480 ≤ Sd) (hSd : Sd + drainFrame + 8 ≤ S)
    (hSr : Sr + 8 ≤ S) (hSm : Sm + 488 ≤ S)
    (hfree : FreeSpec rt Sr) (hcpy : MemcpySpec rt Sr) (hcpyM : MemcpySpec rt Sm) (hκ : a.mem.len = 2 ^ κ)
    (hA : AtT cd m0 c2126 (BackF Q rt S σ0 T pool wp cell sc a cd tb m0 (fun _ b ↦ b) (freed1 a)) g st) :
    Eventually (step1 Host.exe) (fun mid ↦ Stp mid ∨
      mid.pc = Host.addrOf (cd + 2624) ∧ At2624 Q rt S σ0 T pool wp cell tb sc a m0 mid.data ∧
        Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (cd + 2656) ∧
          BuildPostRtTabs rt S σ0 T pool wp cell tb sc proveBuildLoc a m0 st'.data ∧ StackAt Q st'.data) mid) st := by
  refine (d4_run (Stp := Stp) hp hpM h hd hSd480 hSd (by omega) (Sr := S - 8) (by omega) (by omega) hcpyM hκ hA).bind
      fun s1 h1 ↦ ?_
  rcases h1 with h1 | ⟨wins, b, ba, g1, h1⟩
  · exact .done _ (.inl h1)
  obtain ⟨l, σ, C⟩ := h1.p
  refine (d5_run hp hpC h hd (by omega) hSd (by omega) h1 C).bind fun s2 ⟨g2, h2⟩ ↦ ?_
  exact (end_2624 hp h hSr hfree (t := 1) (by decide) h2).mono fun _ ⟨_, h3⟩ ↦
    .inr ⟨h3.pc, at_2624 h (by omega) h3, run_2624 hp h hSr hfree hcpy hκ h3⟩

/-- **2126 to 2656**: `back_2624`, then the execution's move and the last frees. -/
theorem back_run {Stp : MachineState → Prop} [PanicOk Stp a] (hp : PlacedBut 2656 code cd)
    (hpM : Placed ProverX64V3Clmul.Witness.Closure5Closure2.code km)
    (hpC : Placed ProverX64V3Clmul.Witness.Closure5Closure3Closure0.code kc) (h : BuildPreAt .none rt₀ S σ0 T pool wp
    cell tb sc
    proveBuildLoc a m0)
    (hd : DrainSpecMachine rt Sd cell sc.off) (hSd480 : rt.budget + 480 ≤ Sd) (hSd : Sd + drainFrame + 8 ≤ S)
    (hSr : Sr + 8 ≤ S) (hSm : Sm + 488 ≤ S)
    (hfree : FreeSpec rt Sr) (hcpy : MemcpySpec rt Sr) (hcpyM : MemcpySpec rt Sm) (hκ : a.mem.len = 2 ^ κ)
    (hA : AtT cd m0 c2126 (BackF Q rt S σ0 T pool wp cell sc a cd tb m0 (fun _ b ↦ b) (freed1 a)) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ Stp st' ∨
      st'.pc = Host.addrOf (cd + 2656) ∧ BuildPostRtTabs rt S σ0 T pool wp cell tb sc proveBuildLoc a m0 st'.data ∧
        StackAt Q st'.data) st :=
  (back_2624 (Stp := Stp) hp hpM hpC h hd hSd480 hSd hSr hSm hfree hcpy hcpyM hκ hA).bind fun _ hx ↦
    hx.elim (fun hx ↦ .done _ (.inl hx)) fun ⟨_, _, hx⟩ ↦ hx.mono fun _ hx ↦ .inr hx

end

#guard_axioms back_2624
#guard_axioms back_run

end ProverAsm.Layout.X64.Build.Back
