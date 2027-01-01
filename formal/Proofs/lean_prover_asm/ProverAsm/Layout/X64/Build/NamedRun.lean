module

public import ProverAsm.Layout.X64.Build.Nested
public import ProverAsm.Layout.X64.Build.S3.Named

/-!
# The build from 1856 on with its stops named (x86-64)

From 1856 the build's own code makes no allocation that may fail, and its `resume_unwind`s (2001, 2299, 2575) are
refuted by the drain contract: every stop there is inside a callee. The parts take `PanicOk` (their panics) and their
callees' contracts with the stops in `Stp`:

- D3 (1856 to 2009), `witness::run`'s dispatch: its claims allocate, and a failed `calloc` inside a claim (`runCalls`), on
  the build's thread or on a worker, is the only stop of the site (`D3.run_site`). `SiteNamed Stp` is that site with its
  stops in `Stp`. `site_named` gives it for `StopOk`, and `site_namedC` for the stops of a stage that lists the dispatch
  (`runDisp`), as the build's does.
- S4 (2009 to 2126), the tables' fills: the stops of the `padding` functions (`S4.PaddingS`), `FillsRunP`.
- 2126 to 2656 (D4, the memory's copies, the release): no stop but the panics (`back_2624`).

`run_2009P` and `nested_runC` are `run_2009` and `nested_run` with these.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverX64V3Clmul.Prove.CpuProveExecution (code)
open ProverAsm.Model.Witness.Columns
open ProverAsm.Layout.X64.Build.T ProverAsm.Layout.X64.Build.D2 ProverAsm.Layout.X64.Build.S3
open ProverAsm.Layout.X64.Build.Back

set_option Elab.async false

@[expose] public section

/-- **D3's site (1856 to 2009) with its stops in `Stp`**: from the cut at 1856, with its state `s` and its ghosts `g`,
to S4's start (`JoinedAt`) or to a stop of `Stp`. -/
def SiteNamed [Host] (Stp : MachineState → Prop) (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat)
    (pool wp cell : BitVec 64) (sc : Scratches) (a : BuildArgs) (cd : Nat) (tb : BitVec 64) (m0 : MachineData) :
    Prop :=
  ∀ g s, AtT cd m0 c1856 (S3.PD none rt S σ0 T pool wp cell sc a cd tb m0) g s →
    Eventually (step1 Host.exe) (fun st ↦ Stp st ∨ JoinedAt none rt S σ0 T pool wp cell sc a cd tb m0 g s st) s

end

public section

variable [Host] {rt₀ rt : Runtime} {S Sr Sd S2 Sm : Nat} {σ0 σw : RtState} {T : Nat} {pool wp cell tb : BitVec 64}
  {sc : Scratches} {a : BuildArgs} {cd kR kL kLin kc km κ : Nat} {m0 : MachineData} {g : Nat → BitVec 64}
  {s st : MachineState} {Stp : MachineState → Prop}

/-- **D3's site with its stops in `Stp`, for `StopOk`**: a failed allocation inside a claim is a stop. -/
theorem site_named [StopOk Stp a] (hp : PlacedBut 2010 code cd)
    (hpR : Placed ProverX64V3Clmul.KeccakGkr.RunClosure1Closure0.code kR)
    (hpL : Placed ProverX64V3Clmul.KeccakGkr.Closure1Closure1.code kL)
    (hpLin : Placed ProverX64V3Clmul.Keccak.WitnessXor.code kLin)
    (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hL : a.LanesHeld)
    (hd : DrainSpecMachine rt Sd cell sc.off) (hbud : rt.budget ≤ S2) (hS2 : S2 + 2728 ≤ Sd) (hSd : Sd + 768 ≤ S)
    (hlin : ProverAsm.Statement.Keccak.linearStack ≤ S2 + 1328) (Lo : LoneLib rt (sc.tbs 0)) :
    SiteNamed Stp rt S σ0 T pool wp cell sc a cd tb m0 :=
  fun _ _ hA ↦ site_2009 hp hpR hpL hpLin h hL hd hbud hS2 hSd hlin Lo hA

/-- **D3's site with its stops in `Stp`, for a stage that lists the dispatch**: the stop is a claim's, its failed call named. -/
theorem site_namedC {G : Stage} [StopOkC G Stp a] (hG : runDisp (ProverAsm.Witness.X64.Tramp.Run.runCalls kR) cd ∈ G.disps) (hp : Placed code cd)
    (hpR : Placed ProverX64V3Clmul.KeccakGkr.RunClosure1Closure0.code kR)
    (hpL : Placed ProverX64V3Clmul.KeccakGkr.Closure1Closure1.code kL)
    (hpLin : Placed ProverX64V3Clmul.Keccak.WitnessXor.code kLin)
    (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hL : a.LanesHeld)
    (hd : DrainSpecMachine rt Sd cell sc.off) (hbud : rt.budget ≤ S2) (hS2 : S2 + 2728 ≤ Sd) (hSd : Sd + 768 ≤ S)
    (hlin : ProverAsm.Statement.Keccak.linearStack ≤ S2 + 1328) (Lo : LoneLib rt (sc.tbs 0)) :
    SiteNamed Stp rt S σ0 T pool wp cell sc a cd tb m0 := fun _ s hA ↦ by
  by_cases hs : Stp s
  · exact .done _ (.inl hs)
  refine (ProverX64V3Clmul.DispKit.eventually_runsBy (R := fun _ ↦ False) (fun _ h ↦ h.elim)
    (site_null hp hpR hpL hpLin h hL hd hbud hS2 hSd hlin Lo hA)).mono fun st ⟨hq, hr⟩ ↦ ?_
  exact hq.imp_left fun hn ↦ StopOkC.claim (G := G) (Stp := Stp) (a := a) _ hG s st hs hA.pc hr hn

/-- **2009 to 2656, with the cut at 2624 kept**, the fills' stops in `Stp` (`FillsRunP`), the back part's only its
panics. -/
theorem run_2009P [PanicOk Stp a] {Q : BitVec 64 × BitVec 64} (hp : PlacedBut 2656 code cd)
    (hpC : Placed ProverX64V3Clmul.Witness.Closure5Closure3Closure0.code kc)
    (hpM : Placed ProverX64V3Clmul.Witness.Closure5Closure2.code km)
    (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hL : a.LanesHeld)
    (hd : DrainSpecMachine rt Sd cell sc.off) (hbud : rt.budget + 480 ≤ Sd) (hSf : Sd + drainFrame + 8 ≤ S)
    (hSr : Sr + 8 ≤ S) (hSm : Sm + 488 ≤ S) (hfree : FreeSpec rt Sr) (hcpy : MemcpySpec rt Sr) (hcpyM : MemcpySpec rt Sm)
    (hκ : a.mem.len = 2 ^ κ) (hτ : TausFit a.layout) (hfills : FillsRunP Stp rt S cd T pool wp cell tb sc)
    (h9 : At2009 none Stp Q rt S σ0 T pool wp cell sc a cd tb m0 st) :
    Eventually (step1 Host.exe) (fun mid ↦ Stp mid ∨ (mid.pc = Host.addrOf (cd + 2624) ∧ Exec2624 rt S a Q mid.data ∧
      Eventually (step1 Host.exe) (fun stop ↦ stop.pc = Host.addrOf (cd + 2656) ∧
        BuildPostRtTabs rt S σ0 T pool wp cell tb sc proveBuildLoc a m0 stop.data ∧ StackAt Q stop.data) mid)) st := by
  refine (hfills rt₀ Q σ0 a m0 st ⟨κ, hκ⟩ hτ inferInstance hL h h9).bind fun s2 h3 ↦ ?_
  rcases h3 with h3 | ⟨g2, h3⟩
  · exact .done _ (.inl h3)
  · exact (back_2624 hp hpM hpC h hd hbud hSf hSr hSm hfree hcpy hcpyM hκ h3).mono fun _ hx ↦ hx.imp_right
      fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2.release h (by omega), h3⟩

/-- **1856 to 2656 with the cuts at 2009 and 2624 kept**, or to a stop in `Stp`: D3's site's (`SiteNamed`), the fills'
(`FillsRunP`), and the panics. -/
theorem nested_runC [PanicOk Stp a] (hp : Placed code cd)
    (hpC : Placed ProverX64V3Clmul.Witness.Closure5Closure3Closure0.code kc)
    (hpM : Placed ProverX64V3Clmul.Witness.Closure5Closure2.code km)
    (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hL : a.LanesHeld)
    (hd : DrainSpecMachine rt Sd cell sc.off) (hbud : rt.budget + 480 ≤ Sd)
    (hSf : Sd + drainFrame + 8 ≤ S) (hSr : Sr + 8 ≤ S) (hSm : Sm + 488 ≤ S)
    (hfree : FreeSpec rt Sr) (hcpy : MemcpySpec rt Sr) (hcpyM : MemcpySpec rt Sm) (hκ : a.mem.len = 2 ^ κ)
    (hτ : TausFit a.layout) (hsite : SiteNamed Stp rt S σ0 T pool wp cell sc a cd tb m0)
    (hfills : FillsRunP Stp rt S cd T pool wp cell tb sc)
    (hA : AtT cd m0 c1856 (S3.PD none rt S σ0 T pool wp cell sc a cd tb m0) g s)
    (W : StateWindow rt S σ0 σw T pool wp cell tb sc a m0 s.data) :
    Eventually (step1 Host.exe) (fun joined ↦ Stp joined ∨ (joined.pc = Host.addrOf (cd + 2009) ∧
      KsAt joined.data.dmem (windowBase s.data) (keccakInputsOf a.blocks (2 ^ rowsLog a)).toList ∧
      Eventually (step1 Host.exe) (fun mid ↦ Stp mid ∨ (mid.pc = Host.addrOf (cd + 2624) ∧
        Exec2624 rt S a (stackQ s.data) mid.data ∧
        Eventually (step1 Host.exe) (fun stop ↦ stop.pc = Host.addrOf (cd + 2656) ∧
          BuildPostRtTabs rt S σ0 T pool wp cell tb sc proveBuildLoc a m0 stop.data ∧
          StackAt (stackQ s.data) stop.data) mid)) joined)) s :=
  (hsite g s hA).mono fun st hx ↦ by
    have h9 : At2009 none Stp (stackQ s.data) rt S σ0 T pool wp cell sc a cd tb m0 st :=
      hx.imp id fun hx ↦ ⟨g, s, cut_stack hA, hx⟩
    have hS8 : 8 ≤ S := by omega
    rcases lanes_2009 h hL hS8 (by rw [hκ]; exact Nat.two_pow_pos κ) W h9 with h1 | ⟨h1, h2⟩
    · exact .inl h1
    exact .inr ⟨h1, h2, run_2009P hp hpC hpM h hL hd hbud hSf hSr hSm hfree hcpy hcpyM hκ hτ hfills h9⟩

end

end ProverAsm.Layout.X64.Build

#guard_axioms ProverAsm.Layout.X64.Build.site_named
#guard_axioms ProverAsm.Layout.X64.Build.site_namedC
#guard_axioms ProverAsm.Layout.X64.Build.run_2009P
#guard_axioms ProverAsm.Layout.X64.Build.nested_runC
