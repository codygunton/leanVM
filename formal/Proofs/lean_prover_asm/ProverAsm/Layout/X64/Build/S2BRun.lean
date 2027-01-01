module

public import ProverAsm.Layout.X64.Build.S2BPlace
public import ProverAsm.Layout.X64.Build.S2BWalksV
public import ProverAsm.Layout.X64.Build.S2BWalksV_0
public import ProverAsm.Layout.X64.Build.S2BWalksW

/-!
# `split_stack` (S2), its windows from the join to the placement loop

From the join `c907b` (`X907`) the windows are allocated (`c907_step`, `c916_step`, a null result a stop), set to the
empty slice in turns (`c919_step` to `cWinV_step`), up to the last (`cWinV 12`).

- `wins_run`: the windows' turns, `cWinV j` to `cWinV 12`;
- `WLeg`: the windows' allocation, from `c907` to `c919` or a stop; `wleg` with `StopOk`, the named leg with
  `StopOkC` is `S2Named`'s;
- `join_winsL` from a leg, `join_wins`: from the join to the windows' last turn;
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Commit.X64.Keep (FreshK)
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt₀ rt : Runtime} {S Sr : Nat} {σs : RtState} {T : Nat} {cold : Option Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}
  {Stp : MachineState → Prop}

/-- **The windows' allocation** from `c907`: to `c919`, the windows not null, or a stop. -/
abbrev WLeg (Stp : MachineState → Prop) (cold : Option Nat) (rt : Runtime) (S : Nat) (σs : RtState) (T : Nat)
    (pool wp cell tb : BitVec 64) (sc : Scratches) (m0 : MachineData) (a : BuildArgs) (k : Nat) : Prop :=
  ∀ {g : Nat → BitVec 64} {st : MachineState},
    AtQ cold rt S σs T pool wp cell sc a k tb m0 c907 (X907 σs m0 a) g st →
    Eventually (step1 Host.exe) (fun s =>
      (∃ g, AtQ cold rt S σs T pool wp cell sc a k tb m0 c919 (X919 σs m0 a) g s) ∨ Stp s) st

/-- **The windows' turns**: from turn `j` (`cWinV j`, the first `16 j` windows empty) to the last (`cWinV 12`). -/
theorem wins_run (hp : NativeRustcX64.Sym.PlacedBut 1856 code k) (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hS8 : 8 ≤ S) :
    ∀ n j, j + n = 12 → ∀ {g : Nat → BitVec 64} {st : MachineState},
      AtQ cold rt S σs T pool wp cell sc a k tb m0 (cWinV j) (XWin σs m0 a (16 * j)) g st →
      Eventually (step1 Host.exe) (fun st2 =>
        ∃ g, AtQ cold rt S σs T pool wp cell sc a k tb m0 (cWinV 12) (XWin σs m0 a 192) g st2) st := by
  intro n
  induction n with
  | zero =>
    intro j hj g st hA
    obtain rfl : j = 12 := by omega
    exact .done _ ⟨g, hA⟩
  | succ n ih =>
    intro j hj g st hA
    exact (cWinV_step hp h hS8 (j := j) (by omega) (wWinV_ok j (by omega)) hA).bind fun _ hA1 =>
      ih (j + 1) (by omega) hA1

/-- **The windows' leg with `StopOk`**: `__rust_alloc` of the windows, a null result a stop. -/
theorem wleg [StopOk Stp a] (hp : NativeRustcX64.Sym.PlacedBut 1856 code k)
    (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hSr : Sr + 8 ≤ S) (hal : RustAllocSpec rt Sr) : WLeg Stp cold rt S σs T pool wp cell tb sc m0 a k :=
  fun hA => (c907_step hp h hS8 hSr hal w907G_ok hA).bind fun _ ⟨_, hA1⟩ => c916_step hp h hS8 w916G_ok hA1

/-- **From the join to the windows' last turn**, with the windows' allocation `hleg`, then the `13` turns that empty
them. -/
theorem join_winsL (hp : NativeRustcX64.Sym.PlacedBut 1856 code k) (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hS8 : 8 ≤ S) (hleg : WLeg Stp cold rt S σs T pool wp cell tb sc m0 a k) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtQ cold rt S σs T pool wp cell sc a k tb m0 c907b (X907 σs m0 a) g st) :
    Eventually (step1 Host.exe) (fun st2 =>
      (∃ g, AtQ cold rt S σs T pool wp cell sc a k tb m0 (cWinV 12) (XWin σs m0 a 192) g st2) ∨ Stp st2) st := by
  refine (hleg (atB_c907 h hS8 hA)).bind fun s2 h2 => ?_
  rcases h2 with ⟨g2, hA2⟩ | hs
  swap
  · exact .done _ (.inr hs)
  have hA2' : AtQ cold rt S σs T pool wp cell sc a k tb m0 c919 (XWin σs m0 a 0) g2 s2 :=
    { hA2 with p := hA2.p.imp fun _ hx => ⟨hx, fun c hc => absurd hc (Nat.not_lt_zero c)⟩ }
  refine (c919_step hp h hS8 w919G_ok hA2').bind fun s3 hA3 => ?_
  refine (c940_step' hp h hS8 hA3).bind fun s4 hA4 => ?_
  refine (c941_step hp h hS8 w941G_ok hA4).bind fun s5 hA5 => ?_
  exact (wins_run hp h hS8 12 0 rfl hA5).mono fun _ h => .inl h

/-- **From the join to the windows' last turn**: `__rust_alloc` of the windows (with `Sr + 8 ≤ S` bytes of stack), a
null result a stop, then the `13` turns that empty them. -/
theorem join_wins [StopOk Stp a] (hp : NativeRustcX64.Sym.PlacedBut 1856 code k)
    (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hS8 : 8 ≤ S)
    (hSr : Sr + 8 ≤ S) (hal : RustAllocSpec rt Sr) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtQ cold rt S σs T pool wp cell sc a k tb m0 c907b (X907 σs m0 a) g st) :
    Eventually (step1 Host.exe) (fun st2 =>
      (∃ g, AtQ cold rt S σs T pool wp cell sc a k tb m0 (cWinV 12) (XWin σs m0 a 192) g st2) ∨ Stp st2) st :=
  join_winsL hp h hS8 (wleg hp h hS8 hSr hal) hA

end

end

end ProverAsm.Layout.X64.Build

#guard_axioms ProverAsm.Layout.X64.Build.join_wins
