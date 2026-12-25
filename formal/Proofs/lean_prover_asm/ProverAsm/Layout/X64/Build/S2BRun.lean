module

public import ProverAsm.Layout.X64.Build.S2BPlace
public import ProverAsm.Layout.X64.Build.S2BWalksV
public import ProverAsm.Layout.X64.Build.S2BWalksV_0
public import ProverAsm.Layout.X64.Build.S2BWalksW

/-!
# `split_stack` (S2), its windows from the join to the placement loop

From the join `c907b` (`X907`) the windows are allocated (`c907_step`, `c916_step`, a null result a stop), set to the
empty slice in `13` turns (`c919_step` to `cWinV_step`), and the windows' last turn goes on to the placement loop at
its first pair (`cWinV12_cL2`) or, with no pairs and no pairs' block, to `c1038` (`cWinV12_end`).

- `PA.imp`: `PA`'s facts in other facts;
- `wins_run`: the windows' turns, `cWinV j` to `cWinV 12`;
- `join_wins`: from the join to the windows' last turn;
- `FreeEnd12`: the last turn's exit through `free` of the pairs' block, to `c1038` (a hypothesis);
- `cWinV12_step`: the last turn to the placement loop or to `c1038`.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σs : RtState} {T : Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}
  {R : RtState → MachineData → Prop}

/-- `PA`'s facts `X` give `PA`'s facts `X'` where each state's `X` gives its `X'`. -/
theorem PA.imp {X X' : (Nat → BitVec 64) → RtState → MachineData → Prop} {it : BitVec 64} {g : Nat → BitVec 64}
    {d : MachineData} (hP : PA R X σs T pool wp k tb it m0 g d) (hf : ∀ σ, X g σ d → X' g σ d) :
    PA R X' σs T pool wp k tb it m0 g d := by
  obtain ⟨⟨⟨hB, σ, ⟨hr, hx⟩, hb⟩, h23⟩, hrest⟩ := hP
  exact ⟨⟨⟨hB, σ, ⟨hr, hf σ hx⟩, hb⟩, h23⟩, hrest⟩

/-- **The windows' turns**: from turn `j` (`cWinV j`, the first `16 j` windows empty) to the last (`cWinV 12`). -/
theorem wins_run (hp : Placed code k) (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hRO : RunOk rt S σs T pool wp cell sc (tb + addrOf inTaskDtpoffLabel) m0 [] R) :
    ∀ n j, j + n = 12 → ∀ {g : Nat → BitVec 64} {st : MachineState},
      AtB (k := k) S σs T pool wp tb sc m0 R (cWinV j) (XWin σs T sc m0 a (16 * j)) g st →
      Eventually (step1 Host.exe) (fun st2 =>
        ∃ g, AtB (k := k) S σs T pool wp tb sc m0 R (cWinV 12) (XWin σs T sc m0 a 192) g st2) st := by
  intro n
  induction n with
  | zero =>
    intro j hj g st hA
    obtain rfl : j = 12 := by omega
    exact .done _ ⟨g, hA⟩
  | succ n ih =>
    intro j hj g st hA
    exact (cWinV_step hp h hS8 hRO (j := j) (by omega) (wWinV_ok j (by omega)) hA).bind fun _ hA1 =>
      ih (j + 1) (by omega) hA1

/-- **From the join to the windows' last turn**: `__rust_alloc` of the windows (with `Sr + 8 ≤ S` bytes of stack), a
null result a stop, then the `13` turns that empty them. -/
theorem join_wins [Fact (2 ≤ T)] (hp : Placed code k) (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hSr : Sr + 8 ≤ S) (hal : RustAllocSpec rt Sr)
    (hRO : RunOk rt S σs T pool wp cell sc (tb + addrOf inTaskDtpoffLabel) m0 [] R) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtB (k := k) S σs T pool wp tb sc m0 R c907b (X907 σs T sc m0 a) g st) :
    Eventually (step1 Host.exe) (fun st2 =>
      (∃ g, AtB (k := k) S σs T pool wp tb sc m0 R (cWinV 12) (XWin σs T sc m0 a 192) g st2) ∨ AtStop st2) st := by
  refine (c907_step hp h hS8 hSr hal hRO w907G_ok (atB_c907 h hRO hA)).bind fun s1 ⟨g1, hA1⟩ => ?_
  refine (c916_step hp h hS8 hRO w916G_ok hA1).bind fun s2 h2 => ?_
  rcases h2 with ⟨g2, hA2⟩ | hs
  swap
  · exact .done _ (.inr hs)
  have hA2' : AtB (k := k) S σs T pool wp tb sc m0 R c919 (XWin σs T sc m0 a 0) g2 s2 :=
    { hA2 with p := hA2.p.imp fun _ hx => ⟨hx, fun c hc => absurd hc (Nat.not_lt_zero c)⟩ }
  refine (c919_step hp h hS8 hRO w919G_ok hA2').bind fun s3 hA3 => ?_
  refine (c940_step' hp h hS8 hRO hA3).bind fun s4 hA4 => ?_
  refine (c941_step hp h hS8 hRO w941G_ok hA4).bind fun s5 hA5 => ?_
  exact (wins_run hp h hS8 hRO 12 0 rfl hA5).mono fun _ h => .inl h

/-- **The last turn's exit through `free`** of the pairs' block (no pairs, a block): to `c1038` with `XEnd`. -/
def FreeEnd12 (k S : Nat) (σs : RtState) (T : Nat) (pool wp tb : BitVec 64) (sc : Scratches) (a : BuildArgs)
    (m0 : MachineData) (R : RtState → MachineData → Prop) : Prop :=
  ∀ g st st1 (lf : Leaf), AtB (k := k) S σs T pool wp tb sc m0 R (cWinV 12) (XWin σs T sc m0 a 192) g st →
    Match ((cWinV 12).envAt k g st.data) lf.S st1.data → CondsOk ((cWinV 12).envAt k g st.data) lf.conds →
    leafOkB (cWinV 12) (tgtWinV 12) (limS2 (cWinV 12)) lf = true →
    Stop.Ok ((cWinV 12).envAt k g st.data) k st1 lf.stop → winsIn lf.S 192 210 = true →
    noW lf.S (rD + 3) 0 3072 = true →
    callTo (cWinV 12) (tgtWinV 12) lf "free" 1038 [(182, .var 95), (183, .var 94)] (rD + 4) = true →
    regIs lf .rdi (.var 166) = true → hasC lf.conds [(plCap0, false), (zeroC 168, true)] = true →
    Eventually (step1 Host.exe) (fun st2 =>
      (∃ g, AtB (k := k) S σs T pool wp tb sc m0 R c1038 (XEnd σs T sc m0 a) g st2) ∨ AtStop st2) st1

/-- **The windows' last turn** on to the placement loop at its first pair (`XL2 0`), or to `c1038` (`XEnd`): with no
pairs and no pairs' block (`cWinV12_end`), or through `free` of the pairs' block (`FreeEnd12`). -/
theorem cWinV12_step [Fact (2 ≤ T)] (hp : Placed code k) (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hS8 : 8 ≤ S) (hRO : RunOk rt S σs T pool wp cell sc (tb + addrOf inTaskDtpoffLabel) m0 [] R)
    (hfree : FreeEnd12 k S σs T pool wp tb sc a m0 R) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtB (k := k) S σs T pool wp tb sc m0 R (cWinV 12) (XWin σs T sc m0 a 192) g st) :
    Eventually (step1 Host.exe) (fun st2 =>
      (∃ g, AtB (k := k) S σs T pool wp tb sc m0 R cL2 (XL2 σs T sc m0 a 0) g st2) ∨
      (∃ g, AtB (k := k) S σs T pool wp tb sc m0 R c1038 (XEnd σs T sc m0 a) g st2) ∨ AtStop st2) st := by
  refine walkStepB hp hA (wWinV_ok 12 le_rfl) fun lf hl hf st1 hh => ?_
  obtain ⟨hm, hc, hpc⟩ := hh
  unfold fWinV at hf
  rw [ite_eq_right (show ¬ (12 < 12) by decide)] at hf
  simp only [Bool.and_eq_true, Bool.or_eq_true] at hf
  obtain ⟨⟨hwin, hnw⟩, (⟨hE, hC⟩ | ⟨hE, hC⟩) | ⟨⟨hE, hdi⟩, hC⟩⟩ := hf
  · exact (cWinV12_cL2 h hS8 hRO hA hm hc hl hpc hwin hnw hE hC).mono fun _ h => .inl h
  · exact (cWinV12_end h hS8 hRO hA hm hc hl hpc hwin hnw hE hC).mono fun _ h => .inr (.inl h)
  · exact (hfree g st st1 lf hA hm hc hl hpc hwin hnw hE hdi hC).mono fun _ h => h.elim (fun h => .inr (.inl h))
      fun h => .inr (.inr h)

end

end

end ProverAsm.Layout.X64.Build

#guard_axioms ProverAsm.Layout.X64.Build.join_wins
#guard_axioms ProverAsm.Layout.X64.Build.cWinV12_step
