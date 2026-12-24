module

public import ProverAsm.Layout.X64.Build.End
public import ProverAsm.Layout.X64.Build.Win5
public import ProverAsm.Layout.X64.Build.RunG
public import ProverAsm.Layout.X64.Build.S5
public import ProverAsm.Layout.X64.Build.S6Facts
public import ProverAsm.Contract.Layout.BuildCallees
public import ProverAsm.Heavy

/-!
# The build fragment's contract (`BuildSpec`), from its segments

`build_spec`: `BuildSpec` at `prove_execution`'s placement (directive `118` to `2656`, `proveBuildLoc`), from

- **the segments before S4** (`Early`, S1 to D3): from `BuildPre` at the start, S4's start `c4` with D4's facts
  (`PD4`, the runtime `RunD` with no block given back, the model's buffers `M`), `g_powers`' buffer and the buffers'
  headers (`X4`), `M` `build`'s up to `place` (`Link4`), or a stop;
- **S4** (`S4X`): from `c4` with those facts, D4's start `c5` with the buffers after the six tables' fills, `X4`
  and `TABLES` kept (`TabKeep`), or a stop: `s4_run` (proved, its tables' fill calls `FillStep4` a hypothesis)
  carrying `X4` and `TabKeep`, which BuildSegS13 adds;
- **D4 to S6** (`Rest`): from `c5`, D4 (to S5's start `c6` with `P6`), S5 (to the counters' dispatch `cT5` with
  `PT5`, `s5_seg`, proved), D5 (to S6's start `c7` with `P7`), all with S4's outer memory (`SegF`), and S6 (to the
  stop `c8`, the outer memory widened at `c7`), whose state at `c8` is the build's result (`atEnd`, proved);
- the workers' cells apart from the runtime's GOT slots (`hcg`, for `runD_ok`) and fewer than `2^32` workers (`hT`,
  S5's first `div`).

The hypotheses are the segments not yet proved, in the shapes their proofs give.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverX64V3Clmul.Prove.CpuProveExecution

@[expose] public section

section
variable [Host]

/-- **D4 to S6**: from D4's start with the buffers after the six tables' fills (`M`, the runtime `R₂`): D4 (`c5` to
S5's start `c6`, D4's facts `P6`), D5 (from the dispatch's start `cT5` with S5's facts `PT5` to S6's start `c7` with
`P7`, S4's buffers at the build's end), both with S4's outer memory (`SegF`), and S6 (`c7` to the stop `c8`, the
outer memory widened by the blocks of `a.taken`, `Seg`) from `P7` and the pages' buffer as at the start
(`PagesKept`). -/
def Rest (k : Nat) (rt : Runtime) (S : Nat) (σs : RtState) (T : Nat) (pool wp cell tb : BitVec 64) (sc : Scratches)
    (a : BuildArgs) (m0 : MachineData) (R₂ : RtState → MachineData → Prop) (M : Model4) : Prop :=
  SegF k S σs T pool wp sc tb a m0 c5
      (fun g d => PF2 R₂ σs T sc pool wp k tb m0 M 6 g d ∧ X4 a M g d ∧ TabKeep m0 d ∧ Win5 a M g) c6
      (P6 R₂ σs T sc pool wp k tb m0 M a) ∧
    SegF k S σs T pool wp sc tb a m0 cT5 (PT5 R₂ σs T sc pool wp k tb m0 M a) c7
      (P7 R₂ σs T sc pool wp k tb m0 M a) ∧
    Seg k S σs T pool wp sc tb a m0 c7 (fun g d => P7 R₂ σs T sc pool wp k tb m0 M a g d ∧ PagesKept a m0 d) c8
      (P8 rt S σs T pool wp cell tb sc a k m0)

/-- **The segments before S4** (S1 to D3): from the start, `c4` with D4's facts, the runtime with no block given
back, and `X4`, for some model's buffers `M` that are `build`'s up to `place`; or a stop. -/
def Early (k : Nat) (rt : Runtime) (S : Nat) (σs : RtState) (T : Nat) (pool wp cell tb : BitVec 64) (sc : Scratches)
    (a : BuildArgs) (m0 : MachineData) : Prop :=
  Eventually (step1 Host.exe) (fun st => (∃ g M, Link4 a M ∧
    At2 k m0 8 (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) (fun _ _ => False) c4
      (fun g d => PD4 (RunD rt σs T pool wp cell sc m0 []) σs T sc pool wp k tb m0 M g d ∧ X4 a M g d ∧
        TabKeep m0 d ∧ GbOff T sc m0 d) g st) ∨
    AtStop st) ⟨m0, Host.addrOf (k + 118)⟩

/-- D4's start (`c5`) with the buffers after the six tables' fills, `X4`, `TABLES` kept and the first four windows
(`Win5`), or a stop. -/
def Done4X (k : Nat) (S : Nat) (σs : RtState) (T : Nat) (pool wp : BitVec 64) (sc : Scratches) (tb : BitVec 64)
    (a : BuildArgs) (m0 : MachineData) (R₂ : RtState → MachineData → Prop) (M : Model4) (st : MachineState) :
    Prop :=
  (∃ g, At2 k m0 8 (OutF S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0 a) (fun _ _ => False) c5
    (fun g d => PF2 R₂ σs T sc pool wp k tb m0 M 6 g d ∧ X4 a M g d ∧ TabKeep m0 d ∧ Win5 a M g) g st) ∨
    AtStop st

/-- **S4 carrying `X4` and `TabKeep`**: from `c4` to `Done4X`. -/
def S4X (k : Nat) (S : Nat) (σs : RtState) (T : Nat) (pool wp : BitVec 64) (sc : Scratches) (tb : BitVec 64)
    (a : BuildArgs) (m0 : MachineData) (R R₂ : RtState → MachineData → Prop) (M : Model4) : Prop :=
  ∀ g st, At2 k m0 8 (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0) (fun _ _ => False) c4
    (fun g d => PD4 R σs T sc pool wp k tb m0 M g d ∧ X4 a M g d ∧ TabKeep m0 d ∧ GbOff T sc m0 d) g st →
    Eventually (step1 Host.exe) (Done4X k S σs T pool wp sc tb a m0 R₂ M) st

/-- **D4 to S6 give the build's result**: from `c5`, the stop with `BuildPost`, or a stop. S5 is `s5_seg`; the
pages' buffer holds its bytes of the start at `c7` (`pagesKept_at`), where the outer memory widens (`widenE`). -/
theorem rest_run {k : Nat} (hp : Placed code k) {rt : Runtime} {S : Nat} {σs : RtState} {T : Nat}
    {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}
    {R₂ : RtState → MachineData → Prop} {M : Model4}
    (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S) {tk : List (BitVec 64 × Nat)}
    (hRO : RunOk rt S σs T pool wp cell sc (tb + addrOf inTaskDtpoffLabel) m0 tk R₂) (hT : T < 2 ^ 32)
    (hR : Rest k rt S σs T pool wp cell tb sc a m0 R₂ M) {st : MachineState}
    (hD : Done4X k S σs T pool wp sc tb a m0 R₂ M st) :
    Eventually (step1 Host.exe) (fun st2 => (st2.pc = Host.addrOf (k + 2656) ∧
      BuildPost rt S σs T pool wp cell tb sc proveBuildLoc a m0 st2.data) ∨ AtStop st2) st := by
  obtain ⟨h4, h5d, h6⟩ := hR
  have hP7 : ∀ g d, P7 R₂ σs T sc pool wp k tb m0 M a g d → ∃ X b, P4B R₂ X σs T sc pool wp k tb m0 M b g d :=
    fun _ _ hp => hp.p4B
  rcases hD with ⟨g, hA⟩ | hs
  swap
  · exact .done _ (.inr hs)
  refine (h4 g st hA).bind fun st1 h1 => ?_
  rcases h1 with ⟨g1, hA1⟩ | hs
  swap
  · exact .done _ (.inr hs)
  refine (s5_seg hp h hS8 hRO hT g1 st1 hA1).bind fun st2 h2 => ?_
  rcases h2 with ⟨g2, hA2⟩ | hs
  swap
  · exact .done _ (.inr hs)
  refine (h5d g2 st2 hA2).bind fun st3 h3 => ?_
  rcases h3 with ⟨g3, hA3⟩ | hs
  swap
  · exact .done _ (.inr hs)
  have hk := pagesKept_at h hS8 hA3 rfl rfl rfl hP7
  have hA3' : At2 k m0 8 (OutF S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0 a) (fun _ _ => False) c7
      (fun g d => P7 R₂ σs T sc pool wp k tb m0 M a g d ∧ PagesKept a m0 d) g3 st3 := { hA3 with p := ⟨hA3.p, hk⟩ }
  refine (h6 g3 st3 (widenE h hS8 rfl rfl (fun g d hp => hP7 g d hp.1) hA3')).bind fun st4 h4 => ?_
  rcases h4 with ⟨g4, hA4⟩ | hs
  · exact .done _ (.inl ⟨hA4.pc, atEnd h hS8 hA4⟩)
  · exact .done _ (.inr hs)

/-- **The build's contract** at `prove_execution`'s placement, from the segments not yet proved (`Early`, S4 carrying
`X4` and `TabKeep` `S4X`, `Rest`). -/
theorem build_spec {k : Nat} (hp : Placed code k) {rt : Runtime} {S Sj Sl Sb Sp Sf Ss : Nat}
    {cell tb : BitVec 64} {off : Nat}
    (hearly : ∀ σs T pool wp sc a m0, BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0 →
      Early k rt S σs T pool wp cell tb sc a m0)
    (hs4 : ∀ σs T pool wp sc a m0 M, BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0 →
      S4X k S σs T pool wp sc tb a m0 (RunD rt σs T pool wp cell sc m0 []) (RunD rt σs T pool wp cell sc m0 (tkB a)) M)
    (hrest : ∀ σs T pool wp sc a m0 M, BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0 → Link4 a M →
      Rest k rt S σs T pool wp cell tb sc a m0 (RunD rt σs T pool wp cell sc m0 (tkB a)) M)
    (hcg : ∀ σs T pool wp sc a m0, BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0 →
      ∀ i < T, GotApart (scratchCell (sc.tbs i) sc.off) scratchCellBytes)
    (hT : ∀ σs T pool wp sc a m0, BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0 → T < 2 ^ 32) :
    BuildSpec rt S Sj Sl Sb Sp Sf Ss cell tb off (Host.addrOf (k + 118)) (Host.addrOf (k + 2656)) proveBuildLoc := by
  intro hSb _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ σs T pool wp sc a _ _ m0 h
  have hS8 : 8 ≤ S := by omega
  refine (hearly σs T pool wp sc a m0 h).bind fun st1 h1 => ?_
  rcases h1 with ⟨g, M, hL, hA⟩ | hs
  · exact (hs4 σs T pool wp sc a m0 M h g st1 hA).bind fun st2 h2 =>
      rest_run hp h hS8 (runD_ok h hS8 (fun _ hx => tkB_sub hx) (hcg σs T pool wp sc a m0 h))
        (hT σs T pool wp sc a m0 h) (hrest σs T pool wp sc a m0 M h hL) h2
  · exact .done _ (.inr hs)

end

end

end ProverAsm.Layout.X64.Build

#guard_axioms ProverAsm.Layout.X64.Build.build_spec
