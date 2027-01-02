import ProverAsm.Layout.X64.Build.FirstPowersTarget
import ProverAsm.Layout.X64.Build.S4.FillAt
import ProverAsm.Layout.X64.Build.S4.Row
import ProverAsm.Layout.X64.Build.S4.FillCall
import ProverAsm.Layout.X64.Build.Stops
import ProverAsm.Layout.TableFill.Spec
import ProverAsm.Contract.Prove.BuildReady
import ProverAsm.Contract.Prove.RunCode
import ProverAsm.Contract.Prove.WarmBuild
import ProverAsm.Heavy

/-!
# The build's call of a table's fill, with its arguments the build's (C7.05 to C7.07)

`FillCallAt`: the call of table `t`'s fill, the fill's arguments those that the build makes (`fa4 a (winsB a wins) t m₀ g`: its windows, inputs,
`g_powers` tables and counts, and its trace, program, memory and height), the walk's state at the call (`SG`), and the fill's return with
`FillPost` (`TABLES` built and unwritten, the same `g_powers` blocks) and the pool placed. There is no stop.

`FillCallFrom`: from the loop's state at the call cut `cPd t` the run reaches `FillCallAt`. `fillCallFrom_holds` proves it for every table
(`t < 6`): the walk from `cPd t` to the call is `fill_walk`, the entry `fill_entry`, the return the fills' contract `FillsSpecS` (`fills_spec`),
at the stops of no row. C7.05 is the tables `t < 2` (XOR, MUL), C7.06 `2 ≤ t ≤ 4` (SET, DEREF, JUMP) and C7.07 `t = 5` (KECCAK).
-/

namespace Deployment.C7.Target
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Contract.Layout ProverAsm.Layout.X64.Build ProverAsm.Layout.X64.Build.S4
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
local notation "code" => ProverX64V3Clmul.Prove.CpuProveExecution.code

/-- **Main's `TableFill.FillPost` with its runtime `σ'` and workers' lines `lines'` named**, and the pool placed at them
(`FillReturn`'s `PoolPlaced`): one witness for both. `FillPost c m' ↔ ∃ σ' lines', FillPostAt c σ' lines' m'` by
unfolding. -/
def FillPostAt [Host] (c : ProverAsm.Layout.TableFill.Call) (σ' : RtState) (lines' : Nat → BitVec 64 × Nat)
    (m' : MachineData) : Prop :=
  ProverAsm.Layout.TableFill.DispatchPostC c.cold c.rt c.S c.σ σ' c.pool c.wp c.cell c.T c.sc
      (fun p ↦ InRegions c.a.regions p ∨ InRange (off c.ctx 96) 8 p) c.m0.dmem lines' c.m0 m' ∧
    (∀ i < c.T, lines' i = c.sc.lines i) ∧ (∀ b, b ∈ σ'.live ↔ b ∈ c.σ.live) ∧ HoleKept c.m0 m' ∧
    WordAt m'.dmem c.it 1 0 ∧ UsizeAt m'.dmem (off c.ctx 96) c.n ∧
    (∀ i (h : i < c.a.windows.length), c.a.windows[i].2 = c.a.height →
      KsAt m'.dmem c.a.windows[i].1 ((c.kind.fill (c.a.ctx c.kind) c.a.out).getD i #[]).toList) ∧
    ProverAsm.Statement.Build.X64.GPowTablesAt σ' m'.dmem ∧ TablesBuilt m'.dmem ∧
    ProverAsm.Statement.Build.X64.gPowBlocks m'.dmem = ProverAsm.Statement.Build.X64.gPowBlocks c.m0.dmem ∧
    (2 ≤ c.T → ProverAsm.Runtime.CallSince c.T c.pool c.wp [] c.σ c.sc.lines c.m0.dmem σ' lines' m'.dmem) ∧
    ProverAsm.Contract.Prove.EntryImage.PoolPlaced σ' c.T c.pool c.wp c.cell { c.sc with lines := lines' } m'.dmem

/-- **The fills' stack**, as main's `TableFill.fills_spec` (`Layout/TableFill/Spec.lean:31`) asks of it: `Sf` bytes
for the fill, with `rt.budget + 72464` for its library calls and a drain stack `Sd` (at most the workers' `Sw`) for
each kind's jobs. -/
def FillStack (rt : Runtime) (Sf Sw : Nat) : Prop :=
  rt.budget + 72464 ≤ Sf ∧ ∃ Sd, Sd ≤ Sw ∧ 72464 + Sd + drainFrame ≤ Sf ∧
    FillTramp.Set.O.fsz + 56 + rt.budget + 16 ≤ Sd ∧ FillTramp.Deref.O.fsz + 56 + rt.budget + 16 ≤ Sd ∧
    FillTramp.Jump.O.fsz + (ProverX64V3Clmul.Field.Inv.invStack + 8) + rt.budget + 16 ≤ Sd ∧
    FillTramp.Arith.O.fsz + 56 + rt.budget + 16 ≤ Sd ∧ rt.budget + 8 + 51600 ≤ Sd ∧
    ProverAsm.Statement.Keccak.keccakFStack + 8 + 51600 ≤ Sd

/-- **At the build's call of table `t`'s fill**, from the cut whose ghosts are `g`: the fill's label, the return address `ret`, the walk's
state (`SG`) with the windows `wins`, the fill's arguments those of the build (`fa4`), its precondition and the pool placed, and the run
from there back to `ret` with `FillPost` and the pool placed at the same runtime and lines (`FillPostAt`). No stop. -/
def FillCallAt [Host] (Q : BitVec 64 × BitVec 64) (rt : Runtime) (S Sf : Nat) (σ0 : RtState) (T : Nat)
    (pool wp cell tb : BitVec 64) (sc : Scratches) (a : BuildArgs) (cd ret : Nat) (m₀ : MachineData) (t : Nat)
    (g : Nat → BitVec 64) (s : MachineState) : Prop :=
  ∃ v, (v, kindOf t) ∈ tableKinds ∧ s.pc = Kraken.label! v.fill ∧ retOf s.data = Host.addrOf ret ∧
    ∃ wins bP l ba σ, SG none Q rt S σ0 T pool wp cell sc a cd tb m₀ t (Back.freed1 a) wins bP l ba σ g s.data ∧
      let c : ProverAsm.Layout.TableFill.Call :=
        ⟨rt, Sf, σ, T, pool, wp, cell, tb, { sc with lines := l }, kindOf t,
          fa4 a (Back.winsB a wins) t m₀ g s.data.dmem, s.data, none⟩
      ProverAsm.Layout.TableFill.Entry c ∧ ProverAsm.Contract.Prove.EntryImage.PoolPlaced σ T pool wp cell { sc with lines := l } s.data.dmem ∧
      Eventually (step1 Host.exe) (fun e ↦ e.pc = retOf s.data ∧ rspOf e.data = rspOf s.data + 8#64 ∧
        ∃ σ' lines', FillPostAt c σ' lines' e.data) s

/-- **From the call cut `cPd t` to the call of table `t`'s fill and its return**, with no stop: from `BuildPre` at 118 and the loop's
state at `cPd t` (`PS4 … (RowS …)`). The host places the build's code and the fills' (`Table::fill` of each kind and its jobs), under the
runtime's contracts (`BuildCalls`); the trace rows' instructions are their tables' (`StopFacts`, whose `ops` refutes the
fills' panics, `OpsFit.stop`); each table's height is below `2^64` (`TausFit`); the pool is placed at 118 (`PoolPlaced`) and the
dispatcher's thread-local storage is worker 0's; the fill has the stack that main's fills' theorem asks (`FillStack`). -/
def FillCallFrom [Host] (rt : Runtime) (S Sf Sw : Nat) (pool wp cell tb : BitVec 64) (t : Nat) : Prop :=
  ∀ k, Placed code k → Sf + 8 ≤ S → FillStack rt Sf Sw → ∀ σ T sc a m₀ Q g,
    BuildCalls rt Sw tb cell sc.off → BuildStack rt S →
    StopFacts a → TausFit a.layout → ProverAsm.Contract.Prove.EntryImage.PoolPlaced σ T pool wp cell sc m₀.dmem → sc.tbs 0 = tb →
    BuildPre rt S σ T pool wp cell tb sc proveBuildLoc a m₀ →
    ∀ (st : MachineState),
      ProverAsm.Layout.X64.Build.T.AtT k m₀ (cPd t) (PS4 none Q rt S σ T pool wp cell sc a k tb m₀ t (Back.freed1 a)
        (RowS σ T sc m₀ t (Back.freed1 a))) g st →
      Eventually (step1 Host.exe) (FillCallAt Q rt S Sf σ T pool wp cell tb sc a k (k + 2113) m₀ t g) st


/-- C7.05, table-loop `Table::fill`, directive 2112 → 2113, for the two distinct ARITH receivers: `t = 0` is XOR, `t = 1` MUL. -/
def ArithFillAtBuildCall [Host] (rt : Runtime) (S Sf Sw : Nat) (pool wp cell tb : BitVec 64) : Prop :=
  ∀ t, t < 2 → FillCallFrom rt S Sf Sw pool wp cell tb t

/-- C7.06, `SetTable`/`DerefTable`/`JumpTable` calls at 2112 → 2113, with the code-selected receiver and its own trace, padding, height and
windows: `kindOf t` for `2 ≤ t ≤ 4`. No minimum row count and no global bound on DEREF's `o2` are added; `DerefTable`'s fallback and JUMP's
zero/nonzero batch inverse are part of `kind.fill` in `FillPost`'s windows. -/
def SetDerefJumpAtBuildCall [Host] (rt : Runtime) (S Sf Sw : Nat) (pool wp cell tb : BitVec 64) : Prop :=
  ∀ t, 2 ≤ t ∧ t ≤ 4 → FillCallFrom rt S Sf Sw pool wp cell tb t

/-- C7.07, KECCAK's table-loop fill at 2112 → 2113. Zero executed rows at the KECCAK floor, vector groups and scalar remainder are all in
`kind.fill`. -/
def KeccakFillAtBuildCall [Host] (rt : Runtime) (S Sf Sw : Nat) (pool wp cell tb : BitVec 64) : Prop :=
  FillCallFrom rt S Sf Sw pool wp cell tb 5

/-- **A fill's postcondition with the pool's placement at its call gives `FillPostAt`.** -/
theorem fillPostAt_of [Host] {rt : Runtime} {S : Nat} {σ : RtState} {T : Nat} {p wp cell tb : BitVec 64} {sc : Scratches}
    {kind : ProverAsm.Model.Witness.Tables.TableKind} {x : FillArgs} {m m' : MachineData}
    (hE : ProverAsm.Layout.TableFill.Entry ⟨rt, S, σ, T, p, wp, cell, tb, sc, kind, x, m, none⟩)
    (hP : ProverAsm.Contract.Prove.EntryImage.PoolPlaced σ T p wp cell sc m.dmem)
    (hF : ProverAsm.Layout.TableFill.FillPost ⟨rt, S, σ, T, p, wp, cell, tb, sc, kind, x, m, none⟩ m') :
    ∃ σ' lines', FillPostAt ⟨rt, S, σ, T, p, wp, cell, tb, sc, kind, x, m, none⟩ σ' lines' m' := by
  obtain ⟨σ1, l1, hd, h2, h3, h4, hit, hu, hw, hg, hTB, hb, hCS⟩ := hF
  have hR : PoolReady σ T p wp cell sc m.dmem := hE.ready
  refine ⟨σ1, l1, hd, h2, h3, h4, hit, hu, hw, hg, hTB, hb, hCS, ?_⟩
  refine hP.dispatch hd.1 (fun q hq ↦ ?_) hb
  have hn : ¬ InRegions ([] : List (BitVec 64 × Nat)) q := fun ⟨_, hr, _⟩ ↦ absurd hr List.not_mem_nil
  rcases hq with (hq | hq) | hq
  · exact ⟨ProverAsm.Runtime.PoolReady.reads_mapped hR (.inl hq), (hE.shared.2.2.2.1 q (.inl hq)).2.1, hn⟩
  · exact ⟨ProverX64V3Clmul.Runtime.workerMem_mapped hR hE.rtPre.2.2.1.2.2 hE.shared.2.2.2.2.2 hq, (hE.shared.2.2.2.1 q (.inr hq)).2.1, hn⟩
  · have hu := (hE.src q (.inr (.inr (.inr (.inl hq))))).1
    exact ⟨hu.mapped, hu.off.1, hn⟩

theorem fillRoom1 {b Sd : Nat} (h : b + 8 + 51600 ≤ Sd) : b + 51608 ≤ Sd := by
  rw [Nat.add_assoc] at h
  exact h

theorem fillRoom2 {Sd : Nat} (h : ProverAsm.Statement.Keccak.keccakFStack + 8 + 51600 ≤ Sd) : 51888 ≤ Sd := by
  have e : ProverAsm.Statement.Keccak.keccakFStack = 280 := rfl
  rw [e] at h
  exact h

theorem fillRoom3 {b Sd : Nat} (h : b + 8 + 51600 ≤ Sd) : b + 48 ≤ Sd :=
  Nat.le_trans (Nat.add_le_add_left (by decide : 48 ≤ 51608) b) (fillRoom1 h)

theorem fillCallFrom_holds [Host] (rt : Runtime) (S Sf Sw : Nat) (pool wp cell tb : BitVec 64) (t : Nat) (ht : t < 6) :
    FillCallFrom rt S Sf Sw pool wp cell tb t := by
  intro k hp hSf FS σ T sc a m₀ Q g B BS hf hτ hP htb h st hA
  have hS8 : 8 ≤ S := by omega
  have h' := (BuildPre.held h).1
  have hfc := (ProverAsm.Contract.Prove.PlacedCode.runCode B.code.list B.code.more hp).fills
  obtain ⟨hSr, Sd, hSdw, hSd, hSs, hSe, hSj, hSa, hfB, hfS⟩ := FS
  obtain ⟨_, _, hmc, hmv, hms, _, _, _, _, _, _, _, htls, hplt, -⟩ := B.contracts.1
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := ProverAsm.Contract.Prove.EntryImage.fill_claims (B := rt.budget) (Sd := Sd) (fillRoom1 hfB) (fillRoom2 hfS)
  obtain ⟨⟨_, pS⟩, ⟨_, pD⟩, ⟨_, pJ⟩, ⟨_, pK⟩, ⟨_, pA⟩, ⟨_, tS⟩, ⟨_, tD⟩, ⟨_, tJ⟩, ⟨_, tA⟩, ⟨_, tK⟩, ⟨_, pP⟩, ⟨_, pC⟩,
      ⟨_, pI⟩, ⟨_, pF⟩, -, -⟩ := hfc
  have hfs : ProverAsm.Layout.TableFill.FillsSpecOn rt Sf cell tb sc.off (fun _ ↦ False) :=
    (ProverAsm.Layout.TableFill.fills_spec pS pD pJ pK pA tS tD tJ tA pC pI pF (Sr := rt.budget) (Sd := Sd) hSr hSd hSs hSe hSj hSa hmc htls hplt
      ⟨hmc, hmv, hms, B.df.bcmp⟩ (B.drain Sd (fillRoom3 hfB) hSdw)
      (ProverAsm.Layout.TableFill.keccak_claim tK pC pP b5 b6 b7)).on _
  refine fill_walk hp.but h' hτ hS8 ht hA fun wins bP l ba σ' lf s A ↦ ?_
  have hpc := A.pc
  obtain ⟨v, hv, hf'⟩ := tableKinds_at ht
  rw [hf' (·.fill)] at hpc
  have he := fill_entry h' hSf ht A.sg A.row A.regs
  have hPl : ProverAsm.Contract.Prove.EntryImage.PoolPlaced σ' T pool wp cell { sc with lines := l } s.data.dmem :=
    hP.dispatch A.sg.past.rt (fun _ hq ↦ Back.use_quiet h' hq) (gb_same h' hS8 A.sg.past)
  have hr := hfs v (kindOf t) hv σ' T pool wp { sc with lines := l } (fa4 a (Back.winsB a wins) t m₀ g s.data.dmem) rfl
    ⟨.inl hf.ops⟩ s.data he
  obtain ⟨d, pc⟩ := s
  obtain ⟨h1, h2⟩ := hpc
  obtain rfl : pc = Kraken.label! v.fill := h1
  exact .done _ ⟨v, hv, rfl, h2, wins, bP, l, ba, σ', A.sg, he, hPl,
    hr.mono fun _ hx ↦ hx.elim (fun ⟨k1, k2, hF⟩ ↦ ⟨k1, k2, fillPostAt_of he hPl hF⟩) False.elim⟩

theorem ArithFillAtBuildCall_holds [Host] (rt : Runtime) (S Sf Sw : Nat) (pool wp cell tb : BitVec 64) :
    ArithFillAtBuildCall rt S Sf Sw pool wp cell tb := fun t ht ↦ fillCallFrom_holds rt S Sf Sw pool wp cell tb t (by omega)

theorem SetDerefJumpAtBuildCall_holds [Host] (rt : Runtime) (S Sf Sw : Nat) (pool wp cell tb : BitVec 64) :
    SetDerefJumpAtBuildCall rt S Sf Sw pool wp cell tb := fun t ht ↦ fillCallFrom_holds rt S Sf Sw pool wp cell tb t (by omega)

theorem KeccakFillAtBuildCall_holds [Host] (rt : Runtime) (S Sf Sw : Nat) (pool wp cell tb : BitVec 64) :
    KeccakFillAtBuildCall rt S Sf Sw pool wp cell tb := fillCallFrom_holds rt S Sf Sw pool wp cell tb 5 (by omega)

#guard_axioms fillCallFrom_holds
#guard_axioms ArithFillAtBuildCall_holds
#guard_axioms SetDerefJumpAtBuildCall_holds
#guard_axioms KeccakFillAtBuildCall_holds

end Deployment.C7.Target
