module

public import ProverX64V3Clmul.Execute.SegWalk.RunStep
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Reads.StepsM
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Reads.Exit
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Reads.StepsC
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Reads.StepsP
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Reads.StepsO
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Reads.StepsV
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Reads.StepsH
import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `reads`: the contract

`reads_spec`: from `reads`' entry (8895) under `ReadsPre`, `Mid`'s witnesses give the piece's
context (`RC`, `RC.Pre`); the entry is at the cut `E` (`entry_at`), the machine on its segment as
`s`; the steps (`from_*`) from the end back to `E` give `ReadsSpec`'s goal.

Each cut's facts (`Reads.Plan`, `q*`) are satisfiable: the entry establishes `qE` (`Pre.at`), and
each step establishes the facts of every cut its walk reaches from its own (`from_*`), so every
fact is reached from `ReadsPre`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Reads

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

public section

variable [Host] {ρ : RunCfg} {k : Nat} {r : RC}

namespace RC

/-- **At the piece's entry the machine is on its segment as `s`**: the empty step. -/
theorem Pre.seg (P : r.Pre) : r.Seg r.s anyH r.m := by
  have O := P.on
  refine ⟨rfl, r.σ, r.h, r.tb, SegStep.of_writes (X := fun _ ↦ False) O.rt.2.1 O.rt.2.2.1
    O.rt.2.2.2.2.1 O.held.live (fun _ h ↦ h) (fun _ _ ↦ rfl) (fun _ h ↦ h.elim)
    (fun _ h ↦ h.elim) (fun _ _ _ _ h ↦ h) O.held rfl (fun _ h ↦ h.elim), trivial⟩

/-- **The entry is at the cut `E`.** -/
theorem Pre.at (P : r.Pre) : r.At k E r.qE (gE r.c r.isXor r.aa r.ab r.ac r.m)
    ⟨r.m, Host.addrOf (k + 8895)⟩ :=
  entry_at (k := k) (P := r.PF r.qE) (Hp := r.OutU) P.pre.toMid P.hf P.pre.r10 P.pre.aaW P.pre.abW
    ⟨gE_gh P.pre.toMid, P.on.df.df, P.seg⟩

/-- **The goal from the entry**, every step chained. -/
theorem goal (H : r.Hyp ρ k) :
    Eventually ρ.tr (r.Goal ρ k) ⟨r.m, Host.addrOf (k + 8895)⟩ := by
  have hX := from_X H
  have hB := from_B H hX
  have hA := from_A H hB
  have hM := from_M H hA
  have hH2 := from_H2 H hM hX
  have hG2 := from_G2 H hH2
  have hF2 := from_F2 H hG2
  have hO4 := from_O4 H hG2 hF2
  have hQ2 := from_Q2 H hO4
  have hC2v := from_C2v H hQ2
  have hO3 := from_O3 H hC2v
  have hV2 := from_V2 H hO3
  have hC2o := from_C2o H hM hX
  have hP2 := from_P2 H hC2o
  have hJ := from_J H hP2 hV2
  have hH1 := from_H1 H hJ
  have hG1 := from_G1 H hH1
  have hF1 := from_F1 H hG1
  have hO2 := from_O2 H hG1 hF1
  have hQ1 := from_Q1 H hO2
  have hC1v := from_C1v H hQ1
  have hO1 := from_O1 H hC1v
  have hV1 := from_V1 H hO1
  have hC1o := from_C1o H hJ
  have hP1 := from_P1 H hC1o
  exact from_E H hP1 hV1 _ _ H.pre.at

end RC

/-- **`reads`' contract** (`ReadsSpec`), its code placed at `k`, `over`'s and the pending
counts' `grow_one`'s contracts given. -/
theorem reads_spec (hR : ρ.Ok) (hF : ρ.Full) {c : OpCtx} (hI : HIn ρ c.toHCtx) (hp : Placed code k) {isXor : Bool} (hO : OverE ρ c.rt c.S)
    (hG : GrowOneE ρ RC.pendGrowLabel 8 4 c.rt c.S) :
    ReadsSpec ρ k c isXor := by
  intro aa ab ac s m H hsr haa hroom hRd
  obtain ⟨σ', h', tb', hs, hra, hon, hfr, hlk, hro⟩ := hRd.step
  have r2 : Room ρ (s.read aa).2.2 1 1 := hroom.uses (n := 1) (k := 0) (r := 1) (j := 1) (.read s haa)
  have hg := RC.goal (k := k) (r := ⟨c, isXor, aa, ab, ac, s, m, σ', h', tb'⟩)
    ⟨hR, hF, hI.of_segStep H.toPieceCore hs hsr (hroom.mono (Nat.le_refl _) (by decide)), hp, RC.Pre.mk hRd hs hra hon hfr hlk hro,
      by dsimp only; exact r2, hO, hG⟩
  -- `RC.mk`'s projections reduced by `dsimp`: a defeq check through them would reduce
  -- `readsOut` (`Prod.snd` of it) to whnf.
  unfold RC.Goal at hg
  dsimp only at hg
  exact hg

end

#guard_axioms reads_spec

end ProverX64V3Clmul.Execute.SegWalk.Arith.Reads
