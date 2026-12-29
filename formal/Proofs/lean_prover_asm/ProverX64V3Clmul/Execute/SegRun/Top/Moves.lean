module

public import ProverAsm.Contract.Prove.RtMove
public import ProverX64V3Clmul.Execute.SegRun.Top.Rebase

/-!
# `segments::run` (x86-64): what the call did so far, as a step of the runtime

- `Sofar.move`: `Sofar` as an `RtMove` from the context's start, which composes (`RtMove.trans`);
- `SetupStep.move`: a setup of the pool as one.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Contract.Prove (RtMove Source)
open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame)
open ProverX64V3Clmul.Hints (GPowHdr TableMem tableNew DlogTableAt)

@[expose] public section

/-- **What the call writes**, beside the runtime's memory and unmapped bytes: its stack, its objects and their blocks, what a dispatch may write, `TABLE`. -/
def MoveW [Kraken.Labels] (c : Ctx) (q : BitVec 64) : Prop :=
  scratch c.m0 (c.S + segRunFrame) q ∨ WalkMem.WalkW c.m0 c.bl0 q ∨ c.E.writes c.m0 q ∨ TableMem c.tb0 q

end

public section

variable [Kraken.Labels] {c : Ctx} {σ σ' : RtState} {lv : List Region} {tb : Option GPowHdr} {d d' : DataMem} {W : BitVec 64 → Prop} {q : BitVec 64}

/-- `TABLE`'s memory now was `TABLE`'s at the start, or free then. -/
theorem Sofar.tableMem (so : Sofar c σ lv tb d) (hT : DlogTableAt c.σ0 c.m0.dmem c.tb0) (hq : TableMem tb q) :
    TableMem c.tb0 q ∨ Source c.σ0 c.m0 (· ∈ c.bl0) q := by
  obtain ⟨-, hs, -⟩ := so.table _ hT
  rcases hq with hq | ⟨g, rfl, b, hb, hin⟩
  · exact .inl (.inl hq)
  cases e : c.tb0 with
  | none =>
    obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hin
    exact .inr (so.tabSrc b (by rw [e]; exact hb) i hi)
  | some g' =>
    have h := hs (by rw [e]; rfl)
    rw [e] at h
    exact .inl (.inr ⟨g, h.symm, b, hb, hin⟩)

/-- **What the call did so far**, as a step of the runtime. -/
theorem Sofar.move (so : Sofar c σ lv tb d) (hT : DlogTableAt c.σ0 c.m0.dmem c.tb0) :
    RtMove (MoveW c) (· ∈ c.bl0) c.σ0 c.m0 σ (c.virt d) where
  kept q hq hm := so.kept q (fun h ↦ hq (h.elim .inl fun h ↦ .inr (.inr h))) hm
  same q hq := so.same q fun h ↦ hq (by
    rcases h with h | h | (h | h) | h | h
    · exact .inl (.inl h)
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl h)))
    · exact (so.tableMem hT h).elim (fun h ↦ .inr (.inr (.inr (.inr h)))) .inl
    · exact .inl (.inr (.inl h)))
  own p hp := so.own p hp
  new b hb hn q hq := by
    obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
    exact (so.swap.live b hb).resolve_left hn i hi
  live b hb hn := so.swap.keeps b hb hn
  hole := so.hole

/-- **A setup of the pool**, as a step of the runtime. -/
theorem SetupStep.move (H : SetupStep c W σ d σ' d') :
    RtMove (fun q ↦ scratch c.m0 (c.S + segRunFrame) q ∨ W q) (fun _ ↦ False) σ (c.virt d) σ' (c.virt d') where
  kept q hq hm := H.kept q (fun h ↦ hq (.inl h)) hm
  same q hq := H.same q fun h ↦ hq (by
    rcases h with h | h | h | h
    · exact .inl (.inl h)
    · exact .inl (.inr (.inl h))
    · exact .inr (.inl h)
    · exact .inr (.inr h))
  own p hp := (H.own p hp).imp_right .inl
  new b hb hn q hq := (H.new b hb hn q hq).imp_right .inl
  live b hb _ := H.live b hb
  hole := H.hole

end

end ProverX64V3Clmul.Execute.SegRun.Top

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.Sofar.move
