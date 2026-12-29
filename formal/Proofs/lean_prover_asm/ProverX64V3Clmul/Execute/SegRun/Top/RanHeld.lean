module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeldFree
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.FirstHalfMore
public import ProverX64V3Clmul.Execute.SegRun.Top.RanSeeds
import ProverAsm.Heavy

/-!
# From an output's seeds' check to its deltas', or to the return with `Ok(false)` (x86-64)

- `seeds_held`: from output `j`'s first checks passed (`SeedsAt`, 2462) the checks of its seeds and of the next segment's first frame pass
  (`HeldAt`, 2698), or one fails and `segments::run` is at its epilogue with `Ok(false)` written, or a failed allocation ends the process.
- `merge_held`: the same from the head of output `j`'s merge (`MergeHead`, 2241), by `merge_seeds`.
- `ran_held`: the same for output `0` from the end of the segments' dispatch (`AtRan`, 2131), by `ran_seeds`.

`Prediction::args`' contract is `ArgsSpecAbort` (`Args/ContractAbort`): its only stop is a failed allocation.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open NativeRustcX64.Sym.Cfg (At2)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg LinksBy)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Execute.SegmentsRun (code)
open ProverX64V3Clmul.Execute.SegRun.Args (ArgsSpecAbort argsFrame)
open ProverX64V3Clmul.Execute.WalkMem (walkFrame)
open ProverX64V3Clmul.Execute.SegRun.Top.Merge
open ProverX64V3Clmul.Execute.SegRun.Top.Leave (EntryPre DispatchCounts)
open ProverX64V3Clmul.Hints (GPowHdr)

@[expose] public section

/-- **Output `j`'s first four checks passed** (`cDelta0`, 2698), for some workers' lines and ghosts. -/
def HeldAt [ObPin] [Host] (c : Ctx) (s t yp : WalkState GPow) (p : Prediction Arg) (n j : Nat) (es' : List ProverAsm.Model.Trace.Emit)
    (bl own : List Region) (tb : Option GPowHdr) (st : MachineState) : Prop :=
  ∃ (lines : Nat → BitVec 64 × Nat) (it : BitVec 64) (g : Nat → BitVec 64), BaseG c it g ∧
    At2 c.k c.m0 Serial.frameSize (Out c) NoH cDelta0 (DeltaP c s t yp p n j es' bl own tb lines) g st c.rel

end

public section

variable [Host] {c : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n j : Nat}
  {es' : List ProverAsm.Model.Trace.Emit} {bl own : List Region} {σ : RtState} {tb : Option GPowHdr} {st : MachineState}

/-- **From output `j`'s first checks passed (2462) to its first four passed (2698), or to the epilogue (4843) with `Ok(false)`**, or to a failed
allocation. The premises are `merge_seeds`', and `hargs`, `hkit`: `Prediction::args`' contract, and the workers' kit reads only the image. -/
theorem seeds_held [ObPin] (hp : NativeRustcX64.Placed code c.k) (hL : Layout c) (hpre : EntryPre c)
    (hfree : FreeSpec c.rt (c.S + walkFrame)) (hcpy : MemcpySpec (c.S + walkFrame))
    (hargs : ArgsSpecAbort c.rt (c.S + walkFrame - argsFrame)) (hkit : KitImage c)
    (hout : DropGlue.RunVec2.RunVec2DropSpecH c.rt (c.S + walkFrame)) (hdrop : DropGlue.GPow.GPowDropSpecH c.rt (c.S + walkFrame))
    (hdc : DispatchCounts c) (hk : ObPin.links) (h : SeedsAt c s t yp p n j es' bl own tb st) :
    Eventually (step1 Host.exe) (fun st' ↦ AllocAbort st' ∨ HeldAt c s t yp p n j es' bl own tb st' ∨ RetFalse c p n yp st') st := by
  obtain ⟨lines, it, g, hg, h⟩ := h
  obtain ⟨-, -, -, -, _, _, hH, -⟩ := h.p
  have hKR := hkit.roOff hH.sofar
  have hD : OutDropSpec c.KS c.rt (c.S + walkFrame) := outDropSpec hout _ _
  have kA : ∀ (σ : RtState) (ab : List Region) (st1 : MachineState), FailA c s t yp p n j es' bl own ab σ tb st1 →
      Eventually (step1 Host.exe) (fun st' ↦ AllocAbort st' ∨ HeldAt c s t yp p n j es' bl own tb st' ∨ RetFalse c p n yp st') st1 := by
    refine fun σ ab st1 h1 ↦ (FailA.next hp hL hfree hD h1).bind fun st2 h2 ↦ ?_
    rcases h2 with h2 | ⟨own', σ', -, h2⟩
    · exact .done _ (.inl h2)
    · exact (h2.retFalse hp hL hpre hfree hcpy hdrop hdc hk).mono fun _ h3 ↦ .inr (.inr h3)
  exact seeds_walk hp hL hKR hg h kA fun g1 st1 hg1 h1 ↦
    held_walk hp hL hKR hargs hfree hg1 h1 (fun _ h2 ↦ .inl h2) kA fun g2 st2 hg2 h2 ↦
      .done _ (.inr (.inl ⟨lines, it, g2, hg2, h2⟩))

/-- **From the head of output `j`'s merge (2241) to its first four checks passed (2698), or to the epilogue (4843) with `Ok(false)`**, or to a
failed allocation: `merge_seeds`, then `seeds_held`. -/
theorem merge_held [ObPin] (hp : NativeRustcX64.Placed code c.k) (hL : Layout c) (hpre : EntryPre c)
    (hfree : FreeSpec c.rt (c.S + walkFrame)) (hcpy : MemcpySpec (c.S + walkFrame)) (halloc : RustAllocSpec c.rt (c.S + walkFrame))
    (hcmp : BcmpSpec (c.S + walkFrame)) (hdk : DfKept) (hargs : ArgsSpecAbort c.rt (c.S + walkFrame - argsFrame)) (hkit : KitImage c)
    (hout : DropGlue.RunVec2.RunVec2DropSpecH c.rt (c.S + walkFrame)) (hdrop : DropGlue.GPow.GPowDropSpecH c.rt (c.S + walkFrame))
    (hdc : DispatchCounts c) (hk : ObPin.links) (hM : MergeHead c s t yp p n j es' bl own σ tb st) :
    Eventually (step1 Host.exe) (fun st' ↦ AllocAbort st' ∨ HeldAt c s t yp p n j es' bl own tb st' ∨ RetFalse c p n yp st') st := by
  refine (merge_seeds hp hL hpre hfree hcpy halloc hcmp hdk hout hdrop hdc hk hM).bind fun st1 h1 ↦ ?_
  rcases h1 with h1 | h1 | h1
  · exact .done _ (.inl h1)
  · exact seeds_held hp hL hpre hfree hcpy hargs hkit hout hdrop hdc hk h1
  · exact .done _ (.inr (.inr h1))

/-- **From the joined segments (2131) to output `0`'s first four checks passed (2698), or to the epilogue (4843) with `Ok(false)`**, or to a
failed allocation: `ran_seeds`, then `seeds_held`. For the state at 2131 the premises are `ran_seeds`'. -/
theorem ran_held [ObPin] (hp : NativeRustcX64.Placed code c.k) (hL : Layout c) (hpre : EntryPre c)
    (hfree : FreeSpec c.rt (c.S + walkFrame)) (hcpy : MemcpySpec (c.S + walkFrame)) (halloc : RustAllocSpec c.rt (c.S + walkFrame))
    (hcmp : BcmpSpec (c.S + walkFrame)) (hdk : DfKept) (hargs : ArgsSpecAbort c.rt (c.S + walkFrame - argsFrame)) (hkit : KitImage c)
    (hout : DropGlue.RunVec2.RunVec2DropSpecH c.rt (c.S + walkFrame)) (hdrop : DropGlue.GPow.GPowDropSpecH c.rt (c.S + walkFrame))
    (hdc : DispatchCounts c) (hk : ObPin.links) (h : AtRan c s t yp p n es' bl own σ tb st) (hlk : LinksBy s)
    (hpin : ∀ ob, WordAt st.data.dmem (c.R + 536#64) 8 ob.toNat → ObPin.holds ob)
    (hsi : SiteIn c σ tb (bl ++ own) st.data.dmem) (hls : ExecOnce.LinksStatic st.data.dmem c.ma) :
    Eventually (step1 Host.exe) (fun st' ↦ AllocAbort st' ∨ HeldAt c s t yp p n 0 es' bl own tb st' ∨ RetFalse c p n yp st') st := by
  refine (ran_seeds hp hL hpre hfree hcpy halloc hcmp hdk hout hdrop hdc hk h hlk hpin hsi hls).bind fun st1 h1 ↦ ?_
  rcases h1 with h1 | h1 | h1
  · exact .done _ (.inl h1)
  · exact seeds_held hp hL hpre hfree hcpy hargs hkit hout hdrop hdc hk h1
  · exact .done _ (.inr (.inr h1))

end

#guard_axioms merge_held

#guard_axioms ran_held

end ProverX64V3Clmul.Execute.SegRun.Top
