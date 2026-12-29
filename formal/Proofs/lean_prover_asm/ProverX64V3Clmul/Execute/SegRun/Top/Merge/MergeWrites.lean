module

public import ProverX64V3Clmul.Runtime.FailStop
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.CountsStage
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.EventsStage

/-!
# The second half of an output's merge in `segments::run` (x86-64): its stages joined

`mergeWrites`: from `MidAt j` (2767) to `OutDone j` (3620), the failed merge (`Fail`) or a stop: the links (`LinksStage`,
2767 to 3022), the events (`events_stage`, 3022 to 3480), a failed event's cleanup (`FailA.next`, 4339) and the counts
(`counts_stage`, 3480 to 3620).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open ProverX64V3Clmul.Runtime (AllocAbort)
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

open ProverAsm.Runtime

open ProverAsm.Statement.TranscriptTier

open ProverAsm.Model.Execute (WalkState Mem)

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Model.Segments (Prediction Arg Event segmentCount)

open ProverX64V3Clmul.Hints (GPowHdr)

@[expose] public section

/-- **The links moved** (3022): the events' cut, every event left (`hall`: as many as the events' `Vec` at output `j`'s
byte `304` holds), the function's blocks those before but the links' that were given back. -/
def AtEvents [ObPin] [Host] (c : Ctx) (s t yp : WalkState GPow) (p : Prediction Arg) (n j : Nat)
    (es' : List ProverAsm.Model.Trace.Emit) (own ab : List Region) (st : MachineState) : Prop :=
  ∃ (bl own' : List Region) (σ : RtState) (tb : Option GPowHdr) (l : List Event) (m : Mem GPow) (it : BitVec 64)
    (g : Nat → BitVec 64), own' ⊆ own ∧ BaseG c it g ∧ EvAt c 3022 s t yp p n j es' bl own' ab σ tb l m st ∧
    At2 c.k c.m0 Serial.frameSize (Out c) NoH cEvents0 (fun _ _ ↦ True) g st c.rel ∧
    ∀ (o : BitVec 64) (N : Nat), WordAt st.data.dmem (c.R + 176#64) 8 o.toNat →
      WordAt st.data.dmem (o + BitVec.ofNat 64 304) 8 N → l.length = N

/-- **The links stage** (2767 to 3022): from `MidAt j`, output `j`'s links moved into memory's; or a stop. -/
def LinksStage [ObPin] [Host] (c : Ctx) : Prop :=
  ∀ {s t yp : WalkState GPow} {p : Prediction Arg} {n j : Nat} {es' : List ProverAsm.Model.Trace.Emit}
    {bl own ab : List Region} {σ : RtState} {tb : Option GPowHdr} {st : MachineState},
    MidAt c s t yp p n j es' bl own ab σ tb st →
    Eventually (step1 Host.exe) (fun st' ↦ AllocAbort st' ∨ AtEvents c s t yp p n j es' own ab st') st

end

public section

variable [Host] {c : Ctx}

/-- **The second half of an output's merge** from its stages. -/
theorem mergeWrites_of_links [ObPin] (C : Callees c) (E : EvCallees c) (D : EvDrops c) (hLk : LinksStage c) :
    MergeWrites c := by
  intro s t yp p n j es' bl own ab σ tb st _ hcb hM
  refine (hLk hM).bind fun st1 h1 ↦ ?_
  rcases h1 with h1 | ⟨bl1, own1, σ1, tb1, l, m, it, g, hs, hg, hE, hA, hall⟩
  · exact .done _ (.inl (.inl (.inl h1)))
  refine (events_stage E D C.code C.layout C.kit hg hE hA hall).bind fun st2 h2 ↦ ?_
  rcases h2 with h2 | ⟨bl2, σ2, tb2, m2, g2, hg2, hE2, hA2⟩ | ⟨bl2, σ2, tb2, hF⟩
  · exact .done _ (.inl (.inl h2))
  · exact (counts_stage C hcb hg2 hE2 hA2).mono fun _ h ↦ h.elim (fun h ↦ .inl (.inl (.inl h)))
      fun ⟨bl', σ', tb', h⟩ ↦ .inr ⟨bl', own1, σ', tb', hs, h⟩
  · exact (hF.next C.code C.layout C.free C.drop).mono fun _ h ↦
      .inl (h.imp .inl fun ⟨own', σ', _, h⟩ ↦ ⟨bl2, own', σ', tb2, h⟩)

end

#guard_axioms mergeWrites_of_links

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
