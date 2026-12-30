module

public import ProverX64V3Clmul.Execute.WalkMem.BareKit
public import ProverX64V3Clmul.Runtime.FailStop
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.BcmpStep
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.CountsOff
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.DeltaLoop
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.EnsureStep
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.FailDrop
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.Fit
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeldFree
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.InDrop
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.InWalk
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.SeedsStep
public import ProverX64V3Clmul.Shim.Spec

/-!
# The merge in `segments::run` (x86-64): one output's merge up to its writes, and the loop

- `mergeHead_mid`: from `MergeHead j` (2241) through the checks and the deltas to `MidAt` (2767), or the failed merge
  (`Fail`, 4355), or a stop;
- `ran_atFin`: from `AtRan` (2131) to `AtFin` (3625), or the failed merge, or a stop, given the second half of each
  output's merge (`MergeWrites`, `MidAt` to `OutDone`: the links, the events, the counts and the run's end).

The kit's data off what the call writes (`KitRoOff`) is `KitImage`'s and `Sofar.image`'s; the workers' lines are the
pool's (`SiteIn`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open ProverX64V3Clmul.Runtime (AllocAbort FailStop)
open ProverX64V3Clmul.Execute.SegmentsRun (code)

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

open ProverAsm.Statement.TranscriptTier

open ProverAsm.Model.Execute (WalkState)

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Model.Segments (Prediction Arg segmentCount RunSegs segMachine)

open ProverX64V3Clmul.Hints (GPowHdr DlogTableAt)

open ProverX64V3Clmul.Execute.WalkMem (walkFrame MemGrowHoleSpec)

open ProverX64V3Clmul.Execute.SegRun.Args (ArgsSpec argsFrame)

open ProverX64V3Clmul.Execute.WalkMem (BareKit)

@[expose] public section

/-- **`Mid` as the second half takes it** (2767): the machine at the template `cLinks0`, the held cells' ends (`HeldW`)
and the next output's address (`NextOut`) in the frame, the kit's data in none of `end`'s block. -/
structure MidAt [ObPin] [Host] (c : Ctx) (s t yp : WalkState GPow) (p : Prediction Arg) (n j : Nat)
    (es' : List ProverAsm.Model.Trace.Emit) (bl own ab : List Region) (σ : RtState) (tb : Option GPowHdr)
    (st : MachineState) : Prop where
  mid : Mid c s t yp p n j es' bl own ab σ tb st
  held : HeldW c p n j yp st.data.dmem
  next : NextOut c j st.data.dmem
  kitOff : ∀ b ∈ ab, ∀ q, InRange b.1 b.2 q → ¬ InRegions c.KS.ro q ∧ ¬ c.KS.reads q
  tpl : ∃ it g, BaseG c it g ∧ At2 c.k c.m0 Serial.frameSize (Out c) NoH cLinks0 (fun _ _ ↦ True) g st c.rel

/-- **The runtime and the functions that the first half calls**, on the callees' stack: `__rust_alloc`, `free`, `bcmp`,
`Prediction::args`, `Mem::grow`, the outputs' drop; `TABLE` at the entry; the workers' kit read-only (`KitImage`). -/
structure Callees [Host] (c : Ctx) : Prop where
  code : Placed code c.k
  layout : Layout c
  alloc : RustAllocSpec c.rt (c.S + walkFrame)
  free : FreeSpec c.rt (c.S + walkFrame)
  bcmp : BcmpSpec (c.S + walkFrame)
  df : DfKept
  args : ArgsSpec c.rt (c.S + walkFrame - argsFrame)
  grow : MemGrowHoleSpec c.rt (c.S + walkFrame)
  drop : OutDropSpec c.KS c.rt (c.S + walkFrame)
  table0 : DlogTableAt c.σ0 c.m0.dmem c.tb0
  kit : KitImage c

/-- **The failed merge or a stop** (`Fail` at 4355: the outputs' blocks given back). The stop is a failed allocation; only
where the model's dispatch fails it may be a capacity overflow, of a conflict's message. -/
def FailOrStop [ObPin] [Host] (c : Ctx) (s t yp : WalkState GPow) (p : Prediction Arg) (n : Nat)
    (es' : List ProverAsm.Model.Trace.Emit) (st : MachineState) : Prop :=
  FailStop (Failed c p n yp ∧ ¬ BareKit c.K) st ∨ ∃ bl own σ tb, Fail c s t yp p n es' bl own σ tb st

/-- **The segments' run returned** (2131): what the join of the workers hands to the merge: `Ran`, the outputs' bytes in
RBX, what the outputs hold (`RanSegs`, `RanKeep`, `RanCounts`) and the counts of the serial state at the pass's head
(`Prep.CountsBy`, which `countsBy_dispatch` keeps from pass to pass). -/
structure AtRan [Host] (c : Ctx) (s t yp : WalkState GPow) (p : Prediction Arg) (n : Nat)
    (es' : List ProverAsm.Model.Trace.Emit) (bl own : List Region) (σ : RtState) (tb : Option GPowHdr)
    (st : MachineState) : Prop where
  ran : Ran c s t yp p n es' bl own σ tb st
  rbx : reg st.data .rbx = BitVec.ofNat 64 (outBytes * segmentCount n c.threads)
  outs : ∃ (ob : BitVec 64) (pg : Nat → BitVec 64) (obl : Nat → List Region),
    RanSegs c yp p n ob pg obl own st.data.dmem ∧
      RanKeep c yp p n ob pg obl (c.es0 ++ es') bl own σ tb st.data.dmem ∧
      RanCounts c ob (segmentCount n c.threads) st.data.dmem
  counts : Prep.CountsBy s

/-- **The second half of output `j`'s merge**, from `MidAt` (2767) to `OutDone` (3620): the segment's links moved, its
events replayed, its counts made serial, the run set to the stop. The links' blocks of output `j` are given back (`own' ⊆ own`). The counts and the links fit by `HeadBy`
(`fits_of_countsBy`). -/
def MergeWrites [ObPin] [Host] (c : Ctx) : Prop :=
  ∀ {s t yp : WalkState GPow} {p : Prediction Arg} {n j : Nat} {es' : List ProverAsm.Model.Trace.Emit}
    {bl own ab : List Region} {σ : RtState} {tb : Option GPowHdr} {st : MachineState},
    j < segmentCount n c.threads → HeadBy s → MidAt c s t yp p n j es' bl own ab σ tb st →
    Eventually (step1 Host.exe) (fun st' ↦ FailOrStop c s t yp p n es' st' ∨
      ∃ bl' own' σ' tb', own' ⊆ own ∧ OutDone c s t yp p n j es' bl' own' σ' tb' st') st

end

public section

variable [Host] {c : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n j : Nat}
  {es' : List ProverAsm.Model.Trace.Emit} {bl own : List Region} {σ : RtState} {tb : Option GPowHdr}
  {st : MachineState}

/-- The kit's data is static at the entry. -/
theorem KitImage.roOff (hK : KitImage c) {lv : List Region} {d : DataMem} (so : Sofar c σ lv tb d) : KitRoOff c :=
  fun q hq ↦ have ⟨h1, h2, _, h4⟩ := (so.image q (hK q (.inl hq))).1; ⟨h1, h2, h4⟩

/-- The workers' lines are live and none of the call's blocks. -/
theorem _root_.ProverX64V3Clmul.Execute.SegRun.Top.SiteIn.lines {lv : List Region} {d : DataMem}
    (h : SiteIn c σ tb lv d) : ∃ lines, LinesOffLv c.threads lines lv ∧
      ∀ i < c.threads, 0 < (lines i).2 → lineBlock (lines i) ∈ σ.live :=
  have ⟨_, l, h, _⟩ := h
  ⟨l, fun b hb _ i hi e ↦ h.blks b hb (.inl ⟨i, hi, e⟩), fun i hi hp ↦ (h.ctx.tls i hi).2.1 hp⟩

/-- **One output's merge up to its writes.** -/
theorem mergeHead_mid [ObPin] (C : Callees c) (hM : MergeHead c s t yp p n j es' bl own σ tb st) :
    Eventually (step1 Host.exe) (fun st' ↦ FailOrStop c s t yp p n es' st' ∨
      ∃ bl' ab σ' tb', MidAt c s t yp p n j es' bl' own ab σ' tb' st') st := by
  have hp := C.code
  have hL := C.layout
  have hKR := C.kit.roOff hM.base.sofar
  obtain ⟨lines, hlo, hlines⟩ := hM.site.lines
  have stop : ∀ {st'}, AllocAbort st' → FailOrStop c s t yp p n es' st' ∨
      ∃ bl' ab σ' tb', MidAt c s t yp p n j es' bl' own ab σ' tb' st' := fun h ↦ .inl (.inl (.inl h))
  have fin : ∀ {tb0 : Option GPowHdr} {st'}, (AllocAbort st' ∨ ∃ own' σ', own' ⊆ own ∧
      Fail c s t yp p n es' bl own' σ' tb0 st') → FailOrStop c s t yp p n es' st' ∨
      ∃ bl' ab σ' tb', MidAt c s t yp p n j es' bl' own ab σ' tb' st' := fun h ↦
    .inl (h.imp .inl fun ⟨own', σ', _, h⟩ ↦ ⟨bl, own', σ', _, h⟩)
  have kA : ∀ (σ1 : RtState) (ab : List Region) (st' : MachineState),
      FailA c s t yp p n j es' bl own ab σ1 tb st' → Eventually (step1 Host.exe) _ st' := fun σ1 ab st' h ↦
    (h.next hp hL C.free C.drop).mono fun _ ↦ fin
  refine mergeHead_toSeeds hp hL C.alloc C.free C.bcmp C.df hM hlo hlines
    (fun _ h ↦ stop h) kA
    (fun σ1 ab bb st' h ↦ (h.next hp hL C.free C.drop).mono fun _ ↦ fin) fun it g st1 hg h1 ↦ ?_
  refine seeds_walk hp hL hKR hg h1 kA fun g2 st2 hg2 h2 ↦ ?_
  refine held_walk hp hL hKR C.args C.free hg2 h2 (fun _ ↦ stop) kA fun g3 st3 hg3 h3 ↦ ?_
  obtain ⟨-, hs, hh, -⟩ := h3.p
  refine delta_walk hp hL hKR hg3 h3 (fun m1 ctrl T mm hd held K g4 st4 h4 ↦ ?_)
    fun m1 ctrl T mm hd held g4 st4 hg4 h4 ↦ ?_
  · obtain ⟨σ1, ab, h⟩ := delta_failA hL h4
    exact kA σ1 ab st4 h
  · exact ensure_step hp hL C.kit C.table0 C.grow hg4 hs hh h4 (fun _ ↦ stop)
      fun bl' ab σ' tb' g5 st5 hg5 hMid hHW hNx _ hk hT ↦
        .done _ (.inr ⟨bl', ab, σ', tb', hMid, hHW, hNx, hk, it, g5, hg5, hT⟩)

/-- **Every output merged**, from `MergeHead j`. -/
theorem merge_loop [ObPin] (C : Callees c) (hW : MergeWrites c) (hcb : HeadBy s) : ∀ (k j : Nat) {bl own : List Region} {σ : RtState}
    {tb : Option GPowHdr} {st : MachineState}, j + k = segmentCount n c.threads → 0 < k →
    MergeHead c s t yp p n j es' bl own σ tb st →
    Eventually (step1 Host.exe) (fun st' ↦ FailOrStop c s t yp p n es' st' ∨
      ∃ bl' own' σ' tb', own' ⊆ own ∧ AtFin c s t yp p n es' bl' own' σ' tb' st' ∧
        SiteIn c σ' tb' (bl' ++ own') st'.data.dmem ∧
          (∀ ob, WordAt st'.data.dmem (c.R + 24#64) 8 ob.toNat → ObPin.holds ob) ∧
            (ObPin.links → ExecOnce.LinksStatic st'.data.dmem c.ma)) st
  | 0, _, _, _, _, _, _, _, h0, _ => absurd h0 (Nat.lt_irrefl 0)
  | k + 1, j, bl, own, σ, tb, st, hk, _, hM => by
    refine (mergeHead_mid C hM).bind fun st1 h1 ↦ ?_
    rcases h1 with h1 | ⟨bl1, ab, σ1, tb1, h1⟩
    · exact .done _ (.inl h1)
    refine (hW (by omega) hcb h1).bind fun st2 h2 ↦ ?_
    rcases h2 with h2 | ⟨bl2, own2, σ2, tb2, hsub, h2⟩
    · exact .done _ (.inl h2)
    refine (outDone_next C.code C.layout h2 (countsSpec c)).bind fun st3 h3 ↦ ?_
    rcases h3 with ⟨hj, -, h3⟩ | ⟨-, h3⟩
    · refine (merge_loop C hW hcb k (j + 1) (by omega) (by omega) h3).mono fun _ h ↦ h.imp_right ?_
      exact fun ⟨bl', own', σ', tb', hs, h⟩ ↦ ⟨bl', own', σ', tb', fun _ hb ↦ hsub (hs hb), h⟩
    · exact .done _ (.inr ⟨bl2, own2, σ2, tb2, hsub, h3⟩)

/-- **From the segments' run to `finish`** (`AtRan` at 2131 to `AtFin` at 3625, with the pool's site), or the failed merge,
or a stop. -/
theorem ran_atFin [ObPin] (C : Callees c) (hW : MergeWrites c) (h : AtRan c s t yp p n es' bl own σ tb st)
    (hlk : ProverAsm.Model.Segments.LinksBy s)
    (hpin : ∀ ob, WordAt st.data.dmem (c.R + 536#64) 8 ob.toNat → ObPin.holds ob)
    (hsi : SiteIn c σ tb (bl ++ own) st.data.dmem)
    (hln : ObPin.links → ExecOnce.LinksStatic st.data.dmem c.ma) :
    Eventually (step1 Host.exe) (fun st' ↦ FailOrStop c s t yp p n es' st' ∨
      ∃ bl' own' σ' tb', own' ⊆ own ∧ AtFin c s t yp p n es' bl' own' σ' tb' st' ∧
        SiteIn c σ' tb' (bl' ++ own') st'.data.dmem ∧
          (∀ ob, WordAt st'.data.dmem (c.R + 24#64) 8 ob.toNat → ObPin.holds ob) ∧
            (ObPin.links → ExecOnce.LinksStatic st'.data.dmem c.ma)) st := by
  obtain ⟨hR, hbx, ⟨ob, pg, obl, hS, hK, hC⟩, hcb⟩ := id h
  have hF : ∀ s' gs, RunSegs (segMachine c.plan) p (Pass.bs n c.threads) 0 yp (some (s', gs)) →
      Fits s'.1 s'.2.1 gs := fun s' gs hr ↦ by
    simpa using fits_of_countsBy (j := 0) (segs := segmentCount n c.threads) ⟨hcb, hlk⟩ hR.pass hr rfl
  refine (ran_next C.layout (headInWalk C.code C.layout) (headInDrop C.code C.layout C.drop) hR hbx hS hK hF hC
    (hpin ob hK.keep.outVec.2) hsi hln).bind
    fun st1 h1 ↦ ?_
  rcases h1 with h1 | ⟨-, h1⟩ | ⟨own', σ', -, h1⟩
  · exact .done _ (.inl (.inl (.inl h1)))
  · obtain ⟨v, hv, -⟩ := hR.pass
    have h2 := (ProverAsm.Model.Segments.prep_segs hv.prep).1
    exact merge_loop C hW ⟨h.counts, hlk⟩ (segmentCount n c.threads) 0 (Nat.zero_add _) (by omega) h1
  · exact .done _ (.inl (.inr ⟨bl, own', σ', tb, h1⟩))

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.Merge.ran_atFin
