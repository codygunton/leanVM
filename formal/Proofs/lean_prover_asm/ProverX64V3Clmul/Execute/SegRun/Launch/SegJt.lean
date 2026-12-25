module

public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Free
public import ProverX64V3Clmul.Execute.SegRun.Worker.Site
public import ProverX64V3Clmul.Execute.SegWalk.Loop.Pieces.Keep
public import ProverX64V3Clmul.Execute.Ends.Basic

/-!
# `WorkerPre.jt` from `segments::run`'s precondition and the cut `Launch`

`walk::<Segment>`'s jump tables (`SegJtAt`, `.LJTI520_0` and `.LJTI520_1`) are read-only objects of
`segments::run`'s precondition (`SegRunPre.segRo`, `ExecOnce.segRunRoRegions`). As `finish`'s
(`AtFin.finEnv`), they are carried from the entry to a cut by `Sofar` alone, no cut holding them:

- `segJt_of_sofar`: at a cut, the tables' bytes and place (`SegJtRo`), from the entry's
  `SegRunPre` and `Sofar`, given `TABLE` apart from them (`OffTable`, `Launch.segJtTable`);
- `segJtTable_of_pre`: that fact, from `segments::run`'s precondition at a cut (`Ready.pre`);
- `SegJtRo.workerJt`: `WorkerPre.jt` at a worker's entry, on any stack apart from the tables;
- `launch_workerJt`: `WorkerPre.jt` at an entry on the call's own stack (the serial path), from
  `Launch`.

The pool's path enters the worker on another thread's stack: it takes `launch_segJt` and
`SegJtRo.workerJt` with that stack apart from the tables.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Launch

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun (SegJtAt segJtRegions segJtTargets)
open ProverX64V3Clmul.Execute.SegRun.Top (Ctx Sofar)
open ProverX64V3Clmul.Execute.ExecOnce (SegRunPre segRunFrame segRunRoRegions segRunRoRegions_of_segJt
  segRunImageRegions)
open ProverX64V3Clmul.Hints (GPowHdr OffTable TableMem DlogTableAt ConstArea tableLabel tableBytes)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg)

public section

private theorem segJt_pos [Kraken.Labels] {r : Region} (hr : r ∈ segJtRegions) : 0 < r.2 := by
  simp only [segJtRegions, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · show 0 < 4 * (segJtTargets 0).length; decide
  · show 0 < 4 * (segJtTargets 1).length; decide

/-- **`walk::<Segment>`'s jump tables in `d`, where they lie**, the runtime at `σ`: their entries,
each table not wrapping around, off the GOT slots, `TABLE`, the runtime's memory, every live block
and the bytes `A` (the call's shared reads and stack). -/
structure SegJtRo [Kraken.Labels] (A : BitVec 64 → Prop) (σ : RtState) (d : DataMem) : Prop where
  entries : SegJtAt d
  noWrap : ∀ r ∈ segJtRegions, NoWrap r.1 r.2
  got : ∀ r ∈ segJtRegions, GotApart r.1 r.2
  offTable : ∀ r ∈ segJtRegions, Apart r.1 r.2 (addrOf tableLabel) tableBytes
  own : ∀ q, InRegions segJtRegions q → ¬ σ.own q
  offLive : ∀ q, InRegions segJtRegions q → ¬ InRegions σ.live q
  off : ∀ q, InRegions segJtRegions q → ¬ A q

/-- **`WorkerPre.jt` at an entry `m` of the worker**, with `S` bytes of stack: memory agreeing on
the tables, the stack apart from them, what the worker writes and walks (`W`, `WorkerT`) and its
kit's shared reads (`Kr`) in the live blocks or in `A`. `TABLE`'s blocks are live
(`DlogTableAt`), so they are apart from the tables in either state. -/
theorem SegJtRo.workerJt [Kraken.Labels] {A W Kr : BitVec 64 → Prop} {σ : RtState} {d : DataMem}
    (h : SegJtRo A σ d) {m : MachineData} {S : Nat}
    (hag : ∀ q, InRegions segJtRegions q → m.dmem.get? q = d.get? q) (hla : LiveMapped σ m.dmem)
    (hstk : ∀ r ∈ segJtRegions, Apart r.1 r.2 (rspOf m - BitVec.ofNat 64 S) (S + 8))
    (hW : ∀ q, W q → InRegions σ.live q ∨ A q) (hKr : ∀ q, Kr q → InRegions σ.live q ∨ A q) :
    SegJtAt m.dmem ∧ ∀ r ∈ segJtRegions, ConstArea σ m S r.1 r.2 ∧ GotApart r.1 r.2 ∧
      (∀ q, InRange r.1 r.2 q → ¬ W q ∧ ¬ Kr q) ∧
      ∀ tb, DlogTableAt σ m.dmem tb → OffTable tb [r] := by
  refine ⟨SegWalk.Loop.segJtAt_agree h.entries fun r hr q hq ↦ hag q ⟨r, hr, hq⟩, fun r hr ↦
    ⟨⟨h.noWrap r hr, hstk r hr, fun i hi ↦
      h.own _ ⟨r, hr, ProverX64V3Clmul.Hints.inRange_off0 hi⟩⟩, h.got r hr, fun q hq ↦
      ⟨fun hw ↦ (hW q hw).elim (h.offLive q ⟨r, hr, hq⟩) (h.off q ⟨r, hr, hq⟩),
        fun hk ↦ (hKr q hk).elim (h.offLive q ⟨r, hr, hq⟩) (h.off q ⟨r, hr, hq⟩)⟩,
      fun tb htb r' hr' ↦ ?_⟩⟩
  obtain rfl := List.mem_singleton.mp hr'
  refine ⟨h.offTable r' hr, fun g e b hb ↦ ?_⟩
  subst e
  have hbl := (htb.2.2.2.2.2.2.2.1 b hb).1
  have hbm := hla b hbl
  exact Ends.apart_of_forall (h.noWrap r' hr) hbm.2.1 (segJt_pos hr) hbm.2.2.2.2.1 fun i hi hin ↦
    h.offLive _ ⟨r', hr, ProverX64V3Clmul.Hints.inRange_off0 hi⟩ ⟨b, hbl, hin⟩

variable [Host] {c : Ctx} {σ : RtState} {tb : Option GPowHdr} {d : DataMem}

/-- **`TABLE` apart from the jump tables** at a cut that holds `segments::run`'s precondition on
the current memory (`Ready.pre`): no byte of a region of `segRunRoRegions` is `TABLE`'s or its
blocks' (`SegRunPre.segRo`). -/
theorem segJtTable_of_pre {x : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit}
    {bl : List Region}
    (h : SegRunPre c.K c.E c.rt c.S σ c.plan c.prog c.threads x es bl tb (c.virt d)) :
    OffTable tb segJtRegions := by
  intro r hr
  obtain ⟨-, hn, -, hx⟩ := h.segRo.2.1 r (segRunRoRegions_of_segJt hr)
  have hT := h.table.1
  refine ⟨Ends.apart_of_forall hn hT.2.1 (segJt_pos hr) (by decide) fun i hi hin ↦
    (hx i hi).2.2.2.1 (.inl hin), fun g e b hb ↦ ?_⟩
  subst e
  have hbm := h.rt.2.2.1.2.2 b (hT.2.2.2.2.2.2.2.1 b hb).1
  exact Ends.apart_of_forall hn hbm.2.1 (segJt_pos hr) hbm.2.2.2.2.1 fun i hi hin ↦
    (hx i hi).2.2.2.1 (.inr ⟨g, rfl, b, hb, hin⟩)

/-- **A read-only byte of the entry at a cut** (`Sofar`): data memory at the entry, off the call's
stack, none of the runtime's, of what the run or a dispatch writes or of a live block, and off `TABLE`'s
memory at the cut: it holds what it held, the runtime has not taken it and no live block holds it. -/
theorem ro_of_sofar {lv : List Region}
    (h0 : SegRunPre c.K c.E c.rt c.S c.σ0 c.plan c.prog c.threads c.x0 c.es0 c.bl0 c.tb0 c.m0)
    (so : Sofar c σ lv tb d) {q : BitVec 64}
    (key : (c.m0.dmem.get? q).isSome ∧ ¬ scratchRet c.m0 (c.S + segRunFrame) q ∧ ¬ c.σ0.own q ∧
      ¬ WalkMem.WalkW c.m0 c.bl0 q ∧ ¬ c.E.writes c.m0 q ∧ ∀ b ∈ c.σ0.live, ¬ InRange b.1 b.2 q)
    (htm : ¬ TableMem tb q) :
    d.get? q = c.m0.dmem.get? q ∧ ¬ σ.own q ∧ ¬ InRegions σ.live q := by
  obtain ⟨hm, hs, ho, hw, he, hlv0⟩ := key
  have hmapped : ¬ (c.m0.dmem.get? q).isNone := fun hn ↦ by
    rw [Option.isNone_iff_eq_none.mp hn] at hm
    exact absurd hm (by simp)
  refine ⟨so.same q ?_, fun h ↦ ?_, ?_⟩
  · rintro (h1 | h1 | (h1 | h1) | h1 | h1)
    · exact ho h1
    · refine hs ?_
      unfold scratch InRange at h1
      unfold scratchRet InRange
      omega
    · exact hw h1
    · exact he h1
    · exact htm h1
    · exact hmapped h1
  · rcases so.own q h with h1 | h1 | ⟨b, hb, hin⟩
    · exact ho h1
    · exact hmapped h1
    · exact hw ⟨b, List.mem_append_right _ hb, hin⟩
  · rintro ⟨b, hb, hin⟩
    rcases (so.swap b).1 hb with ⟨hb0, -⟩ | hb'
    · exact hlv0 b hb0 hin
    rcases List.mem_append.1 hb' with hlv | htn
    · rcases so.handed b hlv with hbl | hd
      · exact hlv0 b (h0.live b hbl).1 hin
      · obtain ⟨j, hj, e⟩ := ProverAsm.Runtime.InRange.offset hin
        have hy := (hd.2.2 j hj).1
        rw [e] at hy
        rcases hy with hy | hy | ⟨b', hb0', hin'⟩
        · exact ho hy
        · exact hmapped hy
        · exact hlv0 b' (h0.live b' hb0').1 hin'
    · obtain ⟨g, e, hbt⟩ := Top.mem_tableNew htn
      exact htm (.inr ⟨g, e, b, hbt, hin⟩)

/-- **The jump tables at a cut of `segments::run`**, carried from the entry's precondition
(`SegRunPre.segRo`, `roReads`) by `Sofar`: none of their bytes is one the call may change
(`Sofar.same`), the runtime takes none (`Sofar.own`), and no block handed out since holds one
(`Sofar.handed`); `TABLE`'s memory by `htb`. They are off the call's shared reads and its stack. -/
theorem segJt_of_sofar {lv : List Region}
    (h0 : SegRunPre c.K c.E c.rt c.S c.σ0 c.plan c.prog c.threads c.x0 c.es0 c.bl0 c.tb0 c.m0)
    (so : Sofar c σ lv tb d) (htb : OffTable tb segJtRegions) :
    SegJtRo (fun q ↦ c.K.reads q ∨ scratchRet c.m0 (c.S + segRunFrame) q) σ d := by
  -- the entry's facts, byte by byte
  have key0 : ∀ q, InRegions segJtRegions q → (c.m0.dmem.get? q).isSome ∧
      ¬ scratchRet c.m0 (c.S + segRunFrame) q ∧ ¬ c.σ0.own q ∧ ¬ WalkMem.WalkW c.m0 c.bl0 q ∧
      ¬ c.E.writes c.m0 q ∧ ∀ b ∈ c.σ0.live, ¬ InRange b.1 b.2 q := by
    rintro q ⟨r, hr, hq⟩
    obtain ⟨hm, -, -, hx⟩ := h0.segRo.2.1 r (segRunRoRegions_of_segJt hr)
    obtain ⟨i, hi, rfl⟩ := ProverAsm.Runtime.InRange.offset hq
    obtain ⟨h1, h2, h3, -, h5, -, h7⟩ := hx i hi
    exact ⟨hm i hi, h1, h2, h3, h5, h7⟩
  have hnw : ∀ r ∈ segJtRegions, NoWrap r.1 r.2 := fun r hr ↦
    (h0.segRo.2.1 r (segRunRoRegions_of_segJt hr)).2.1
  have htm : ∀ q, InRegions segJtRegions q → ¬ TableMem tb q := by
    rintro q ⟨r, hr, hq⟩ ht
    have hd := (so.table c.tb0 h0.table.1).1
    obtain ⟨i, hi, rfl⟩ := ProverAsm.Runtime.InRange.offset hq
    rcases ht with h1 | ⟨g, rfl, b, hb, hin⟩
    · exact NativeRustcX64.Apart.not_inRange (htb r hr).1 (hnw r hr) hd.2.1 hi h1
    · exact NativeRustcX64.Apart.not_inRange ((htb r hr).2 g rfl b hb) (hnw r hr)
        (hd.2.2.2.2.2.2.2.1 b hb).2.2 hi hin
  have ro := fun q hq ↦ ro_of_sofar h0 so (key0 q hq) (htm q hq)
  refine
    { entries := SegWalk.Loop.segJtAt_agree h0.segRo.1.2.2.2.2.2.2 fun r hr q hq ↦
        (ro q ⟨r, hr, hq⟩).1
      noWrap := hnw
      got := fun r hr ↦ (h0.segRo.2.1 r (segRunRoRegions_of_segJt hr)).2.2.1
      offTable := fun r hr ↦ (htb r hr).1
      own := fun q hq ↦ (ro q hq).2.1
      offLive := fun q hq ↦ (ro q hq).2.2
      off := fun q hq hA ↦ ?_ }
  rcases hA with hk | hs
  · obtain ⟨r, hr, hin⟩ := hq
    refine h0.roReads q ⟨r, ?_, hin⟩ hk
    unfold segRunImageRegions
    exact List.mem_append_right _ (List.mem_append_left _ (segRunRoRegions_of_segJt hr))
  · exact (key0 q hq).2.1 hs

section Cut

variable {s t yp : WalkState GPow} {p : Prediction Arg} {n : Nat}
  {es' : List ProverAsm.Model.Trace.Emit} {bl own : List Region} {st : MachineState}

/-- **The jump tables at `Launch`** (`segJt_of_sofar`). -/
theorem launch_segJt
    (h0 : SegRunPre c.K c.E c.rt c.S c.σ0 c.plan c.prog c.threads c.x0 c.es0 c.bl0 c.tb0 c.m0)
    (hL : Top.Launch c s t yp p n es' bl own σ tb st) :
    SegJtRo (fun q ↦ c.K.reads q ∨ scratchRet c.m0 (c.S + segRunFrame) q) σ st.data.dmem :=
  segJt_of_sofar h0 hL.base.sofar hL.segJtTable

/-- **`WorkerPre.jt` at an entry on the call's own stack** (the serial path, `launch_serial`'s
`hpre`), `j` bytes below the entry's RSP, with `S` bytes of stack: from `Launch`, memory kept and
agreeing on the tables, what the worker writes and walks (`W`, `WorkerT`) and its kit's shared
reads (`Kr`) in the live blocks, the call's shared reads or its stack. -/
theorem launch_workerJt
    (h0 : SegRunPre c.K c.E c.rt c.S c.σ0 c.plan c.prog c.threads c.x0 c.es0 c.bl0 c.tb0 c.m0)
    (hL : Top.Launch c s t yp p n es' bl own σ tb st) {m : MachineData} {S j : Nat}
    (hS : S + j ≤ c.S + segRunFrame) (hrsp : rspOf m = rspOf c.m0 - BitVec.ofNat 64 j)
    (hk : Kept st.data.dmem m.dmem)
    (hag : ∀ q, InRegions segJtRegions q → m.dmem.get? q = st.data.dmem.get? q)
    {W Kr : BitVec 64 → Prop}
    (hW : ∀ q, W q → InRegions σ.live q ∨ c.K.reads q ∨ scratchRet c.m0 (c.S + segRunFrame) q)
    (hKr : ∀ q, Kr q → InRegions σ.live q ∨ c.K.reads q ∨
      scratchRet c.m0 (c.S + segRunFrame) q) :
    SegJtAt m.dmem ∧ ∀ r ∈ segJtRegions, ConstArea σ m S r.1 r.2 ∧ GotApart r.1 r.2 ∧
      (∀ q, InRange r.1 r.2 q → ¬ W q ∧ ¬ Kr q) ∧
      ∀ tb, DlogTableAt σ m.dmem tb → OffTable tb [r] := by
  have hro := launch_segJt h0 hL
  have so := hL.base.sofar
  refine hro.workerJt hag (fun b hb ↦ ⟨fun i hi ↦ hk _ ((so.apart.2.2 b hb).1 i hi),
    (so.apart.2.2 b hb).2⟩) (fun r hr ↦ Worker.Site.apart_entry h0.rt hS hrsp ?_) hW hKr
  exact Ends.apart_of_forall (hro.noWrap r hr) so.stack_noWrap (segJt_pos hr)
    (by omega) fun i hi hin ↦
      hro.off _ ⟨r, hr, ProverX64V3Clmul.Hints.inRange_off0 hi⟩ (.inr hin)

end Cut

end

end ProverX64V3Clmul.Execute.SegRun.Launch
