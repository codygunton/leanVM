module

public import Elf.MemMono
public import Elf.X64.Sym.Basic
public import Elf.X64.Sym.Cfg.Frame
public import ProverAsm.Model.Execute.EmitCount
public import ProverAsm.Model.Execute.Hints
public import ProverAsm.Model.Execute.Interp
public import ProverAsm.Model.Execute.Link
public import ProverAsm.Model.Execute.Model
public import ProverAsm.Model.HashTable.Rehash
public import ProverAsm.Model.Segments.DispatchRows
public import ProverAsm.Model.Segments.E2Facts
public import ProverAsm.Model.Segments.E2Links
public import ProverAsm.Model.Segments.E2b
public import ProverAsm.Model.Segments.E3
public import ProverAsm.Model.Segments.E3Facts
public import ProverAsm.Model.Segments.E3Links
public import ProverAsm.Model.Segments.Exec
public import ProverAsm.Model.Segments.FixupsOk
public import ProverAsm.Model.Segments.Frame
public import ProverAsm.Model.Segments.MergeMem
public import ProverAsm.Model.Segments.Model
public import ProverAsm.Model.Segments.Preserve
public import ProverAsm.Model.Segments.RawTable
public import ProverAsm.Model.Segments.Reorder
public import ProverAsm.Model.Segments.SegEmitsTail
public import ProverAsm.Model.Segments.SegMachine
public import ProverAsm.Model.Segments.Serial
public import ProverAsm.Model.Segments.SerialInv
public import ProverAsm.Model.Segments.SerialKeep
public import ProverAsm.Model.Segments.Sim.Esc
public import ProverAsm.Model.Segments.Sim.Hist
public import ProverAsm.Model.Segments.Sim.Link
public import ProverAsm.Model.Segments.Sim.Store
public import ProverAsm.Model.Segments.Simulate
public import ProverAsm.Model.Segments.WalkEntries
public import ProverAsm.Model.Trace.CountRows
public import ProverAsm.Model.Trace.Equiv
public import ProverAsm.Runtime.TraceAppendSite
public import ProverX64V3Clmul.Execute.SegRun.Top.AtFin
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.Cut
public import ProverX64V3Clmul.Execute.SegWalk.Kit.Shared
public import ProverX64V3Clmul.KeccakGkr.Frame
public import ProverX64V3Clmul.Pool.FinishCall.Frame

/-!
# `segments::run`'s merged dispatch (x86-64): what the model's state keeps

`dispatch_keep`: a merged dispatch keeps the g-power table and every stream's entries. So `GoOk` after
it follows from the counts (`DispatchCounts`): `DispatchCounts.go`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Leave
open ProverAsm.Model.Execute (WalkState Plan Mem)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments
public section
/-- A merge keeps the g-power table and the streams' entries. -/
theorem segMerge_keep {s s' : WalkState GPow} {g : SegOut} {p : Prediction Arg} {b : Nat}
    {last : Bool} (h : segMerge s g p b last = some s') :
    s'.1.g = s.1.g ∧ s'.2.1.entries = s.2.1.entries := by
  obtain ⟨m1, hr, -, -, -, -, -, rfl⟩ := segMerge_some h
  constructor
  · show ((g.2.1.overlayKeys.foldl (putCount (mergeSkip g.2.1 last)
      (mergeOverlay s.1 g.2.1 (mergeSkip g.2.1 last))) m1)).g = s.1.g
    rw [foldl_putCount_g, (CountKeep.replayAll hr).g]
    show (mergeUsed s.1 g.2.1).g = s.1.g
    unfold mergeUsed
    split
    · exact Mem.ensure_g _ _
    · rfl
  · show (mergeRun s.2.1 g.1 (p.start b)).streams.map (·.entries) = s.2.1.streams.map (·.entries)
    refine Array.ext (by simp [mergeRun]) fun i h1 h2 ↦ ?_
    simp only [mergeRun, Array.getElem_map, Array.getElem_mapIdx]
    split <;> rfl
/-- The merges keep the g-power table and the streams' entries. -/
theorem mergeAll_keep {plan : Plan} {p : Prediction Arg} {bs : List Nat} {segs : Nat} :
    ∀ {gs : List SegOut} {c : Nat} {w w' : WalkState GPow},
      mergeAll (segMachine plan) p bs segs c w gs = some w' →
        w'.1.g = w.1.g ∧ w'.2.1.entries = w.2.1.entries
  | [], _, _, _, hm => by
    cases hm
    exact ⟨rfl, rfl⟩
  | g :: gs, c, w, w', hm => by
    unfold mergeAll at hm
    obtain ⟨w1, h1, h2⟩ := Option.bind_eq_some_iff.mp hm
    have h3 : segMerge w g p (bs.getD (c + 1) 0) (Nat.beq (c + 1) segs) = some w1 := h1
    obtain ⟨a1, a2⟩ := segMerge_keep h3
    obtain ⟨b1, b2⟩ := mergeAll_keep h2
    exact ⟨b1.trans a1, b2.trans a2⟩
/-- **A merged dispatch keeps the g-power table and the streams' entries.** -/
theorem dispatch_keep {plan : Plan} {p : Prediction Arg} {bs : List Nat} {y w : WalkState GPow}
    (hd : Dispatch (segMachine plan) p bs y (some w)) :
    w.1.g = y.1.g ∧ w.2.1.entries = y.2.1.entries := by
  generalize hx : (some w : Option (WalkState GPow)) = x at hd
  cases hd with
  | failed => cases hx
  | @ran s' gs hr =>
    obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp hx.symm
    obtain ⟨h1, h2, -⟩ := runSegs_get hr
    obtain ⟨a1, a2⟩ := mergeAll_keep hm
    have h3 : s'.1.g = y.1.g := by
      have h := congrArg (fun z ↦ z.g) h2.2
      exact h
    refine ⟨a1.trans h3, a2.trans ?_⟩
    rw [h1]
/-- **`GoOk` after a merged dispatch**, from the counts'. -/
theorem DispatchCounts.go [Kraken.Labels] {c : Ctx} (h : DispatchCounts c) {p : Prediction Arg}
    {n : Nat} {yp w s' : WalkState GPow} {gs : List SegOut}
    {rows : List ProverAsm.Model.Trace.CountRow} {es : List ProverAsm.Model.Trace.Emit}
    {s t v : WalkState GPow} (hP : Pass c s t p n v)
    (hy : yp = (execDriver c.plan).prepare v (reach p n)) (hg : GoOk c yp es)
    (hr : RunSegs (segMachine c.plan) p (Pass.bs n c.threads) 0 yp (some (s', gs)))
    (hd : Dispatch (segMachine c.plan) p (Pass.bs n c.threads) yp (some w))
    (hc : SegsCountRows c.plan c.prog p (Pass.bs n c.threads) (segmentCount n c.threads) 0 yp s'
      (fun _ ↦ 0) rows) : GoOk c w (es ++ rows.map (·.emit)) := by
  obtain ⟨h1, h2⟩ := dispatch_keep hd
  obtain ⟨h3, h4⟩ := h s t v p n yp w s' gs rows es hP hy hg hr hd hc
  refine ⟨h3, h4, fun pc l st hl hm ↦ ?_, h1 ▸ hg.inv, ?_, hg.ins⟩
  · rw [streamLen_congr h2]
    exact hg.marks pc l st hl hm
  · have h5 := congrArg Array.size h2
    simp only [ProverAsm.Model.Execute.Run.entries, Array.size_map] at h5
    rw [h5]
    exact hg.streams
end
end ProverX64V3Clmul.Execute.SegRun.Top.Leave
