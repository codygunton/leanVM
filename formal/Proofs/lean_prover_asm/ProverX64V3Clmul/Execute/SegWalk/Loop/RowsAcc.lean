module

public import ProverX64V3Clmul.Execute.SegWalk.Loop.AccStep
public import ProverX64V3Clmul.Execute.SegWalk.RowsHold
public import ProverX64V3Clmul.Execute.SegWalk.RowIn

/-!
# The rows `walk::<Segment>` pushed since its entry

`RowsMid c a s0 s d`: the walk's rows from its start `a` are some `l`, then those from the last
pass's first state `s0` (`WalkRows`), and the rows' tables of the loop's state `s`, in that pass, hold
`l` in `d` (`RowsHold`). `AccR` is the run since the entry (`Acc`, no error) with it and the number of
the run's bytecode counts, the entry's; `AccR.step` extends it over a step that pushes no row.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Loop

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Segments (WalkRows segInterp segPassRow)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.WalkMem (InsMatch)

@[expose] public section

/-- **The rows pushed up to the pass from `s0`**, held by the tables of `s` in `d`, for every program
the plan is compiled from. -/
def RowsMid (c : Ctx) (a : Start) (s0 s : LS) (d : DataMem) : Prop :=
  ∀ prog, InsMatch c.plan prog → ∃ l,
    (∀ l', WalkRows (segInterp c.plan) (segPassRow c.plan prog) c.stop (xOf a s0) l' →
      WalkRows (segInterp c.plan) (segPassRow c.plan prog) c.stop a.x0 (l ++ l')) ∧
    RowsHold d s.rs l

/-- **The run since the entry with the rows pushed**, in the pass from `s0`. -/
structure AccR [Kraken.Labels] (c : Ctx) (a : Start) (s0 s : LS) (m : MachineData) : Prop
    extends Acc c a s [] m where
  rows : RowsMid c a s0 s m.dmem
  /-- The run's bytecode counts, as many as at the entry (their `Vec`'s length at `ra + 40`). -/
  pcs : ∀ n, WordAt c.m0.dmem (c.ra + 40#64) 8 n → s.pcs = n

end

public section

variable {c : Ctx} {a : Start} {s0 s0' s s' : LS}

/-- The rows where no row is pushed. -/
theorem RowsMid.keep {d d' : DataMem} (h : RowsMid c a s0 s d) (hO : RowsOld d d' s.rs s'.rs)
    (hc : ∀ t < 6, (s'.rs t).count = (s.rs t).count) : RowsMid c a s0 s' d' := fun prog hi ↦ by
  obtain ⟨l, hl, hh⟩ := h prog hi
  exact ⟨l, hl, hh.keep hO hc⟩

variable [Kraken.Labels] {m m' : MachineData}

/-- **A step of the loop that pushes no row.** -/
theorem AccR.step (h : AccR c a s0 s m) (hon : On c s m) (hown : s.mem.seg.own = a.x0.2.2.1.own)
    (hst : Step c s s' [] m m') (hO : RowsOld m.dmem m'.dmem s.rs s'.rs) (hon' : On c s' m')
    (hr : s'.mem.seg.rows = s.mem.seg.rows) : AccR c a s0 s' m' where
  toAcc := h.toAcc.step hon hown hst
  rows := h.rows.keep hO fun t ht ↦ by
    rw [hon'.held.rows.counts t ht, hon.held.rows.counts t ht, hr]
  pcs n hn := hst.taken.2.2.2.trans (h.pcs n hn)

end

end ProverX64V3Clmul.Execute.SegWalk.Loop
