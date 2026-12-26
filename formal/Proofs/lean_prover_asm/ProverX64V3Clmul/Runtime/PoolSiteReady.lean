module

public import ProverX64V3Clmul.Runtime.PoolSite
public import ProverX64V3Clmul.Runtime.PoolSiteOf

/-!
# `PoolSite` from the pool's readiness

`PoolSite` (`Runtime/PoolSite`) bundles what a dispatch in `segments::run` (the segments' and
`finish`'s) takes of the pool and the dispatching thread. Its producers, from `PoolReady` and the
hypotheses `PoolSiteOf` names (`TlsLayout`, `OffLive`, `LinesOffPool`):

- `poolSite_one`: one thread; the pool's clause is vacuous, `LinesOffPool` and `LiveApart` unused.
- `CellsFrom`, `CellsFrom.cellsGot`: the workers' `SCRATCH` cells apart from the GOT slots (`CellsGot`) for a whole run,
  from where the run got its workers: a pool that was ready, or the setup.
- `poolSite_of_ready`: any number of threads; with two or more, the pool's clause from `PoolReady`'s
  `PoolPre`, `LiveApart` and `LinesOffPool`, and the pool's blocks live (`PoolReady`'s `PoolLive`).

`IN_TASK` is `sc.tbs 0 + IN_TASK@DTPOFF` and `WORKER_ID` is `cell = sc.tbs 0 + WORKER_ID@DTPOFF`
(`PoolReady`): both are fixed by the workers' blocks `sc.tbs`, so a run's dispatch and its `finish`
get the same `it` and `cell` from any two states with the same blocks. `w0` is the word at `cell`.
-/

namespace ProverX64V3Clmul.Runtime

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit.X64

@[expose] public section

section
variable [Kraken.Labels]

/-- **Where a run's `T` workers come from**, their blocks of thread-local storage at `tbs`, `SCRATCH` at `off`:
- the pool was ready for a dispatch in some state on these cells (`PoolReady`), as at the entry of a call that finds
  it set up; or
- the pool's setup (`PoolInitSpec`, from the runtime at `σ` in `m`) started the workers `i > 0` (`WorkersFresh`), and
  the dispatcher's cell, at `tb`, was apart from the GOT slots before it.

No dispatch moves a cell, so one of these serves every dispatch of the run, its first one included. -/
inductive CellsFrom (T : Nat) (cell : BitVec 64) : (Nat → BitVec 64) → Nat → Prop
  | ready {σ : RtState} {pool wp : BitVec 64} {sc : Scratches} {d : DataMem}
      (h : PoolReady σ T pool wp cell sc d) : CellsFrom T cell sc.tbs sc.off
  | setup {S off : Nat} {σ σ' : RtState} {p wp tb : BitVec 64} {tbs : Nat → BitVec 64} {m m' : MachineData}
      (h0 : CellsGot 1 (fun _ ↦ tb) off) (hg : GotSlots σ m.dmem) (hw : WorkersFresh S σ σ' p wp T tbs off m m') :
      CellsFrom T cell (fun i ↦ if i = 0 then tb else tbs i) off

/-- **The workers' `SCRATCH` cells are apart from the GOT slots** at every dispatch of the run. -/
theorem CellsFrom.cellsGot {T off : Nat} {cell : BitVec 64} {tbs : Nat → BitVec 64} (h : CellsFrom T cell tbs off) :
    CellsGot T tbs off := by
  cases h with
  | ready h => exact h.2.1
  | setup h0 hg hw => exact cellsGot_of_poolInit (h0 0 Nat.zero_lt_one).1 (fun q hq ↦ (h0 0 Nat.zero_lt_one).2 q (.inl hq)) hg hw

end

section
variable [Kraken.Labels] {σ : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches} {d : DataMem}

/-- The dispatcher's index, the word at `cell`, is below `T`: `PoolReady` says that it is `0`. -/
theorem w0_lt_of_ready (h : PoolReady σ T pool wp cell sc d) {w0 : Nat} (hw0 : WordAt d cell 8 w0) :
    w0 < T := by
  obtain ⟨_, _, -, -, -, -, h1⟩ := h.1.1
  rw [← hw0.2, h.1.2.2.1.2]
  exact h1

/-- **`PoolSite` with one thread**, from the pool's readiness, `IN_TASK` clear, the runtime owning
none of the bytes a dispatch reads nor `IN_TASK`, the static layout and the fixed bytes in no live
block. -/
theorem poolSite_one (hT : T = 1) (h : PoolReady σ T pool wp cell sc d)
    (hit : WordAt d (sc.tbs 0 + addrOf inTaskDtpoffLabel) 1 0)
    (hrd : ∀ q, DispatchReads pool wp T cell d q ∨ InRange (sc.tbs 0 + addrOf inTaskDtpoffLabel) 1 q →
      ¬ σ.own q)
    (hL : TlsLayout T (sc.tbs 0 + addrOf inTaskDtpoffLabel) cell sc.tbs sc.off)
    (hlv : OffLive σ T (sc.tbs 0 + addrOf inTaskDtpoffLabel) cell sc.tbs sc.off) {w0 : Nat}
    (hw0 : WordAt d cell 8 w0) :
    PoolSite T (sc.tbs 0 + addrOf inTaskDtpoffLabel) cell w0 σ sc.tbs sc.off sc.lines d where
  pub := pubPre_of_ready h hw0 (w0_lt_of_ready h hw0) hit (hrd _ (.inr (inRange_self (by decide)))) hL
  tls := h.1.2.2.2.1
  statM := statM_of_ready h
  statOff := statOff_of_ready h.1.2.2.2.1 hrd hL hlv
  itOff := itOff_of_ready h.1.2.2.2.1 hrd hL hlv
  cellOff := cellOff_of_ready h.1.2.2.2.1 hrd hL hlv
  pool := fun h2 ↦ absurd h2 (by omega)
  poolLive := fun h2 ↦ absurd h2 (by omega)

/-- **`PoolSite`**: `poolSite_one`'s facts, and with two threads or more the pool's: `PoolPre` is
`PoolReady`'s, its memory off the runtime's state given the live blocks apart (`LiveApart`) and no
worker's lines one of the pool's blocks (`LinesOffPool`). -/
theorem poolSite_of_ready (hla : LiveApart σ d) (h : PoolReady σ T pool wp cell sc d)
    (hit : WordAt d (sc.tbs 0 + addrOf inTaskDtpoffLabel) 1 0)
    (hrd : ∀ q, DispatchReads pool wp T cell d q ∨ InRange (sc.tbs 0 + addrOf inTaskDtpoffLabel) 1 q →
      ¬ σ.own q)
    (hL : TlsLayout T (sc.tbs 0 + addrOf inTaskDtpoffLabel) cell sc.tbs sc.off)
    (hlv : OffLive σ T (sc.tbs 0 + addrOf inTaskDtpoffLabel) cell sc.tbs sc.off)
    (hlp : 2 ≤ T → LinesOffPool pool wp T sc.lines d) {w0 : Nat} (hw0 : WordAt d cell 8 w0) :
    PoolSite T (sc.tbs 0 + addrOf inTaskDtpoffLabel) cell w0 σ sc.tbs sc.off sc.lines d where
  pub := pubPre_of_ready h hw0 (w0_lt_of_ready h hw0) hit (hrd _ (.inr (inRange_self (by decide)))) hL
  tls := h.1.2.2.2.1
  statM := statM_of_ready h
  statOff := statOff_of_ready h.1.2.2.2.1 hrd hL hlv
  itOff := itOff_of_ready h.1.2.2.2.1 hrd hL hlv
  cellOff := cellOff_of_ready h.1.2.2.2.1 hrd hL hlv
  pool := fun h2 ↦ ⟨pool, wp, h.1.2.1 h2, poolOff_of_ready hla h hlv (hlp h2)⟩
  poolLive := fun h2 ↦ ⟨pool, wp, (h.1.2.1 h2).pool, h.1.2.2.2.2.2.2.1 h2⟩

end

end

end ProverX64V3Clmul.Runtime
