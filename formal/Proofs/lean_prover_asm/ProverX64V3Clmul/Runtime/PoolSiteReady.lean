module

public import ProverX64V3Clmul.Runtime.PoolSite
public import ProverX64V3Clmul.Runtime.PoolSiteOf

/-!
# `PoolSite` from the pool's readiness

`PoolSite` (`Runtime/PoolSite`) bundles what a dispatch in `segments::run` (the segments' and
`finish`'s) takes of the pool and the dispatching thread. Its producers, from `PoolReady` and the
hypotheses `PoolSiteOf` names (`TlsLayout`, `OffLive`, `LinesOffPool`):

- `poolSite_one`: one thread; the pool's clause is vacuous, `LinesOffPool` and `LiveApart` unused.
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
variable [Kraken.Labels] {σ : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches} {d : DataMem}

/-- `PoolReady`'s worker index is the word at `cell`, below `T`. -/
theorem w0_lt_of_ready (h : PoolReady σ T pool wp cell sc d) {w0 : Nat} (hw0 : WordAt d cell 8 w0) :
    w0 < T := by
  obtain ⟨w1, hw1, hlt⟩ := h.2.2.1
  rw [← hw0.2, hw1.2]
  exact hlt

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
  tls := h.2.2.2.1
  statM := statM_of_ready h.2.1 h.1
  statOff := statOff_of_ready h.2.2.2.1 hrd hL hlv
  itOff := itOff_of_ready h.2.2.2.1 hrd hL hlv
  cellOff := cellOff_of_ready h.2.2.2.1 hrd hL hlv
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
  tls := h.2.2.2.1
  statM := statM_of_ready h.2.1 h.1
  statOff := statOff_of_ready h.2.2.2.1 hrd hL hlv
  itOff := itOff_of_ready h.2.2.2.1 hrd hL hlv
  cellOff := cellOff_of_ready h.2.2.2.1 hrd hL hlv
  pool := fun h2 ↦ ⟨pool, wp, h.2.1, poolOff_of_ready hla h hlv (hlp h2)⟩
  poolLive := fun _ ↦ ⟨pool, wp, h.2.1.pool, h.2.2.2.2.2.2⟩

end

end

end ProverX64V3Clmul.Runtime
