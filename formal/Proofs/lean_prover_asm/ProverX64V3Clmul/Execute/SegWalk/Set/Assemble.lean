module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Counts
public import ProverX64V3Clmul.Execute.SegWalk.Set.Cells.Proof
public import ProverX64V3Clmul.Execute.SegWalk.Set.Put.Spec
public import ProverX64V3Clmul.Execute.SegWalk.Set.Row.Proof
import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `Set` handler (x86-64): the pieces composed

`set_spec`: the handler's contract `Spec` (`Set/Contract.lean`) from its three pieces': `cells`
(`cells_spec`, 4650 to `put`'s entry or the error exit 10452), `put` (`put_spec`, 4669 to 5390,
`put(c, k)`), `row` (`row_spec`, 5390 to the back edge 9534, `bump(c)` and the row of table `2`).
The machine they reach is `setMem c.s c k` (`Set/Model.lean`).

Its hypotheses on the code's environment are the callees' contracts, one bundle `Callees`:
`ExecError::new`, `Segment::over`, `Segment::spread`, `grow_one` of `Event`, of the pending counts'
`(u8, u32)`, of `Fixup` and of the chunks' `Vec<Drow>`, `malloc`. On the handler's state: the frame's
`RawVec` words (`ArithFrame`), the machine's counts leaving room for one bump (`CountsFit 1`), the
next pc and table `2`'s rows below `2^32`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Set

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.Arith (ArithFrame)
open LeanVM LeanVM.Parameters

public section

/-- **The handler's callees' contracts**, with `S` bytes of stack: `row`'s (`Row.RowCallees`:
`Segment::over`, `grow_one` of the pending counts, of `Fixup`, of the chunks, `malloc`), and
`ExecError::new`, `Segment::spread`, `grow_one<Event>`. -/
structure Callees [Host] (ρ : RunCfg) (rt : Runtime) (S : Nat) : Prop extends Row.RowCallees ρ rt S where
  errNew : ExecErrorNewE ρ rt S
  spread : SpreadE ρ rt S
  event : GrowOneE ρ ProverAsm.Statement.RawVec.eventGrowOneSym 32 8
    rt S

variable [Host] {ρ : RunCfg} {k : Nat} {c : OpCtx} {o : Nat} {v : E}

/-- **`Set`'s contract**, its code placed at `k`, under the run `ρ` and its callees' contracts (`Callees`, at the
handler's callees' stack `c.S`). -/
theorem set_spec (hp : Placed SegmentsSegment.code k) (hR : ρ.Ok) (hF : ρ.Full) (hI : HIn ρ c.toHCtx) (hC : Callees ρ c.rt c.S) (hpre : OpPre c)
    (hroom : Room ρ c.s 1 2) (hS : SetAt c o v) (hAF : ArithFrame c) (hfit : CountsFit 1 c.s) (hpc1 : c.pc + 1 < 2 ^ 32)
    (hrows : c.s.seg.rows 2 < 2 ^ 32) (hcnt : c.cnt < 2 ^ 32) : Spec ρ k c o v := by
  refine Eventually.bindR (Cells.cells_spec hp hR hF hI hC.errNew hpre hS hAF hfit) fun st h ↦ ?_
  obtain ⟨d, pc⟩ := st
  rcases h with ⟨hpc, hlt, hPP⟩ | hE | hs
  · dsimp only at hpc hPP
    subst hpc
    refine Eventually.bindR (Put.put_spec hR hF hp hI hpre.toPieceCore hC.over hC.event hC.spread _ _ _ d (.refl _) (hroom.mono (Nat.le_refl _) (by decide)) hPP) fun st h ↦ ?_
    rcases h with ⟨hpc2, hRP⟩ | hs
    · obtain ⟨d2, pc2⟩ := st
      dsimp only at hpc2 hRP
      subst hpc2
      exact (Row.row_spec hR hF hp hI hC.toRowCallees hpre hpc1 hrows hcnt _ _ d2
        (ProverAsm.Model.Segments.SegMem.put_ranges c.s (c.fp + o) v) (hroom.uses (k := 0) (j := 0) (.put c.s hlt v)) hRP).monoR fun _ h ↦
        h.imp (fun ⟨hpc3, hN⟩ ↦ ⟨hpc3, hlt, by
          rw [Arith.segCnt_of_grow (ProverX64V3Clmul.Execute.SegWalk.Loop.grow_put c.s (c.fp + o) v)] at hN
          rw [setMem_eq]; exact hN⟩) Or.inr
    · exact .done _ (.inr (.inr hs))
  · exact .done _ (.inr (.inl hE))
  · exact .done _ (.inr (.inr hs))

end

#guard_axioms set_spec

end ProverX64V3Clmul.Execute.SegWalk.Set
