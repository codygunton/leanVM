module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Pieces
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Counts
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Cells.Proof
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Xor
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Mul
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Inv.Proof
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Zero.Proof
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Put.Proof
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Put.Spec
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsC.Second
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsAB.Proof
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Reads.Spec
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get.Proof
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Row.Proof
public import ProverX64V3Clmul.Execute.SegWalk.Ranges
import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64): the pieces composed

`arith_of_pieces`: the five pieces' contracts (`CellsSpec`, `BackSpec`, `ReadsSpec`, `PutSpec`,
`RowSpec`, `Pieces.lean`) give the handler's `Spec`, along the model: `arith_step` (the cells
or `OutOfMemory`), then `arithRun_eq` (`backRun`, `readsOut`, `put`, `rowOut`). The run `r` is the
walk's (`r.pc`, `r.fp` the frame's), and the machine's counts leave room for the handler's three
bumps (`CountsFit 3`).

`arith_spec`: the handler's contract from the proved pieces: `cells` (`cells_spec`), `back`
(`back_xor` for `XOR`; for `MUL`, `back_mul_of_pieces` with `written(c)`'s `obsC_spec`,
`written(a)`, `written(b)`'s `obs_ab_spec`, `get(k)`, `get(c)`'s `get_spec`, the quotient's
`inv_spec`, the zero's `zero_spec` and `back`'s `put`'s `put_bspec`), `reads` (`reads_spec`),
`put` (`put_spec`), `row` (`row_spec`). Its only hypotheses on the code's environment are the
callees' contracts, one bundle `Callees`: `ExecError::new`, `F64::inv` (its stack within the
handler's callees', `invStack ≤ S`), `Segment::over`, `Segment::spread`, `grow_one` of `Event`,
of the pending counts' `(u8, u32)`, of `Fixup` and of a table's chunks' `Vec<Drow>`, `malloc`
(`row`'s, `Row.Callees`).

`arithRun_eq` splits the model's `arithRun` at `backRun`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open LeanVM LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Model.Execute (Machine Run runArithS maxCells)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

public section

/-- **`arithRun` split at the back-solve**: `backRun`, then the reads, `put_counted` and the row
(the monad laws, branch by branch). -/
theorem arithRun_bind (isXor : Bool) (r : Run) (aa ab ac : Nat) :
    arithRun isXor r aa ab ac = (backRun isXor aa ab ac >>= fun _ ↦ do
      let va ← Machine.readS aa
      let vb ← Machine.readS ab
      Machine.putCountedS ac (if isXor then va + vb else va * vb)
      Machine.rowS (if isXor then 0 else 1)
      pure { r with pc := r.pc + 1 }) := by
  cases isXor
  · simp only [arithRun, backRun, Bool.not_false, ↓reduceIte, bind_assoc]
    congr 1; funext b
    split
    · simp only [bind_assoc]
      congr 1; funext ha; congr 1; funext hb
      split
      · simp only [bind_assoc]
        congr 1; funext vk
        split
        · simp
        · simp [bind_assoc]
      · simp
    · simp
  · simp [arithRun, backRun]

/-- **`arithRun` on a machine**: `backRun`'s fault, or after it `readsOut`, the value `arithVal`
put, `rowOut`, the pc advanced. -/
theorem arithRun_eq (isXor : Bool) (r : Run) (aa ab ac : Nat) (s : SegMem GPow) :
    arithRun isXor r aa ab ac s = match backRun isXor aa ab ac s with
      | .ok (_, s1) => let o := readsOut s1 aa ab
        .ok ({ r with pc := r.pc + 1 }, rowOut isXor (o.2.2.put ac (arithVal isXor o.1 o.2.1)) ac)
      | .error f => .error f := by
  rw [arithRun_bind]
  show StateT.bind _ _ s = _
  simp only [StateT.bind]
  rcases backRun isXor aa ab ac s with f | ⟨⟨⟩, s1⟩
  · rfl
  · simp only [bind, StateT.bind, Machine.readS, Machine.putCountedS, Machine.putS, Machine.bumpS,
      Machine.rowS, pure, StateT.pure, Except.pure, Except.bind, Except.map]
    have hput : ∀ (t : SegMem GPow) c v, Machine.put t c v = .ok (t.put c v) := fun _ _ _ ↦ rfl
    have hread : ∀ (t : SegMem GPow) c, Machine.read t c = t.read c := fun _ _ ↦ rfl
    have hbump : ∀ (t : SegMem GPow) c, Machine.bump t c = t.bump c := fun _ _ ↦ rfl
    have hrow : ∀ (t : SegMem GPow) c, Machine.row t c = t.row c := fun _ _ ↦ rfl
    simp only [hput, hread, hbump, hrow, readsOut, rowOut, arithVal]

/-- **The handler's callees' contracts**, with `S` bytes of stack: `row`'s (`Row.Callees`:
`Segment::over`, `grow_one` of the pending counts, of `Fixup`, of the chunks, `malloc`), and
`ExecError::new`, `F64::inv` on at most `S` bytes, `Segment::spread`, `grow_one<Event>`. -/
structure Callees [Host] (ρ : RunCfg) (rt : Runtime) (S : Nat) : Prop extends Row.Callees ρ rt S where
  errNew : ExecErrorNewE ρ rt S
  inv : InvE ρ
  invStack : Field.Inv.invStack ≤ S
  spread : SpreadE ρ rt S
  event : GrowOneE ρ ProverAsm.Statement.RawVec.eventGrowOneSym 32 8
    rt S

variable [Host] {ρ : RunCfg} {k : Nat} {c : OpCtx} {isXor : Bool} {r : Run} {a b c' : Nat}

omit [Host] in
/-- The two reads keep the ranges. -/
theorem readsOut_ranges (s : SegMem GPow) (aa ab : Nat) : SegMem.SameRanges s (readsOut s aa ab).2.2 := by
  unfold readsOut
  dsimp only
  exact (SegMem.read_ranges s aa).trans (SegMem.read_ranges (s.read aa).2.2 ab)

omit [Host] in
/-- The two reads use two counts. -/
theorem readsOut_uses {s : SegMem GPow} {aa ab : Nat} (ha : aa < maxCells) (hb : ab < maxCells) : ProverAsm.Model.Segments.Uses 0 2 s (readsOut s aa ab).2.2 := by
  unfold readsOut
  dsimp only
  exact (ProverAsm.Model.Segments.Uses.read s ha).trans (.read _ hb)

omit [Host] in
/-- The back-solve keeps the ranges. -/
theorem backRun_ranges {isXor : Bool} {aa ab ac : Nat} {s s1 : SegMem GPow} (h : backRun isXor aa ab ac s = .ok ((), s1)) : SegMem.SameRanges s s1 := by
  have hP := SegMem.ranges_preserves s
  have hb : ProverAsm.Model.Execute.PresS (SegMem.SameRanges s) (backRun isXor aa ab ac) := by
    unfold backRun
    repeat' first
      | split
      | dsimp only
      | with_reducible exact .pure _
      | with_reducible exact .throw _
      | with_reducible exact .writtenS hP _
      | with_reducible exact .getS hP _
      | with_reducible exact .putS hP _ _
      | with_reducible refine .bind ?_ fun _ ↦ ?_
  exact hb s () s1 (.refl s) h

/-- **The handler's contract from its pieces'.** -/
theorem arith_of_pieces (hC : CellsSpec ρ k c isXor a b c') (hB : BackSpec ρ k c isXor)
    (hR : ReadsSpec ρ k c isXor) (hP : PutSpec ρ k c isXor) (hW : RowSpec ρ k c isXor) (hroom : Room ρ c.s 6 4)
    (hpre : OpPre c) (hfr : ArithFrame c) (hpcLt : c.pc + 1 < 2 ^ 32)
    (hrows : c.s.seg.rows (if isXor then 0 else 1) < 2 ^ 32) (hfit : CountsFit 3 c.s)
    (hcnt : c.cnt < 2 ^ 32) (hpc : r.pc = c.pc) (hfp : r.fp = c.fp) :
    Spec ρ k c isXor r a b c' := by
  have hstep := arith_step isXor r a b c' c.s
  rw [hfp] at hstep
  refine Eventually.bindR hC fun st h ↦ ?_
  obtain ⟨d, pc⟩ := st
  rcases h with ⟨hpc1, hok, hBP⟩ | ⟨e, he, hpc1, hno, hE⟩ | hs
  · -- the cells below `MAX_CELLS`: `back`
    dsimp only at hpc1 hBP
    subst hpc1
    have hrun : runArithS (M := SegMem GPow) isXor r a b c' c.s =
        arithRun isXor r (c.fp + a) (c.fp + b) (c.fp + c') c.s := by
      rw [hstep]
      simp only [hok.1, hok.2.1, hok.2.2, and_self, ↓reduceIte]
    refine Eventually.bindR (hB _ _ _ d hpre hfr hok.1 hok.2.1 hok.2.2 hBP hfit hroom) fun st h ↦ ?_
    rcases h with ⟨hpc2, s1, hb, hRP⟩ | ⟨hpc2, f, hb, hE⟩ | hs
    · -- `reads`, `put`, `row`
      obtain ⟨d2, pc2⟩ := st
      dsimp only at hpc2 hRP
      subst hpc2
      have r1 := hroom.uses (n := 1) (k := 5) (r := 4) (j := 0) (Back.backRun_uses hok.1 hok.2.1 hb)
      have r2 := r1.uses (n := 1) (k := 0) (r := 2) (j := 2) (readsOut_uses hok.1 hok.2.1)
      refine Eventually.bindR (hR _ _ _ _ d2 hpre (backRun_ranges hb) hok.1 (r1.mono (Nat.le_refl _) (by decide)) hRP) fun st h ↦ ?_
      rcases h with ⟨hpc3, hPP⟩ | hs
      · obtain ⟨d3, pc3⟩ := st
        have hr3 := (backRun_ranges hb).trans (readsOut_ranges s1 (c.fp + a) (c.fp + b))
        dsimp only at hpc3 hPP
        subst hpc3
        have r4 := r2.uses (n := 1) (k := 0) (r := 2) (j := 0) (.put _ hok.2.2 (arithVal isXor (readsOut s1 (c.fp + a) (c.fp + b)).1 (readsOut s1 (c.fp + a) (c.fp + b)).2.1))
        refine Eventually.bindR (hP _ _ _ _ d3 hpre hr3 (r2.mono (Nat.le_refl _) (by decide)) hPP) fun st h ↦ ?_
        rcases h with ⟨hpc4, hRwP⟩ | hs
        · obtain ⟨d4, pc4⟩ := st
          dsimp only at hpc4 hRwP
          subst hpc4
          refine (hW hpre hpcLt hrows hcnt _ _ _ d4 (hr3.trans (SegMem.put_ranges _ _ _)) r4 hRwP).monoR fun st h ↦ ?_
          rcases h with ⟨hpc5, hN⟩ | hs
          · refine .inl ⟨hpc5, { r with pc := r.pc + 1 }, rowOut isXor
              ((readsOut s1 (c.fp + a) (c.fp + b)).2.2.put (c.fp + c')
                (arithVal isXor (readsOut s1 (c.fp + a) (c.fp + b)).1
                  (readsOut s1 (c.fp + a) (c.fp + b)).2.1)) (c.fp + c'), ?_, ?_⟩
            · rw [hrun, arithRun_eq, hb]
            · rw [arith_counts, backRun_segCnt hb] at hN
              rw [hpc, hfp]
              exact hN
          · exact .inr (.inr hs)
        · exact .done _ (.inr (.inr hs))
      · exact .done _ (.inr (.inr hs))
    · -- the back-solve through zero
      exact .done _ (.inr (.inl ⟨9807, by decide, hpc2, f,
        by rw [hrun, arithRun_eq, hb], hE⟩))
    · exact .done _ (.inr (.inr hs))
  · -- a cell past `MAX_CELLS`
    have he' : e ∈ errExits := by
      simp only [cellsErrExits, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl <;> decide
    exact .done _ (.inr (.inl ⟨e, he', hpc1, .outOfMemory, by
      have hno' : ¬ (c.fp + a < maxCells ∧ c.fp + b < maxCells ∧ c.fp + c' < maxCells) := hno
      rw [hstep]
      simp only [hno', ↓reduceIte], hE⟩))
  · exact .done _ (.inr (.inr hs))

/-- **The handler's contract**, its code placed at `k`, under its callees' contracts (`Callees`,
at the handler's callees' stack `c.S`). -/
theorem arith_spec (hR : ρ.Ok) (hF : ρ.Full) (hI : HIn ρ c.toHCtx) (hp : Placed SegmentsSegment.code k) (hC : Callees ρ c.rt c.S) (hpre : OpPre c) (hroom : Room ρ c.s 6 4)
    (hA0 : ArithAt c isXor a b c') (hfr : ArithFrame c) (hpcLt : c.pc + 1 < 2 ^ 32)
    (hrows : c.s.seg.rows (if isXor then 0 else 1) < 2 ^ 32) (hfit : CountsFit 3 c.s)
    (hcnt : c.cnt < 2 ^ 32) (hpc : r.pc = c.pc) (hfp : r.fp = c.fp) :
    Spec ρ k c isXor r a b c' := by
  have hB : BackSpec ρ k c isXor := by
    cases isXor
    · exact Back.back_mul_of_pieces (Back.ObsC.obsC_spec hR hF hI hp hC.over hC.event (hroom.mono (by decide) (by decide)))
        (Back.ObsAB.obs_ab_spec hR hF hI hp hC.over hC.event) (Back.Get.get_spec hR hF hI hp hC.over hC.event)
        (Back.Inv.inv_spec hR hI hp hC.inv hC.invStack)
        (Back.Put.put_bspec hR hF hI hp hC.over hC.event hC.spread) (Back.zero_spec hR hF hI hp hC.errNew)
    · exact Back.back_xor hR hI hp
  exact arith_of_pieces (Cells.cells_spec hR hF hI hp hC.errNew hpre hA0) hB
    (Reads.reads_spec hR hF hI hp hC.over hC.pend) (Put.put_spec hR hF hI hp hC.over hC.event hC.spread)
    (Row.row_spec hR hF hI hp hC.toCallees) hroom hpre hfr hpcLt hrows hfit hcnt
    hpc hfp

end

#guard_axioms arithRun_eq
#guard_axioms arith_of_pieces
#guard_axioms arith_spec

end ProverX64V3Clmul.Execute.SegWalk.Arith
