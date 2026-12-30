module

public import ProverAsm.Model.Trace.Equiv

/-!
# A step's row's counts, from the counts before it

walk::<Mem>'s loop keeps the cells' access counts and the pcs' execution counts as the steps handed
the trace so far count them (`esCnt`, `esBc`); a step's row's access counts are its reads' from those
(`rowCounts`, `readCountsN`: each read gets its cell's count, which then advances), its bytecode
count its pc's (`Trace.Rec.step`'s, over `Nat`).
-/

namespace ProverAsm.Model.Trace

@[expose] public section

/-- The cells' access counts after the steps `es`: the times each cell is among their reads. -/
def esCnt (es : List Emit) (c : Nat) : Nat := (es.flatMap (·.cells)).count c

/-- The pcs' execution counts after the steps `es`. -/
def esBc (es : List Emit) (i : Nat) : Nat := es.countP (·.pc.toNat = i)

/-- The counts `mc` with the cell `c`'s one more. -/
def cntBump (mc : Nat → Nat) (c : Nat) : Nat → Nat := fun i ↦ if i = c then mc c + 1 else mc i

/-- The access counts of reads of `cells` from the counts `mc`, in order (`Trace.readCounts` over
`Nat`): each read gets its cell's count, which then advances. -/
def readCountsN : List Nat → (Nat → Nat) → List Nat
  | [], _ => []
  | c :: cs, mc => mc c :: readCountsN cs (cntBump mc c)

/-- **A step's row's access counts**, from the cells' counts `mc` before it: its reads'
(`readCountsN`), `countsOf` of them, zero past the reads (as `Trace.Rec.step`'s `k j`). -/
def rowCounts (e : Emit) (mc : Nat → Nat) : List Nat :=
  (List.range (countsOf e.ins)).map fun j ↦ (readCountsN e.cells mc).getD j 0

theorem rowCounts_length (e : Emit) (mc : Nat → Nat) : (rowCounts e mc).length = countsOf e.ins := by
  simp [rowCounts]

theorem esCnt_append (es : List Emit) (e : Emit) (c : Nat) :
    esCnt (es ++ [e]) c = esCnt es c + e.cells.count c := by
  simp [esCnt, List.flatMap_append, List.count_append]

theorem esBc_append (es : List Emit) (e : Emit) (i : Nat) :
    esBc (es ++ [e]) i = esBc es i + if e.pc.toNat = i then 1 else 0 := by
  simp only [esBc, List.countP_append, List.countP_singleton, decide_eq_true_eq]

/-- A step reading one cell `a` (`SET`): its count. -/
theorem rowCounts_one {e : Emit} {a : Nat} (h1 : countsOf e.ins = 1) (hc : e.cells = [a])
    (mc : Nat → Nat) : rowCounts e mc = [mc a] := by
  simp [rowCounts, h1, hc, readCountsN]

/-- A step reading three cells `a`, `b`, `c'`: each's count, after the reads before it. -/
theorem rowCounts_three {e : Emit} {a b c' : Nat} (h3 : countsOf e.ins = 3)
    (hc : e.cells = [a, b, c']) (mc : Nat → Nat) :
    rowCounts e mc = [mc a, cntBump mc a b, cntBump (cntBump mc a) b c'] := by
  simp [rowCounts, h3, hc, readCountsN, List.range_succ]

end

end ProverAsm.Model.Trace
