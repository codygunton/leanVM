module

public import ProverAsm.Model.Trace.Equiv

/-!
# A step's row's counts, from the counts before it

The cells' access counts and the pcs' execution counts of the steps so far (`esCnt`, `esBc`), and the counts that a step's reads find
(`rowCounts`).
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

end

end ProverAsm.Model.Trace
