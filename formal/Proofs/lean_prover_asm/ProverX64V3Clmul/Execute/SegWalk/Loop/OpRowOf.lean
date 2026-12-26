module

public import ProverX64V3Clmul.Execute.SegWalk.Loop.OpLift
public import ProverX64V3Clmul.Execute.SegWalk.Loop.PassRow
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Counts

/-!
# An op's row's fields are the model's (`XOR`, `MUL`, `SET`, `DEREF`, `JUMP`)

`opFields_of`: a handler that pushes the pc, `fp`, the counts of the cells its op names, in order,
and the bytecode count, each before the step, gives `OpFields`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Loop

open ProverX64V3Clmul.Execute.WalkMem (OpIns tableOf rowFields)
open ProverAsm.Model.Execute (Run Op runOpE)
open ProverAsm.Model.Segments (SegMem segCnt)
open ProverAsm.Model.Trace (Emit countsOf readCountsN rowCounts cntBump)
open ProverAsm.Model.Hints (GPow)

public section

/-- **A row's counts** are its cells' when it names as many as its table counts. -/
theorem rowCounts_eq {e : Emit} {cells : List Nat} (hc : e.cells = cells)
    (hn : countsOf e.ins = cells.length) (mc : Nat → Nat) : rowCounts e mc = readCountsN cells mc := by
  subst hc
  unfold rowCounts
  rw [hn, ← Arith.readCountsN_length e.cells mc]
  exact List.ext_getElem (by simp) fun i h1 h2 ↦ by simp [h2]

/-- **The fields of a row that is no `KECCAK`'s.** -/
theorem rowFields_drow {e : Emit} (h5 : tableOf e.ins ≠ 5) (cs : List Nat) (br : Nat) :
    rowFields e cs br = drowFields e.pc.toNat e.fp.toNat cs br := by
  unfold rowFields drowFields
  cases h : e.ins <;> first | rfl | exact absurd (by rw [h]; rfl) h5

/-- **An op's row's fields are the model's**, `cells` the cells its emit names. -/
theorem opFields_of {c : Ctx} {s : LS} {op : Op} {r' : Run} {ks' : Array LeanVM.Semantics.KeccakState}
    {mem' : SegMem GPow} {t : Nat} {cells : List Nat} (hpc : s.r.pc < 2 ^ 32) (hfp : s.r.fp < 2 ^ 32)
    (hcells : ∀ prog e, runOpE c.plan prog s.ks s.r op s.mem = .ok (((r', ks'), e), mem') →
      e.cells = cells)
    (hk : ∀ ins, OpIns op ins → tableOf ins = t ∧ countsOf ins = cells.length) (h5 : t ≠ 5) :
    OpFields c s op r' ks' mem' t
      (drowFields s.r.pc s.r.fp (readCountsN cells (segCnt s.mem))
        (s.r.bytecodeCount s.r.pc - 1)) := by
  intro prog e hi he
  obtain ⟨ht, hn⟩ := hk _ hi
  obtain ⟨hepc, hefp, -⟩ := runOpE_base c.plan prog s.ks s.r op s.mem _ _ he
  refine ⟨ht, ?_⟩
  rw [rowFields_drow (ht ▸ h5), rowCounts_eq (hcells prog e he) hn, hepc, hefp,
    show (UInt32.ofNat s.r.pc).toNat = s.r.pc from Nat.mod_eq_of_lt hpc,
    show (UInt32.ofNat s.r.fp).toNat = s.r.fp from Nat.mod_eq_of_lt hfp]

end

#guard_axioms opFields_of

end ProverX64V3Clmul.Execute.SegWalk.Loop
