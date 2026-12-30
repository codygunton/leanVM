module

public import ProverAsm.Layout.TableFill.OfPre
import ProverAsm.Commit.X64.Mem

/-!
# `TableFillPre` lets a window hold the thread's `IN_TASK` byte

- `tableFillPre_in_window`: from a state that meets `TableFillPre`, each window byte `q` that is `0` gives a block of thread-local storage at which
  `TableFillPre` holds and `IN_TASK` is `q`. `FillGap` does not hold there.
- `inTask_column`: if `IN_TASK` is byte `j` of a window that holds its column and `IN_TASK` is `0`, then byte `j` of the column is `0`.

So the return of `P05TableFillReturn` has no state at such a call when the column's byte is not `0`. The first lemma speaks of `TableFillPre` alone:
it does not keep a pool's `sc.tbs 0` equal to the new block.
-/

namespace ProverX64V3Clmul.Shim.PoolEntry

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Layout (TableFillPre FillArgs)
open ProverAsm.Layout.TableFill
open ProverAsm.Model.Witness.Tables (TableKind)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol
open LeanVM.Protocol.KeccakHash

public section

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {T : Nat} {p wp cell tb q : BitVec 64} {sc : Scratches} {kind : TableKind}
  {a : FillArgs} {m : MachineData}

/-- `FillGap` keeps `IN_TASK` off the windows. -/
theorem inTask_not_window (hg : FillGap ⟨rt, S, σ, T, p, wp, cell, tb, sc, kind, a, m, none⟩) :
    ¬ InRegions a.regions (tb + addrOf inTaskDtpoffLabel) := by
  rintro ⟨r, hr, h⟩
  have h1 : InRange (tb + addrOf inTaskDtpoffLabel) 1 (tb + addrOf inTaskDtpoffLabel) := by
    show (_ - _ : BitVec 64).toNat < 1
    rw [BitVec.sub_self]
    decide
  have hp : 0 < r.2 := pos_of_inRange h
  have hw := hg.wsPw
  rw [show Call.ws ⟨rt, S, σ, T, p, wp, cell, tb, sc, kind, a, m, none⟩ =
    a.regions ++ [(off (reg m .rsi) 96, 8), (tb + addrOf inTaskDtpoffLabel, 1)] from rfl, List.filter_append, List.pairwise_append] at hw
  have hap := hw.2.2 r (List.mem_filter.mpr ⟨hr, decide_eq_true hp⟩) (tb + addrOf inTaskDtpoffLabel, 1) (by simp)
  exact ProverAsm.Commit.X64.not_inRange_of_apart' hap (hg.wsNw r (List.mem_append_left _ hr) hp)
    (hg.wsNw (tb + addrOf inTaskDtpoffLabel, 1)
      (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)) Nat.one_pos) h h1

/-- **`TableFillPre` with `IN_TASK` at a window byte `q` that is `0`.** `FillGap` does not hold there. -/
theorem tableFillPre_in_window (h : TableFillPre rt S σ T p wp cell tb sc kind a m) (hq : InRegions a.regions q)
    (h0 : WordAt m.dmem q 1 0) :
    ∃ tb', tb' + addrOf inTaskDtpoffLabel = q ∧ TableFillPre rt S σ T p wp cell tb' sc kind a m ∧
      ¬ FillGap ⟨rt, S, σ, T, p, wp, cell, tb', sc, kind, a, m, none⟩ := by
  have e : q - addrOf inTaskDtpoffLabel + addrOf inTaskDtpoffLabel = q := BitVec.sub_add_cancel _ _
  refine ⟨q - addrOf inTaskDtpoffLabel, e, ?_, fun hg ↦ inTask_not_window hg (by rw [e]; exact hq)⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, -, h8, h9, h10, h11, h12, h13, h14, hr, hx⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, by rw [e]; exact h0, h8, h9, h10, h11, h12, h13, h14, fun x hxr ↦ ?_, hx⟩
  obtain ⟨a1, a2, a3, a4, a5, a6, -, a8, a9⟩ := hr x hxr
  refine ⟨a1, a2, a3, a4, a5, a6, ?_, a8, a9⟩
  rw [e]
  intro hin
  obtain rfl : x = q := by
    have h1 := BitVec.sub_add_cancel x q
    rw [show x - q = 0#64 from BitVec.eq_of_toNat_eq (Nat.lt_one_iff.mp hin), BitVec.zero_add] at h1
    exact h1.symm
  obtain ⟨r, hr', hin'⟩ := hq
  exact a3 ⟨r, List.mem_append_left _ hr', hin'⟩

end

/-- **`IN_TASK` in a window that holds its column**: the column's byte there is `0`. -/
theorem inTask_column {d : DataMem} {w it : BitVec 64} {xs : List K} {j : Nat} (hk : KsAt d w xs)
    (hj : j < (xs.flatMap K.toBytes).length) (he : off w j = it) (hi : WordAt d it 1 0) : (xs.flatMap K.toBytes)[j] = 0 := by
  have h1 := hk.2 j hj
  subst he
  generalize (xs.flatMap K.toBytes)[j] = x at h1 ⊢
  have h2 := hi.2
  simp only [wordOf, List.range_one, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, BitVec.add_zero, off, h1, Option.getD_some,
    Nat.pow_zero, Nat.mul_one, Nat.add_zero] at h2
  exact UInt8.toNat.inj h2

end

#guard_axioms tableFillPre_in_window
#guard_axioms inTask_column

end ProverX64V3Clmul.Shim.PoolEntry
