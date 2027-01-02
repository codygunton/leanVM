import ProverX64V3Clmul.Shim.ProveJoin.BusInputs.Lists
import ProverAsm.Heavy

/-!
# A table of the loop: its words

`row_words`: the thirteen words of a table that the loop copies to 480, with the numbers of its blocks and columns.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.BusInputs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.Cut ProverX64V3Clmul.Shim.ProveJoin.BusTables ProverX64V3Clmul.Shim.ProveJoin.Rows
open ProverAsm.Bus.X64.BodyKit hiding FrSame After FrSame.trans FrSame.mono callee_step rt_step pure_step malloc_step free_step
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Bus.X64.LayoutTables (TableAt TableShape)
open ProverAsm.Model.Layout.Verifier (tablesRs)

set_option linter.unusedSectionVars false
set_option maxRecDepth 4000

theorem tables_len : tablesRs.length = 6 ∧ ∀ i (h : i < tablesRs.length), tablesRs[i].columns.length = nS i ∧ tablesRs[i].flushes.push.length = nB i ∧ tablesRs[i].flushes.pull.length = nB i ∧ tablesRs[i].opcode = i ∧ tablesRs[i].padding.length = nS i := by
  decide +kernel

/-- The values of a table's thirteen words: the capacities and the buffers of its four `Vec`s and the lengths. -/
def rowV (t : Nat) (s : TableShape) (i : Nat) : Nat :=
  [s.columns.cap, s.columns.ptr.toNat, nS t, s.padding.cap, s.padding.ptr.toNat, nS t, s.flushes.push.buf.cap, s.flushes.push.buf.ptr.toNat, nB t, s.flushes.pull.buf.cap, s.flushes.pull.buf.ptr.toNat, nB t, t].getD i 0

theorem row_words {d : DataMem} {p : BitVec 64} {t : Nat} (ht : t < tablesRs.length) {s : TableShape} (h : TableAt d p tablesRs[t] s) : (∀ i < 13, WordAt d (p + BitVec.ofNat 64 (8 * i)) 8 (rowV t s i)) ∧ rowV t s 0 < 2 ^ 63 := by
  obtain ⟨⟨⟨a1, a2, a3, -, a5, -⟩, -⟩, ⟨b1, b2, b3, -⟩, -, ⟨⟨⟨c1, c2, c3, -⟩, -⟩, ⟨⟨e1, e2, e3, -⟩, -⟩⟩, g⟩ := h
  obtain ⟨n1, n2, n3, n4, n5⟩ := tables_len.2 t ht
  rw [n1] at a3; rw [n5] at b3; rw [n2] at c3; rw [n3] at e3; rw [n4] at g
  have w : ∀ {a : BitVec 64} {n : Nat}, UsizeAt d a n → WordAt d a 8 n := fun h ↦ ProverAsm.Bus.X64.LayoutTables.Pair.wordAt_of_usizeAt h
  have r : ∀ x y : Nat, off (off p x) y = p + BitVec.ofNat 64 (x + y) := fun x y ↦ by unfold off; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine ⟨fun i hi ↦ ?_, a5⟩
  have z : p + BitVec.ofNat 64 (8 * 0) = p := BitVec.add_zero p
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i
  · rw [z]; exact w a1
  · exact w a2
  · exact w a3
  · exact w b1
  · exact (r 24 8) ▸ w b2
  · exact (r 24 16) ▸ w b3
  · exact w c1
  · exact (r 48 8) ▸ w c2
  · exact (r 48 16) ▸ w c3
  · exact (r 48 24) ▸ w e1
  · have := w e2
    rwa [r 48 24, off, BitVec.add_assoc, ← BitVec.ofNat_add] at this
  · have := w e3
    rwa [r 48 24, off, BitVec.add_assoc, ← BitVec.ofNat_add] at this
  · exact w g
  · omega

#guard_axioms row_words

end ProverX64V3Clmul.Shim.ProveJoin.BusInputs
