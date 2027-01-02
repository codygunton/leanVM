module

public import ProverAsm.Bus.X64.Table.Prove.Msg.State
public import ProverAsm.Bus.X64.Table.Prove.Evals.State
import ProverAsm.Bus.X64.Table.Prove.Sizes
import ProverAsm.Model.Table.FormSize
import ProverAsm.Contract.Bus.Equiv
import all ProverAsm.Contract.Bus.Equiv
import ProverAsm.Bus.X64.Kit
import ProverAsm.Heavy

/-!
# A table of the driver against the call's input

`tab_facts`: its height, its columns, and its form, which has at most as many groups as the table has columns and reads no other column. `state_size`: so the vectors of a state are few, and no size of it overflows.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Msg

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Bus ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit ProverAsm.Model.Table
open ProverAsm.Contract.Bus.Rows (tableCode)
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Mle (F192.ofE)
open ProverAsm.Bus.X64.Table.Prove.Bind (recOf bufOf)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover


set_option Elab.async false
open ProverAsm.Bus.X64.Table.Prove.Evals (inp ncols)

public section

variable [Host] {c : TCall} {r i : Nat} {d : Driver} {sp : Sponge} {bytes : List UInt8}

/-- **Table `i` of the driver** has the input's height and columns; its form is that of the input. -/
theorem tab_facts (he : Entry c) (hr : r ≤ c.a.n) (h : transcriptRun (driverAt c.a r) c.a.ps.sponge = some (d, sp, bytes)) (hi : i < 6) :
    (tab d i).tau = (inp c i).tau ∧ (tab d i).cols = (inp c i).cols.map List.toArray ∧ (tab d i).form.groups.length ≤ ncols c i ∧ (∀ x ∈ (tab d i).form.used, x < ncols c i) ∧ UsedCovers (tab d i).form := by
  obtain ⟨st, hR⟩ := he.rel hr h
  have hT := hR.table i hi
  have hm := Evals.Entry.inp_mem he hi
  have hp := he.pre.2.2.2.2.2.2.2.2.1 _ hm
  have ef : (tab d i).form = Summand.new (toForm (inp c i)) := hT.form
  have el : (toForm (inp c i)).coeffs.length = ncols c i := hp.2.1
  have hl : EndsLt (toForm (inp c i)).coeffs.length (toForm (inp c i)).prods := hp.2.2.2
  exact ⟨hT.tau.trans (by
      show (c.a.ts.map (·.tau)).getD i 0 = (c.a.ts.getD i default).tau
      have h6 : i < c.a.ts.length := by rw [he.pre.2.2.2.2.2.1]; exact hi
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h6]), hT.cols, by rw [ef, ← el]; exact groups_le hl, fun x hx ↦ by rw [ef] at hx; rw [← el]; exact used_lt hl x hx, by rw [ef]; exact usedCovers_new _⟩

/-- **A state is small**: the vectors of both halves of a table that joins. -/
theorem state_size (he : Entry c) (hr : r ≤ c.a.n) (h : transcriptRun (driverAt c.a r) c.a.ps.sponge = some (d, sp, bytes)) (hi : i < 6) (ht : (tab d i).tau = varAt c.a r + 1) :
    2 ^ varAt c.a r / 8 * (tab d i).form.width < 2 ^ 54 ∧ (tab d i).form.width < 2 ^ 57 ∧ 0 < (tab d i).form.width := by
  obtain ⟨h1, -, h2, -, -⟩ := tab_facts he hr h hi
  have h3 := he.size _ (Evals.Entry.inp_mem he hi)
  obtain ⟨h4, h5, -, -⟩ := Evals.Entry.inp_sizes he hi
  have h3 : ncols c i * 2 ^ (inp c i).tau < 2 ^ 56 := h3
  rw [← h1, ht, Nat.pow_succ] at h3
  unfold Summand.width
  generalize hg : (tab d i).form.groups.length = g at *
  generalize hh : 2 ^ varAt c.a r = half at *
  generalize hn : ncols c i = n at *
  have a1 : half / 8 * (1 + 2 * g) ≤ half / 8 * (1 + 2 * n) := Nat.mul_le_mul_left _ (by omega)
  have a2 : half / 8 * (1 + 2 * n) ≤ half / 8 * (3 * n) := Nat.mul_le_mul_left _ (by omega)
  have a3 : half / 8 * 8 * (3 * n) ≤ half * (3 * n) := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
  have a4 : half / 8 * 8 * (3 * n) = 8 * (half / 8 * (3 * n)) := by ring
  have a5 : n * (half * 2) * 3 = 2 * (half * (3 * n)) := by ring
  exact ⟨by omega, by omega, by omega⟩

end

#guard_axioms tab_facts
#guard_axioms state_size

end ProverAsm.Bus.X64.Table.Prove.Msg
