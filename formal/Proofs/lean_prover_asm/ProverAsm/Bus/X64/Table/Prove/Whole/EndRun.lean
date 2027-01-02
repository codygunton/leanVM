module

public import ProverAsm.Bus.X64.Table.Prove.CutState
import ProverAsm.Bus.X64.Table.Prove.Driver
import ProverAsm.Bus.X64.Table.Prove.Sizes
import ProverAsm.Bus.X64.Table.Prove.Send.Model
import ProverAsm.Contract.Bus.Equiv
import ProverAsm.Model.Bus.Stages
import ProverAsm.Heavy

/-!
# The transcript at the end of `table_sumcheck::prove`

`end_run`: with all values sent, the run is the specification's whole sumcheck, and each table's values are those of its input's columns at the point.
-/

namespace ProverAsm.Bus.X64.Table.Prove

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Bus ProverAsm.Contract.Prove.Cut ProverAsm.Model.Table
open ProverAsm.Statement.Transcript (observed)
open ProverAsm.Bus.X64.Table.Prove.Send (run_sendList sent_parts)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover

set_option Elab.async false

public section
variable [Kraken.Labels] {c : TCall} {d : Driver} {sp : Sponge} {bytes : List UInt8}

/-- **Table `i`'s values** after the rounds, at the driver's point. -/
theorem claim_of (he : Entry c) {sp1 : Sponge} {b1 : List UInt8} (h : transcriptRun (driverAt c.a c.a.n) c.a.ps.sponge = some (d, sp1, b1)) {i : Nat} (hi : i < 6) :
    evalsAt d i = (tableClaim d.chi (c.a.ts.getD i default)).2 ∧ (d.tables.getD i default).tau = (c.a.ts.getD i default).tau := by
  obtain ⟨st, hR⟩ := he.rel le_rfl h
  have h6 := he.pre.2.2.2.2.2.1
  have e1 : (d.tables.getD i default).tau = (c.a.ts.getD i default).tau := by
    refine (hR.table i hi).tau.trans ?_
    show (c.a.ts.map (·.tau)).getD i 0 = _
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    rfl
  have e2 : (d.tables.getD i default).cols = (c.a.ts.getD i default).cols.map List.toArray := (hR.table i hi).cols
  refine ⟨?_, e1⟩
  rw [evalsAt, evalsOf, e1, e2, List.map_map]
  rfl

/-- **The whole sumcheck.** -/
theorem end_run (he : Entry c) (h : transcriptRun (sentAt c.a 6 0) c.a.ps.sponge = some (d, sp, bytes)) :
    transcriptRun (tableSumcheckA c.a.zeta c.a.ts) c.a.ps.sponge = some ((d.chi, c.a.ts.flatMap fun t ↦ (tableClaim d.chi t).2), sp, bytes) ∧
      ∀ i < 6, evalsAt d i = (tableClaim d.chi (c.a.ts.getD i default)).2 ∧ (d.tables.getD i default).tau = (c.a.ts.getD i default).tau := by
  obtain ⟨sp1, b1, h1, h2, h3⟩ := sent_parts.mp h
  have hcl := fun i hi ↦ claim_of he h1 (i := i) hi
  have h6 := he.pre.2.2.2.2.2.1
  have hlen := (he.sizes le_rfl h1).1
  have hfl : d.tables.flatMap (evalsOf d.chi) = c.a.ts.flatMap fun t ↦ (tableClaim d.chi t).2 := by
    rw [List.flatMap_def, List.flatMap_def]
    refine congrArg List.flatten (List.ext_getElem (by rw [List.length_map, List.length_map, hlen, h6]) fun i a b ↦ ?_)
    rw [List.length_map] at a b
    have := (hcl i (by omega)).1
    rw [evalsAt, List.getD_eq_getElem _ _ a, List.getD_eq_getElem _ _ b] at this
    rw [List.getElem_map, List.getElem_map]
    exact this
  rw [List.take_of_length_le hlen.le, List.take_zero, List.append_nil, hfl] at h2 h3
  refine ⟨?_, hcl⟩
  have hshape := fun t ht ↦ (he.pre.2.2.2.2.2.2.2.2.1 t ht).2.2
  have hn := he.pre.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hS, hI⟩ := setupOf_ok c.a.zeta c.a.ts h6 hshape hn
  obtain ⟨x, hx, e⟩ := driverAt_run h6 hshape hn le_rfl h1 (fun d ↦ (d.chi, d.tables.flatMap (evalsOf d.chi))) (fun x ↦ (x.1.reverse, tableEvals x.2)) fun d' st cs hR hc ↦ by
    have hc : d'.chi = cs.reverse := by rw [hc, Nat.sub_self]; rfl
    exact Prod.ext hc (claims_eq hS (Nat.sub_self c.a.n ▸ hR))
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  show transcriptRun ((specAt c.a c.a.n).bind fun r ↦ (Script.sendList (tableEvals r.2)).bind fun _ ↦ .ret (r.1.reverse, tableEvals r.2)) _ = _
  rw [transcriptRun_bind, hx, Option.bind_some, transcriptRun_bind, run_sendList]
  simp only [transcriptRun, Option.bind_some, Option.map_some, List.append_nil]
  rw [← e1, ← e2, hfl, h2, h3]

end

#guard_axioms end_run

end ProverAsm.Bus.X64.Table.Prove
