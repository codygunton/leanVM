module

public import ProverX64V3Clmul.Shim.PoolEntry.FillStatement
public import ProverAsm.Layout.TableFill.OfPre
import ProverX64V3Clmul.Shim.PoolEntry.FillPart
import ProverAsm.Layout.TableFill.Spec

/-!
# The return of a table's fill

- `fillClause_placed`: each table's fill meets its contract, from the placed code and the runtime's contracts.
- `p05_tableFillReturn_entry`, `p05_tableFillReturn_gap`: `P05TableFillReturn` with `Entry`, or with `FillGap`, as one more fact of the call.

`P05TableFillReturn` itself is not proved: that each call with its precondition has `FillGap` is not shown, nor refuted.
-/

namespace ProverX64V3Clmul.Shim.PoolEntry

open NativeRustcX64 Wave0.Runtime
open ProverAsm.Statement ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Layout.TableFill

set_option Elab.async false

public section

section
variable [Host] {rt : Runtime} {S Sw Sf Sd : Nat} {cell tb : BitVec 64} {off : Nat}

/-- **Each table's fill meets its contract**, at the stops of its claims, from the contracts that it uses. -/
theorem fillClause_of (hb : BodiesPlaced FillBodies) (hbS : rt.budget ≤ S) (hdr : DrainSpec rt Sd cell off) (hmc : MemcpySpec rt S) (htls : TlsGetAddrSpec rt S tb) (hplt : PltJmp "__tls_get_addr") (h1 : S ≤ Sd)
    (h3 : S + 72464 ≤ Sf) (h4 : 72464 + Sd + drainFrame ≤ Sf) (hm : MemSpecs rt rt.budget) {v : ProverAsm.Statement.Build.X64.TableVtable}
    {kind : ProverAsm.Model.Witness.Tables.TableKind} (hk : (v, kind) ∈ ProverAsm.Contract.Layout.tableKinds) {Stp : MachineState → Prop} (hD : FillClaimAt rt Sd kind Stp) :
    FillClauseAt rt Sf cell tb off v.fill kind Stp := by
  have pl : ∀ {c}, c ∈ FillBodies → ∃ k, NativeRustcX64.Placed c k := fun hc ↦ hb _ hc
  have hbud : rt.budget ≤ Sd + drainFrame := by omega
  have leR : ∀ {n}, n ≤ 72464 → S + n ≤ Sf := fun hn ↦ by omega
  have leD : ∀ {n}, n ≤ 72464 → n + Sd + drainFrame ≤ Sf := fun hn ↦ by omega
  obtain ⟨kS, hpS⟩ := pl (c := ProverX64V3Clmul.Witness.TableFill.code) (by simp [FillBodies])
  obtain ⟨kE, hpD⟩ := pl (c := ProverX64V3Clmul.Witness.TableFill2.code) (by simp [FillBodies])
  obtain ⟨kJ, hpJ⟩ := pl (c := ProverX64V3Clmul.Witness.TableFill3.code) (by simp [FillBodies])
  obtain ⟨kK, hpK⟩ := pl (c := ProverX64V3Clmul.Witness.TableFill4.code) (by simp [FillBodies])
  obtain ⟨kA, hpA⟩ := pl (c := ProverX64V3Clmul.Witness.TableFill5.code) (by simp [FillBodies])
  simp only [ProverAsm.Contract.Layout.tableKinds, ProverAsm.Statement.Build.X64.tableVtables, ProverAsm.Model.Witness.Tables.tables, List.zip_cons_cons,
    List.zip_nil_right, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hk
  rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Arith.arith_spec_at hpA (leR (by decide)) (leD (by decide)) hmc htls hplt hbud hm hD hdr
  · exact Arith.arith_spec_at hpA (leR (by decide)) (leD (by decide)) hmc htls hplt hbud hm hD hdr
  · exact Set.set_spec_at hpS (leR (n := 2352) (by decide)) (leD (n := 2352) (by decide)) htls hplt hbud hm hD hdr
  · exact Deref.deref_spec_at hpD (leR (n := 8176) (by decide)) (leD (n := 8176) (by decide)) hmc htls hplt hbud hm hD hdr
  · exact Jump.jump_spec_at hpJ (leR (n := 7664) (by decide)) (leD (n := 7664) (by decide)) hmc htls hplt hbud hm hD hdr
  · exact Keccak.keccak_spec_at hpK h3 h4 hmc htls hplt hbud hm hD hdr

/-- **Each table's fill meets its contract**, at the stops of its claims, from the runtime's contracts. -/
theorem fillClause_placed (hb : BodiesPlaced (RuntimeBodies ++ FillBodies)) (h : RuntimeContracts rt S Sw tb cell off) (h1 : S ≤ Sd) (h2 : Sd ≤ Sw)
    (h3 : S + 72464 ≤ Sf) (h4 : 72464 + Sd + drainFrame ≤ Sf) (hm : MemSpecs rt rt.budget) {v : ProverAsm.Statement.Build.X64.TableVtable}
    {kind : ProverAsm.Model.Witness.Tables.TableKind} (hk : (v, kind) ∈ ProverAsm.Contract.Layout.tableKinds) {Stp : MachineState → Prop} (hD : FillClaimAt rt Sd kind Stp) :
    FillClauseAt rt Sf cell tb off v.fill kind Stp :=
  fillClause_of (fun c hc ↦ hb c (List.mem_append_right _ hc)) h.1.1.1 (h.2.1 Sd h1 h2) h.1.2.2.1 h.1.2.2.2.2.2.2.2.2.2.2.2.2.1 h.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h1 h3 h4 hm hk hD

/-- **The return of a table's fill, with `Entry` at the call.** -/
theorem p05_tableFillReturn_entry : P05TableFillReturnWith Entry rt S Sw Sf Sd cell tb off := by
  intro hb h h1 h2 h3 h4 hm v kind hk hD σ T p wp sc a _ hoff m ⟨_, hP, hE⟩
  exact fillReturn_of_clause (fillClause_placed hb h h1 h2 h3 h4 hm hk hD.claimAt) σ T p wp sc a hoff inferInstance stopsOk_atStop m ⟨hE, hP⟩

/-- **The return of a table's fill, with `FillGap` at the call.** -/
theorem p05_tableFillReturn_gap : P05TableFillReturnWith FillGap rt S Sw Sf Sd cell tb off := by
  intro hb h h1 h2 h3 h4 hm v kind hk hD σ T p wp sc a _ hoff m ⟨hpre, hP, hg⟩
  exact fillReturn_of_clause (fillClause_placed hb h h1 h2 h3 h4 hm hk hD.claimAt) σ T p wp sc a hoff inferInstance stopsOk_atStop m ⟨entry_of_pre hpre hg, hP⟩

end

end

#guard_axioms p05_tableFillReturn_entry
#guard_axioms p05_tableFillReturn_gap

end ProverX64V3Clmul.Shim.PoolEntry
