module

public import ProverX64V3Clmul.Shim.PoolEntry.FillStatement
public import ProverAsm.Layout.TableFill.OfPre
import ProverX64V3Clmul.Shim.PoolEntry.FillPart
import ProverAsm.Layout.TableFill.Spec

/-!
# The return of a table's fill

- `fillClause_placed`: each table's fill meets its contract, from the placed code and the runtime's contracts.
- `p05_tableFillReturn_entry`, `p05_tableFillReturn_gap`: `P05TableFillReturn` with `Entry`, or with `FillGap`, as one more fact of the call.
- `p05_tableFillReturn_of`: `P05TableFillReturn` itself, if each call that meets its precondition has `FillGap`.
-/

namespace ProverX64V3Clmul.Shim.PoolEntry

open NativeRustcX64 Wave0.Runtime
open ProverAsm.Statement ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Layout (TableFillPre)
open ProverAsm.Layout.TableFill

set_option Elab.async false

public section

section
variable [Host] {rt : Runtime} {S Sw Sf Sd : Nat} {cell tb : BitVec 64} {off : Nat}

/-- **Each table's fill meets its contract.** -/
theorem fillClause_placed (hb : BodiesPlaced (RuntimeBodies ++ FillBodies)) (h : RuntimeContracts rt S Sw tb cell off) (h1 : S ≤ Sd) (h2 : Sd ≤ Sw)
    (h3 : S + 72464 ≤ Sf) (h4 : 72464 + Sd + drainFrame ≤ Sf) (hm : MemSpecs rt.budget) {v : ProverAsm.Statement.Build.X64.TableVtable}
    {kind : ProverAsm.Model.Witness.Tables.TableKind} (hk : (v, kind) ∈ ProverAsm.Contract.Layout.tableKinds) (hD : FillClaimAt rt Sd kind AtStop) :
    FillClauseAt rt Sf cell tb off v.fill kind AtStop := by
  have pl : ∀ {c}, c ∈ FillBodies → ∃ k, NativeRustcX64.Placed c k := fun hc ↦ hb _ (List.mem_append_right _ hc)
  have hbud : rt.budget ≤ Sd + drainFrame := by have := h.1.1.1; omega
  have hdr := h.2.1 Sd h1 h2
  have hmc := h.1.2.2.1
  have htls : TlsGetAddrSpec rt S tb := h.1.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hplt : PltJmp "__tls_get_addr" := h.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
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

/-- **The return of a table's fill, with `Entry` at the call.** -/
theorem p05_tableFillReturn_entry : P05TableFillReturnWith Entry rt S Sw Sf Sd cell tb off := by
  intro hb h h1 h2 h3 h4 hm v kind hk hD σ T p wp sc a _ hoff m ⟨_, hP, hE⟩
  exact fillReturn_of_clause (fillClause_placed hb h h1 h2 h3 h4 hm hk hD.claimAt) σ T p wp sc a hoff m ⟨hE, hP⟩

/-- **The return of a table's fill, with `FillGap` at the call.** -/
theorem p05_tableFillReturn_gap : P05TableFillReturnWith FillGap rt S Sw Sf Sd cell tb off := by
  intro hb h h1 h2 h3 h4 hm v kind hk hD σ T p wp sc a _ hoff m ⟨hpre, hP, hg⟩
  exact fillReturn_of_clause (fillClause_placed hb h h1 h2 h3 h4 hm hk hD.claimAt) σ T p wp sc a hoff m ⟨entry_of_pre hpre hg, hP⟩

/-- **The return of a table's fill, if each call has `FillGap`.** -/
theorem p05_tableFillReturn_of
    (hgap : ∀ σ T p wp (sc : Scratches) kind a m, sc.tbs 0 = tb → sc.off = off →
      TableFillPre rt Sf σ T p wp cell tb sc kind a m → PoolPlacement σ T p wp cell sc m.dmem →
      FillGap ⟨rt, Sf, σ, T, p, wp, cell, tb, sc, kind, a, m, none⟩) :
    P05TableFillReturn rt S Sw Sf Sd cell tb off :=
  fun hb h h1 h2 h3 h4 hm v kind hk hD σ T p wp sc a ht hoff m ⟨hpre, hP⟩ ↦
    p05_tableFillReturn_gap hb h h1 h2 h3 h4 hm v kind hk hD σ T p wp sc a ht hoff m
      ⟨hpre, hP, hgap σ T p wp sc kind a m ht hoff hpre hP⟩

end

end

#guard_axioms p05_tableFillReturn_entry
#guard_axioms p05_tableFillReturn_gap
#guard_axioms p05_tableFillReturn_of

end ProverX64V3Clmul.Shim.PoolEntry
