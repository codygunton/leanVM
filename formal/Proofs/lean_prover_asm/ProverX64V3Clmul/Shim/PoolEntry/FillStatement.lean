module

public import ProverX64V3Clmul.Shim.PoolEntry.EntryStatement
public import ProverAsm.Layout.TableFill.Job
public import Bridge.ProverX64V3Clmul.Code.Witness.TableFill
public import Bridge.ProverX64V3Clmul.Code.Witness.TableFill2
public import Bridge.ProverX64V3Clmul.Code.Witness.TableFill3
public import Bridge.ProverX64V3Clmul.Code.Witness.TableFill4
public import Bridge.ProverX64V3Clmul.Code.Witness.TableFill5
public import Bridge.ProverX64V3Clmul.Code.Witness.Closure0Closure22
public import Bridge.ProverX64V3Clmul.Code.Witness.Closure0Closure23
public import Bridge.ProverX64V3Clmul.Code.Witness.Closure2Closure2
public import Bridge.ProverX64V3Clmul.Code.Witness.Closure0Closure24
public import Bridge.ProverX64V3Clmul.Code.Witness.Closure0Closure2
public import Bridge.ProverX64V3Clmul.Code.Verifier.FieldClmul
public import Bridge.ProverX64V3Clmul.Code.Field.F64Inv
public import Bridge.ProverX64V3Clmul.Code.Field.Gf264Frobenius

/-!
# The return of a table's fill, the statement

`P05TableFillReturn`: from `TableFillPre` and the pool's placement, a table's fill returns with the pool ready and placed, `IN_TASK` clear,
`TABLES` in place and each window its column, or it ends at a stop. `P05TableFillReturnWith X`: the same with one more fact `X` of the call.
-/

namespace Wave0.Runtime

open NativeRustcX64
open ProverAsm.Statement ProverAsm.Runtime ProverAsm.Statement.Commit.X64

@[expose] public section

/-- The five fills, the closures of their jobs and the callees of these. -/
def FillBodies : List (List Directive) :=
  [ProverX64V3Clmul.Witness.TableFill.code, ProverX64V3Clmul.Witness.TableFill2.code,
    ProverX64V3Clmul.Witness.TableFill3.code, ProverX64V3Clmul.Witness.TableFill4.code,
    ProverX64V3Clmul.Witness.TableFill5.code, ProverX64V3Clmul.Witness.Closure0Closure22.code,
    ProverX64V3Clmul.Witness.Closure0Closure23.code, ProverX64V3Clmul.Witness.Closure2Closure2.code,
    ProverX64V3Clmul.Witness.Closure0Closure24.code, ProverX64V3Clmul.Witness.Closure0Closure2.code,
    ProverX64V3Clmul.Verifier.FieldClmul.code, ProverX64V3Clmul.Field.F64Inv.code,
    ProverX64V3Clmul.Field.Gf264Frobenius.code]

open ProverAsm.Contract.Layout ProverAsm.Statement.Build.X64 in
/-- **The return of a table's fill**, from its entry with `Sf` bytes of stack, `Sd` for a claim. -/
def P05TableFillReturn [Host] (rt : Runtime) (S Sw Sf Sd : Nat) (cell tb : BitVec 64) (off : Nat) : Prop :=
  BodiesPlaced (RuntimeBodies ++ FillBodies) → RuntimeContracts rt S Sw tb cell off →
  S ≤ Sd → Sd ≤ Sw → S + 72464 ≤ Sf → 72464 + Sd + drainFrame ≤ Sf →
  MemSpecs rt rt.budget →
  ∀ v kind, (v, kind) ∈ tableKinds → ProverAsm.Layout.TableFill.FillClaimIn rt Sd kind →
  ∀ σ T p wp (sc : Scratches) a, sc.tbs 0 = tb → sc.off = off →
    SpecOrStop (Kraken.label! v.fill)
      (fun m => TableFillPre rt Sf σ T p wp cell tb sc kind a m ∧ PoolPlacement σ T p wp cell sc m.dmem)
      (fun m m' =>
        let ctx := reg m .rsi
        let cols := kind.fill (a.ctx kind) a.out
        ∃ σ' lines, DispatchPostAt rt Sf σ σ' p wp cell T sc
          (fun q => InRegions a.regions q ∨ InRange (ctx + 96#64) 8 q ∨
            InRange (addrOf gPowTablesLabel) 56 q ∨ InRegions (gPowBlocks m'.dmem) q)
          m.dmem lines m m' ∧
          PoolPlacement σ' T p wp cell { sc with lines := lines } m'.dmem ∧
          WordAt m'.dmem (tb + addrOf inTaskDtpoffLabel) 1 0 ∧ GPowTablesAt σ' m'.dmem ∧
          ProverAsm.Statement.Commit.UsizeAt m'.dmem (ctx + 96#64) kind.nCommittedColumns ∧
          ∀ i (h : i < a.windows.length), a.windows[i].2 = a.height →
            ProverAsm.Statement.Commit.KsAt m'.dmem a.windows[i].1 (cols.getD i #[]).toList)

open ProverAsm.Contract.Layout ProverAsm.Statement.Build.X64 in
/-- `P05TableFillReturn` with the fact `X` of the call beside its precondition. -/
def P05TableFillReturnWith [Host] (X : ProverAsm.Layout.TableFill.Call → Prop) (rt : Runtime) (S Sw Sf Sd : Nat) (cell tb : BitVec 64) (off : Nat) : Prop :=
  BodiesPlaced (RuntimeBodies ++ FillBodies) → RuntimeContracts rt S Sw tb cell off →
  S ≤ Sd → Sd ≤ Sw → S + 72464 ≤ Sf → 72464 + Sd + drainFrame ≤ Sf →
  MemSpecs rt rt.budget →
  ∀ v kind, (v, kind) ∈ tableKinds → ProverAsm.Layout.TableFill.FillClaimIn rt Sd kind →
  ∀ σ T p wp (sc : Scratches) a, sc.tbs 0 = tb → sc.off = off →
    SpecOrStop (Kraken.label! v.fill)
      (fun m => TableFillPre rt Sf σ T p wp cell tb sc kind a m ∧ PoolPlacement σ T p wp cell sc m.dmem ∧
        X ⟨rt, Sf, σ, T, p, wp, cell, tb, sc, kind, a, m, none⟩)
      (fun m m' =>
        let ctx := reg m .rsi
        let cols := kind.fill (a.ctx kind) a.out
        ∃ σ' lines, DispatchPostAt rt Sf σ σ' p wp cell T sc
          (fun q => InRegions a.regions q ∨ InRange (ctx + 96#64) 8 q ∨
            InRange (addrOf gPowTablesLabel) 56 q ∨ InRegions (gPowBlocks m'.dmem) q)
          m.dmem lines m m' ∧
          PoolPlacement σ' T p wp cell { sc with lines := lines } m'.dmem ∧
          WordAt m'.dmem (tb + addrOf inTaskDtpoffLabel) 1 0 ∧ GPowTablesAt σ' m'.dmem ∧
          ProverAsm.Statement.Commit.UsizeAt m'.dmem (ctx + 96#64) kind.nCommittedColumns ∧
          ∀ i (h : i < a.windows.length), a.windows[i].2 = a.height →
            ProverAsm.Statement.Commit.KsAt m'.dmem a.windows[i].1 (cols.getD i #[]).toList)

end

end Wave0.Runtime
