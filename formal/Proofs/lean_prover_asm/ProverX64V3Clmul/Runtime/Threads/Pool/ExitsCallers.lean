import ProverX64V3Clmul.Runtime.Threads.Pool.Exits
import ProverX64V3Clmul.Runtime.Threads.Pool.WindowThm
import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.SiteCode
import ProverX64V3Clmul.Whir.FoldLsbFn.Site
import ProverAsm.Whir.Open.Blocks.Site
import ProverAsm.Layout.X64.Build.Disp.Site3
import ProverAsm.Layout.X64.Build.Disp.Sites
import ProverAsm.Bus.X64.Balance.Leaves.Code
import ProverAsm.Bus.X64.Table.Prove.Disp.Sites
import ProverAsm.Bus.X64.Products.Two.MsgSites
import ProverAsm.Bus.X64.Products.Round.Sites
import ProverAsm.Witness.X64.FromCommitted.Pooled.Code
import ProverX64V3Clmul.KeccakGkr.ProveLayer.PartSite

/-!
# The exit table against today's callers (the seam's ruling (a1))

For each site whose `out` today's callers pass in a row form (`DispSite.SiteC`: `ret + out`; `DispKit.SiteCert`:
`ret + over`; `SiteRow.out`), the opening `j` of `openings` is the site's (same code, entry store two past the
opening's first store), and the table's exit `exits[j]` is the caller's `out`. Each by `rfl`.
-/

namespace ProverAsm.Threads.Pool.ExitsCallers

open NativeRustcX64 ProverAsm.Threads.Pool ProverAsm.Runtime.X64.DispSite

/-- **Opening `j` is the site at `code`, entry store `i`, and its exit is `e`.** -/
def At (j : Nat) (code : List Directive) (i e : Nat) : Prop :=
  (openings[j]?).map (fun o ↦ (o.1, o.2.1 + 2)) = some (code, i) ∧ exits[j]? = some e

theorem planJob : At 34 ProverX64V3Clmul.Execute.ExecOnce.PlanJob.site.code
    ProverX64V3Clmul.Execute.ExecOnce.PlanJob.site.openI
    (ProverX64V3Clmul.Execute.ExecOnce.PlanJob.site.ret + ProverX64V3Clmul.Execute.ExecOnce.PlanJob.site.out) :=
  ⟨rfl, rfl⟩
theorem foldLsb : At 64 ProverX64V3Clmul.Whir.FoldLsbFn.site.code ProverX64V3Clmul.Whir.FoldLsbFn.site.openI
    (ProverX64V3Clmul.Whir.FoldLsbFn.site.ret + ProverX64V3Clmul.Whir.FoldLsbFn.site.out) := ⟨rfl, rfl⟩
theorem blocks : At 52 ProverAsm.Whir.Open.Blocks.site.code ProverAsm.Whir.Open.Blocks.site.openI
    (ProverAsm.Whir.Open.Blocks.site.ret + ProverAsm.Whir.Open.Blocks.site.out) := ⟨rfl, rfl⟩
theorem site2 : At 15 ProverAsm.Layout.X64.Build.Disp.site2.code ProverAsm.Layout.X64.Build.Disp.site2.openI
    (ProverAsm.Layout.X64.Build.Disp.site2.ret + ProverAsm.Layout.X64.Build.Disp.site2.out) := ⟨rfl, rfl⟩
theorem site3 : At 16 ProverAsm.Layout.X64.Build.Disp.site3.code ProverAsm.Layout.X64.Build.Disp.site3.openI
    (ProverAsm.Layout.X64.Build.Disp.site3.ret + ProverAsm.Layout.X64.Build.Disp.site3.out) := ⟨rfl, rfl⟩
theorem site4 : At 17 ProverAsm.Layout.X64.Build.Disp.site4.code ProverAsm.Layout.X64.Build.Disp.site4.openI
    (ProverAsm.Layout.X64.Build.Disp.site4.ret + ProverAsm.Layout.X64.Build.Disp.site4.out) := ⟨rfl, rfl⟩
theorem site5 : At 18 ProverAsm.Layout.X64.Build.Disp.site5.code ProverAsm.Layout.X64.Build.Disp.site5.openI
    (ProverAsm.Layout.X64.Build.Disp.site5.ret + ProverAsm.Layout.X64.Build.Disp.site5.out) := ⟨rfl, rfl⟩
theorem leaves : At 19 ProverAsm.Bus.X64.Balance.Leaves.site.code ProverAsm.Bus.X64.Balance.Leaves.site.openI
    (ProverAsm.Bus.X64.Balance.Leaves.site.ret + ProverAsm.Bus.X64.Balance.Leaves.site.out) := ⟨rfl, rfl⟩
theorem fold : At 21 ProverAsm.Bus.X64.Table.Prove.Disp.foldSite.code ProverAsm.Bus.X64.Table.Prove.Disp.foldSite.openI
    (ProverAsm.Bus.X64.Table.Prove.Disp.foldSite.ret + ProverAsm.Bus.X64.Table.Prove.Disp.foldSite.out) := ⟨rfl, rfl⟩
theorem evals : At 22 ProverAsm.Bus.X64.Table.Prove.Disp.evalsSite.code
    ProverAsm.Bus.X64.Table.Prove.Disp.evalsSite.openI
    (ProverAsm.Bus.X64.Table.Prove.Disp.evalsSite.ret + ProverAsm.Bus.X64.Table.Prove.Disp.evalsSite.out) :=
  ⟨rfl, rfl⟩
theorem vmsg : At 24 ProverAsm.Bus.X64.Products.Two.vmsgSite.code ProverAsm.Bus.X64.Products.Two.vmsgSite.openI
    (ProverAsm.Bus.X64.Products.Two.vmsgSite.ret + ProverAsm.Bus.X64.Products.Two.vmsgSite.out) := ⟨rfl, rfl⟩
theorem rms : At 25 ProverAsm.Bus.X64.Products.Two.rmsSite.code ProverAsm.Bus.X64.Products.Two.rmsSite.openI
    (ProverAsm.Bus.X64.Products.Two.rmsSite.ret + ProverAsm.Bus.X64.Products.Two.rmsSite.out) := ⟨rfl, rfl⟩
theorem last : At 26 ProverAsm.Bus.X64.Products.Round.Disp.lastSite.code
    ProverAsm.Bus.X64.Products.Round.Disp.lastSite.openI
    (ProverAsm.Bus.X64.Products.Round.Disp.lastSite.ret + ProverAsm.Bus.X64.Products.Round.Disp.lastSite.out) :=
  ⟨rfl, rfl⟩
theorem scalar : At 27 ProverAsm.Bus.X64.Products.Round.Disp.scalarSite.code
    ProverAsm.Bus.X64.Products.Round.Disp.scalarSite.openI
    (ProverAsm.Bus.X64.Products.Round.Disp.scalarSite.ret + ProverAsm.Bus.X64.Products.Round.Disp.scalarSite.out) :=
  ⟨rfl, rfl⟩
theorem vertical : At 28 ProverAsm.Bus.X64.Products.Round.Disp.verticalSite.code
    ProverAsm.Bus.X64.Products.Round.Disp.verticalSite.openI
    (ProverAsm.Bus.X64.Products.Round.Disp.verticalSite.ret +
      ProverAsm.Bus.X64.Products.Round.Disp.verticalSite.out) := ⟨rfl, rfl⟩
theorem pooled : At 1 ProverAsm.Witness.X64.FromCommitted.Pooled.site.code
    ProverAsm.Witness.X64.FromCommitted.Pooled.site.openI
    (ProverAsm.Witness.X64.FromCommitted.Pooled.site.ret + ProverAsm.Witness.X64.FromCommitted.Pooled.site.out) :=
  ⟨rfl, rfl⟩
theorem part : At 10 ProverX64V3Clmul.KeccakGkr.ProverProveLayer.code ProverX64V3Clmul.KeccakGkr.ProveLayer.partC.opn
    (ProverX64V3Clmul.KeccakGkr.ProveLayer.partC.ret + ProverX64V3Clmul.KeccakGkr.ProveLayer.partC.over) := ⟨rfl, rfl⟩
theorem repl : At 48 replRow.code replRow.o replRow.out := ⟨rfl, rfl⟩
theorem sums : At 6 sumsRow.code sumsRow.o sumsRow.out := ⟨rfl, rfl⟩

end ProverAsm.Threads.Pool.ExitsCallers
