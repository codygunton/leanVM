import ProverX64V3Clmul.Runtime.Threads.Pool.SiteKit
import ProverAsm.Bus.X64.Products.Two.VmsgOk
import ProverAsm.Bus.X64.Products.Two.RmsOk
import ProverAsm.Bus.X64.Products.Round.VerticalOk
import ProverAsm.Bus.X64.Products.Round.ScalarOk
import ProverAsm.Bus.X64.Products.Round.LastOk

/-!
# The dispatches of `gkr::prove_products_with`: their rows (threads, step 2)

Each of the five sites that `DispSite` proves is `SiteC.Plain`, and its row passes the row's checks (`SiteRow.Ok`, `SiteRow.KitSlotsOk`). So `siteAtOpen`, `poolAtOpen` and `site_dispatch` of
`Pool/SiteKit.lean` hold at each.
-/

namespace ProverAsm.Threads.Pool.SitesGkr

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.X64.DispSite ProverAsm.Threads.Pool
open ProverAsm.Bus.X64.Products.Two (vmsgSite rmsSite vmsgSite_ok rmsSite_ok)
open ProverAsm.Bus.X64.Products.Round.Disp (verticalSite scalarSite lastSite verticalSite_ok scalarSite_ok lastSite_ok)

theorem vmsg_plain : vmsgSite.Plain := ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem rms_plain : rmsSite.Plain := ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem vertical_plain : verticalSite.Plain := ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem scalar_plain : scalarSite.Plain := ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem last_plain : lastSite.Plain := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem vmsg_row : vmsgSite.row.Ok = true := by decide +kernel
theorem rms_row : rmsSite.row.Ok = true := by decide +kernel
theorem vertical_row : verticalSite.row.Ok = true := by decide +kernel
theorem scalar_row : scalarSite.row.Ok = true := by decide +kernel
theorem last_row : lastSite.row.Ok = true := by decide +kernel

/-- **The rows' kit checks.** -/
theorem kits : vmsgSite.row.KitSlotsOk = true ∧ rmsSite.row.KitSlotsOk = true ∧ verticalSite.row.KitSlotsOk = true ∧ scalarSite.row.KitSlotsOk = true ∧ lastSite.row.KitSlotsOk = true :=
  ⟨vmsg_plain.kit vmsgSite_ok, rms_plain.kit rmsSite_ok, vertical_plain.kit verticalSite_ok, scalar_plain.kit scalarSite_ok, last_plain.kit lastSite_ok⟩

end ProverAsm.Threads.Pool.SitesGkr

#guard_axioms ProverAsm.Threads.Pool.SitesGkr.kits
#guard_axioms ProverAsm.Threads.Pool.SitesGkr.vmsg_row
#guard_axioms ProverAsm.Threads.Pool.SitesGkr.rms_row
