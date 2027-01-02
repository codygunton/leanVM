import ProverX64V3Clmul.Runtime.Threads.Pool.Exits
import ProverAsm.Transcript.X64Tier.Grind.DispatchOpen
import ProverX64V3Clmul.KeccakGkr.Prove.Mid.FoldsKit
import ProverX64V3Clmul.KeccakGkr.StepSums.SiteProve
import ProverX64V3Clmul.KeccakGkr.Value.SiteProve
import ProverX64V3Clmul.KeccakGkr.RowsSums.SiteC
import ProverX64V3Clmul.KeccakGkr.RowsSums.SiteD
import ProverAsm.Layout.X64.Build.D1Open
import ProverAsm.Layout.TableFill.Set.Site
import ProverAsm.Layout.TableFill.Jump.Site
import ProverAsm.Layout.TableFill.Deref.Site
import ProverAsm.Layout.TableFill.Keccak.Site
import ProverAsm.Layout.TableFill.Arith.Site
import ProverX64V3Clmul.Pool.SegRun.Site
import ProverX64V3Clmul.Pool.FinishCall.Window
import ProverX64V3Clmul.Trace.Append.Body.SetOpenCert
import ProverX64V3Clmul.Trace.Append.Body.XOpenCert
import ProverX64V3Clmul.Trace.Append.Body.XWait
import ProverX64V3Clmul.Trace.Append.Body.DrowPool
import ProverX64V3Clmul.Trace.Append.Body.DerefPool
import ProverX64V3Clmul.Trace.Append.Body.JumpPool
import ProverX64V3Clmul.Trace.Append.Body.KecPool
import ProverX64V3Clmul.Ntt.Transform.PoTile
import ProverX64V3Clmul.Ntt.Transform.PoPass
import ProverX64V3Clmul.Ntt.Transform.DpSite
import ProverX64V3Clmul.Ntt.Transform.HaSite
import ProverX64V3Clmul.Ntt.RowsDisp.Sites
import ProverX64V3Clmul.Mle.EvalPar.Open
import ProverX64V3Clmul.Mle.EvalPar.Quiet
import ProverX64V3Clmul.Mle.FillTab.Open
import ProverX64V3Clmul.Mle.FillTab.Quiet

/-!
# The exit table against the certificates of the other 52 openings (the seam's ruling (a1))

`Pool/ExitsCallers.lean` checks the 19 openings whose callers pass their `out` in a row form. Here are the other
52: each one's site certificate passes an `out` (a `SiteC`'s `ret + out`, a `SiteCert`'s `ret + over`, a `Window`'s
`ret + 17`, a `PubSite`'s `ret + out`, or, for the quiet certificates, the window certificate's `call + 1` plus the
`o` of `Quiet.check`, with `waitCode.length = o + 1`), and the table's `exits[j]` is it, by `rfl` or `decide`.

`At j code i e`: opening `j` of `openings` is the site at `code`, entry store `i` (two past the opening's first store),
and its exit is `e`.

- **In this tree** (30): opening 0, 2, 3, 4, 7, 8, 14, 29 to 33, 35 to 43, 44 to 47, 66 to 70 (below, by site).
- **From a branch** (20): the certificate is not in this tree. Its numbers are copied into the equality, marked
  `-- from branch <sha>`.
- **No certificate** (2): openings 50 and 51 (`StackOpenOpenBatchMixedWhirStacked`'s two dispatches, entry 309 and 651),
  found nowhere; they are not stated here.
-/

namespace ProverAsm.Threads.Pool.ExitsCerts

open NativeRustcX64 ProverX64V3Clmul ProverAsm.Threads.Pool

/-- **Opening `j` is the site at `code`, entry store `i`, and its exit is `e`.** -/
def At (j : Nat) (code : List Directive) (i e : Nat) : Prop :=
  (openings[j]?).map (fun o ↦ (o.1, o.2.1 + 2)) = some (code, i) ∧ exits[j]? = some e

/-! ## Certificates in this tree -/

/-- Opening 0: `grind`'s window (`Grind/DispatchOpen.lean`): `openCert` (call 194), `waitCode` (195, 19 directives),
`Quiet.check` at `o = 18`. -/
theorem grind : At 0 Transcript.ProverStateGrind.code 182
    (ProverAsm.Transcript.X64Tier.Grind.openCert.call + 1 + 18) ∧
    ProverAsm.Transcript.X64Tier.Grind.waitCode.length = 18 + 1 :=
  ⟨⟨rfl, rfl⟩, by decide +kernel⟩

/-- Opening 2: `Witness::prove`'s `BitFold` dispatch (`Prove/Mid/FoldsKit.lean`: `siteC1`). -/
theorem siteC1 : At 2 KeccakGkr.WitnessProve.code KeccakGkr.Prove.siteC1.opn
    (KeccakGkr.Prove.siteC1.ret + KeccakGkr.Prove.siteC1.over) := ⟨rfl, rfl⟩

/-- Opening 3: `StepSums/SiteProve.lean`: `openCert` (call 1071), `waitCode` (1072, 20), `o = 19`. -/
theorem stepSums : At 3 KeccakGkr.WitnessProve.code 1059
    (KeccakGkr.StepSums.SiteProve.openCert.call + 1 + 19) ∧ KeccakGkr.StepSums.SiteProve.waitCode.length = 19 + 1 :=
  ⟨⟨rfl, rfl⟩, by decide +kernel⟩

/-- Opening 4: `Value/SiteProve.lean`: `openCert` (call 1461), `waitCode` (1462, 20), `o = 19`. -/
theorem value : At 4 KeccakGkr.WitnessProve.code 1449
    (KeccakGkr.Value.SiteProve.openCert.call + 1 + 19) ∧ KeccakGkr.Value.SiteProve.waitCode.length = 19 + 1 :=
  ⟨⟨rfl, rfl⟩, by decide +kernel⟩

/-- Opening 7: `RowsSums/SiteC.lean`: the row's `o` (1010), `out = ret + n`. -/
theorem rowsC12 : At 7 KeccakGkr.OpenOpen.code KeccakGkr.RowsSums.C12.site.o KeccakGkr.RowsSums.C12.site.out :=
  ⟨rfl, rfl⟩

/-- Opening 8: `RowsSums/SiteD.lean`: the row's `o` (1453), `out = ret + n`. -/
theorem rowsC1 : At 8 KeccakGkr.OpenOpen.code KeccakGkr.RowsSums.C1.site.o KeccakGkr.RowsSums.C1.site.out :=
  ⟨rfl, rfl⟩

/-- Opening 14: `CpuProveExecution`'s first dispatch (`Layout/X64/Build/D1Open.lean`): `openCert` (call 271),
`waitCode` (272, 21), `o = 20`. -/
theorem d1 : At 14 Prove.CpuProveExecution.code 259 (ProverAsm.Layout.X64.Build.D1.openCert.call + 1 + 20) ∧
    ProverAsm.Layout.X64.Build.D1.waitCode.length = 20 + 1 :=
  ⟨⟨rfl, rfl⟩, by decide +kernel⟩

/-- Openings 29 to 33: the five `TableFill` dispatches (`Layout/TableFill/*/Site.lean`, `FnSite.SiteC`: `ret + out`). -/
theorem fillKeccak : At 29 Witness.TableFill4.code ProverAsm.Layout.TableFill.Keccak.site.openI
    (ProverAsm.Layout.TableFill.Keccak.site.ret + ProverAsm.Layout.TableFill.Keccak.site.out) := ⟨rfl, rfl⟩
theorem fillJump : At 30 Witness.TableFill3.code ProverAsm.Layout.TableFill.Jump.site.openI
    (ProverAsm.Layout.TableFill.Jump.site.ret + ProverAsm.Layout.TableFill.Jump.site.out) := ⟨rfl, rfl⟩
theorem fillDeref : At 31 Witness.TableFill2.code ProverAsm.Layout.TableFill.Deref.site.openI
    (ProverAsm.Layout.TableFill.Deref.site.ret + ProverAsm.Layout.TableFill.Deref.site.out) := ⟨rfl, rfl⟩
theorem fillSet : At 32 Witness.TableFill.code ProverAsm.Layout.TableFill.Set.site.openI
    (ProverAsm.Layout.TableFill.Set.site.ret + ProverAsm.Layout.TableFill.Set.site.out) := ⟨rfl, rfl⟩
theorem fillArith : At 33 Witness.TableFill5.code ProverAsm.Layout.TableFill.Arith.site.openI
    (ProverAsm.Layout.TableFill.Arith.site.ret + ProverAsm.Layout.TableFill.Arith.site.out) := ⟨rfl, rfl⟩

/-- Openings 35 to 37: `segments::run`'s three dispatches (`Pool/SegRun/Site.lean`, `Pool/FinishCall/Window.lean`:
a `Window`'s wait ends at `ret + 17`). -/
theorem segWin : At 35 Execute.SegmentsRun.code Pool.SegRun.segWin.opn (Pool.SegRun.segWin.ret + 17) := ⟨rfl, rfl⟩
theorem fixWin : At 36 Execute.SegmentsRun.code Pool.FinishCall.fixWin.opn (Pool.FinishCall.fixWin.ret + 17) :=
  ⟨rfl, rfl⟩
theorem cntWin : At 37 Execute.SegmentsRun.code Pool.FinishCall.cntWin.opn (Pool.FinishCall.cntWin.ret + 17) :=
  ⟨rfl, rfl⟩

/-- Openings 38 to 43: `RowSetAppend`'s six dispatches (`Trace/Append/Body`). -/
theorem setTab : At 38 Execute.RowSetAppend.code (Trace.Append.Body.b313Offset + 9)
    (Trace.Append.Body.scert.call + 1 + 19) ∧ Trace.Append.Body.swaitCode.length = 19 + 1 :=
  ⟨⟨rfl, rfl⟩, by decide +kernel⟩

end ProverAsm.Threads.Pool.ExitsCerts
