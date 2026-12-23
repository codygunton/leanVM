module

public import ProverAsm.Bus.X64.Fams.Seg
public import ProverAsm.Bus.X64.Fams.Body.Defs
public import ProverAsm.Bus.X64.LayoutTables.Kit
public meta import ProverAsm.Bus.X64.Fams.Body.Defs
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Fams.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Bus.FoldAndMessageScalarClosure0

/-!
# `fold_and_message_scalar`'s task: a segment's rows

From a segment found (`sg`, `sg_step`): a gap's first row to fold (`fo`, `FoQ`), an identity run's
first element to write (`on`, `OQ`), or `slice_index_fail` (`AtStop`) when the gap's row has fewer
than four scalars. From an identity run's element (`on_step`): its next element, or the segment done
(`nx`).

The stage's elements are written in order: a gap's row `row` at the stage's element
`4 (row - 2 first)` (`fo`'s region 17, 96 bytes), an identity run's element `t - 128 index` at its
absolute element `t` (`on`'s region 17, 24 bytes: `F192::ONE`).
-/

namespace ProverAsm.Bus.X64.Fams

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products
open ProverAsm.Bus.X64.Products.Closure
open ProverAsm.Bus.X64.FoldWindow (gOf_keep gOf_lookup add_toNat Ahead)
open ProverAsm.Bus.X64.Coarsen (add64 sub64 eq64 ult64 and64)
open ProverAsm.Model.Gkr
open ProverX64V3Clmul.Bus.FoldAndMessageScalarClosure0

set_option Elab.async false

sym_walk wSg := run code jumpTargets cuts sg.i sg.S
sym_walk wOn := run code jumpTargets cuts on.i on.S

@[expose] public section

/-! ## The edges -/

/-- The edge from a segment to its identity run's first element. -/
def σSo : List (Nat × Sym) :=
  let t96 (x : Sym) : Sym := .bin .add .W64 (.bin .shl .W64 x (.lit 5)) (.bin .mul .W64 (.bin .shl .W64 x (.lit 5)) (.lit 2))
  [(49, t96 (.var 40)), (50, t96 (.var 51)), (52, .bin .add .W64 (.var 44) (t96 (.var 40)))]

/-- The edge from an identity element to the next. -/
def σOo : List (Nat × Sym) :=
  [(49, .bin .add .W64 (.lit 24) (.var 49)), (52, .bin .add .W64 (.var 44) (.bin .add .W64 (.lit 24) (.var 49)))]

/-- An identity element's writes: the local area's first 712 bytes, the element. -/
def limO : List (Nat × Nat × Nat) := [(7, 0, 712), (17, 0, 24)]

theorem eSf : edgeOk2 σSf sg fo 17 wSg.S4 limF = true := by decide +kernel
theorem eSo : edgeOk2 σSo sg on 17 wSg.S6 limF = true := by decide +kernel
theorem eOo : edgeOk2 σOo on on 17 wOn.S0 limO = true := by decide +kernel
theorem eOn : edgeOk2 σN on nx 17 wOn.S0 limO = true := by decide +kernel

/-- An identity element's words: `ONE`'s first two limbs from its label (region 6), then zero. -/
def oneW : List Sym := [.load 6 0 8, .load 6 8 8, .lit 0]

/-- The element stored at region 17, on the way to the next element and to `nx`. -/
theorem sOn : ((List.range 3).all fun j => (List.range 8).all fun t =>
    findWrite 17 (8 * j + t) wOn.S0.mem == some (oneW.getD j (.lit 0), t)) = true := by decide +kernel

/-- `fo`'s regions' kinds: the base regions, the row's output in the stage, its halves read. -/
def ksFo : List Kd := ksL 712 ++ [.stk 48 3120, .rd, .rd]

/-- `on`'s regions' kinds: the base regions, the element in the stage. -/
def ksOn : List Kd := ksL 712 ++ [.stk 48 3120]

theorem fo_kinds : kindsOk fo ksFo 17 = true := by decide +kernel
theorem on_kinds : kindsOk on ksOn 17 = true := by decide +kernel

end

end ProverAsm.Bus.X64.Fams
