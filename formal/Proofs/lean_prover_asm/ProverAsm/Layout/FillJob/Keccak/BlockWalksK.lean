module

public import ProverAsm.Layout.FillJob.Keccak.BlockWalksK0
public import ProverAsm.Layout.FillJob.Keccak.BlockWalksK1
public import ProverAsm.Layout.FillJob.Keccak.RowEnterDefs
public import ProverAsm.Keccak.X64.HashMany.CallFast
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Layout.FillJob.Keccak.RowCuts

/-!
# `KECCAK`'s block closure: the walks of the copy, the groups and `keccak_f`'s loop

One walk from `cC1`, `cR`, `cK` and `cKr` (the groups' cuts `cGr q`, `cM1 q` and `cA q` are `BlockWalksK0`'s, `q < 4`,
and `BlockWalksK1`'s); their edges (`edge_A_B_j`) and call edges (`call_A_B`), and the checks of their leaves the
steps
use (`Keccak.StepsGroups`). The checks are in the module of the walks, so the kernel reads the walks' states from this
module.
-/

namespace ProverAsm.Layout.FillJob.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Layout.FillJob.Block (pOf svKeep svIs)

set_option Elab.async false

@[expose] public section

sym_walk wC1 := run code jt cuts cC1.i cC1.S
sym_walk wR := run code jt cuts cR.i cR.S
sym_walk wK := run code jt cuts cK.i cK.S
sym_walk wKr := run code jt cuts cKr.i cKr.S

theorem edge_cC1_cR_0 : edgeOk2 (kσ cC1 cR wC1.S0) cC1 cR (pOf edgeCap cC1 cR) wC1.S0 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_cC1_cGr0_1 : edgeOk2 (kσ cC1 (cGr 0) wC1.S1) cC1 (cGr 0) (pOf edgeCap cC1
    (cGr 0)) wC1.S1 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_cR_cW_0 : edgeOk2 (kσ cR cW wR.S0) cR cW (pOf edgeCap cR cW) wR.S0 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_cR_cK_1 : edgeOk2 (kσ cR cK wR.S1) cR cK (pOf edgeCap cR cK) wR.S1 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_cKr_cK_0 : edgeOk2 (kσ cKr cK wKr.S0) cKr cK (pOf edgeCap cKr cK) wKr.S0 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_cKr_cW_1 : edgeOk2 (kσ cKr cW wKr.S1) cKr cW (pOf edgeCap cKr cW) wKr.S1 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem call_cK_cKr : callOk2 (cσ cRes cK cKr wK.S0) cRes [] cK cKr (pOf edgeCap cK cKr) wK.S0 dirtyAll
    [(0, 10000, 16400)] [] = true :=
  ProverAsm.Keccak.X64.HashMany.callOk2_of_callOkF (by decide +kernel)

/-! ## The copy's leaves and the groups' `memset` -/

/-- `cC1`'s leaves: to `cR` (no group) and to `cG 0`, R14 (and RBX to `cG 0`) `grSym`; neither writes. -/
theorem leaf_cC1 : wC1.S0.mem = [] ∧ svKeep (kσ cC1 cR wC1.S0) postKeep = true ∧
    svIs (kσ cC1 cR wC1.S0) [(114, grSym)] = true ∧ wC1.S1.mem = [] ∧
    svKeep (kσ cC1 (cGr 0) wC1.S1) postKeep = true ∧
    svIs (kσ cC1 (cGr 0) wC1.S1) [(101, grSym), (114, grSym)] = true := by
  decide +kernel

/-! ## The remaining states: `cR`, `keccak_f`'s loop -/

/-- `h - 32 t` and `nRows - 32 t` as the code sums them (ghost 1039 `-32 t`). -/
def kHS : Sym := .bin .add .W64 (.var 1039) (.var 1007)
def kRS : Sym := .bin .add .W64 (.var 1039) (.var 1117)
/-- The block's rows as `cR` computes them: `min 32 (min (h - 32 t) (nRows - 32 t))`. -/
def kNS : Sym :=
  .ite (.not (.cmp .ult .W64 (.ite (.cmp .ult .W64 kHS kRS) kHS kRS) (.lit 32))) (.lit 32) (.ite
      (.cmp .ult .W64 kHS kRS) kHS kRS)
/-- `200 (n mod 4)`, RBX at `keccak_f`'s loop's head. -/
def kRbx : Sym := .bin .mul .W64 (.bin .and .W32 kNS (.lit 3)) (.lit 200)
/-- The first state left, `9992 + 200 · 4 ⌊n/4⌋` from RSP (R14 `4 ⌊n/4⌋`). -/
def kRdi : Sym := .bin .add .W64 (.lit 9992) (.bin .add .W64 (.ptr 0 8) (.bin .mul .W64 (.var 114) (.lit 200)))
/-- `cR`'s test: `n mod 4` (the low byte of ghost 1006) is zero. -/
def rCond : SBool := .cmp .eq .W8 (.bin .and .W8 (.un (.bytes 0 1) .W64 (.var 1006)) (.lit 3)) (.lit 0)
/-- `cKr`'s test: RBX less 200 is not zero (another state). -/
def krCond : SBool := .not (.cmp .eq .W64 (.bin .add .W64 (.lit 18446744073709551416) (.var 101)) (.lit 0))

/-- **`cR`'s leaves**: no state left to the rows' head (row 0), else to `keccak_f`'s loop (`kRbx`, `kRdi`); neither
writes. -/
theorem leaf_cR : wR.S0.mem = [] ∧ svKeep (kσ cR cW wR.S0) postKeep = true ∧
    svIs (kσ cR cW wR.S0) [(50, .lit 0)] = true ∧
    wR.S1.mem = [] ∧ svKeep (kσ cR cK wR.S1) (postKeep ++ [114]) = true ∧
    svIs (kσ cR cK wR.S1) [(101, kRbx), (105, kRdi)] = true := by
  decide +kernel

/-- **`cK`'s leaf**: the call of `keccak_f` on RDI's state, to `cKr`, R14 RDI's plus 200, RBX kept. -/
theorem leaf_cK : wK.S0.reg .rdi = some (.var 105) ∧ wK.S0.reg .rsp = some (.ptr 0 0) ∧
    writesWithin wK.S0 [(0, 0, 8)] = true ∧ svKeep (cσ cRes cK cKr wK.S0) (postKeep ++ [101]) = true ∧
    svIs (cσ cRes cK cKr wK.S0) [(114, .bin .add .W64 (.var 105) (.lit 200))] = true := by
  decide +kernel

/-- **`cKr`'s leaves**: another state to `cK` (RDI R14's, RBX less 200), else to the rows' head (row 0); neither
writes. -/
theorem leaf_cKr : wKr.S0.mem = [] ∧ svKeep (kσ cKr cK wKr.S0) postKeep = true ∧
    svIs (kσ cKr cK wKr.S0) [(101, .bin .add .W64 (.lit 18446744073709551416) (.var 101)), (105, .var 114)] = true ∧
    wKr.S1.mem = [] ∧ svKeep (kσ cKr cW wKr.S1) postKeep = true ∧
    svIs (kσ cKr cW wKr.S1) [(50, .lit 0)] = true := by
  decide +kernel

/-- **The rows' head from `cR` and from `cKr`**: row 0, the addresses of its chunk header and of its trace row. -/
theorem enter_cR : svIs (kσ cR cW wR.S0) ((24, enRa) :: enG (enLd enRa) (.lit 0)) = true := by decide +kernel
theorem enter_cKr : svIs (kσ cKr cW wKr.S1) ((24, enRa) :: enG (enLd enRa) (.lit 0)) = true := by decide +kernel

/-- `cK`'s leaf writes only the callee's return slot. -/
theorem leaf_cK_ok : shape.frameOk true wK.S0 = true := Block.Shape.frameOk_of_F (by decide +kernel)

end

end ProverAsm.Layout.FillJob.Keccak
