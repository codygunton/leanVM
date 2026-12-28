module

public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb.Cuts
public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Walk
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Rt
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Rt
public meta import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Isa.ProgramNew
import Elf.X64.Sym.Cfg.EdgeFast

/-!
# A new root: the walks

From `NR` to `NC`; `malloc(464)` from `NC`, which returns to `NM`; from `NM` to `handle_alloc_error`
(`nrStop`) when it failed, else to `NB`, the block a region; from `NB`, the new root written (its
`parent` `0`, its length `1`, the middle entry, the old root and the right half its children), to the
key's entry `PG`, or to the panics `.LBB188_344` and `.LBB188_345`, which no run reaches. The edges'
checks, decided here (rule 14).
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Isa.ProgramNew

set_option Elab.async false

@[expose] public section

sym_walk wNR := run code jt ccuts NR.i NR.S

sym_walk wNC := run code jt ccuts NC.i NC.S

sym_walk wNM := run code jt ccuts NM.i NM.S

sym_walk wNB := run code jt ccuts NB.i NB.S

sym_walk wNS := run code jt [] nrStop stopS

/-- `NB → PG`: the new root, the height and the length one more, the root's copy in R15, the key's
entry's `Vec`. -/
def σNBG : List (Nat × Sym) :=
  [(69, .ptr 13 0), (70, .bin .add .W64 (.var 70) (.lit 1)), (71, .bin .add .W64 (.var 71) (.lit 1)),
    (73, .ptr 13 0), (85, .bin .add .W64 entS (.lit 96))]

/-- The new root's writes: the frame, the old root's and the right half's `parent` and
`parent_idx`, the new root. -/
def limNB : List (Nat × Nat × Nat) := [(0, 0, fsz), (11, 0, 368), (12, 0, 368), (13, 0, 464)]

theorem ok_NRC : edgeOk2 [] NR NC 13 wNR.S0 [(0, 0, fsz)] = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem ok_NCM : callOk2 [] [(.rax, 96)] [] NC NM 13 wNC.S0 [(0, 0, fsz)] [] [] = true := by
  decide +kernel
theorem ok_NMB : edgeOk2 [] NM NB 13 wNM.S0 [] = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem ok_NBG : edgeOk2 σNBG NB PG 11 wNB.S2 limNB = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)

theorem ww_NR : writesWithin wNR.S0 [(0, 0, fsz)] = true := by decide +kernel
theorem ww_NC : writesWithin wNC.S0 [(0, 0, fsz)] = true := by decide +kernel
theorem ww_NM : writesWithin wNM.S0 [] = true := by decide +kernel
theorem ww_NB : writesWithin wNB.S2 limNB = true := by decide +kernel

theorem rdi_NC : wNC.S0.reg .rdi = some (.lit 464) := by decide +kernel
theorem rsp_NC : wNC.S0.reg .rsp = some (.ptr 0 0) := by decide +kernel
theorem rsp_NS : wNM.S0.reg .rsp = some (.ptr 0 8) := by decide +kernel

theorem cov_NRC : (NR.dirty ++ [(0, 0, fsz)]).all (covered [] [] NR NC) = true := by decide +kernel
theorem cov_NCM : (NC.dirty ++ [(0, 0, fsz)]).all (covered [] [96] NC NM) = true := by decide +kernel
theorem cov_NMB : NM.dirty.all (covered [] [] NM NB) = true := by decide +kernel
theorem cov_NBG : (NB.dirty ++ [(0, 0, fsz)]).all (covered σNBG [] NB PG) = true := by decide +kernel

/-- The new root: `parent` `0`, the middle entry, length `1`, the old root and the right half its
edges. -/
theorem nb_par : ∀ t < 8, findWrite 13 (0 + t) wNB.S2.mem = some (.lit 0, t) := by decide +kernel
theorem nb_key : ∀ t < 8, findWrite 13 (8 + t) wNB.S2.mem = some (.var 94, t) := by decide +kernel
theorem nb_cap : ∀ t < 8, findWrite 13 (96 + t) wNB.S2.mem = some (.var 91, t) := by decide +kernel
theorem nb_ptr : ∀ t < 8, findWrite 13 (104 + t) wNB.S2.mem = some (.var 92, t) := by decide +kernel
theorem nb_vlen : ∀ t < 8, findWrite 13 (112 + t) wNB.S2.mem = some (.var 93, t) := by decide +kernel
theorem nb_len : ∀ t < 2, findWrite 13 (362 + t) wNB.S2.mem = some (.lit 1, t) := by decide +kernel
theorem nb_e0 : ∀ t < 8, findWrite 13 (368 + t) wNB.S2.mem = some (.ptr 11 0, t) := by decide +kernel
theorem nb_e1 : ∀ t < 8, findWrite 13 (376 + t) wNB.S2.mem = some (.ptr 12 0, t) := by decide +kernel
/-- The old root's and the right half's `parent` the new root, `parent_idx` `0` and `1`. -/
theorem nb_lp : ∀ t < 8, findWrite 11 (0 + t) wNB.S2.mem = some (.ptr 13 0, t) := by decide +kernel
theorem nb_lpi : ∀ t < 2, findWrite 11 (360 + t) wNB.S2.mem = some (.lit 0, t) := by decide +kernel
theorem nb_rp : ∀ t < 8, findWrite 12 (0 + t) wNB.S2.mem = some (.ptr 13 0, t) := by decide +kernel
theorem nb_rpi : ∀ t < 2, findWrite 12 (360 + t) wNB.S2.mem = some (.lit 1, t) := by decide +kernel
/-- Only those bytes of the old root and the right half. -/
theorem nb_lo : ∀ t < 368, (t < 8 ∨ (360 ≤ t ∧ t < 362)) ∨ findWrite 11 t wNB.S2.mem = none := by
  decide +kernel
theorem nb_ro : ∀ t < 368, (t < 8 ∨ (360 ≤ t ∧ t < 362)) ∨ findWrite 12 t wNB.S2.mem = none := by
  decide +kernel

end

end ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb
