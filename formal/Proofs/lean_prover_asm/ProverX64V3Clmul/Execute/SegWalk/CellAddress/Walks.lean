module

public import ProverX64V3Clmul.Execute.SegWalk.CellAddress.Cuts
public meta import ProverX64V3Clmul.Execute.SegWalk.CellAddress.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.Call2
public import ProverX64V3Clmul.Field.Inv.Ops
public meta import ProverX64V3Clmul.Field.Inv.Ops

/-!
# `walk::<Segment>`'s `CellAddress` handler (x86-64): the walks from the cuts (`CellAddress.Cuts`)

Each walk's leaf state is a definition of this module (`sym_walk`), so the edges' checks are here,
one lemma per leaf at a cut or call (`ok_*`). A leaf whose condition the precondition excludes (the
`Ok` niche of `ExecError::new`'s result) and a call of `expect_failed` (a stop entry) need none.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.CellAddress

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsSegment

set_option Elab.async false

sym_walk wEntry := run code jt cuts entry.i entry.S

sym_walk wAfterErr := run code jt (cuts ++ [820]) afterErr.i afterErr.S

sym_walk wCov := run code jt cuts cov.i cov.S

sym_walk wPw := run code jt cuts pw.i pw.S

sym_walk wAfterErr2 := run code jt (cuts ++ [1453]) afterErr2.i afterErr2.S

@[expose] public section

/-- A leaf's register, as a substitution's value. -/
def regOf (S : SState) (r : Reg64) : Sym := (S.reg r).getD (.lit 0)

/-- The entry's leaf to the power, the table not covering `c`: the power `1`. -/
def σOne : List (Nat × Sym) := [(41, .lit 1)]

/-- The stride's and the first power's addresses, the new regions' ghosts at the cover test's
edge. -/
def σCov : List (Nat × Sym) := covAliases.mapIdx fun j q ↦ (24 + j, q.1)

/-- The product's leaf to the power: R14. -/
def σPow (S : SState) : List (Nat × Sym) := [(41, regOf S .r14)]





/-- `ExecError::new`'s calls: the return slot and the fault's tag; the error's 104 bytes; its
first 16 bytes the results. -/
def limErr : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 536, 540)]
def climErr : List (Nat × Nat × Nat) := [(0, 200, 304)]
def resErr : List (Nat × Nat × Nat) := [(0, 200, 40), (0, 208, 42)]


/-- The table not covering `c`: the abandoned flag. -/
def limAbandon : List (Nat × Nat × Nat) := [(1, 264, 265)]






end

/-! ## The edges -/

public section

theorem ok_entryPw : edgeOk2 σOne entry pw 5 wEntry.S0 limAbandon = true ∧
    (entry.dirty ++ limAbandon).all (covered σOne [] entry pw) = true := by decide +kernel

theorem ok_entryCov : edgeOk2 σCov entry cov 5 wEntry.S1 limAbandon = true ∧
    (entry.dirty ++ limAbandon).all (covered σCov [] entry cov) = true := by decide +kernel

theorem ok_entryErr : callOk2 [] [] resErr entry afterErr 5 wEntry.S2 limErr climErr [] = true ∧
    writesWithin wEntry.S2 limErr = true ∧
    (entry.dirty ++ limErr ++ climErr).all (covered [] (exOf [] resErr) entry afterErr) = true ∧
    wEntry.S2.reg .rsp = some (.ptr 0 0) ∧ wEntry.S2.reg .rdi = some (.ptr 0 200) ∧
    wEntry.S2.reg .rcx = some (.ptr 0 536) ∧ wEntry.S2.reg .rsi = some (.var 31) ∧
    wEntry.S2.reg .rdx = some (.un (.bytes 0 4) .W64 (.var 32)) := by decide +kernel

theorem ok_errExit : edgeOk2 [] afterErr exitErr 5 wAfterErr.S0 [] = true ∧
    afterErr.dirty.all (covered [] [] afterErr exitErr) = true := by decide +kernel

theorem ok_covPw : edgeOk2 (σPow wCov.S0) cov pw 5 wCov.S0 [] = true ∧
    cov.dirty.all (covered (σPow wCov.S0) [] cov pw) = true := by decide +kernel

theorem ok_pwErr :
    callOk2 [] [] resErr pw afterErr2 5 wPw.S1 limErr climErr [] = true ∧
    writesWithin wPw.S1 limErr = true ∧
    (pw.dirty ++ limErr ++ climErr).all (covered [] (exOf [] resErr) pw afterErr2) = true ∧
    wPw.S1.reg .rsp = some (.ptr 0 0) ∧ wPw.S1.reg .rdi = some (.ptr 0 200) ∧
    wPw.S1.reg .rcx = some (.ptr 0 536) ∧ wPw.S1.reg .rsi = some (.var 31) ∧
    wPw.S1.reg .rdx = some (.un (.bytes 0 4) .W64 (.var 32)) := by decide +kernel

theorem ok_errExit2 : edgeOk2 [] afterErr2 exitErr2 5 wAfterErr2.S0 [] = true ∧
    afterErr2.dirty.all (covered [] [] afterErr2 exitErr2) = true := by decide +kernel


theorem ok_pwPut : edgeOk2 [] pw putE 5 wPw.S0 [] = true ∧
    pw.dirty.all (covered [] [] pw putE) = true := by decide +kernel

/-! ## The leaves' values -/

theorem ok_entry_flag : ∀ i < 1, findWrite 1 (264 + i) wEntry.S0.mem = some (.lit 1, i) := by
  decide +kernel

/-- The flag `abandoned` or'd with the cover test's failure (`setae; orb`), which the table
covering `c` leaves as it was. -/
theorem ok_entryCov_flag : ∀ i < 1, findWrite 1 (264 + i) wEntry.S1.mem = some (.bin .or .W8
    (.load 1 264 1) (.bin .merge .W8 (.reg .rsi)
      (.ite (SBool.cmp .ult .W64 FrameAddress.kHi (.var 34)).not (.lit 1) (.lit 0))), i) := by
  decide +kernel

theorem ok_entryErr_tag : ∀ i < 4, findWrite 0 (536 + i) wEntry.S2.mem = some (.lit 6, i) := by
  decide +kernel

theorem ok_pwErr_tag : ∀ i < 4, findWrite 0 (536 + i) wPw.S1.mem = some (.lit 6, i) := by
  decide +kernel

theorem ok_cov_r14 : regOf wCov.S0 .r14 =
    ProverX64V3Clmul.Field.Inv.mulT (.load 5 0 8) (.load 6 0 8) := by decide +kernel

theorem ok_cov_mem : wCov.S0.mem = [] := by decide +kernel

end

end ProverX64V3Clmul.Execute.SegWalk.CellAddress
