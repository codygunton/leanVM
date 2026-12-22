module

public import ProverX64V3Clmul.Execute.SegWalk.CellAddress.Cuts
public meta import ProverX64V3Clmul.Execute.SegWalk.CellAddress.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.Call2
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy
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

sym_walk wPage := run code jt cuts page.i page.S

sym_walk wSlot := run code jt cuts slot.i slot.S

sym_walk wPush := run code jt cuts push.i push.S

sym_walk wAfterSpread := run code jt cuts afterSpread.i afterSpread.S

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

/-- A leaf to the page: the page table's slot, RBP, the page. -/
def σPage (S : SState) : List (Nat × Sym) :=
  [(26, mkAdd64 (mkAdd64 (.var 43) (mkBin .mul .W64 (regOf S .rcx) (.lit 8))) (.lit 0)),
    (44, regOf S .rbp), (45, regOf S .rcx)]

/-- A leaf to the slot from the page: the slot's address. -/
def σSlot (S : SState) : List (Nat × Sym) := [(27, regOf S .rax)]

/-- `over`'s call: RBP's ghost. -/
def σOver (S : SState) : List (Nat × Sym) := [(44, regOf S .rbp)]

/-- A leaf to the event's push (directly or through `grow_one`): R13 (the length), R12 (the
state's byte). -/
def σPush (S : SState) : List (Nat × Sym) := [(47, regOf S .r13), (48, regOf S .r12)]

/-- `ExecError::new`'s calls: the return slot and the fault's tag; the error's 104 bytes; its
first 16 bytes the results. -/
def limErr : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 536, 540)]
def climErr : List (Nat × Nat × Nat) := [(0, 200, 304)]
def resErr : List (Nat × Nat × Nat) := [(0, 200, 40), (0, 208, 42)]

/-- The power and its zero limbs at `192(%rsp)`, `used` at `248` of the segment. -/
def limPut : List (Nat × Nat × Nat) := [(0, 200, 224), (1, 248, 256)]

/-- The table not covering `c`: the abandoned flag. -/
def limAbandon : List (Nat × Nat × Nat) := [(1, 264, 265)]

/-- The slot's word and state. -/
def limStore : List (Nat × Nat × Nat) := [(5, 0, 24), (5, 28, 29)]

/-- The slot's word's limbs `1` and `2`, rewritten. -/
def limSame : List (Nat × Nat × Nat) := [(5, 8, 24)]

/-- A call's return slot. -/
def limRet : List (Nat × Nat × Nat) := [(0, 0, 8)]

/-- A call on the segment: the segment. -/
def climSeg : List (Nat × Nat × Nat) := [(1, 0, 272)]

/-- The event and the events' length. -/
def limEvent : List (Nat × Nat × Nat) := [(5, 0, 32), (1, 16, 24)]

/-! ## The edges

A range of a born region (the slot, the event) is the callees' outer memory, not a dirty range of
the next cut: the edges from `slot` and `push` check `covered` off region 5 (`offBorn`). -/

@[expose] public section

/-- The ranges off region 5. -/
def offBorn (l : List (Nat × Nat × Nat)) : List (Nat × Nat × Nat) := l.filter (·.1 != 5)

end

public section

theorem ok_entryPw : edgeOk2 σOne entry pw 5 wEntry.S0 limAbandon = true ∧
    (entry.dirty ++ limAbandon).all (covered σOne [] entry pw) = true := by heavy_decide

theorem ok_entryCov : edgeOk2 σCov entry cov 5 wEntry.S1 limAbandon = true ∧
    (entry.dirty ++ limAbandon).all (covered σCov [] entry cov) = true := by heavy_decide

theorem ok_entryErr : callOk2 [] [] resErr entry afterErr 5 wEntry.S2 limErr climErr [] = true ∧
    writesWithin wEntry.S2 limErr = true ∧
    (entry.dirty ++ limErr ++ climErr).all (covered [] (exOf [] resErr) entry afterErr) = true ∧
    wEntry.S2.reg .rsp = some (.ptr 0 0) ∧ wEntry.S2.reg .rdi = some (.ptr 0 200) ∧
    wEntry.S2.reg .rcx = some (.ptr 0 536) ∧ wEntry.S2.reg .rsi = some (.var 31) ∧
    wEntry.S2.reg .rdx = some (.un (.bytes 0 4) .W64 (.var 32)) := by heavy_decide

theorem ok_errExit : edgeOk2 [] afterErr exitErr 5 wAfterErr.S0 [] = true ∧
    afterErr.dirty.all (covered [] [] afterErr exitErr) = true := by heavy_decide

theorem ok_covPw : edgeOk2 (σPow wCov.S0) cov pw 5 wCov.S0 [] = true ∧
    cov.dirty.all (covered (σPow wCov.S0) [] cov pw) = true := by heavy_decide

theorem ok_pwOver :
    callOk2 (σOver wPw.S0) [(.rax, 27)] [] pw slot 5 wPw.S0 (limPut ++ limRet) climSeg [] = true ∧
    writesWithin wPw.S0 (limPut ++ limRet) = true ∧
    (pw.dirty ++ (limPut ++ limRet) ++ climSeg).all
      (covered (σOver wPw.S0) (exOf [(.rax, 27)] []) pw slot) = true ∧
    wPw.S0.reg .rsp = some (.ptr 0 0) ∧ wPw.S0.reg .rdi = some (.ptr 1 0) := by heavy_decide

theorem ok_pwPage2 : edgeOk2 (σPage wPw.S2) pw page 5 wPw.S2 limPut = true ∧
    (pw.dirty ++ limPut).all (covered (σPage wPw.S2) [] pw page) = true := by heavy_decide

theorem ok_pwPage4 : edgeOk2 (σPage wPw.S4) pw page 5 wPw.S4 limPut = true ∧
    (pw.dirty ++ limPut).all (covered (σPage wPw.S4) [] pw page) = true := by heavy_decide

theorem ok_pwErr :
    callOk2 [] [] resErr pw afterErr2 5 wPw.S5 limErr climErr [] = true ∧
    writesWithin wPw.S5 limErr = true ∧
    (pw.dirty ++ limErr ++ climErr).all (covered [] (exOf [] resErr) pw afterErr2) = true ∧
    wPw.S5.reg .rsp = some (.ptr 0 0) ∧ wPw.S5.reg .rdi = some (.ptr 0 200) ∧
    wPw.S5.reg .rcx = some (.ptr 0 536) ∧ wPw.S5.reg .rsi = some (.var 31) ∧
    wPw.S5.reg .rdx = some (.un (.bytes 0 4) .W64 (.var 32)) := by heavy_decide

theorem ok_errExit2 : edgeOk2 [] afterErr2 exitErr2 5 wAfterErr2.S0 [] = true ∧
    afterErr2.dirty.all (covered [] [] afterErr2 exitErr2) = true := by heavy_decide

theorem ok_pageSlot : edgeOk2 (σSlot wPage.S0) page slot 5 wPage.S0 [] = true ∧
    page.dirty.all (covered (σSlot wPage.S0) [] page slot) = true := by heavy_decide

/-- The slot written with another word, or with nonzero high limbs: the segment gives up. -/
theorem ok_slotConflict : ∀ S ∈ [wSlot.S0, wSlot.S1, wSlot.S2],
    edgeOk2 [] slot exitNext 5 S limAbandon = true ∧
    (offBorn (slot.dirty ++ limAbandon)).all (covered [] [] slot exitNext) = true := by
  heavy_decide

/-- The slot written with the same word: its high limbs rewritten as they were. -/
theorem ok_slotSame : edgeOk2 [] slot exitNext 5 wSlot.S3 limSame = true ∧
    (offBorn (slot.dirty ++ limSame)).all (covered [] [] slot exitNext) = true := by heavy_decide

/-- An own cell not written before, not linked: the store, to the next hint. -/
theorem ok_slotStore : edgeOk2 [] slot exitNext 5 wSlot.S4 limStore = true ∧
    (offBorn (slot.dirty ++ limStore)).all (covered [] [] slot exitNext) = true := by heavy_decide

/-- An own cell linked: the store, then `spread(self, p, &v)`. -/
theorem ok_slotSpread :
    callOk2 [] [] [] slot afterSpread 5 wSlot.S5 (limStore ++ limRet) climSeg [] = true ∧
    writesWithin wSlot.S5 (limStore ++ limRet) = true ∧
    (offBorn (slot.dirty ++ (limStore ++ limRet) ++ climSeg)).all
      (covered [] [] slot afterSpread) = true ∧
    wSlot.S5.reg .rsp = some (.ptr 0 0) ∧ wSlot.S5.reg .rdi = some (.ptr 1 0) ∧
    wSlot.S5.reg .rdx = some (.ptr 0 200) := by heavy_decide

/-- Another segment's cell: the store, then the event's push into the `Vec`'s room. -/
theorem ok_slotPush : edgeOk2 (σPush wSlot.S6) slot push 5 wSlot.S6 limStore = true ∧
    (offBorn (slot.dirty ++ limStore)).all (covered (σPush wSlot.S6) [] slot push) = true := by
  heavy_decide

/-- Another segment's cell, the events' `Vec` full: the store, then `grow_one`. -/
theorem ok_slotGrow :
    callOk2 (σPush wSlot.S7) [] [] slot push 5 wSlot.S7 (limStore ++ limRet) climSeg [] = true ∧
    writesWithin wSlot.S7 (limStore ++ limRet) = true ∧
    (offBorn (slot.dirty ++ (limStore ++ limRet) ++ climSeg)).all
      (covered (σPush wSlot.S7) [] slot push) = true ∧
    wSlot.S7.reg .rsp = some (.ptr 0 0) ∧ wSlot.S7.reg .rdi = some (.ptr 1 0) := by heavy_decide

theorem ok_pushNext : edgeOk2 [] push exitNext 5 wPush.S0 limEvent = true ∧
    (offBorn (push.dirty ++ limEvent)).all (covered [] [] push exitNext) = true := by heavy_decide

theorem ok_pushSpread :
    callOk2 [] [] [] push afterSpread 5 wPush.S1 (limEvent ++ limRet) climSeg [] = true ∧
    writesWithin wPush.S1 (limEvent ++ limRet) = true ∧
    (offBorn (push.dirty ++ (limEvent ++ limRet) ++ climSeg)).all
      (covered [] [] push afterSpread) = true ∧
    wPush.S1.reg .rsp = some (.ptr 0 0) ∧ wPush.S1.reg .rdi = some (.ptr 1 0) ∧
    wPush.S1.reg .rdx = some (.ptr 0 200) := by heavy_decide

theorem ok_spreadNext : edgeOk2 [] afterSpread exitNext 5 wAfterSpread.S0 [] = true ∧
    afterSpread.dirty.all (covered [] [] afterSpread exitNext) = true := by heavy_decide

end

end ProverX64V3Clmul.Execute.SegWalk.CellAddress
