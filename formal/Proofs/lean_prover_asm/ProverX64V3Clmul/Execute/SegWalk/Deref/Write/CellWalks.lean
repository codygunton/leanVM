module

public import ProverX64V3Clmul.Execute.SegWalk.Deref.Write.CellCuts
public meta import ProverX64V3Clmul.Execute.SegWalk.Deref.Write.CellCuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.Call2
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Put.Walks

/-!
# `walk::<Segment>`'s `Deref` handler (x86-64), the write: `Cell`'s prologue, the walks

One walk per cut of `Write.CellCuts`; the edges' checks (`decide +kernel`):

- `wCE` (`cellEnt`): the own tests of `a2` and `a3`, to the event (`evS`) or past it (`pre2`);
- `wCV` (`evS`): the events' `Vec` with room, or `grow_one<Event>`, to `evR`; `wCR` (`evR`): the
  event's slot (`evSl`); `wCP` (`evSl`): `Link(a2, a3)` and the length plus one, to `pre2`;
- `w2` (`sl2`): `a2`'s own test: the page's slot (`pg2`), `over` (`ov2`), the bounds panic;
  `wG2`, `wO2`: the cell (`c2`); `wC2`: its word and state read (`rd2`);
- `w3` (`a3t`), `wG3`, `wO3`: the same for `a3` (`pg3`, `ov3`, `c3`); `wC3`: its word read, then
  the tails' entries by the cells' states.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Deref.Write

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsSegment
open ProverX64V3Clmul.Execute.SegWalk.Arith.Put (limCall climSeg)

set_option Elab.async false

sym_walk wCE := run code jt [evS.i, pre2.i] cellEnt.i cellEnt.S

sym_walk wCV := run code jt [evR.i] evS.i evS.S

sym_walk wCR := run code jt [evSl.i] evR.i evR.S

sym_walk wCP := run code jt [pre2.i] evSl.i evSl.S

sym_walk w2 := run code jt [pg2.i, ov2.i, 9665] sl2.i sl2.S

sym_walk wG2 := run code jt [c2.i] pg2.i pg2.S

sym_walk wO2 := run code jt [c2.i] ov2.i ov2.S

sym_walk wC2 := run code jt [rd2.i] c2.i c2.S

sym_walk w3 := run code jt [pg3.i, ov3.i, 9665] a3t.i a3t.S

sym_walk wG3 := run code jt [c3.i] pg3.i pg3.S

sym_walk wO3 := run code jt [c3.i] ov3.i ov3.S

sym_walk wC3 := run code jt [7133, 7153, 7194] c3.i c3.S

@[expose] public section

/-- A leaf's register, `0` if unknown. -/
def rgC (S : SState) (r : Reg64) : Sym := (S.reg r).getD (.lit 0)

/-- To an own page's slot (`PutKit.σPg`'s): its address (from the page's index in `rI`), the flag `0`, the cell's
offset (in `rO`), the page's index. -/
def σPgC (S : SState) (rI rO : Reg64) : List (Nat × Sym) :=
  [(21, mkAdd64 (.var 45) (mkBin .mul .W64 (rgC S rI) (.lit 8))), (34, .lit 0), (36, rgC S rO),
    (37, rgC S rI)]

/-- To the cell from its page's slot. -/
def σCell : List (Nat × Sym) := [(22, .bin .add .W64 (.load 2 0 8) (.var 36))]

/-- `over`'s flag: not own. -/
def σOv : List (Nat × Sym) := [(34, .lit 1)]

/-- The read cell's word (`GetKit.σW`) and, for `c2`, its state. -/
def σRd : List (Nat × Sym) :=
  [(24, .load 2 0 8), (25, .load 2 8 8), (26, .load 2 16 8),
    (27, .un (.zext .W8) .W32 (.load 2 28 1))]
def σRd3 : List (Nat × Sym) := [(24, .load 2 0 8), (25, .load 2 8 8), (26, .load 2 16 8)]

/-- The event's place. -/
def σEv : List (Nat × Sym) :=
  [(23, mkAdd64 (.load 1 8 8) (.bin .shl .W64 (.var 38) (.lit 5))), (39, .load 1 8 8)]

end

public section

/-! ## The event -/

theorem ok_E : ∀ S ∈ [wCE.S0, wCE.S1, wCE.S2, wCE.S3, wCE.S4],
    edgeOk2 [] cellEnt evS 2 S [] = true ∧ edgeOk2 [] cellEnt pre2 2 S [] = true := by
  decide +kernel

theorem ok_E_cov : cellEnt.dirty.all (covered [] [] cellEnt evS) = true ∧
    cellEnt.dirty.all (covered [] [] cellEnt pre2) = true := by decide +kernel

theorem ok_V : edgeOk2 [(38, .load 1 16 8)] evS evR 2 wCV.S0 [] = true ∧
    evS.dirty.all (covered [(38, .load 1 16 8)] [] evS evR) = true ∧
    rgC wCV.S0 .rbx = .load 1 16 8 := by decide +kernel

theorem ok_Vc : callOk2 [(38, .load 1 16 8)] [] [] evS evR 2 wCV.S1 limCall climSeg [] = true ∧
    writesWithin wCV.S1 limCall = true ∧
    (evS.dirty ++ limCall ++ climSeg).all (covered [(38, .load 1 16 8)] [] evS evR) = true ∧
    wCV.S1.reg .rsp = some (.ptr 0 0) ∧ wCV.S1.reg .rdi = some (.ptr 1 0) := by decide +kernel

theorem ok_R : edgeOk2 σEv evR evSl 2 wCR.S0 [] = true ∧
    evR.dirty.all (covered σEv [] evR evSl) = true := by decide +kernel

theorem ok_P : edgeOk2 [] evSl pre2 2 wCP.S0 [(1, 16, 24), (2, 0, 32)] = true ∧
    (evSl.dirty ++ [(1, 16, 24)]).all (covered [] [] evSl pre2) = true ∧
    (∀ i < 8, findWrite 1 (16 + i) wCP.S0.mem = some (.bin .add .W64 (.var 38) (.lit 1), i)) ∧
    (∀ i < 4, findWrite 2 (0 + i) wCP.S0.mem = some (.lit 1, i)) ∧
    (∀ i < 4, findWrite 2 (4 + i) wCP.S0.mem = some (.un .trunc .W32 (.var 63), i)) ∧
    (∀ i < 4, findWrite 2 (8 + i) wCP.S0.mem = some (.un .trunc .W32 (.var 56), i)) := by
  decide +kernel

/-! ## The slot of `a2` -/

theorem ok_2P : edgeOk2 (σPgC w2.S1 .rsi .rax) sl2 pg2 2 w2.S1 [] = true ∧
    sl2.dirty.all (covered (σPgC w2.S1 .rsi .rax) [] sl2 pg2) = true := by decide +kernel

theorem ok_2O : ∀ S ∈ [w2.S2, w2.S3],
    callOk2 σOv [(.rax, 22)] [] sl2 ov2 2 S limCall climSeg [] = true ∧
    writesWithin S limCall = true ∧
    (sl2.dirty ++ limCall ++ climSeg).all (covered σOv (exOf [(.rax, 22)] []) sl2 ov2) = true ∧
    S.reg .rsp = some (.ptr 0 0) ∧ S.reg .rdi = some (.ptr 1 0) ∧
    S.reg .rsi = some (.var 63) := by decide +kernel

theorem ok_2panic : w2.S0.reg .rsp = some (.ptr 0 8) := by decide +kernel

theorem ok_G2 : edgeOk2 σCell pg2 c2 2 wG2.S0 [] = true ∧
    pg2.dirty.all (covered σCell [] pg2 c2) = true ∧
    rgC wG2.S0 .rax = .bin .add .W64 (.load 2 0 8) (.var 36) := by decide +kernel

theorem ok_O2 : edgeOk2 [] ov2 c2 3 wO2.S0 [] = true ∧
    ov2.dirty.all (covered [] [] ov2 c2) = true := by decide +kernel

theorem ok_C2 : edgeOk2 σRd c2 rd2 2 wC2.S0 [(0, 536, 560)] = true ∧
    (cellDirty ++ [(0, 536, 560)]).all (covered σRd [] c2 rd2) = true := by decide +kernel

/-! ## The slot of `a3` -/

theorem ok_3P : edgeOk2 (σPgC w3.S3 .rcx .rax) a3t pg3 2 w3.S3 [] = true ∧
    a3t.dirty.all (covered (σPgC w3.S3 .rcx .rax) [] a3t pg3) = true := by decide +kernel

theorem ok_3O : ∀ S ∈ [w3.S0, w3.S1],
    callOk2 σOv [(.rax, 22)] [] a3t ov3 2 S limCall climSeg [] = true ∧
    writesWithin S limCall = true ∧
    (a3t.dirty ++ limCall ++ climSeg).all (covered σOv (exOf [(.rax, 22)] []) a3t ov3) = true ∧
    S.reg .rsp = some (.ptr 0 0) ∧ S.reg .rdi = some (.ptr 1 0) ∧
    S.reg .rsi = some (.var 56) := by decide +kernel

theorem ok_3panic : w3.S2.reg .rsp = some (.ptr 0 8) := by decide +kernel

theorem ok_G3 : edgeOk2 σCell pg3 c3 2 wG3.S0 [] = true ∧
    pg3.dirty.all (covered σCell [] pg3 c3) = true ∧
    rgC wG3.S0 .rax = .bin .add .W64 (.load 2 0 8) (.var 36) := by decide +kernel

theorem ok_O3 : edgeOk2 [] ov3 c3 3 wO3.S0 [] = true ∧
    ov3.dirty.all (covered [] [] ov3 c3) = true := by decide +kernel

theorem ok_C3 : ∀ i ∈ [7133, 7153, 7194], ∀ S ∈ [wC3.S0, wC3.S1],
    edgeOk2 σRd3 c3 (tailCut i) 2 S [(0, 200, 224)] = true ∧
    (cellDirty ++ [(0, 200, 224)]).all (covered σRd3 [] c3 (tailCut i)) = true := by
  decide +kernel

/-! ## The leaves' values -/

theorem ok_vals : rgC w2.S1 .rsi = .bin .shr .W32 (.var 63) (.lit 16) ∧
    rgC w2.S1 .rax = .bin .shl .W32 (.un (.zext .W16) .W32 r12C) (.lit 5) ∧
    rgC w3.S3 .rcx = .bin .shr .W32 (.un .trunc .W32 (.var 56)) (.lit 16) ∧
    rgC w3.S3 .rax = .bin .shl .W32 (.un (.zext .W16) .W32 (.var 56)) (.lit 5) := by
  decide +kernel


/-! ## ECX and EDX, the first own range, to `a3`'s re-base -/

theorem ok_rcx : (∀ S ∈ [wCE.S0, wCE.S1, wCE.S2, wCE.S3, wCE.S4],
      S.reg .rcx = some (.load 1 224 4) ∧ S.reg .rdx = some (.load 1 228 4)) ∧
    wCP.S0.reg .rcx = some (.load 1 224 4) ∧ wCP.S0.reg .rdx = some (.load 1 228 4) ∧
    w2.S1.reg .rcx = some (.un (.bytes 0 4) .W64 (.var 40)) ∧
    w2.S1.reg .rdx = some (.un (.bytes 0 4) .W64 (.var 41)) ∧
    wG2.S0.reg .rcx = some (.reg .rcx) ∧ wG2.S0.reg .rdx = some (.reg .rdx) ∧
    wO2.S0.reg .rcx = some (.load 1 224 4) ∧ wO2.S0.reg .rdx = some (.load 1 228 4) ∧
    wC2.S0.reg .rcx = some (.reg .rcx) ∧ wC2.S0.reg .rdx = some (.reg .rdx) := by
  decide +kernel

/-! ## The cuts' RSP -/

theorem rsp_cells : cellEnt.S.reg .rsp = some (.ptr 0 8) ∧ evS.S.reg .rsp = some (.ptr 0 8) ∧
    evR.S.reg .rsp = some (.ptr 0 8) ∧ evSl.S.reg .rsp = some (.ptr 0 8) ∧
    pre2.S.reg .rsp = some (.ptr 0 8) ∧ sl2.S.reg .rsp = some (.ptr 0 8) ∧
    pg2.S.reg .rsp = some (.ptr 0 8) ∧ ov2.S.reg .rsp = some (.ptr 0 8) ∧
    c2.S.reg .rsp = some (.ptr 0 8) ∧ rd2.S.reg .rsp = some (.ptr 0 8) ∧
    a3t.S.reg .rsp = some (.ptr 0 8) ∧ pg3.S.reg .rsp = some (.ptr 0 8) ∧
    ov3.S.reg .rsp = some (.ptr 0 8) ∧ c3.S.reg .rsp = some (.ptr 0 8) ∧
    (∀ i ∈ [7133, 7153, 7194], (tailCut i).S.reg .rsp = some (.ptr 0 8)) := by
  decide +kernel


/-! ## The re-bases' and the tails' registers and words -/

theorem pre2_facts : pre2.S.reg .rdi = some (.ptr 1 0) ∧ pre2.S.reg .rsi = some (.var 63) ∧
    pre2.S.reg .r9 = some (.un (.bytes 0 4) .W64 (.var 56)) ∧ a3Word ∈ pre2.words ∧
    (⟨0, 40, 8, .var 63⟩ : Write) ∈ pre2.words ∧ (⟨0, 56, 8, .var 56⟩ : Write) ∈ pre2.words := by
  decide +kernel

theorem rd2_facts : rd2.S.reg .rdi = some (.ptr 1 0) ∧ rd2.S.reg .rbp = some (.var 27) ∧
    rd2.S.reg .r12 = some r12C ∧ rd2.S.reg .r9 = some (.var 56) ∧
    (⟨0, 32, 8, .var 56⟩ : Write) ∈ rd2.words ∧ (⟨0, 40, 8, .var 63⟩ : Write) ∈ rd2.words ∧
    (⟨0, 56, 8, .var 56⟩ : Write) ∈ rd2.words ∧ (⟨0, 536, 8, .var 24⟩ : Write) ∈ rd2.words ∧
    (⟨0, 544, 8, .var 25⟩ : Write) ∈ rd2.words ∧ (⟨0, 552, 8, .var 26⟩ : Write) ∈ rd2.words := by
  decide +kernel

theorem tail_facts : ∀ i ∈ [7133, 7153, 7194],
    (tailCut i).S.reg .rdi = some (.ptr 1 0) ∧ (tailCut i).S.reg .r12 = some r12C ∧
    (tailCut i).S.reg .r9 = some (.var 56) ∧
    (⟨0, 32, 8, .var 56⟩ : Write) ∈ (tailCut i).words ∧
    (⟨0, 40, 8, .var 63⟩ : Write) ∈ (tailCut i).words ∧
    (⟨0, 56, 8, .var 56⟩ : Write) ∈ (tailCut i).words ∧
    (⟨0, 536, 8, .var 64⟩ : Write) ∈ (tailCut i).words ∧
    (⟨0, 544, 8, .var 65⟩ : Write) ∈ (tailCut i).words ∧
    (⟨0, 552, 8, .var 66⟩ : Write) ∈ (tailCut i).words ∧
    (⟨0, 200, 8, .var 24⟩ : Write) ∈ (tailCut i).words ∧
    (⟨0, 208, 8, .var 25⟩ : Write) ∈ (tailCut i).words ∧
    (⟨0, 216, 8, .var 26⟩ : Write) ∈ (tailCut i).words := by
  decide +kernel

theorem w3_regs : (∀ S ∈ [w3.S0, w3.S1], S.reg .rsi = some (.var 56)) ∧
    wC3.S0.reg .rsp = some (.ptr 0 8) := by
  decide +kernel

end

end ProverX64V3Clmul.Execute.SegWalk.Deref.Write
