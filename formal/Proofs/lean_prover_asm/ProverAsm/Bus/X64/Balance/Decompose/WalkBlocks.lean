module

public import ProverAsm.Bus.X64.Balance.Decompose.Block
public import ProverAsm.Bus.X64.Balance.Decompose.OMul
public import ProverAsm.Bus.X64.Balance.LeafChk
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Balance.Decompose.Block
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafProveBalance
public import ProverAsm.Bus.X64.Balance.Forms.Edges
public import Bridge.ProverAsm.Statement.Runtime.Alloc
public meta import ProverAsm.Bus.X64.Balance.Forms.Edges

/-!
# `decompose_prove`'s blocks loop: the walks of the owned blocks

The walks from the blocks loop's cuts through an owned block (`Decompose.Block`), one per side, and their leaves'
checks: the head's walk (`w_cD s`) is its label, an edge to `cO s` that writes nothing (`w_cD_ok`); `cO s`'s
(`w_cO_ok`) panics when `ζ`'s length is not the layout's `μ` or `owners[s]` is empty, ends the side when it has no
blocks (an edge to `cEnd s`), and reaches the first block (an edge to `cBk0 s` under `σO s`).
-/

namespace ProverAsm.Bus.X64.Balance

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.LeafProveBalance

set_option Elab.async false

@[expose] public section

sym_walk w_cD0 := run code jumpTargets cutsK (cD 0).i (cD 0).S

sym_walk w_cD1 := run code jumpTargets cutsK (cD 1).i (cD 1).S

sym_walk w_cD2 := run code jumpTargets cutsK (cD 2).i (cD 2).S

/-- The head's walk to `cO s`: an edge that writes nothing, `cO s`'s new region from 7 on. -/
def cDChk (s : Nat) (S : SState) : Bool :=
  edgeOk2 [] (cD s) (cO s) 7 S [] && ((cD s).dirty ++ []).all (covered [] [] (cD s) (cO s)) && S.mem.isEmpty

theorem w_cD0_ok : cDChk 0 w_cD0.S0 = true := by decide +kernel

theorem w_cD1_ok : cDChk 1 w_cD1.S0 = true := by decide +kernel

theorem w_cD2_ok : cDChk 2 w_cD2.S0 = true := by decide +kernel

sym_walk w_cO0 := run code jumpTargets cutsK (cO 0).i (cO 0).S

sym_walk w_cO1 := run code jumpTargets cutsK (cO 1).i (cO 1).S

sym_walk w_cO2 := run code jumpTargets cutsK (cO 2).i (cO 2).S

/-- The ghosts at the first block: the side's first block (85), index 0 (81), the jobs empty (82 to 84), `owners[s]`'
buffer and length (88, 89), the owner entry (90), `.LCPI332_6` (140). -/
def σO (s : Nat) : List (Nat × Sym) :=
  [(85, sv s 57), (81, .lit 0), (82, .lit 8), (83, .lit 0), (84, .lit 0), (88, .load 7 (24 * s + 8) 8),
    (89, .load 7 (24 * s + 16) 8), (90, .load 7 (24 * s + 8) 8), (140, .label ".LCPI332_6")]

/-- `cO s`'s walk: the side's end (`S1`), the first block (`S3`); its two panics are never reached. -/
def cOChk (s : Nat) (S1 S3 : SState) : Bool :=
  edgeOk2 [] (cO s) (cEnd s) 7 S1 limO && ((cO s).dirty ++ limO).all (covered [] [] (cO s) (cEnd s)) &&
  edgeOk2 (σO s) (cO s) (cBk0 s) 7 S3 limO && ((cO s).dirty ++ limO).all (covered (σO s) [] (cO s) (cBk0 s))

theorem w_cO0_ok : cOChk 0 w_cO0.S1 w_cO0.S3 = true := by decide +kernel

theorem w_cO1_ok : cOChk 1 w_cO1.S1 w_cO1.S3 = true := by decide +kernel

theorem w_cO2_ok : cOChk 2 w_cO2.S1 w_cO2.S3 = true := by decide +kernel

sym_walk w_cH0 := run code jumpTargets cutsK (cH 0).i (cH 0).S

sym_walk w_cH1 := run code jumpTargets cutsK (cH 1).i (cH 1).S

sym_walk w_cH2 := run code jumpTargets cutsK (cH 2).i (cH 2).S

sym_walk w_cBk0 := run code jumpTargets cutsK (cBk 0).i (cBk 0).S

sym_walk w_cBk1 := run code jumpTargets cutsK (cBk 1).i (cBk 1).S

sym_walk w_cBk2 := run code jumpTargets cutsK (cBk 2).i (cBk 2).S

/-- The block's address (ghost 85) as region 8's base, which `cBk s` holds it as. -/
def σH : List (Nat × Sym) := [(85, .ptr 8 0)]

/-- `cBk s`'s walk's leaf at a `None` block with no coordinates (`S0`): the blocks loop's head, an edge that writes
nothing and drops the block's regions. -/
def cBkHChk (s : Nat) (S : SState) : Bool :=
  edgeOk2 σH (cBk s) (cH s) 8 S [] && ((cBk s).dirty ++ []).all (covered σH [] (cBk s) (cH s)) && S.mem.isEmpty

theorem w_cBk0_H : cBkHChk 0 w_cBk0.S0 = true := by decide +kernel

theorem w_cBk1_H : cBkHChk 1 w_cBk1.S0 = true := by decide +kernel

theorem w_cBk2_H : cBkHChk 2 w_cBk2.S0 = true := by decide +kernel

/-- A framework block's first coordinate: ghost 85 region 8's base, 94 the coordinates' buffer, 95 their end. -/
def σBK : List (Nat × Sym) :=
  [(85, .ptr 8 0), (94, .var 91), (95, adS (.var 91) (.bin .shl .W64 (.var 92) (.lit 5)))]

/-- `cBk s`'s walk's leaf at a `None` block with coordinates (`S2`): the coordinates loop, an edge that writes
nothing, region 8 the first coordinate's tag. -/
theorem w_cBk0_K : quietChk σBK (cBk 0) (cK 0) 8 w_cBk0.S2 = true := by decide +kernel

theorem w_cBk1_K : quietChk σBK (cBk 1) (cK 1) 8 w_cBk1.S2 = true := by decide +kernel

theorem w_cBk2_K : quietChk σBK (cBk 2) (cK 2) 8 w_cBk2.S2 = true := by decide +kernel

/-- The owner entry's table's address (ghost 132), 8 bytes past its tag. -/
def σW : List (Nat × Sym) := [(132, adS (.var 90) (.lit 8))]

/-- `cBk s`'s walk's leaf at an owned block (`S3`, as the panic): `cOw s`, an edge that writes nothing, region 9
(the entry's table) new. -/
theorem w_cBk0_W : quietChk σW (cBk 0) (cOw 0) 9 w_cBk0.S3 = true := by decide +kernel

theorem w_cBk1_W : quietChk σW (cBk 1) (cOw 1) 9 w_cBk1.S3 = true := by decide +kernel

theorem w_cBk2_W : quietChk σW (cBk 2) (cOw 2) 9 w_cBk2.S3 = true := by decide +kernel

/-- The next block's ghosts: its address 40 bytes on (85), its index one more (81), its owner entry (90). -/
def σN : List (Nat × Sym) :=
  [(85, adS (.lit 40) (.var 85)), (81, adS (.var 81) (.lit 1)),
    (90, adS (.var 88) (muS (adS (adS (.var 81) (.lit 1)) (muS (adS (.var 81) (.lit 1)) (.lit 2))) (.lit 8)))]

/-- `cH s`'s walk's next block (`S4`, an edge to `cBk0 s` under `σN`); its panic (the next index past `owners[s]`) is
never reached. -/
def cHNChk (s : Nat) (S4 : SState) : Bool :=
  edgeOk2 σN (cH s) (cBk0 s) 8 S4 limO &&
    ((cH s).dirty ++ limO).all (covered σN [] (cH s) (cBk0 s))

theorem w_cH0_N : cHNChk 0 w_cH0.S4 = true := by decide +kernel

theorem w_cH1_N : cHNChk 1 w_cH1.S4 = true := by decide +kernel

theorem w_cH2_N : cHNChk 2 w_cH2.S4 = true := by decide +kernel

/-- `cH s`'s walk's leaf at the blocks' end with no jobs and none allocated (`S0`): the side's end, an edge that
drops region 7. -/
def cHSChk (s : Nat) (S : SState) : Bool :=
  edgeOk2 [] (cH s) (cEnd s) 7 S limO && ((cH s).dirty ++ limO).all (covered [] [] (cH s) (cEnd s))

theorem w_cH0_S : cHSChk 0 w_cH0.S0 = true := by decide +kernel

theorem w_cH1_S : cHSChk 1 w_cH1.S0 = true := by decide +kernel

theorem w_cH2_S : cHSChk 2 w_cH2.S0 = true := by decide +kernel

/-- The call of `free` on the jobs' buffer (ghost 82) at the blocks' end with no jobs, returning to the side's end. -/
def cbF (s : Nat) : CallB := { B := cEnd s, p := 7, res := [], σ := some [], args := [(.rdi, .var 82)] }

/-- `cH s`'s walk's leaf at the blocks' end with no jobs and a buffer (`S1`): `free` of the buffer, the leaf
writing the frame below the pushes. -/
def cHFChk (s : Nat) (S : SState) : Bool :=
  leafOk (cH s) (.callTo (cbF s)) ⟨[], S, .call "free" 5314⟩ && writesWithin S limO

theorem w_cH0_F : cHFChk 0 w_cH0.S1 = true := by decide +kernel

theorem w_cH1_F : cHFChk 1 w_cH1.S1 = true := by decide +kernel

theorem w_cH2_F : cHFChk 2 w_cH2.S1 = true := by decide +kernel

/-- The first job's address (ghost 143), the jobs' buffer. -/
def σJ0 : List (Nat × Sym) := [(143, .var 82)]

/-- `cH s`'s walk's leaf at the blocks' end with jobs (`S2`): the jobs loop's first job, an edge whose new region 7
is the job. -/
def cHJChk (s : Nat) (S : SState) : Bool :=
  edgeOk2 σJ0 (cH s) (cJb s) 7 S limO && ((cH s).dirty ++ limO).all (covered σJ0 [] (cH s) (cJb s))

theorem w_cH0_J : cHJChk 0 w_cH0.S2 = true := by decide +kernel

theorem w_cH1_J : cHJChk 1 w_cH1.S2 = true := by decide +kernel

theorem w_cH2_J : cHJChk 2 w_cH2.S2 = true := by decide +kernel

sym_walk w_cOw0 := run code jumpTargets cutsK (cOw 0).i (cOw 0).S

sym_walk w_cOw1 := run code jumpTargets cutsK (cOw 1).i (cOw 1).S

sym_walk w_cOw2 := run code jumpTargets cutsK (cOw 2).i (cOw 2).S

/-- The owner entry's column's address (ghost 133), the block's offset's (97), the table (98). -/
def σF (s : Nat) : List (Nat × Sym) := [(133, adS (.var 132) (.lit 8)), (97, offAddr s), (98, .load 9 0 8)]

/-- `cOw s`'s walk: `cOf s` (`S1`, regions 9 and 10 new); its panic at too many bits is never reached. -/
def cOwChk (s : Nat) (S1 : SState) : Bool :=
  edgeOk2 (σF s) (cOw s) (cOf s) 9 S1 limO &&
    ((cOw s).dirty ++ limO).all (covered (σF s) [] (cOw s) (cOf s))

theorem w_cOw0_ok : cOwChk 0 w_cOw0.S1 = true := by decide +kernel

theorem w_cOw1_ok : cOwChk 1 w_cOw1.S1 = true := by decide +kernel

theorem w_cOw2_ok : cOwChk 2 w_cOw2.S1 = true := by decide +kernel

sym_walk w_cOf0 := run code jumpTargets cutsK (cOf 0).i (cOf 0).S

sym_walk w_cOf1 := run code jumpTargets cutsK (cOf 1).i (cOf 1).S

sym_walk w_cOf2 := run code jumpTargets cutsK (cOf 2).i (cOf 2).S

sym_walk w_cA0 := run code jumpTargets cutsK (cA 0).i (cA 0).S

sym_walk w_cA1 := run code jumpTargets cutsK (cA 1).i (cA 1).S

sym_walk w_cA2 := run code jumpTargets cutsK (cA 2).i (cA 2).S

sym_walk w_cSel0 := run code jumpTargets cutsK (cSel 0).i (cSel 0).S

sym_walk w_cSel1 := run code jumpTargets cutsK (cSel 1).i (cSel 1).S

sym_walk w_cSel2 := run code jumpTargets cutsK (cSel 2).i (cSel 2).S

sym_walk w_cP20 := run code jumpTargets cutsK (cP2 0).i (cP2 0).S

sym_walk w_cP21 := run code jumpTargets cutsK (cP2 1).i (cP2 1).S

sym_walk w_cP22 := run code jumpTargets cutsK (cP2 2).i (cP2 2).S

sym_walk w_cS10 := run code jumpTargets cutsK (cSo 0).i (cSo 0).S

sym_walk w_cS11 := run code jumpTargets cutsK (cSo 1).i (cSo 1).S

sym_walk w_cS12 := run code jumpTargets cutsK (cSo 2).i (cSo 2).S

sym_walk w_cE0 := run code jumpTargets cutsK (cE 0).i (cE 0).S

sym_walk w_cE1 := run code jumpTargets cutsK (cE 1).i (cE 1).S

sym_walk w_cE2 := run code jumpTargets cutsK (cE 2).i (cE 2).S

sym_walk w_cF0 := run code jumpTargets cutsK (cFo 0).i (cFo 0).S

sym_walk w_cF1 := run code jumpTargets cutsK (cFo 1).i (cFo 1).S

sym_walk w_cF2 := run code jumpTargets cutsK (cFo 2).i (cFo 2).S

sym_walk w_cC0 := run code jumpTargets cutsK (cC 0).i (cC 0).S

sym_walk w_cC1 := run code jumpTargets cutsK (cC 1).i (cC 1).S

sym_walk w_cC2 := run code jumpTargets cutsK (cC 2).i (cC 2).S

sym_walk w_cAc0 := run code jumpTargets cutsK (cAc 0).i (cAc 0).S

sym_walk w_cAc1 := run code jumpTargets cutsK (cAc 1).i (cAc 1).S

sym_walk w_cAc2 := run code jumpTargets cutsK (cAc 2).i (cAc 2).S

sym_walk w_cFr0 := run code jumpTargets cutsK (cFr 0).i (cFr 0).S

sym_walk w_cFr1 := run code jumpTargets cutsK (cFr 1).i (cFr 1).S

sym_walk w_cFr2 := run code jumpTargets cutsK (cFr 2).i (cFr 2).S

/-- `eq_eval`'s symbol. -/
def eqEvalSym : String := "_RNvNtCs7VU6Pm764Vb_21primitives_x86v3clmul11multilinear7eq_eval"

/-- `accumulate_form`'s symbol. -/
def accFormSym : String := "_RNvNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul4leaf15accumulate_form"

/-- The selector (ghost 101): the block's offset `offsets[b] >> κ`. -/
abbrev selS : Sym := .bin .shr .W64 (.load 10 0 8) (.var 93)

/-- The selector's words written at the edge from `cOf s` to `cSel s` with no bits: the buffer dangling (`8`),
the count `0`, the table's first column. -/
def σSel0 : List (Nat × Sym) :=
  [(101, selS), (85, .ptr 8 0), (99, .load 9 0 8), (100, .lit 8), (102, .lit 0)]

/-- The call of `__rust_alloc(24 (μ - κ), 8)` at 4915: the bits' buffer at ghost 100 (RAX). -/
def cbSa (s : Nat) : CallB :=
  { B := cA s, p := 8, res := [(.rax, 100)], σ := some [(101, selS), (85, .ptr 8 0), (99, .load 9 0 8)],
    ws := some [⟨0, 0, 8, .retAddr⟩, ⟨0, 168, 8, .lit 8⟩, ⟨0, 240, 8, .load 9 0 8⟩],
    args := [(.rdi, sel24), (.rsi, .lit 8)] }

/-- `cOf s`'s walk: no bits (`S0`, an edge to `cSel s`), `__rust_alloc` of them (`S1`). -/
def cOfChk (s : Nat) (S0 S1 : SState) : Bool :=
  leafOk (cOf s) (.edge (cSel s) 8 (some σSel0)
      (some [⟨0, 712, 8, .lit 0⟩, ⟨0, 592, 8, .lit 8⟩, ⟨0, 240, 8, .load 9 0 8⟩])) ⟨[], S0, .at 5026⟩ &&
    leafOk (cOf s) (.callTo (cbSa s)) ⟨[], S1, .call ProverAsm.Runtime.rustAllocLabel 4916⟩

theorem w_cOf0_ok : cOfChk 0 w_cOf0.S0 w_cOf0.S1 = true := by decide +kernel
theorem w_cOf1_ok : cOfChk 1 w_cOf1.S0 w_cOf1.S1 = true := by decide +kernel
theorem w_cOf2_ok : cOfChk 2 w_cOf2.S0 w_cOf2.S1 = true := by decide +kernel

/-- `cA s`'s walk: the bits' buffer (`S0`, an edge to `cSel s`), the allocation's failure (`S1`, 5357). -/
def cAChk (s : Nat) (S0 S1 : SState) : Bool :=
  leafOk (cA s) (.edge (cSel s) 8 (some [(102, selN)]) (some [⟨0, 592, 8, .var 100⟩, ⟨0, 712, 8, selN⟩]))
      ⟨[], S0, .at 5026⟩ &&
    leafOk (cA s) .stop ⟨[], S1, .at 5357⟩ && S1.mem == [⟨0, 592, 8, .var 100⟩, ⟨0, 712, 8, selN⟩]

theorem w_cA0_ok : cAChk 0 w_cA0.S0 w_cA0.S0 = true := by decide +kernel
theorem w_cA1_ok : cAChk 1 w_cA1.S0 w_cA1.S0 = true := by decide +kernel
theorem w_cA2_ok : cAChk 2 w_cA2.S0 w_cA2.S0 = true := by decide +kernel

/-- `ζ[κ..]`'s address, `ζ`'s buffer `24 κ` bytes on. -/
abbrev zetaHi : Sym := adS (.var 55) (muS (adS (.var 93) (muS (.var 93) (.lit 2))) (.lit 8))

/-- The call of `eq_eval(bits, ζ[κ..])` from a walk of side `s`'s selector, the leaf writing `ws` but the return
address: the result at `976` (ghosts 105 to 107). -/
def cbEq (s : Nat) (ws : List Write) : CallB :=
  { B := cE s, p := 8, res := [], resM := [(0, 984, 105), (0, 992, 106), (0, 1000, 107)], clim := [(0, 984, 1008)],
    σ := some [], ws := some (⟨0, 0, 8, .retAddr⟩ :: ws),
    args := [(.rdi, .ptr 0 984), (.rsi, .var 100), (.rdx, selN), (.rcx, zetaHi), (.r8, selN)] }

/-- The ghosts at the first two bits: their index (104), the bits' even count (134), 32 bytes past the buffer (109), the slots (103). -/
def σP0 : List (Nat × Sym) :=
  [(104, .lit 0), (134, .bin .and .W64 (.lit 576460752303423486) selN), (109, adS (.var 100) (.lit 32)),
    (103, .bin .sub .W64 (adS (.var 100) (.lit 32)) (.lit 32))]

/-- The ghosts at a last bit that is the first: its index (104), its slot (103). -/
def σS0 : List (Nat × Sym) :=
  [(104, .lit 0), (103, adS (.var 100) (muS (adS (.lit 0) (muS (.lit 0) (.lit 2))) (.lit 8)))]

/-- The ghosts at the next two bits. -/
def σP : List (Nat × Sym) :=
  [(104, adS (.lit 2) (.var 104)), (109, adS (.lit 48) (.var 109)), (103, .bin .sub .W64 (adS (.lit 48) (.var 109)) (.lit 32))]

/-- The ghosts at the last bit, after the pairs. -/
def σS : List (Nat × Sym) :=
  [(104, adS (.lit 2) (.var 104)),
    (103, adS (.var 100) (muS (adS (adS (.lit 2) (.var 104)) (muS (adS (.lit 2) (.var 104)) (.lit 2))) (.lit 8)))]

/-- `cSel s`'s walk: the panic at `μ < κ` (`S0`), `eq_eval` at no bits (`S1`), two bits (`S2`), one (`S3`). -/
def cSelChk (s : Nat) (S0 S1 S2 S3 : SState) : Bool :=
  leafOk (cSel s) .stop ⟨[], S0, .at 5395⟩ &&
    leafOk (cSel s) (.callTo (cbEq s [])) ⟨[], S1, .call eqEvalSym 5091⟩ &&
    leafOk (cSel s) (.edge (cP2 s) 8 (some σP0) (some [])) ⟨[], S2, .at 5052⟩ &&
    leafOk (cSel s) (.edge (cSo s) 8 (some σS0) (some [])) ⟨[], S3, .at 5071⟩

theorem w_cSel0_ok : cSelChk 0 w_cSel0.S0 w_cSel0.S1 w_cSel0.S2 w_cSel0.S3 = true := by decide +kernel
theorem w_cSel1_ok : cSelChk 1 w_cSel1.S0 w_cSel1.S1 w_cSel1.S2 w_cSel1.S3 = true := by decide +kernel
theorem w_cSel2_ok : cSelChk 2 w_cSel2.S0 w_cSel2.S1 w_cSel2.S2 w_cSel2.S3 = true := by decide +kernel

/-- Bit `i` of the selector (ghost 101) at index `i` (ghost 104), even. -/
abbrev bitLo : Sym :=
  .bin .and .W32 (.bin .shr .W64 (.var 101)
    (.bin .merge .W8 (.un .trunc .W32 (.var 104)) (.bin .and .W8 (.un .trunc .W32 (.var 104)) (.lit 62)))) (.lit 1)

/-- Bit `i + 1` of the selector. -/
abbrev bitHi : Sym :=
  .bin .and .W32 (.bin .shr .W64 (.var 101) (.un .trunc .W32 (adS (.un .trunc .W32 (.var 104)) (.lit 1)))) (.lit 1)

/-- Two bits' slots written: each bit as `F192`, its high words zero. -/
def p2W : List Write :=
  [⟨8, 40, 8, .lit 0⟩, ⟨8, 32, 8, .lit 0⟩, ⟨8, 24, 8, bitHi⟩, ⟨8, 16, 8, .lit 0⟩, ⟨8, 8, 8, .lit 0⟩,
    ⟨8, 0, 8, bitLo⟩]

/-- `cP2 s`'s walk: the next two bits (`S0`), the panic at `μ < κ` (`S1`), `eq_eval` (`S2`), the last bit
(`S3`). -/
def cP2Chk (s : Nat) (S0 S1 S2 S3 : SState) : Bool :=
  leafOk (cP2 s) (.edge (cP2 s) 8 (some σP) (some p2W)) ⟨[], S0, .at 5052⟩ &&
    leafOk (cP2 s) .stop ⟨[], S1, .at 5395⟩ &&
    leafOk (cP2 s) (.callTo (cbEq s p2W)) ⟨[], S2, .call eqEvalSym 5091⟩ &&
    leafOk (cP2 s) (.edge (cSo s) 8 (some σS) (some p2W)) ⟨[], S3, .at 5071⟩

theorem w_cP20_ok : cP2Chk 0 w_cP20.S0 w_cP20.S1 w_cP20.S2 w_cP20.S3 = true := by decide +kernel
theorem w_cP21_ok : cP2Chk 1 w_cP21.S0 w_cP21.S1 w_cP21.S2 w_cP21.S3 = true := by decide +kernel
theorem w_cP22_ok : cP2Chk 2 w_cP22.S0 w_cP22.S1 w_cP22.S2 w_cP22.S3 = true := by decide +kernel

/-- The last bit's slot written. -/
def s1W : List Write :=
  [⟨8, 16, 8, .lit 0⟩, ⟨8, 8, 8, .lit 0⟩, ⟨8, 0, 8, .bin .and .W32 (.bin .shr .W64 (.var 101) (.var 104)) (.lit 1)⟩]

/-- `cSo s`'s walk: the panic at `μ < κ` (`S0`), `eq_eval` (`S1`). -/
def cS1Chk (s : Nat) (S0 S1 : SState) : Bool :=
  leafOk (cSo s) .stop ⟨[], S0, .at 5395⟩ && leafOk (cSo s) (.callTo (cbEq s s1W)) ⟨[], S1, .call eqEvalSym 5091⟩

theorem w_cS10_ok : cS1Chk 0 w_cS10.S0 w_cS10.S1 = true := by decide +kernel
theorem w_cS11_ok : cS1Chk 1 w_cS11.S0 w_cS11.S1 = true := by decide +kernel
theorem w_cS12_ok : cS1Chk 2 w_cS12.S0 w_cS12.S1 = true := by decide +kernel

/-- The form's address (ghost 108). -/
def σE (s : Nat) : List (Nat × Sym) := [(108, formAddr s)]

/-- `cE s`'s walk: the panic at a table past `forms[s]` (`S0`), the form (`S1`, region 9 new). -/
def cEChk (s : Nat) (S0 S1 : SState) : Bool :=
  leafOk (cE s) .stop ⟨[], S0, .at 5409⟩ &&
    leafOk (cE s) (.edge (cFo s) 8 (some (σE s)) (some [])) ⟨[], S1, .at 5093⟩

theorem w_cE0_ok : cEChk 0 w_cE0.S0 w_cE0.S0 = true := by decide +kernel
theorem w_cE1_ok : cEChk 1 w_cE1.S0 w_cE1.S0 = true := by decide +kernel
theorem w_cE2_ok : cEChk 2 w_cE2.S0 w_cE2.S0 = true := by decide +kernel

/-- The call of `free` on the bits' buffer (ghost 100), returning to `cFr s`, under `σ`, the leaf writing `ws` but the return address. -/
def cbFb (s : Nat) (σ : List (Nat × Sym)) (ws : List Write) : CallB :=
  { B := cFr s, p := 8, res := [], σ := some σ, ws := some (⟨0, 0, 8, .retAddr⟩ :: ws), args := [(.rdi, .var 100)] }

/-- Limb `l` of the form's constant with `eq_hi · β` added. -/
def cstE (s l : Nat) : Sym :=
  Decompose.limbEk (.var 105) (.var 106) (.var 107) (xorS (.var 106) (.var 105)) (xorS (.var 107) (.var 106)) (xorS (.var 107) (.var 105))
    (sv s 61) (sv s 62) (sv s 63) (.load 9 (48 + 8 * l) 8) l

/-- What the block's constant writes: the form's constant, `eq_hi`'s limbs and their sums. -/
def cstW (s : Nat) : List Write :=
  [⟨9, 64, 8, cstE s 2⟩, ⟨9, 56, 8, cstE s 1⟩, ⟨9, 48, 8, cstE s 0⟩, ⟨0, 176, 8, xorS (.var 106) (.var 105)⟩, ⟨0, 168, 8, .var 107⟩,
    ⟨0, 160, 8, xorS (.var 107) (.var 106)⟩, ⟨0, 152, 8, xorS (.var 107) (.var 105)⟩, ⟨0, 208, 8, .var 106⟩, ⟨0, 200, 8, .var 105⟩]

/-- The ghosts at the first coordinate: `w`'s first entry (110), the index less one (111), the coordinate (112), the bytes left (113), `eq_hi`'s limbs and their sums (114 to 119), the form (120). -/
def σC (s : Nat) : List (Nat × Sym) :=
  [(110, .bin .sub .W64 (adS (.lit 16) (sv s 59)) (.lit 16)), (111, .lit 18446744073709551615), (112, .load 8 8 8), (113, .bin .shl .W64 (.load 8 16 8) (.lit 5)), (85, .ptr 8 0),
    (114, .var 105), (115, .var 106), (116, xorS (.var 107) (.var 105)), (117, xorS (.var 107) (.var 106)), (118, .var 107), (119, xorS (.var 106) (.var 105)), (120, formAddr s)]

/-- `cFo s`'s walk: the block's constant added, then no coordinates and no bits (`S0`, the blocks loop's head),
`free` of the bits (`S1`), the first coordinate (`S2`). -/
def cFChk (s : Nat) (S0 S1 S2 : SState) : Bool :=
  leafOk (cFo s) (.edge (cH s) 8 (some σH) (some (cstW s))) ⟨[], S0, .at 4871⟩ &&
    leafOk (cFo s) (.callTo (cbFb s σH (cstW s))) ⟨[], S1, .call "free" 5227⟩ &&
    leafOk (cFo s) (.edge (cC s) 8 (some (σC s)) (some (slotW 96 (formAddr s) :: cstW s))) ⟨[], S2, .at 5161⟩

theorem w_cF0_ok : cFChk 0 w_cF0.S0 w_cF0.S1 w_cF0.S2 = true := by decide +kernel
theorem w_cF1_ok : cFChk 1 w_cF1.S0 w_cF1.S1 w_cF1.S2 = true := by decide +kernel
theorem w_cF2_ok : cFChk 2 w_cF2.S0 w_cF2.S1 w_cF2.S2 = true := by decide +kernel

/-- Limb `l` of a coordinate's weight, `eq_hi · w[i]`. -/
def wgtE (l : Nat) : Sym :=
  Decompose.limbE (.var 114) (.var 115) (.var 118) (.var 119) (.var 117) (.var 116) (.load 8 0 8) (.load 8 8 8) (.load 8 16 8) l

/-- The call of `accumulate_form(coordinate, weight, base, form)`, the weight at `272`: `w`'s entry past its first words in R12 (ghost 121), the index one more (111). -/
def cbAf (s : Nat) : CallB :=
  { B := cAc s, p := 8, res := [], σ := some [(121, .ptr 8 16), (111, adS (.var 111) (.lit 1))],
    ws := some [⟨0, 0, 8, .retAddr⟩, ⟨0, 296, 8, wgtE 2⟩, ⟨0, 288, 8, wgtE 1⟩, ⟨0, 280, 8, wgtE 0⟩],
    args := [(.rdi, .var 112), (.rsi, .ptr 0 280), (.rdx, .var 99), (.rcx, .var 120)] }

/-- `cC s`'s walk: the panic at a coordinate past `w` (`S0`), `accumulate_form` (`S1`). -/
def cCChk (s : Nat) (S0 S1 : SState) : Bool :=
  leafOk (cC s) .stop ⟨[], S0, .at 5403⟩ &&
    leafOk (cC s) (.callTo (cbAf s)) ⟨[], S1, .call accFormSym 5218⟩

theorem w_cC0_ok : cCChk 0 w_cC0.S0 w_cC0.S1 = true := by decide +kernel
theorem w_cC1_ok : cCChk 1 w_cC1.S0 w_cC1.S1 = true := by decide +kernel
theorem w_cC2_ok : cCChk 2 w_cC2.S0 w_cC2.S1 = true := by decide +kernel

/-- The next coordinate's ghosts: `w`'s entry (110), the coordinate (112, 32 bytes on), the bytes left (113). -/
def σAc : List (Nat × Sym) :=
  [(110, .bin .sub .W64 (adS (.lit 24) (.var 121)) (.lit 16)), (112, adS (.lit 32) (.var 112)),
    (113, adS (.lit 18446744073709551584) (.var 113))]

/-- `cAc s`'s walk: the next coordinate (`S0`), the blocks loop's head with no bits (`S1`), `free` of them
(`S2`). -/
def cAcChk (s : Nat) (S0 S1 S2 : SState) : Bool :=
  leafOk (cAc s) (.edge (cC s) 8 (some σAc) (some [])) ⟨[], S0, .at 5161⟩ &&
    leafOk (cAc s) (.edge (cH s) 8 (some []) (some [])) ⟨[], S1, .at 4871⟩ &&
    leafOk (cAc s) (.callTo (cbFb s [] [])) ⟨[], S2, .call "free" 5227⟩

theorem w_cAc0_ok : cAcChk 0 w_cAc0.S0 w_cAc0.S1 w_cAc0.S2 = true := by decide +kernel
theorem w_cAc1_ok : cAcChk 1 w_cAc1.S0 w_cAc1.S1 w_cAc1.S2 = true := by decide +kernel
theorem w_cAc2_ok : cAcChk 2 w_cAc2.S0 w_cAc2.S1 w_cAc2.S2 = true := by decide +kernel

/-- `cFr s`'s walk: the blocks loop's head, an edge that writes nothing. -/
def cFrChk (s : Nat) (S0 : SState) : Bool := leafOk (cFr s) (.edge (cH s) 8 (some []) (some [])) ⟨[], S0, .at 4871⟩

theorem w_cFr0_ok : cFrChk 0 w_cFr0.S0 = true := by decide +kernel
theorem w_cFr1_ok : cFrChk 1 w_cFr1.S0 = true := by decide +kernel
theorem w_cFr2_ok : cFrChk 2 w_cFr2.S0 = true := by decide +kernel

end

end ProverAsm.Bus.X64.Balance
