module

public import ProverX64V3Clmul.Execute.WalkMem.E3.Xor.Body.ReadWalks
public meta import ProverX64V3Clmul.Execute.WalkMem.E3.Xor.Body.ReadWalks

/-!
# `walk::<Mem>`'s `Xor`/`Mul` handler (x86-64): the back-solve's tests, the walks

From `3342` (`.LBB484_559`) the tests read the state bytes of `ac`, `aa`, `ab`, each only when
covered (below `used`), so each is a walk whose extra regions are that cell's page entry (`5`) and
the cell (`6`), both read-only:

| walk | from | to |
|---|---|---|
| `tW0` | `3342` | `5400` (`Xor`, or `ac` not covered), `ac`'s page past the table (a panic), `3361` |
| `tWc` | `3361` (`sTc`: RCX the `Mem`, R12 `ac`'s page, R10 `ac`) | `5400` (`ac` not written), `5359` (`aa` not covered), `3369` |
| `tWa` | `3369` (`sTa`: RBP `aa`, RDI the page table) | a panic, `5364` (`ab` covered), `5384` (`aa` written, `ab` not covered), `5400` |
| `tWn` | `5359` | `5400` (`ab` not covered), `5364` (R8 `0`) |
| `tWb` | `5364` (`sTb`: R12 `ab`, RDI the page table) | a panic, `5400` (the two equally written), `5384` |
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E3.Xor

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem

@[expose] public section

/-- At `3361`, `ac`'s state byte: RCX the `Mem`; region `5` the page entry at R12, `6` the cell
R10. -/
def sTc : SState :=
  handlerS [8, 32] [5, 6] [(.rcx, .ptr 2 0)] []
    [(E4.Deref.entryR12, 5, 0), (E4.Deref.cellOf 5 (.reg .r10), 6, 0)]

/-- At `3369`, `aa`'s state byte: RDI the page table; region `5` the page entry of RBP's low
`u32`, `6` the cell RBP. -/
def sTa : SState :=
  handlerS [8, 32] [5, 6] [(.rdi, .load 2 8 8)] []
    [(E4.Deref.entryOf (.un .trunc .W32 (.reg .rbp)), 5, 0), (E4.Deref.cellOf 5 (.reg .rbp), 6, 0)]

/-- At `5364`, `ab`'s state byte: RDI the page table; region `5` the page entry of R12, `6` the
cell R12. -/
def sTb : SState :=
  handlerS [8, 32] [5, 6] [(.rdi, .load 2 8 8)] []
    [(E4.Deref.entryOf (.reg .r12), 5, 0), (E4.Deref.cellOf 5 (.reg .r12), 6, 0)]

/-- The tag's test: R15's low byte zero (`Xor`). -/
def tagC : SBool := .cmp .eq .W8 (.bin .and .W8 (.reg .r15) (.reg .r15)) (.lit 0)

/-- `x ≤ y`, unsigned (`jbe`). -/
def leC (x y : Sym) : SBool := .or (.cmp .ult .W64 x y) (.cmp .eq .W64 x y)

/-- `x > y`, unsigned (`ja`). -/
def gtC (x y : Sym) : SBool := .and (.not (.cmp .ult .W64 x y)) (.not (.cmp .eq .W64 x y))

/-- The cell's state byte is `2` (written). -/
def wrC : SBool := .cmp .eq .W8 (.load 6 28 1) (.lit 2)

/-- The cell's state byte, zero-extended, is `2`. -/
def wrZC : SBool := .cmp .eq .W8 (.un (.zext .W8) .W32 (.load 6 28 1)) (.lit 2)

/-- `sete` into R8B over a `shll $5` of R`r`'s low 16 bits: `wrZC`'s or `wrC`'s bit. -/
def seteS (r : Reg64) (cnd : SBool) : Sym :=
  .bin .merge .W8 (.bin .shl .W32 (.un (.zext .W16) .W32 (.reg r)) (.lit 5)) (.ite cnd (.lit 1) (.lit 0))

/-- R8B against `ab`'s bit (`cmpb %r9b, %r8b`). -/
def sameC : SBool := .cmp .eq .W8 (.reg .r8) (seteS .r12 wrC)

/-- R8B not zero: `aa` written. -/
def aWrC : SBool := .not (.cmp .eq .W8 (.bin .and .W8 (.reg .r8) (.reg .r8)) (.lit 0))

/-- The registers the tests keep. -/
def keepT : List Reg64 := [.rax, .rsi, .rbp, .r13, .r14, .r15]

/-- `ac`'s page (RCX) and offset in it (RDX), from `3361` on. -/
def keepC : List Reg64 := [.rcx, .rdx]

end

set_option Elab.async false

sym_walk tW0 := run code jt [5400, 3361] 3342 sNone
sym_walk tWc := run code jt [5400, 3369, 5359] 3361 sTc
sym_walk tWa := run code jt [5364, 5384, 5400] 3369 sTa
sym_walk tWn := run code jt [5364, 5400] 5359 sNone
sym_walk tWb := run code jt [5384, 5400] 5364 sTb

/-! ## The leaves -/

/-- `ac` at `112(%rsp)` and its low `u32` at `128(%rsp)`. -/
@[expose] public def lim0 : List (Nat × Nat × Nat) := [(0, 120, 128), (0, 136, 144)]

/-- The unknown operand's `u32` at `96(%rsp)`. -/
@[expose] public def lim96 : List (Nat × Nat × Nat) := [(0, 104, 108)]

/-- **`tW0`'s leaves** (`5400` twice, the panic, `3361`): `ac`'s two spills; RBP `aa`'s low half,
R13, R14, R15 kept; at `5400` RAX `used`, R12 `ab`'s low half; at `3361` RAX `used`, RCX the
`Mem`, RSI the pages, R12 `ac`'s page, R10 `ac`'s low half, R11 `ab`'s. -/
public theorem tW0_leaves :
    (∀ S ∈ [tW0.S0, tW0.S1, tW0.S3], writesWithin S lim0 = true ∧ S.reg .rsp = some (.ptr 0 8) ∧
      (∀ i < 8, findWrite 0 (136 + i) S.mem = some (.un .trunc .W32 (.reg .r8), i)) ∧
      (∀ i < 8, findWrite 0 (120 + i) S.mem = some (.reg .r8, i)) ∧
      S.reg .rbp = some (.un .trunc .W32 (.reg .r14)) ∧ S.reg .rax = some (.load 2 736 8) ∧
      ∀ x ∈ [Reg64.r13, .r14, .r15], S.reg x = some (.reg x)) ∧
    (∀ S ∈ [tW0.S0, tW0.S1], S.reg .r12 = some (.un .trunc .W32 (.reg .r13))) ∧
    tW0.S3.reg .rcx = some (.ptr 2 0) ∧ tW0.S3.reg .rsi = some (.load 2 16 8) ∧
    tW0.S3.reg .r12 = some (.bin .shr .W32 (.un .trunc .W32 (.reg .r8)) (.lit 16)) ∧
    tW0.S3.reg .r10 = some (.un .trunc .W32 (.reg .r8)) ∧
    tW0.S3.reg .r11 = some (.un .trunc .W32 (.reg .r13)) := by
  decide +kernel

public theorem slotFree_lim0 : slotFree [] lim0 = true ∧ slotFree [5, 6] lim96 = true := by
  decide +kernel

/-- **`tWc`'s leaves**: nothing written; the tests' registers and R11 kept; at `5400` R12 is R11;
at `5359` and `3369` RDI the page table. -/
public theorem tWc_leaves :
    (∀ S ∈ [tWc.S0, tWc.S1], S.mem = [] ∧ S.reg .rsp = some (.ptr 0 8) ∧
      ∀ x ∈ Reg64.r11 :: keepT, S.reg x = some (.reg x)) ∧
    tWc.S0.reg .r12 = some (.reg .r11) ∧ tWc.S1.reg .rdi = some (.load 2 8 8) ∧
    tWc.S1.reg .rcx = some (.load 5 0 8) ∧
    tWc.S1.reg .rdx = some (.bin .shl .W32 (.un (.zext .W16) .W32 (.reg .r10)) (.lit 5)) := by
  decide +kernel

/-- **`tWa`'s leaves** (`5364`, `5384`, `5400`): the tests' registers kept, R12 is R11; at
`5364` nothing written, RDI the page table, R8 `aa`'s bit; at `5384` and `5400` `ab`'s low half at
`96(%rsp)`, R8 RBP. -/
public theorem tWa_leaves :
    (∀ S ∈ [tWa.S1, tWa.S2], S.reg .rsp = some (.ptr 0 8) ∧ S.reg .r12 = some (.reg .r11) ∧
      S.reg .rdi = some (.load 2 8 8) ∧ ∀ x ∈ keepC ++ keepT, S.reg x = some (.reg x)) ∧
    tWa.S1.mem = [] ∧ tWa.S1.reg .r8 = some (seteS .rbp wrZC) ∧
    writesWithin tWa.S2 lim96 = true ∧
    (∀ i < 4, findWrite 0 (104 + i) tWa.S2.mem = some (.un .trunc .W32 (.reg .r13), i)) ∧
    tWa.S2.reg .r8 = some (.reg .rbp) := by
  decide +kernel

/-- **`tWn`'s leaves**: nothing written, the tests' registers kept, R12 is R11; at `5364` R8
zero. -/
public theorem tWn_leaves :
    (∀ S ∈ [tWn.S0, tWn.S1], S.mem = [] ∧ S.reg .rsp = some (.ptr 0 8) ∧
      S.reg .r12 = some (.reg .r11) ∧ ∀ x ∈ Reg64.rdi :: keepC ++ keepT, S.reg x = some (.reg x)) ∧
    tWn.S1.reg .r8 = some (.lit 0) := by
  decide +kernel

/-- **`tWb`'s leaves** (`5400`, `5384`): the tests' registers and R12 kept; at `5400` nothing
written; at `5384` the unknown operand's low half at `96(%rsp)`, R8 the known one's. -/
public theorem tWb_leaves :
    (∀ S ∈ [tWb.S1, tWb.S2], S.reg .rsp = some (.ptr 0 8) ∧ S.reg .rdi = some (.load 2 8 8) ∧
      ∀ x ∈ Reg64.r12 :: keepC ++ keepT, S.reg x = some (.reg x)) ∧
    tWb.S1.mem = [] ∧ writesWithin tWb.S2 lim96 = true ∧
    (∀ i < 4, findWrite 0 (104 + i) tWb.S2.mem = some (.un .trunc .W32
      (.ite aWrC (.un .trunc .W32 (.reg .r13)) (.un .trunc .W32 (.reg .r14))), i)) ∧
    tWb.S2.reg .r8 = some (.ite aWrC (.un .trunc .W32 (.reg .r14)) (.un .trunc .W32 (.reg .r13))) := by
  decide +kernel

end ProverX64V3Clmul.Execute.WalkMem.E3.Xor
