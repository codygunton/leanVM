module

public import Elf.X64.Sym.Cfg.Got
public import Elf.X64.Sym.Cfg.Call2

/-!
# `walk::<Segment>`'s cell-address checks (x86-64): the cuts' shape

`cell_at(fp, o)?` (`execute.rs`), inlined in the opcode handlers (`Xor`/`Mul`, `Set`, `Jump`,
`Deref`'s `a3`): the cell `fp + o`, past `MAX_CELLS` (`2^28`) an `ExecError::new` of
`OutOfMemory` and an error exit. A piece of such checks runs over cuts of one region, the frame
below the loop's RSP `R` (ghost 17, `R - 8`: the return slot, then 2792 bytes; its `8` is `R`),
built by `mkCut` with the piece's dirty ranges `dl`:

- `fpS`, `frameWords`: `fp` (ghost 30, the word at `64(%rsp)`), the program and the pc
  (ghosts 31, 32, `ExecError::new`'s site), and `xWord o`, a word of the frame as ghost 33;
- `cellS`, `cellLoS`, `cellHiS`: a cell as the code adds it, `fp` plus a register, the low `u32`
  of a register, or ghost 33; `cellLt` its test against `MAX_CELLS`;
- `afterErr dl ret`, `exitErr dl e`: after `ExecError::new` (the error's capacity, ghost 40, at
  `192(%rsp)`) and at the error exit `e`; `niche`, the `Ok` niche's test between them;
- `ErrSrc`, `exitSyms`, `exitSrc`: the registers an error exit copies the error from
  (`ErrExitRegs`), and what the exit's leaf holds of them.

The checks a piece's walks pass (`EdgeOk`, `CallOk`, `ExitOk`, `cwOk`, `dirtyOk`) are decided in
the piece's own walk module (`decide +kernel`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.CellsKit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The walk's frame below the loop's RSP: the return slot, 2744 bytes of locals, six pushes. -/
abbrev frameBytes : Nat := 2800

/-- The one region: the frame (ghost 17). -/
def rs : List (Nat × Nat) := [(17, frameBytes + 8)]

/-- `fp`, the word at `64(%rsp)` (ghost 30). -/
def fpS : Sym := .var 30

/-- The loop's locals: `fp` (`64`), the program (`128`) and the pc (`136`) for
`ExecError::new`. -/
def frameWords : List Write :=
  [⟨0, 72, 8, fpS⟩, ⟨0, 136, 8, .var 31⟩, ⟨0, 144, 4, .var 32⟩]

/-- The frame's word at `o(%rsp)` as ghost 33. -/
def xWord (o : Nat) : Write := ⟨0, o + 8, 8, .var 33⟩

/-- The words a piece's entry may know: the loop's locals and the frame's word at `xo(%rsp)`. -/
def knownWords (xo : Nat) : List Write := frameWords ++ [xWord xo]

/-- `ExecError::new`'s site arguments, loaded before the test and kept: RSI the program, EDX the
pc. -/
def siteRegs : List (Reg64 × Sym) := [(.rsi, .var 31), (.rdx, .un (.bytes 0 4) .W64 (.var 32))]

/-- A cut of a piece at `i` with the dirty ranges `dl`, R15 the entry's. -/
def mkCut (dl : List (Nat × Nat × Nat)) (i : Nat) (regs : List (Reg64 × Sym)) (ws : List Write)
    (ret : Nat := 0) : Cut2 where
  i := i
  rs := rs
  regs := regs ++ [(.r15, .var 15)]
  words := ws
  dirty := dl
  ret := ret

/-- After `ExecError::new` at `ret`: the error's site capacity (ghost 40) at `192(%rsp)`. -/
def afterErr (dl : List (Nat × Nat × Nat)) (ret : Nat) : Cut2 :=
  mkCut dl ret [(.rsp, .ptr 0 8)] [⟨0, 200, 8, .var 40⟩]

/-- The error exit `e`, the error at `192(%rsp)`. -/
def exitErr (dl : List (Nat × Nat × Nat)) (e : Nat) : Cut2 :=
  mkCut dl e [(.rsp, .ptr 0 8)] [⟨0, 200, 8, .var 40⟩]

/-- A cell, register `j` plus `fp`. -/
def cellS (j : Nat) : Sym := .bin .add .W64 (.var j) fpS

/-- A cell, `fp` plus the low `u32` of register `j`. -/
def cellLoS (j : Nat) : Sym := .bin .add .W64 fpS (.un .trunc .W32 (.var j))

/-- A cell, `fp` plus ghost `j`. -/
def cellHiS (j : Nat) : Sym := .bin .add .W64 fpS (.var j)

/-- A cell's test against `MAX_CELLS`. -/
def cellLt (s : Sym) : SBool := .cmp .ult .W64 s (.lit 268435456)

/-- The `Ok` niche test after `ExecError::new`. -/
def niche : SBool := .not (.cmp .eq .W64 (.var 40) (.lit 18446744073709551615))

/-- `ExecError::new`'s call: the return slot and the fault's tag. -/
def limErr : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 536, 540)]

/-- The error's 104 bytes, which `ExecError::new` writes. -/
def climErr : List (Nat × Nat × Nat) := [(0, 200, 304)]

/-- The error's site capacity, the call's memory result (ghost 40). -/
def resErr : List (Nat × Nat × Nat) := [(0, 200, 40)]

/-- **Where an error exit copies the error's `u32` at `200(%rsp)` from**: a register's low half,
or the frame's word at `o(%rsp)` (`ErrRegsR`, `ErrRegsW`). -/
inductive ErrSrc where
  | reg (r : Reg64)
  | word (o : Nat)
  deriving DecidableEq

/-- **What an exit's leaf `S` holds of the registers the exit copies from**: RAX the error's word
at `192(%rsp)` (ghost 40, `afterErr`'s), and the `u32` at `200(%rsp)` in the register or stored at
`o(%rsp)`. -/
def exitSyms : ErrSrc → SState → Bool
  | .reg r, S => S.reg .rax == some (.var 40) && S.reg r == some (.load 0 208 4)
  | .word o, S => S.reg .rax == some (.var 40) &&
      (List.range 8).all fun i ↦ findWrite 0 (o + 8 + i) S.mem == some (.load 0 208 4, i)

/-- A frame word's source lies below the error at `192(%rsp)`. -/
def ErrSrc.fits : ErrSrc → Bool
  | .reg _ => true
  | .word o => o + 8 ≤ 192

/-- The source of each error exit after `ExecError::new` (`ErrExitRegs`'s table). -/
def exitSrc : Nat → Option ErrSrc
  | 9593 => some (.reg .rbx)
  | 9660 => some (.reg .r12)
  | 9884 => some (.word 48)
  | 9927 => some (.reg .rbp)
  | 10452 => some (.word 64)
  | 10464 => some (.reg .r14)
  | _ => none

/-- **A piece's writes on its way through**: frame ranges `(o, n)` from `R`, in the frame. -/
def cwOk (cw : List (Nat × Nat)) : Bool :=
  cw.all fun q ↦ 0 < q.2 && q.1 + q.2 ≤ frameBytes

/-- **The dirty ranges `dl` are the handler's writes `fwl`** (`frameW`'s ranges): each in region
0, below the rows' tables (`1160`, `R + 1152`), and the return slot or in one of `fwl`'s ranges,
which are in the frame. -/
def dirtyOk (dl : List (Nat × Nat × Nat)) (fwl : List (Nat × Nat)) : Bool :=
  dl.all fun q ↦ q.1 == 0 && q.2.2 ≤ 1160 &&
    ((q.2.1 == 0 && q.2.2 ≤ 8) ||
      fwl.any fun w ↦ w.1 + 8 ≤ q.2.1 && q.2.2 ≤ w.1 + 8 + w.2 && w.1 + w.2 ≤ frameBytes &&
        0 < w.2)

/-- **A leaf to the next cut** `B`: the edge's check, the covering, the leaf's writes `lim` in the
piece's writes `cw`. -/
abbrev EdgeOk (cw : List (Nat × Nat)) (A B : Cut2) (S : SState) (lim : List (Nat × Nat × Nat)) :
    Prop :=
  edgeOk2 [] A B 1 S lim = true ∧ (A.dirty ++ lim).all (covered [] [] A B) = true ∧
    ∀ q ∈ lim, ∃ w ∈ cw, q = (0, w.1 + 8, w.1 + 8 + w.2)

/-- **A leaf calling `ExecError::new`** from `A`, returning at `ret`: the call's check, its writes
`lim` in the frame, RSP the return slot, RDI the error at `192(%rsp)`, RCX the fault at
`528(%rsp)` holding `OutOfMemory`'s tag `6`, RSI the program. -/
abbrev CallOk (dl : List (Nat × Nat × Nat)) (A : Cut2) (ret : Nat) (S : SState)
    (lim : List (Nat × Nat × Nat)) : Prop :=
  callOk2 [] [] resErr A (afterErr dl ret) 1 S lim climErr [] = true ∧
    writesWithin S lim = true ∧
    (A.dirty ++ lim ++ climErr).all (covered [] (exOf [] resErr) A (afterErr dl ret)) = true ∧
    lim.all (fun q ↦ q.1 == 0 && decide (q.2.2 ≤ frameBytes + 8)) = true ∧
    S.reg .rsp = some (.ptr 0 0) ∧ S.reg .rdi = some (.ptr 0 200) ∧
    S.reg .rcx = some (.ptr 0 536) ∧ S.reg .rsi = some (.var 31) ∧
    ∀ i < 4, findWrite 0 (536 + i) S.mem = some (.lit 6, i)

/-- **A leaf from `afterErr dl ret` to the error exit `e`**: the edge's check, the covering, its
writes at most the frame's word at `slot(%rsp)`, holding the registers the exit copies from. -/
abbrev ExitOk (dl : List (Nat × Nat × Nat)) (ret e : Nat) (S : SState)
    (lim : List (Nat × Nat × Nat)) (slot : Nat) (src : ErrSrc) : Prop :=
  edgeOk2 [] (afterErr dl ret) (exitErr dl e) 1 S lim = true ∧
    ((afterErr dl ret).dirty ++ lim).all (covered [] [] (afterErr dl ret) (exitErr dl e)) = true ∧
    (∀ q ∈ lim, q = (0, slot + 8, slot + 16)) ∧ exitSyms src S = true ∧ src.fits = true

end

end ProverX64V3Clmul.Execute.SegWalk.CellsKit
