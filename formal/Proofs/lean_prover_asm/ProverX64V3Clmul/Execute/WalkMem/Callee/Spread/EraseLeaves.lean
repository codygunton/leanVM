module

public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.ProbeLeaves
public meta import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.States
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `Mem::spread` (x86-64): the erase's leaves

The leaves of the walks that take the found bucket out of the links' table (`wErase`, `wSet`,
`wMirror`) and of the miss (`wMiss`):

- `wErase` (`83`): the two `EMPTY` runs; `DELETED` (`zDel`) or `EMPTY`, then `growth_left` one up;
- `wSet` (`100`): the byte at the bucket; `wMirror` (`102`): the byte at its mirror, `items` one
  down, the bucket's `Vec` moved to the frame (its capacity at `0`, its pointer at `16` and `64`,
  its length at `56`), RBX its length in bytes and R13 `0`: to the store loop (`144`), or to
  `215` when empty; the `None` case (`113`) is refuted by the capacity;
- `wMiss` (`113`): no `Vec`: capacity `0`, pointer `4` (dangling), to `215`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.Spread

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Execute.MemSpread

set_option Elab.async false

public section

sym_walk wErase := run code (jumpTable code) cuts 83 eraseS
sym_walk wSet := run code (jumpTable code) cuts 100 setS
sym_walk wMirror := run code (jumpTable code) cuts 102 mirrorS
sym_walk wMiss := run code (jumpTable code) cuts 113 missS

end

@[expose] public section

/-- A body walk's leaf: RSP at frame offset `8`, R12 the `Mem`, R15 `v`. -/
def bodyOk (S : SState) : Bool :=
  S.reg .rsp == some (.ptr 0 8) && S.reg .r12 == some (.ptr 1 0) && S.reg .r15 == some (.ptr 2 0)

/-- The group before's position, `(R8 - 16) & RSI`. -/
def befPos : Sym := .bin .and .W64 (.bin .add .W64 (.reg .r8) (.lit 18446744073709551600)) (.reg .rsi)

/-- `lzcntw` of the group before's `EMPTY` mask, merged into DX. -/
def lzM : Sym := .bin .merge .W16 befMask (.un .clz .W16 befMask)

/-- DL `DELETED` (`movb $-128, %dl`). -/
def delByte : Sym := .bin .merge .W8 lzM (.lit 128)

/-- DL `EMPTY` (`movb $-1, %dl`). -/
def empByte : Sym := .bin .merge .W8 delByte (.lit 255)

/-- The bucket's `Vec` is `None` (`cmpq $-1, -24(%r9)`). -/
def capNone : SBool := .cmp .eq .W64 (.load 4 8 8) (.lit 18446744073709551615)

/-- The `Vec`'s length, `0` for `None`. -/
def lenI : Sym := .ite capNone (.lit 0) (.load 4 24 8)

/-- The `Vec`'s capacity, `0` for `None`. -/
def capI : Sym := .ite capNone (.lit 0) (.load 4 8 8)

/-- The `Vec`'s pointer, `4` (dangling) for `None`. -/
def ptrI : Sym := .ite capNone (.lit 4) (.load 4 16 8)

/-- The `Vec`'s frame writes: the pointer at `16` (`24` of the region), the length at `56`, the
capacity at `0`, the pointer again at `64`. -/
def vecW : List Write :=
  [⟨0, 24, 8, ptrI⟩, ⟨0, 72, 8, .load 4 16 8⟩, ⟨0, 8, 8, capI⟩, ⟨0, 64, 8, .load 4 24 8⟩]

/-- The erase's last writes: `items` one down, the mirror's byte. -/
def mirW : List Write :=
  [⟨1, 720, 8, .bin .sub .W64 (.load 1 720 8) (.lit 1)⟩, ⟨3, 0, 1, .un .trunc .W8 (.reg .rdx)⟩]

theorem wErase_eq : run code (jumpTable code) cuts 83 eraseS = some
    [⟨[(zDel, true)], wErase.S0, .at 100⟩, ⟨[(zDel, false)], wErase.S1, .at 100⟩] := by
  rw [wErase]
  decide +kernel

theorem wErase_S0 : bodyOk wErase.S0 = true ∧ wErase.S0.mem = [] ∧
    keepsAll wErase.S0 [.rax, .rbx, .rbp, .rdi, .r8, .r9, .r10, .r11, .r13, .r14] = true ∧
    wErase.S0.reg .rcx = some befPos ∧ wErase.S0.reg .rdx = some delByte := by
  decide +kernel

theorem wErase_S1 : bodyOk wErase.S1 = true ∧
    wErase.S1.mem = [⟨1, 712, 8, .bin .add .W64 (.load 1 712 8) (.lit 1)⟩] ∧
    keepsAll wErase.S1 [.rax, .rbx, .rbp, .rdi, .r8, .r9, .r10, .r11, .r13, .r14] = true ∧
    wErase.S1.reg .rcx = some befPos ∧ wErase.S1.reg .rdx = some empByte := by
  decide +kernel

theorem wSet_eq : run code (jumpTable code) cuts 100 setS = some [⟨[], wSet.S0, .at 102⟩] := by
  rw [wSet]

theorem wSet_S0 : bodyOk wSet.S0 = true ∧ wSet.S0.mem = [⟨3, 0, 1, .un .trunc .W8 (.reg .rdx)⟩] ∧
    keepsAll wSet.S0 [.rax, .rbx, .rcx, .rdx, .rbp, .rdi, .r8, .r9, .r10, .r11, .r13, .r14] =
      true := by
  decide +kernel

theorem wMirror_eq : run code (jumpTable code) cuts 102 mirrorS = some
    [⟨[(capNone, true)], wMirror.S0, .at 113⟩,
     ⟨[(.cmp .eq .W64 (.bin .and .W64 lenI lenI) (.lit 0), true), (capNone, false)], wMirror.S1,
       .at 215⟩,
     ⟨[(.cmp .eq .W64 (.bin .and .W64 lenI lenI) (.lit 0), false), (capNone, false)], wMirror.S2,
       .at 144⟩] := by
  rw [wMirror]
  decide +kernel

theorem wMirror_S1 : bodyOk wMirror.S1 = true ∧ wMirror.S1.mem = vecW ++ mirW ∧
    keepsAll wMirror.S1 [.rbp] = true := by
  decide +kernel

theorem wMirror_S2 : bodyOk wMirror.S2 = true ∧ wMirror.S2.mem = vecW ++ mirW ∧
    keepsAll wMirror.S2 [.rbp] = true ∧ wMirror.S2.reg .rbx = some (.bin .shl .W64 lenI (.lit 2)) ∧
    wMirror.S2.reg .r13 = some (.lit 0) := by
  decide +kernel

theorem wMiss_eq : run code (jumpTable code) cuts 113 missS = some [⟨[], wMiss.S0, .at 215⟩] := by
  rw [wMiss]

theorem wMiss_S0 : bodyOk wMiss.S0 = true ∧ keepsAll wMiss.S0 [.rbp] = true ∧
    wMiss.S0.mem = [⟨0, 24, 8, .lit 4⟩, ⟨0, 72, 8, .reg .r14⟩, ⟨0, 8, 8, .lit 0⟩,
      ⟨0, 64, 8, .load 0 64 8⟩] := by
  decide +kernel

end

end ProverX64V3Clmul.Execute.WalkMem.Spread
