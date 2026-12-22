module

public import Elf.X64.Sym.Walk
public import Bridge.Elf.X64.Spec.Got
public import Bridge.ProverX64V3Clmul.Code.Execute.MemSpread

/-!
# `Mem::spread` (x86-64): the cuts

`Mem::spread(out, self, c, &v)` (`execute.rs:622`, `ProverX64V3Clmul.Execute.MemSpread.code`) is run
by walks of the symbolic executor from cut to cut. The cuts (directive indices of `code`):

- `0`: the entry: six pushes, `sub $296, %rsp`, `malloc(4)` for the stack `todo` (`vec![cell]`);
  `14` its return: `handle_alloc_error` on null, else `todo = [cell]` (cap `1`, ptr, len `1` at
  `24`, `32`, `40` of the frame), `v`'s words copied to `88`, `80`, `72`, then `34`;
- `29` (`.LMemSpread_2`): the stack's length tested; `34` (`.LMemSpread_3`): the pop, `c`'s hash;
- `49` (`.LMemSpread_4`): a group of the links' probe for `c`; `56` (`.LMemSpread_5`) a matching
  byte; `64` its bucket's key compared with `c`;
- `83` (`.LMemSpread_9`): `c` found at bucket `I` (R8): the two groups' `EMPTY` runs (`lzcntw`,
  `tzcntl`) and `growth_left`; `100` (`.LMemSpread_11`) the control byte written; `102` its mirror,
  `items`, the bucket's `Vec<u32>` moved out, to `144` (the store loop) or `215` (empty);
- `113` (`.LMemSpread_15`): `c` absent (R10 `-1`), to `215`;
- `144` (`.LMemSpread_21`): a linked cell `p` of the moved `Vec` (`16(%rsp)`, R13 the byte offset):
  `Mem::grow` when `used ≤ p`, back at `213`; `149` (`.LMemSpread_22`) the page's bound;
  `157` the page's pointer; `159` the cell: a conflict to `Mem::conflict` (back at `196`), else the
  store and to `180` (`.LMemSpread_28`), the cell's old state linked or not;
- `180`: a linked cell pushed: `grow_one` of the stack when full (back at `188`), `137` the push;
  `140` (`.LMemSpread_20`) the next cell, to `144` or `215`;
- `215` (`.LMemSpread_34`): the moved `Vec` freed (back at `221`), to `29`;
- `222` (`.LMemSpread_36`): `Ok` (`-1` at `out`), the stack freed (a tail call of `free`) or `ret`;
- `196`: after `Mem::conflict`, the error copied to the frame, to `238` (`.LMemSpread_39`): the
  error copied to `out`, the moved `Vec` freed (back at `253`), the stack freed or `ret`.

Region 0 is the frame: the 360 bytes from 352 below the entry's RSP (a callee's return address at
0, the 296 bytes of locals at 8, the six pushes at 304, the return address at 352), so that frame
offset `o` of the code is region offset `o + 8`. In the body, region 1 is the `Mem` (R12, 768
bytes) and region 2 `v` (R15, 24 bytes, read-only).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.Spread

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- The frame's bytes. -/
abbrev frameBytes : Nat := 360

/-- The walks' cuts. -/
def cuts : List Nat :=
  [29, 34, 49, 56, 64, 83, 100, 102, 113, 137, 140, 144, 149, 157, 159, 180, 215, 222, 238, 253]

/-- Whether `S` holds each of `rs` as its atom. -/
def keepsAll (S : SState) (rs : List Reg64) : Bool := rs.all fun r ↦ S.reg r == some (.reg r)

/-- XMM0 to XMM3 as their atoms. -/
def xL (r : RegMm) : List Sym := mkLanes 8 (Sym.vreg r)

/-- `S` with XMM0 to XMM3 their atoms. -/
def withX (S : SState) : SState :=
  (((S.setVReg .mm0 (xL .mm0)).setVReg .mm1 (xL .mm1)).setVReg .mm2 (xL .mm2)).setVReg .mm3
    (xL .mm3)

/-- RSP at frame offset `0`, R12 the `Mem`, R15 `v`. -/
def body : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.r12, .ptr 1 0), (.r15, .ptr 2 0)]

/-- A state of the body: the frame, the `Mem`, `v` (read-only) and the regions `ex` (`ro` of them
read-only), the registers `k` known, the labels `lab`, the aliases `al`. -/
def bodyS (ro ex : List Nat) (k : List (Reg64 × Sym) := []) (lab : List (Label × Nat) := [])
    (al : List (Sym × Nat × Int) := []) : SState :=
  withX (initRo (2 :: ro) ([frameBytes, 768, 24] ++ ex) (k ++ body) lab [] al)

/-- At the entry: the frame (RSP at its offset 352), the `Mem` (RSI), `v` (RCX), `malloc`'s GOT
slot. -/
def entS : SState :=
  withX (initRo [1, 2, 3] [frameBytes, 768, 24, 8] [(.rsp, .ptr 0 352), (.rsi, .ptr 1 0),
    (.rcx, .ptr 2 0)] [(gotLabel "malloc", 3)])

/-- After `malloc`, null. -/
def nullS : SState := bodyS [] [] [(.rax, .lit 0)]

/-- After `malloc`, the block (region 3). -/
def allocS : SState := bodyS [] [4] [(.rax, .ptr 3 0)]

/-- The popped cell's address, `RAX + 4 RBP - 4`. -/
def popA : Sym :=
  mkAdd64 (mkAdd64 (.reg .rax) (mkBin .mul .W64 (.reg .rbp) (.lit 4))) (.lit (2 ^ 64 - 4))

/-- The pop: the cell (region 3). -/
def popS : SState := bodyS [3] [4] [] [] [(popA, 3, 0)]

/-- A group of the probe at `RBX + (RCX & RSI)` (region 3). -/
def grpS : SState :=
  bodyS [3] [16] [] [] [(mkAdd64 (.reg .rbx) (mkBin .and .W64 (.reg .rcx) (.reg .rsi)), 3, 0)]

/-- A matching byte. -/
def bitS : SState := bodyS [] []

/-- The bucket's key compared, 32 below R9 (region 3, the bucket). -/
def cmpS : SState := bodyS [3] [32] [(.r9, .ptr 3 32)]

/-- The group before bucket R8, at `RBX + ((R8 - 16) & RSI)` (region 3), and the group at
`RBX + R8` (region 4). -/
def eraseS : SState :=
  bodyS [3, 4] [16, 16] [] []
    [(mkAdd64 (.reg .rbx) (mkBin .and .W64 (mkAdd64 (.reg .r8) (.lit (2 ^ 64 - 16))) (.reg .rsi)),
      3, 0), (mkAdd64 (.reg .rbx) (.reg .r8), 4, 0)]

/-- The control byte at `RBX + R8` (region 3). -/
def setS : SState := bodyS [] [1] [] [] [(mkAdd64 (.reg .rbx) (.reg .r8), 3, 0)]

/-- The mirror's byte at `RBX + RCX + 16` (region 3), the bucket 32 below R9 (region 4). -/
def mirrorS : SState :=
  bodyS [4] [1, 32] [(.r9, .ptr 4 32)] [] [(mkAdd64 (mkAdd64 (.reg .rbx) (.reg .rcx)) (.lit 16), 3, 0)]

/-- `c` absent: R10 `-1`. -/
def missS : SState := bodyS [] [] [(.r10, .lit (2 ^ 64 - 1))]

/-- A linked cell at `16(%rsp) + R13` (region 3). -/
def elemS : SState := bodyS [3] [4] [] [] [(mkAdd64 (.load 0 24 8) (.reg .r13), 3, 0)]

/-- The frame, the `Mem` and `v`. -/
def plainS : SState := bodyS [] []

/-- The page's pointer at `RAX + 8 RDI` (region 3). -/
def pageS : SState :=
  bodyS [3] [8] [] [] [(mkAdd64 (.reg .rax) (mkBin .mul .W64 (.reg .rdi) (.lit 8)), 3, 0)]

/-- The cell at `RDX + RCX` (region 3). -/
def cellS : SState := bodyS [] [32] [] [] [(mkAdd64 (.reg .rdx) (.reg .rcx), 3, 0)]

/-- The push at `RAX + 4 RBP` (region 3). -/
def pushS : SState :=
  bodyS [] [4] [] [] [(mkAdd64 (.reg .rax) (mkBin .mul .W64 (.reg .rbp) (.lit 4)), 3, 0)]

/-- `free`'s GOT slot (region 3). -/
def freeS : SState := bodyS [3] [8] [] [(gotLabel "free", 3)]

/-- `out`, at `48(%rsp)` (region 3), and `free`'s GOT slot (region 4). -/
def outS : SState := bodyS [4] [104, 8] [] [(gotLabel "free", 4)] [(.load 0 56 8, 3, 0)]

/-! ## The probe's and the erase's terms -/

/-- The popped cell, a `u32` (region 3 of `popS`). -/
def keyS : Sym := .load 3 0 4

/-- `Fold`'s multiplier. -/
def kLit : Sym := .lit 11400714819323198485

/-- The cell's hash: the halves of the 128-bit product xored (`mulx`, `xor`). -/
def hashS : Sym := .bin .xor .W64 (.bin .mulhi .W64 kLit keyS) (.bin .mul .W64 kLit keyS)

/-- The low half's top 7 bits (`shr $57`), the hash's `h2`. -/
def h2S : Sym := .bin .shr .W64 (.bin .mul .W64 kLit keyS) (.lit 57)

/-- XMM0 after `vpbroadcastb`: `h2` in each byte. -/
def h2L : List Sym := mkLanes 2 fun _ ↦ rep8 (mkUn .trunc .W8 (.un .trunc .W32 h2S))

/-- A vector of all ones (`vpcmpeqd x, x, x`). -/
def onesL : List Sym := mkLanes 2 fun _ ↦ .lit 18446744073709551615

/-- The group of 16 control bytes in region `r`. -/
def grpL (r : Nat) : List Sym := [.load r 0 8, .load r 8 8]

/-- The group's bytes equal to XMM0's (`h2`). -/
def grpMask : Sym := movmskB 16 (cmpeqBLanes 2 (grpL 3) (xL .mm0))

/-- The group's `EMPTY` bytes. -/
def emptyMask : Sym := movmskB 16 (cmpeqBLanes 2 (grpL 3) onesL)

/-- XMM1's `EMPTY` bytes. -/
def emptyMask1 : Sym := movmskB 16 (cmpeqBLanes 2 (xL .mm1) onesL)

/-- The `EMPTY` bytes of the group before the bucket (region 3 of `eraseS`). -/
def befMask : Sym := movmskB 16 (cmpeqBLanes 2 onesL (grpL 3))

/-- The `EMPTY` bytes of the group at the bucket (region 4 of `eraseS`). -/
def atMask : Sym := movmskB 16 (cmpeqBLanes 2 onesL (grpL 4))

/-- A mask of 16 tested on 32 bits. -/
def zeroOf (M : Sym) : SBool := .cmp .eq .W32 (.bin .and .W32 M M) (.lit 0)

/-- No byte of the group is `h2`. -/
def zX : SBool := zeroOf grpMask

/-- The bucket's key is the cell (EDX). -/
def zK : SBool := .cmp .eq .W32 (.reg .rdx) (.load 3 0 4)

/-- `R10 - 1` on 32 bits (`lea -1(%r10), %r8d`). -/
def r10m1 : Sym := .un .trunc .W32 (.bin .add .W64 (.reg .r10) (.lit 18446744073709551615))

/-- Its 16 bits `and` R10's (`andw %r10w, %r8w`). -/
def andLow : Sym := .bin .and .W16 r10m1 (.reg .r10)

/-- The matching bytes left after the lowest, nonzero. -/
def zB : SBool := (SBool.cmp .eq .W16 andLow (.lit 0)).not

/-- R10 with its lowest set bit cleared. -/
def clrLow : Sym := .un .trunc .W32 (.bin .merge .W16 r10m1 andLow)

/-- The bucket of the lowest matching byte, `(RCX + tzcnt R10) & RSI`. -/
def bucketIdx : Sym :=
  .bin .and .W64 (.bin .add .W64 (.reg .rcx) (.un .ctz .W32 (.reg .r10))) (.reg .rsi)

/-- The bucket's end, `RBX - 32 · bucket`. -/
def bucketEnd : Sym := .bin .sub .W64 (.reg .rbx) (.bin .shl .W64 bucketIdx (.lit 5))

/-- The two `EMPTY` runs about the bucket: `lzcntw` of the group before's, `tzcntl` of the
group's with bit 16 set, added (`addl`). -/
def runSum : Sym :=
  .bin .add .W32 (.bin .merge .W16 befMask (.un .clz .W16 befMask))
    (.un .ctz .W32 (.bin .or .W32 atMask (.lit 65536)))

/-- `cmpw $15, %si; ja`: the runs make a group, the bucket `DELETED`. -/
def zDel : SBool :=
  .and (SBool.cmp .ult .W16 runSum (.lit 15)).not (SBool.cmp .eq .W16 runSum (.lit 15)).not

end

end ProverX64V3Clmul.Execute.WalkMem.Spread
