module

public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.EraseLeaves
public import ProverX64V3Clmul.Execute.Links.Env
public import ProverX64V3Clmul.Execute.SegWalk.Callees
public import ProverX64V3Clmul.Execute.WalkMem.Callees
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentSpread
public import Bridge.ProverAsm.Statement.RawVec

/-!
# `Segment::spread` (x86-64): the cuts and what each walk does

`Segment::spread(self, c, &v)` (`segments.rs:606`, `ProverX64V3Clmul.Execute.SegmentSpread.code`)
is run by walks of the symbolic executor from cut to cut. The cuts (directive indices of `code`):

- `0` the entry: six pushes, `sub $104, %rsp`, `malloc(4)` for the stack `todo`; `13` its return;
- `29` the loop's head; `34` the pop, the cell's hash; `49` a group of the links' probe, `56` a
  matching byte, `64` its bucket's key;
- `83` the cell's bucket found: the `EMPTY` runs about it; `100` its control byte written; `102` the
  byte's mirror, `items`, the `Vec` moved out; `114` the cell has no links;
- `140` a linked cell: own (`160`, its page's pointer `168`) or not (`171`, `Segment::over`); `175` the
  cell at RAX: the store; `134` the conflict, `204` the event's room, `209` the event, `222` pushed
  when linked: `230` after `grow_one`, `232` the push; `136` the next cell;
- `241` the moved `Vec` freed, `246` after `free`; `247` the end: the stack freed or `ret`;
- `268` a cell of no page: a stop.

Region 0 is the frame: the 168 bytes from 160 below the entry's RSP (a callee's return address at
0, the 104 bytes of locals at 8, the six pushes at 112, the return address at 160), so that frame
offset `o` of the code is region offset `o + 8`. Region 1 is the segment (R14, 272 bytes), region 2
the word `v`, read-only; each state adds the regions its walk reads or writes, from 3. The probe's and
the erase's terms are `Mem::spread`'s (`WalkMem.Callee.Spread.States`), the control bytes at RAX.

A walk's leaves are `Links.Exp`s: conditions, stop, and the registers, vectors and writes that
matter after it. `Segment::spread`'s walks have the leaves expected here (`Spread.Walks`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Spread

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.WalkMem (u32GrowOneLabel)
open ProverX64V3Clmul.Execute.WalkMem.Spread (xL withX hashS keyS h2L grpL grpMask emptyMask
  emptyMask1 zeroOf zX zK zB clrLow bucketIdx zDel befPos delByte empByte capNone lenI capI ptrI)
open ProverX64V3Clmul.Execute.Links (Exp ok)
open ProverAsm.Statement.RawVec (eventGrowOneSym)

@[expose] public section

/-- The frame's bytes. -/
abbrev frameBytes : Nat := 168

/-- The walks' cuts. -/
def cuts : List Nat :=
  [29, 34, 49, 56, 64, 83, 100, 102, 114, 134, 136, 140, 160, 168, 171, 175, 204, 209, 222, 232, 241,
    247, 268]

/-! ## The states at the cuts -/

/-- RSP at frame offset `0`, R14 the segment. -/
def body : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.r14, .ptr 1 0)]

/-- A state of the body: the frame, the segment, `v` (read-only) and the regions `ex` (`ro` of them
read-only), the registers `k` known, the labels `lab`, the aliases `al`. -/
def bodyS (ro ex : List Nat) (k : List (Reg64 × Sym) := []) (lab : List (Label × Nat) := [])
    (al : List (Sym × Nat × Int) := []) : SState :=
  withX (initRo (2 :: ro) ([frameBytes, 272, 24] ++ ex) (k ++ body) lab [] al)

/-- The entry: RSP at the frame's `160`, the segment (RDI), the word (RDX), `malloc`'s GOT slot. -/
def entS : SState :=
  withX (initRo [2, 1, 3] [frameBytes, 272, 24, 8] [(.rsp, .ptr 0 160), (.rdi, .ptr 1 0),
    (.rdx, .ptr 2 0)] [(gotLabel "malloc", 3)])

/-- After `malloc`: no memory. -/
def nullS : SState := bodyS [] [] [(.rax, .lit 0)]

/-- After `malloc`: the block (region 3). -/
def allocS : SState := bodyS [] [4] [(.rax, .ptr 3 0), (.rbx, .ptr 2 0)]

/-- The frame, the segment and the word. -/
def plainS : SState := bodyS [] []

/-- The popped cell's address, `R15 + 4 RAX - 4`. -/
def popA : Sym :=
  mkAdd64 (mkAdd64 (.reg .r15) (mkBin .mul .W64 (.reg .rax) (.lit 4))) (.lit (2 ^ 64 - 4))

/-- The stack's top. -/
def popS : SState := bodyS [3] [4] [] [] [(popA, 3, 0)]

/-- A group's address, `RAX + (RCX & RSI)`. -/
def grpA : Sym := mkAdd64 (.reg .rax) (mkBin .and .W64 (.reg .rcx) (.reg .rsi))

/-- A group of the probe. -/
def grpS : SState := bodyS [3] [16] [] [] [(grpA, 3, 0)]

/-- The bucket below R9. -/
def cmpS : SState := bodyS [3] [32] [(.r9, .ptr 3 32)]

/-- The address of the group before bucket R8. -/
def befA : Sym :=
  mkAdd64 (.reg .rax) (mkBin .and .W64 (mkAdd64 (.reg .r8) (.lit (2 ^ 64 - 16))) (.reg .rsi))

/-- Bucket R8's control byte's address. -/
def setA : Sym := mkAdd64 (.reg .rax) (.reg .r8)

/-- The group before bucket R8 (region 3) and the group at it (region 4). -/
def eraseS : SState := bodyS [3, 4] [16, 16] [] [] [(befA, 3, 0), (setA, 4, 0)]

/-- The control byte. -/
def setS : SState := bodyS [] [1] [] [] [(setA, 3, 0)]

/-- The mirror's byte's address, `RAX + RCX + 16`. -/
def mirA : Sym := mkAdd64 (mkAdd64 (.reg .rax) (.reg .rcx)) (.lit 16)

/-- The mirror's byte (region 3), the bucket below R9 (region 4). -/
def mirrorS : SState := bodyS [4] [1, 32] [(.r9, .ptr 4 32)] [] [(mirA, 3, 0)]

/-- The cell has no links: R10 `-1`. -/
def missS : SState := bodyS [] [] [(.r10, .lit (2 ^ 64 - 1))]

/-- A linked cell's address, `24(%rsp) + R15`. -/
def elemA : Sym := mkAdd64 (.load 0 32 8) (.reg .r15)

/-- A linked cell. -/
def elemS : SState := bodyS [3] [4] [] [] [(elemA, 3, 0)]

/-- The page's slot's address, `RDX + 8 RCX`. -/
def pgA : Sym := mkAdd64 (.reg .rdx) (mkBin .mul .W64 (.reg .rcx) (.lit 8))

/-- The page's slot. -/
def pgS : SState := bodyS [3] [8] [] [] [(pgA, 3, 0)]

/-- The cell at RAX (region 3), the word at `16(%rsp)`. -/
def cellS : SState := bodyS [] [32] [(.rax, .ptr 3 0)] [] [(.load 0 24 8, 2, 0)]

/-- The event's place, `32 RBX` past the events' pointer. -/
def eventA : Sym := mkAdd64 (.load 1 8 8) (mkBin .shl .W64 (.reg .rbx) (.lit 5))

/-- The event's place (region 3), the word at `16(%rsp)`. -/
def eventS : SState := bodyS [] [32] [] [] [(eventA, 3, 0), (.load 0 24 8, 2, 0)]

/-- The push's place, `8(%rsp) + 4 (%rsp)`. -/
def pushA : Sym := mkAdd64 (.load 0 16 8) (mkBin .mul .W64 (.load 0 8 8) (.lit 4))

/-- The push's place. -/
def pushS : SState := bodyS [] [4] [] [] [(pushA, 3, 0)]

/-- `free`'s GOT slot. -/
def freeS : SState := bodyS [3] [8] [] [(gotLabel "free", 3)]

/-! ## The leaves -/

/-- A register's low 32 bits. -/
def t32 (r : Reg64) : Sym := .un .trunc .W32 (.reg r)

/-- `x` tested against itself: zero. -/
def zTest (x : Sym) : SBool := .cmp .eq .W64 (.bin .and .W64 x x) (.lit 0)

/-- `x` is zero. -/
def zIs (x : Sym) : SBool := .cmp .eq .W64 x (.lit 0)

/-- `x` is not `y`. -/
def neS (x y : Sym) : SBool := .not (.cmp .eq .W64 x y)

/-- A callee's return address. -/
def retW : Write := ⟨0, 0, 8, .retAddr⟩

/-- The entry's writes: the return address of `malloc`, the pushes. -/
def entW : List Write :=
  [retW, ⟨0, 112, 8, .reg .rbx⟩, ⟨0, 120, 8, .reg .r12⟩, ⟨0, 128, 8, .reg .r13⟩,
    ⟨0, 136, 8, .reg .r14⟩, ⟨0, 144, 8, .reg .r15⟩, ⟨0, 152, 8, .reg .rbp⟩]

def entE : List Exp :=
  [⟨[], .callAt (.load 3 0 8) 13, ok true 0 [] [] [(.rdi, .lit 4), (.rbx, .ptr 2 0), (.rbp, t32 .rsi)]
    entW⟩]

/-- `handle_alloc_error`. -/
def allocErrLabel : Label := "_RNvNtCsgFX3jaOk65H_5alloc5alloc18handle_alloc_error"

def nullE : List Exp := [⟨[], .call allocErrLabel 278, fun _ ↦ true⟩]

/-- The stack `[c]` made. -/
def allocW : List Write :=
  [⟨0, 24, 8, .ptr 2 0⟩, ⟨0, 88, 8, .load 2 16 8⟩, ⟨0, 96, 8, .load 2 8 8⟩, ⟨0, 104, 8, .load 2 0 8⟩,
    ⟨0, 48, 8, .ptr 3 0⟩, ⟨0, 40, 8, .lit 1⟩, ⟨3, 0, 4, t32 .rbp⟩]

def allocE : List Exp :=
  [⟨[(zTest (.ptr 3 0), true)], .call allocErrLabel 278, fun _ ↦ true⟩,
   ⟨[(zTest (.ptr 3 0), false)], .at 34, ok true 8 [] [] [(.rax, .lit 1), (.r15, .ptr 3 0)] allocW⟩]

def headE : List Exp :=
  [⟨[(zTest (.load 0 8 8), true)], .at 247, ok true 8 [] [] [] []⟩,
   ⟨[(zTest (.load 0 8 8), false)], .at 34, ok true 8 [] []
    [(.rax, .load 0 8 8), (.r15, .load 0 16 8)] []⟩]

/-- The stack's length less one. -/
def lenM1 : Sym := .bin .add .W64 (.reg .rax) (.lit 18446744073709551615)

def popE : List Exp :=
  [⟨[], .at 49, ok true 8 [] [(.mm0, h2L)] [(.rax, .load 1 152 8), (.rcx, hashS), (.rdx, keyS),
      (.rsi, .load 1 160 8), (.rdi, .lit 0)]
    [⟨0, 8, 8, lenM1⟩, ⟨0, 16, 8, .reg .r15⟩, ⟨0, 56, 8, lenM1⟩]⟩]

/-- The registers of the probe's end and of the probe. -/
def probeKept : List Reg64 := [.rax, .rdx, .rsi]

/-- XMM0 kept. -/
def x0 : List (RegMm × List Sym) := [(.mm0, xL .mm0)]

/-- RCX and RDI for the next group. -/
def nextGrp (pos : Sym) : List (Reg64 × Sym) :=
  [(.rcx, .bin .add .W64 (.lit 16) (.bin .add .W64 (.reg .rdi) pos)),
    (.rdi, .bin .add .W64 (.lit 16) (.reg .rdi))]

/-- The group's position. -/
def posS : Sym := .bin .and .W64 (.reg .rcx) (.reg .rsi)

def grpE : List Exp :=
  [⟨[((zeroOf emptyMask).not, true), (zX, true)], .at 114,
      ok true 8 probeKept x0 [(.r10, .lit 18446744073709551615)] []⟩,
   ⟨[((zeroOf emptyMask).not, false), (zX, true)], .at 49, ok true 8 probeKept x0 (nextGrp posS) []⟩,
   ⟨[(zX, false)], .at 56, ok true 8 (.rdi :: probeKept) ((.mm1, grpL 3) :: x0)
      [(.rcx, posS), (.r10, grpMask)] []⟩]

/-- The bucket's end, `RAX - 32 · bucket`. -/
def bucketEnd : Sym := .bin .sub .W64 (.reg .rax) (.bin .shl .W64 bucketIdx (.lit 5))

def bitE : List Exp :=
  [⟨[], .at 64, ok true 8 (.rcx :: .rdi :: .r10 :: probeKept) ((.mm1, xL .mm1) :: x0)
    [(.r8, bucketIdx), (.r9, bucketEnd)] []⟩]

def cmpE : List Exp :=
  [⟨[(zK, true)], .at 83, ok true 8 (.r8 :: probeKept) x0 [(.r9, .ptr 3 32)] []⟩,
   ⟨[(zB, true), (zK, false)], .at 56, ok true 8 (.rcx :: .rdi :: probeKept) ((.mm1, xL .mm1) :: x0)
      [(.r10, clrLow)] []⟩,
   ⟨[((zeroOf emptyMask1).not, true), (zB, false), (zK, false)], .at 114,
      ok true 8 probeKept x0 [(.r10, .lit 18446744073709551615)] []⟩,
   ⟨[((zeroOf emptyMask1).not, false), (zB, false), (zK, false)], .at 49,
      ok true 8 probeKept x0 (nextGrp (.reg .rcx)) []⟩]

def eraseE : List Exp :=
  [⟨[(zDel, true)], .at 100, ok true 8 [.rax, .r8, .r9] [] [(.rcx, befPos), (.rdx, delByte)] []⟩,
   ⟨[(zDel, false)], .at 100, ok true 8 [.rax, .r8, .r9] [] [(.rcx, befPos), (.rdx, empByte)]
      [⟨1, 168, 8, .bin .add .W64 (.load 1 168 8) (.lit 1)⟩]⟩]

/-- DL. -/
def dl : Sym := .un .trunc .W8 (.reg .rdx)

def setE : List Exp :=
  [⟨[], .at 102, ok true 8 [.rax, .rcx, .rdx, .r9] [] [] [⟨3, 0, 1, dl⟩]⟩]

/-- The mirror's walk's writes: the `Vec` moved to the frame, `items` one down, the mirror's byte. -/
def mirW : List Write :=
  [⟨0, 32, 8, ptrI⟩, ⟨0, 72, 8, .load 4 16 8⟩, ⟨0, 80, 8, capI⟩, ⟨0, 64, 8, .load 4 24 8⟩,
    ⟨1, 176, 8, .bin .sub .W64 (.load 1 176 8) (.lit 1)⟩, ⟨3, 0, 1, dl⟩]

def mirrorE : List Exp :=
  [⟨[(capNone, true)], .at 114, fun _ ↦ true⟩,
   ⟨[(zTest lenI, true), (capNone, false)], .at 241, ok true 8 [] [] [] mirW⟩,
   ⟨[(zTest lenI, false), (capNone, false)], .at 140, ok true 8 [] []
      [(.r12, .bin .shl .W64 lenI (.lit 2)), (.r15, .lit 0)] mirW⟩]

def missE : List Exp :=
  [⟨[], .at 241, ok true 8 [] [] [] [⟨0, 32, 8, .lit 4⟩, ⟨0, 72, 8, .load 0 72 8⟩, ⟨0, 80, 8, .lit 0⟩,
    ⟨0, 64, 8, .load 0 64 8⟩]⟩]

/-- The segment's `u32` at `o` is at most `k`: `setbe`'s and `ja`'s tests. -/
def leS (o : Nat) (k : Sym) : SBool := .or (.cmp .ult .W32 (.load 1 o 4) k) (.cmp .eq .W32 (.load 1 o 4) k)

/-- The segment's `u32` at `o` is above `k`. -/
def gtS (o : Nat) (k : Sym) : SBool :=
  .and (.not (.cmp .ult .W32 (.load 1 o 4) k)) (.not (.cmp .eq .W32 (.load 1 o 4) k))

/-- `k` is below the segment's `u32` at `o`. -/
def ltS (o : Nat) (k : Sym) : SBool := .cmp .ult .W32 k (.load 1 o 4)

/-- A byte register set to a test. -/
def setb (r : Sym) (b : SBool) : Sym := .bin .merge .W8 r (.ite b (.lit 1) (.lit 0))

/-- The cell is not in the second own range. -/
def zOut2 : SBool :=
  .cmp .eq .W8 (.bin .and .W8 (setb (.reg .rdx) (leS 232 (.load 3 0 4)))
    (setb (.reg .rcx) (ltS 236 (.load 3 0 4)))) (.lit 0)

/-- BL: the cell is in neither own range, tested on the second. -/
def outBl : Sym :=
  .bin .merge .W8 (setb (.reg .rbx) (gtS 232 (.load 3 0 4)))
    (.bin .or .W8 (setb (.reg .rbx) (gtS 232 (.load 3 0 4)))
      (setb (.load 0 32 8) (.not (ltS 236 (.load 3 0 4)))))

/-- The cell in EBP, its flag in BL. -/
def elemX (cs : List (SBool × Bool)) (at' : Nat) (bl : Sym) : Exp :=
  ⟨cs, .at at', ok true 8 [.r12, .r15] [] [(.rbp, .load 3 0 4), (.rbx, bl)] []⟩

def elemE : List Exp :=
  [elemX [(zOut2, true), (gtS 224 (.load 3 0 4), true)] 171 outBl,
   elemX [(zOut2, false), (gtS 224 (.load 3 0 4), true)] 160 outBl,
   elemX [(zOut2, true), (.not (ltS 228 (.load 3 0 4)), true), (gtS 224 (.load 3 0 4), false)] 171 outBl,
   elemX [(zOut2, false), (.not (ltS 228 (.load 3 0 4)), true), (gtS 224 (.load 3 0 4), false)] 160 outBl,
   elemX [(.not (ltS 228 (.load 3 0 4)), false), (gtS 224 (.load 3 0 4), false)] 160 (.lit 0)]

/-- The cell's page's number. -/
def pgNo : Sym := .bin .shr .W32 (t32 .rbp) (.lit 16)

/-- Past the pages. -/
def zPg : SBool := .not (.cmp .ult .W64 pgNo (.load 1 80 8))

/-- The element's registers. -/
def elemK : List Reg64 := [.rbx, .rbp, .r12, .r15]

def ownE : List Exp :=
  [⟨[(zPg, true)], .at 268, fun _ ↦ true⟩,
   ⟨[(zPg, false)], .at 168, ok true 8 elemK []
      [(.rax, .bin .shl .W32 (.un (.zext .W16) .W32 (.reg .rbp)) (.lit 5)), (.rcx, pgNo),
        (.rdx, .load 1 72 8)] []⟩]

def pgE : List Exp :=
  [⟨[], .at 175, ok true 8 elemK [] [(.rax, .bin .add .W64 (.load 3 0 8) (.reg .rax))] []⟩]

def overE : List Exp :=
  [⟨[], .call overLabel 175, ok true 0 elemK [] [(.rdi, .ptr 1 0), (.rsi, t32 .rbp)] [retW]⟩]

/-- The cell's state. -/
def stS : Sym := .un (.zext .W8) .W32 (.load 3 28 1)

/-- The cell is not written. -/
def zNw : SBool := .not (.cmp .eq .W8 stS (.lit 2))

/-- BL is zero: the cell is own. -/
def zOwn : SBool := .cmp .eq .W8 (.bin .and .W8 (.reg .rbx) (.reg .rbx)) (.lit 0)

/-- The word written in the cell. -/
def wordW : List Write := [⟨3, 8, 8, .load 2 8 8⟩, ⟨3, 0, 8, .load 2 0 8⟩, ⟨3, 16, 8, .load 2 16 8⟩]

/-- The conflict. -/
def confX (cs : List (SBool × Bool)) : Exp := ⟨cs, .at 134, ok true 8 elemK [] [] []⟩

/-- The cell's lanes differ from `v`'s in the frame. -/
def d0 : SBool := neS (.load 3 0 8) (.load 0 104 8)
def d1 : SBool := neS (.load 3 8 8) (.load 0 96 8)
def d2 : SBool := neS (.load 3 16 8) (.load 0 88 8)

def cellE : List Exp :=
  [⟨[(zOwn, true), (zNw, true)], .at 222, ok true 8 elemK [] [(.r13, stS)] (⟨3, 28, 1, .lit 2⟩ :: wordW)⟩,
   ⟨[(zOwn, false), (zNw, true)], .at 204, ok true 8 elemK [] [(.r13, stS)]
      (⟨3, 28, 1, .lit 2⟩ :: wordW)⟩,
   confX [(d0, true), (zNw, false)],
   confX [(d1, true), (d0, false), (zNw, false)],
   confX [(d2, true), (d1, false), (d0, false), (zNw, false)],
   ⟨[(d2, false), (d1, false), (d0, false), (zNw, false)], .at 136, ok true 8 elemK [] [] wordW⟩]

/-- The pass's registers. -/
def passK : List Reg64 := [.r12, .r15]

def abE : List Exp := [⟨[], .at 136, ok true 8 passK [] [] [⟨1, 264, 1, .lit 1⟩]⟩]

/-- The registers between the store and the push. -/
def midK : List Reg64 := [.rbp, .r12, .r13, .r15]

def evE : List Exp :=
  [⟨[(neS (.load 1 16 8) (.load 1 0 8), true)], .at 209,
      ok true 8 midK [] [(.rbx, .load 1 16 8)] []⟩,
   ⟨[(neS (.load 1 16 8) (.load 1 0 8), false)], .call eventGrowOneSym 209,
      ok true 0 midK [] [(.rbx, .load 1 16 8), (.rdi, .ptr 1 0)] [retW]⟩]

def eventE : List Exp :=
  [⟨[], .at 222, ok true 8 midK [] []
    [⟨1, 16, 8, .bin .add .W64 (.reg .rbx) (.lit 1)⟩, ⟨3, 24, 8, .load 2 16 8⟩, ⟨3, 16, 8, .load 2 8 8⟩,
      ⟨3, 8, 8, .load 2 0 8⟩, ⟨3, 4, 4, t32 .rbp⟩, ⟨3, 0, 4, .lit 0⟩]⟩]

/-- The cell was not linked. -/
def zNl : SBool := .not (.cmp .eq .W8 (.reg .r13) (.lit 1))

/-- The stack has room. -/
def zRoom : SBool := neS (.load 0 8 8) (.load 0 40 8)

/-- The registers of the push. -/
def pushK : List Reg64 := [.rbp, .r12, .r15]

def linkE : List Exp :=
  [⟨[(zNl, true)], .at 136, ok true 8 passK [] [] []⟩,
   ⟨[(zRoom, true), (zNl, false)], .at 232, ok true 8 pushK [] [] []⟩,
   ⟨[(zRoom, false), (zNl, false)], .call u32GrowOneLabel 230,
      ok true 0 pushK [] [(.rdi, .ptr 0 40)] [retW]⟩]

def grewE : List Exp := [⟨[], .at 232, ok true 8 pushK [] [] [⟨0, 16, 8, .load 0 48 8⟩]⟩]

/-- The stack's length plus one. -/
def lenP1 : Sym := .bin .add .W64 (.load 0 8 8) (.lit 1)

def pushE : List Exp :=
  [⟨[], .at 136, ok true 8 passK [] [] [⟨0, 56, 8, lenP1⟩, ⟨0, 8, 8, lenP1⟩, ⟨3, 0, 4, t32 .rbp⟩]⟩]

/-- The next cell's offset. -/
def nextO : Sym := .bin .add .W64 (.lit 4) (.reg .r15)

def nextE : List Exp :=
  [⟨[(.cmp .eq .W64 (.reg .r12) nextO, true)], .at 241, ok true 8 [] [] [] []⟩,
   ⟨[(.cmp .eq .W64 (.reg .r12) nextO, false)], .at 140, ok true 8 [.r12] [] [(.r15, nextO)] []⟩]

def freeE : List Exp :=
  [⟨[(zIs (.load 0 80 8), true)], .at 29, ok true 8 [] [] [] []⟩,
   ⟨[(zIs (.load 0 80 8), false)], .callAt (.load 3 0 8) 246, ok true 0 [] [] [(.rdi, .load 0 32 8)]
      [retW]⟩]

def freedE : List Exp := [⟨[], .at 29, ok true 8 [] [] [] []⟩]

/-- The pushed registers popped. -/
def popped : List (Reg64 × Sym) :=
  [(.rbx, .load 0 112 8), (.r12, .load 0 120 8), (.r13, .load 0 128 8), (.r14, .load 0 136 8),
    (.r15, .load 0 144 8), (.rbp, .load 0 152 8)]

def finE : List Exp :=
  [⟨[(zIs (.load 0 40 8), true)], .ret (.load 0 160 8), ok false 168 [] [] popped []⟩,
   ⟨[(zIs (.load 0 40 8), false)], .jmpAt (.load 3 0 8), ok false 160 [] []
      ((.rdi, .load 0 48 8) :: popped) []⟩]

end

end ProverX64V3Clmul.Execute.SegWalk.Spread
