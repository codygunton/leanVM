module

public import ProverX64V3Clmul.Execute.Links.SegStates
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Reads.Plan
public import ProverX64V3Clmul.Execute.SegWalk.Callee.ReadK.Env

/-!
# `walk::<Segment>::{closure#17}` (x86-64): the walks' states and leaves

The closure is `Segment::read` of a cell `x`, then `in_k`. The cuts, by directive:

- `0` the entry: `used` raised, the six pushes; `17` the ownership test: to `37` (an own cell, its
  page's pointer) or `40` (the call of `Segment::over`, back at `45`), or past the pages to the panic
  at `145`;
- `53` the cell at RAX: its limbs loaded, `abandoned` set unless it is written, `used` written again,
  the second ownership test: to `70` or `97`;
- `70`, `75`, `78` an own cell: its count, `counts` and `nbump` raised;
- `97` the second call of `over`, back at `104`: the count raised; `140` the pending counts full
  (`grow_one`, back at `143`); `112` the pending count pushed, `nbump` raised;
- `126` the word is in `K`: `Ok`; `90` it is not: the fault; both pop and return.

`bodyS` is a cut's state, `…E` its expected leaves (`Links.Exp`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.ReadK

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.Links (Exp ok t32 maxS expectFailedLabel)
open ProverX64V3Clmul.Execute.SegWalk (overLabel)

@[expose] public section

/-- The cuts. -/
def rkCuts : List Nat := [17, 37, 40, 53, 70, 75, 78, 90, 97, 112, 126, 140, 145]

/-- A leaf in the body: RSP at the frame's `8`, R12 the segment, RBX the result and RBP the cell
kept, with the registers `ks`. -/
def body (ks : List Reg64) (rv : List (Reg64 × Sym)) (mem : List Write) : SState → Bool :=
  ok false 8 (.rbx :: .rbp :: ks) [] ((.r12, .ptr 1 0) :: rv) mem

/-- A call's leaf: RSP at its return address, the frame's `0`. -/
def called (ks : List Reg64) (rv : List (Reg64 × Sym)) (mem : List Write) : SState → Bool :=
  ok false 0 (.rbx :: .rbp :: ks) [] ((.r12, .ptr 1 0) :: rv) mem

/-- The entry: `used` raised, the six pushes. -/
def entE : List Exp :=
  [⟨[], .at 17, ok false 8 [.r8] [] [(.rbx, .reg .rdi), (.rsi, .ptr 1 0), (.r12, .ptr 1 0),
      (.rbp, t32 .r8), (.r13, t32 .r8), (.r10, maxS (t32 .r8)),
      (.r14, .bin .add .W64 (t32 .r8) (.lit 1))]
    [⟨1, 248, 8, maxS (t32 .r8)⟩, ⟨0, 48, 8, .reg .rbx⟩, ⟨0, 56, 8, .reg .r12⟩,
      ⟨0, 64, 8, .reg .r13⟩, ⟨0, 72, 8, .reg .r14⟩, ⟨0, 80, 8, .reg .r15⟩, ⟨0, 88, 8, .reg .rbp⟩]⟩]

/-! ## The slot -/

/-- The ownership test's state. -/
def covS : SState := bodyS [] [] [(.rsi, .ptr 1 0)]

/-- `x` not past the first own range's start, as a byte. -/
def zLo1 : SBool :=
  .or (.cmp .ult .W32 (.load 1 224 4) (.reg .r8)) (.cmp .eq .W32 (.load 1 224 4) (.reg .r8))

/-- `x` before the first own range's end. -/
def zHi1 : SBool := .cmp .ult .W32 (.reg .r8) (.load 1 228 4)

/-- `x` in the first own range: the two tests' bytes, `and`ed. -/
def zIn1 : SBool :=
  .not (.cmp .eq .W8 (.bin .and .W8 (.bin .merge .W8 (.reg .rax) (.ite zLo1 (.lit 1) (.lit 0)))
    (.bin .merge .W8 (.reg .rdi) (.ite zHi1 (.lit 1) (.lit 0)))) (.lit 0))

/-- `x` below the second own range. -/
def zLo2 : SBool :=
  .and (.not (.cmp .ult .W32 (.load 1 232 4) (.reg .rbp)))
    (.not (.cmp .eq .W32 (.load 1 232 4) (.reg .rbp)))

/-- `x` at or past its end. -/
def zHi2 : SBool := .not (.cmp .ult .W32 (.reg .rbp) (.load 1 236 4))

/-- `x`'s page's number. -/
def pgNo : Sym := .bin .shr .W32 (t32 .r13) (.lit 16)

/-- Past the pages. -/
def zPg : SBool := .not (.cmp .ult .W64 pgNo (.load 1 80 8))

/-- `x`'s offset in its page. -/
def pgOff : Sym := .bin .shl .W32 (.un (.zext .W16) .W32 (.reg .r13)) (.lit 5)

/-- To the page's pointer. -/
def pageX (cs : List (SBool × Bool)) : Exp :=
  ⟨cs, .at 37, body [.r13, .r14, .r10] [(.rdi, pgNo), (.r8, .load 1 72 8), (.rax, pgOff),
    (.r9, .load 1 224 4), (.rsi, .load 1 228 4)] []⟩

/-- To the call of `Segment::over`. -/
def overX (cs : List (SBool × Bool)) : Exp := ⟨cs, .at 40, body [.r13, .r14] [] []⟩

/-- To the panic. -/
def failX (cs : List (SBool × Bool)) : Exp := ⟨cs, .at 145, ok false 8 [] [] [(.r12, .ptr 1 0)] []⟩

def covE : List Exp :=
  [failX [(zPg, true), (zIn1, true)], pageX [(zPg, false), (zIn1, true)],
   overX [(zLo2, true), (zIn1, false)], overX [(zHi2, true), (zLo2, false), (zIn1, false)],
   failX [(zPg, true), (zHi2, false), (zLo2, false), (zIn1, false)],
   pageX [(zPg, false), (zHi2, false), (zLo2, false), (zIn1, false)]]

/-- The page's pointer's state: region 2 its slot in the page table. -/
def slotS : SState :=
  bodyS [2] [8] [] [(mkAdd64 (.reg .r8) (mkBin .mul .W64 (.reg .rdi) (.lit 8)), 2, 0)]

/-- The own cell's address. -/
def slotE : List Exp :=
  [⟨[], .at 53, body [.r13, .r14, .r9, .rsi, .r10]
    [(.rax, .bin .add .W64 (.load 2 0 8) (.reg .rax))] []⟩]

/-- The call of `Segment::over`. -/
def ovcE : List Exp :=
  [⟨[], .call overLabel 45, called [.r13, .r14] [(.rdi, .ptr 1 0), (.rsi, t32 .rbp)]
    [⟨0, 0, 8, .retAddr⟩, ⟨0, 16, 8, .reg .rdx⟩]⟩]

/-- `used` again, from `x + 1` in R14. -/
def maxR : Sym :=
  .ite (.and (.not (.cmp .ult .W64 (.reg .r14) (.load 1 248 8)))
    (.not (.cmp .eq .W64 (.reg .r14) (.load 1 248 8)))) (.reg .r14) (.load 1 248 8)

/-- Back from it: the cell at RAX. -/
def ovrE : List Exp :=
  [⟨[], .at 53, body [.rax, .r13] [(.r9, .load 1 224 4), (.rsi, .load 1 228 4), (.r10, maxR)] []⟩]

/-! ## The cell -/

/-- A state with region 2 at the register `r`. -/
def atS (ro : List Nat) (n : Nat) (r : Reg64) : SState := bodyS ro [n] [(r, .ptr 2 0)]

/-- The cell is not `written`. -/
def zNW : SBool := .not (.cmp .eq .W8 (.load 2 28 1) (.lit 2))

/-- `abandoned`, set unless the cell is written. -/
def abW : Sym :=
  .bin .or .W8 (.load 1 264 1) (.bin .merge .W8 (.ptr 2 0) (.ite zNW (.lit 1) (.lit 0)))

/-- `x` below the first own range, from R9. -/
def zA1 : SBool :=
  .and (.not (.cmp .ult .W32 (.reg .r9) (.reg .rbp))) (.not (.cmp .eq .W32 (.reg .r9) (.reg .rbp)))

/-- `x` before its end, from RSI. -/
def zB1 : SBool := .cmp .ult .W32 (.reg .rbp) (.reg .rsi)

def cellX (i : Nat) (cs : List (SBool × Bool)) : Exp :=
  ⟨cs, .at i, body [.r13] [(.r8, .load 2 0 8), (.r11, .load 2 8 8), (.r14, .load 2 16 8)]
    [⟨1, 248, 8, .reg .r10⟩, ⟨1, 264, 1, abW⟩]⟩

def cellE : List Exp :=
  [cellX 97 [(zLo2, true), (zA1, true)], cellX 97 [(zHi2, true), (zLo2, false), (zA1, true)],
   cellX 70 [(zHi2, false), (zLo2, false), (zA1, true)], cellX 70 [(zB1, true), (zA1, false)],
   cellX 97 [(zLo2, true), (zB1, false), (zA1, false)],
   cellX 97 [(zHi2, true), (zLo2, false), (zB1, false), (zA1, false)],
   cellX 70 [(zHi2, false), (zLo2, false), (zB1, false), (zA1, false)]]

/-! ## An own cell -/

/-- The bound of the page. -/
def ownE : List Exp :=
  [failX [(zPg, true)],
   ⟨[(zPg, false)], .at 75, body [.r8, .r11, .r14, .r13] [(.rax, pgNo), (.rsi, .load 1 72 8)] []⟩]

/-- The page's slot, from RSI and RAX. -/
def pageS : SState :=
  bodyS [2] [8] [] [(mkAdd64 (.reg .rsi) (mkBin .mul .W64 (.reg .rax) (.lit 8)), 2, 0)]

def pageE : List Exp :=
  [⟨[], .at 78, body [.r8, .r11, .r14] [(.rax, .load 2 0 8), (.rdi, pgOff)] []⟩]

/-- The own cell, region 2. -/
def cntS : SState := bodyS [] [32] [] [(mkAdd64 (.reg .rax) (.reg .rdi), 2, 0)]

/-- The count raised. -/
def cnt1 : Sym := .un .trunc .W32 (.bin .add .W64 (.load 2 24 4) (.lit 1))

/-- `counts`, the largest count. -/
def ctsW : Sym :=
  .un .trunc .W32 (.ite (.and (.not (.cmp .ult .W32 cnt1 (.load 1 260 4)))
    (.not (.cmp .eq .W32 cnt1 (.load 1 260 4)))) cnt1 (.load 1 260 4))

/-- `nbump` raised. -/
def nb1 : Sym := .bin .add .W8 (.load 1 265 1) (.lit 1)

/-- The word is in `K`: the `or` of its upper limbs zero. -/
def zK : SBool := .cmp .eq .W64 (.bin .or .W64 (.reg .r14) (.reg .r11)) (.lit 0)

def cntX (i : Nat) (b : Bool) : Exp :=
  ⟨[(zK, b)], .at i, body [.r8, .r11, .r14] [(.r13, .load 2 24 4)]
    [⟨1, 265, 1, nb1⟩, ⟨1, 260, 4, ctsW⟩, ⟨2, 24, 4, cnt1⟩]⟩

def cntE : List Exp := [cntX 126 true, cntX 90 false]

/-! ## A cell of the overlay -/

/-- The second call of `over`: the limbs and the closure's arguments spilled. -/
def ov2E : List Exp :=
  [⟨[], .call overLabel 104, called [.r14] [(.rdi, .ptr 1 0), (.rsi, t32 .rbp)]
    [⟨0, 0, 8, .retAddr⟩, ⟨0, 40, 8, .reg .rcx⟩, ⟨0, 16, 8, .reg .rdx⟩, ⟨0, 32, 8, .reg .r8⟩,
      ⟨0, 24, 8, .reg .r11⟩]⟩]

/-- The pending counts are full. -/
def zFull : SBool := .cmp .eq .W64 (.load 1 64 8) (.load 1 48 8)

def bmpX (i : Nat) (b : Bool) : Exp :=
  ⟨[(zFull, b)], .at i, body [.r14] [(.r13, .load 2 24 4),
    (.rcx, .un (.zext .W8) .W32 (.load 1 265 1)), (.r15, .load 1 64 8)] [⟨2, 24, 4, cnt1⟩]⟩

def bmpE : List Exp := [bmpX 140 true, bmpX 112 false]

/-- `grow_one` of the pending counts. -/
def grwE : List Exp :=
  [⟨[], .call Arith.Reads.RC.pendGrowLabel 143, called [.r13, .r14, .r15] [(.rdi, .ptr 1 48)]
    [⟨0, 0, 8, .retAddr⟩, ⟨0, 15, 1, .un .trunc .W8 (.reg .rcx)⟩]⟩]

/-- Back from it. -/
def gretE : List Exp :=
  [⟨[], .at 112, body [.r13, .r14, .r15] [(.rcx, .un (.zext .W8) .W32 (.load 0 15 1))] []⟩]

/-- The push's state: region 2 the new pending count. -/
def pshS : SState :=
  bodyS [] [8] [] [(mkAdd64 (.load 1 56 8) (mkBin .mul .W64 (.reg .r15) (.lit 8)), 2, 0)]

/-- The word is not in `K`, its middle limb from the frame. -/
def zNK : SBool := .not (.cmp .eq .W64 (.bin .or .W64 (.reg .r14) (.load 0 24 8)) (.lit 0))

def pshX (i : Nat) (b : Bool) : Exp :=
  ⟨[(zNK, b)], .at i, body [.r13, .r14] [(.r8, .load 0 32 8), (.r11, .load 0 24 8)]
    [⟨1, 265, 1, nb1⟩, ⟨1, 64, 8, .bin .add .W64 (.reg .r15) (.lit 1)⟩, ⟨2, 4, 4, t32 .rbp⟩,
      ⟨2, 0, 1, .un .trunc .W8 (.reg .rcx)⟩]⟩

def pshE : List Exp := [pshX 90 true, pshX 126 false]

/-! ## The returns -/

/-- The return: the pushes popped, the result's words `mem` written. -/
def retE (mem : List Write) : List Exp :=
  [⟨[], .ret (.load 0 96 8), ok false 104 [] [] [(.rbx, .load 0 48 8), (.r12, .load 0 56 8),
    (.r13, .load 0 64 8), (.r14, .load 0 72 8), (.r15, .load 0 80 8), (.rbp, .load 0 88 8)] mem⟩]

/-- `Err(Fault::NotInK)`: the tag, the instruction's words and the word. -/
def errW : List Write :=
  [⟨2, 0, 4, .lit 2⟩, ⟨2, 8, 8, .reg .r8⟩, ⟨2, 40, 8, .reg .rcx⟩, ⟨2, 32, 8, .reg .rdx⟩,
    ⟨2, 24, 8, .reg .r14⟩, ⟨2, 16, 8, .reg .r11⟩]

/-- `Ok((v, count))`. -/
def okW : List Write := [⟨2, 0, 4, .lit 4294967295⟩, ⟨2, 8, 8, .reg .r8⟩, ⟨2, 16, 4, t32 .r13⟩]

/-- The panic: `Option::expect` past the pages. -/
def failE : List Exp := [⟨[], .call expectFailedLabel 150, fun _ ↦ true⟩]

end

end ProverX64V3Clmul.Execute.SegWalk.ReadK
