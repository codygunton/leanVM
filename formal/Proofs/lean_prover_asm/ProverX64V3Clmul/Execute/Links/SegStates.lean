module

public import ProverX64V3Clmul.Execute.Links.Checks
public import ProverX64V3Clmul.Execute.Links.HashVal
public import ProverX64V3Clmul.Execute.SegWalk.Callees

/-!
# `Segment::link` (x86-64): around the pushes

What `Segment::link` does before each push of a half `(x, y)`: `used` raised (the entry with the
seven pushes, or `132`), then `slot` of `x` inlined. The ownership test (`cov`) leads to the page's
pointer (`page`) and the cell in place (`cell`), or to a call of `Segment::over` (`ovc`, back at
`over`, the cell at RAX), or past the pages to a panic (`276`). The cell's state byte is set to
`linked` when it is zero, and the hash of `x` (`hash`) starts the push `L`. `Half` is a half's
layout, `HalfWalks` its walks' expected leaves.
-/

namespace ProverX64V3Clmul.Execute.Links

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.SegWalk (overLabel)
open ProverX64V3Clmul.Execute.WalkMem.Spread (onesL)

@[expose] public section

/-- `Option::expect`'s panic. -/
def expectFailedLabel : Label := "_RNvNtCskADBYZwJmSU_4core6option13expect_failed"

/-- **A half of `Segment::link`**, `(x, y)`: its push `L`; the registers of `x` in the first
comparison (`aR`) and in full (`cR`), of the page table (`pR`); whether RDI is `self` (the first
half); the cuts' directives. -/
structure Half where
  L : Lay
  aR : Reg64
  cR : Reg64
  pR : Reg64
  ent : Bool
  cov : Nat
  page : Nat
  cell : Nat
  ovc : Nat
  over : Nat
  hash : Nat

/-- The first half, `(a, b)`. -/
def halfA : Half where
  L := segA; aR := .rsi; cR := .r15; pR := .rdx; ent := true
  cov := 17; page := 34; cell := 35; ovc := 260; over := 264; hash := 39

/-- The second half, `(b, a)`. -/
def halfB : Half where
  L := segB; aR := .rbp; cR := .rdx; pR := .rsi; ent := false
  cov := 138; page := 155; cell := 156; ovc := 267; over := 272; hash := 160

/-- The cuts, with the two ownership tests', the two calls' of `over` and the panic's. -/
def segCuts2 : List Nat := segCuts ++ [17, 138, 260, 267, 276]

/-- `used` raised to one past the cell `t`: `max` of `t + 1` and the word at `248`. -/
def maxS (t : Sym) : Sym :=
  let t1 := Sym.bin .add .W64 t (.lit 1)
  .ite (.and (.not (.cmp .ult .W64 t1 (.load 1 248 8))) (.not (.cmp .eq .W64 t1 (.load 1 248 8))))
    t1 (.load 1 248 8)

/-- A register's low 32 bits. -/
def t32 (r : Reg64) : Sym := .un .trunc .W32 (.reg r)

/-- The entry's leaf: `used` raised, the seven pushes. -/
def entE : List Exp :=
  [⟨[], .at 17, ok true 8 [.rsi] [] [(.rdi, .ptr 1 0), (.rbx, t32 .rsi), (.r15, t32 .rsi),
      (.rbp, t32 .rdx)]
    [⟨1, 248, 8, maxS (t32 .rsi)⟩, ⟨0, 8, 8, .reg .rax⟩, ⟨0, 16, 8, .reg .rbx⟩,
      ⟨0, 24, 8, .reg .r12⟩, ⟨0, 32, 8, .reg .r13⟩, ⟨0, 40, 8, .reg .r14⟩, ⟨0, 48, 8, .reg .r15⟩,
      ⟨0, 56, 8, .reg .rbp⟩]⟩]

/-- `used` raised for the second half. -/
def usedE : List Exp :=
  [⟨[], .at 138, ok true 8 [.rbx, .rbp] [] [(.rdx, t32 .rbp)] [⟨1, 248, 8, maxS (t32 .rbp)⟩]⟩]

/-- The exit: the saved registers popped. -/
def exitE : List Exp :=
  [⟨[], .ret (.load 0 64 8), ok false 72 [] [] [(.rbx, .load 0 16 8), (.r12, .load 0 24 8),
    (.r13, .load 0 32 8), (.r14, .load 0 40 8), (.r15, .load 0 48 8), (.rbp, .load 0 56 8)] []⟩]

/-- The panic: `Option::expect` past the pages. -/
def failE : List Exp := [⟨[], .call expectFailedLabel 281, fun _ ↦ true⟩]

namespace Half

variable (h : Half)

/-- The ownership test's state. -/
def covS : SState := bodyS 272 [] [] (if h.ent then [(.rdi, .ptr 1 0)] else [])

/-- `x` below the first own range. -/
def zLo1 : SBool :=
  .and (.not (.cmp .ult .W32 (.load 1 224 4) (.reg h.aR)))
    (.not (.cmp .eq .W32 (.load 1 224 4) (.reg h.aR)))

/-- `x` below its end. -/
def zHi1 : SBool := .cmp .ult .W32 (.reg h.L.kR) (.load 1 228 4)

/-- `x` below the second own range. -/
def zLo2 : SBool :=
  .and (.not (.cmp .ult .W32 (.load 1 232 4) (.reg h.L.kR)))
    (.not (.cmp .eq .W32 (.load 1 232 4) (.reg h.L.kR)))

/-- `x` at or past its end. -/
def zHi2 : SBool := .not (.cmp .ult .W32 (.reg h.L.kR) (.load 1 236 4))

/-- `x`'s page's number. -/
def pgNo : Sym := .bin .shr .W32 (t32 h.cR) (.lit 16)

/-- Past the pages. -/
def zPg : SBool := .not (.cmp .ult .W64 h.pgNo (.load 1 80 8))

/-- `x`'s offset in its page. -/
def pgOff : Sym := .bin .shl .W32 (.un (.zext .W16) .W32 (.reg h.cR)) (.lit 5)

/-- To the call of `Segment::over`. -/
def overX (cs : List (SBool × Bool)) : Exp :=
  ⟨cs, .at h.ovc, ok true 8 [h.L.kR, h.L.yR, h.cR] [] [] []⟩

/-- To the panic. -/
def failX (cs : List (SBool × Bool)) : Exp := ⟨cs, .at 276, ok true 8 [] [] [] []⟩

/-- The call of `Segment::over`. -/
def ovcE : List Exp :=
  [⟨[], .call overLabel h.over, ok true 0 [h.L.kR, h.L.yR] [] [(.rdi, .ptr 1 0),
    (.rsi, t32 h.L.kR), (.r15, .reg h.cR)] [⟨0, 0, 8, .retAddr⟩]⟩]

/-- The page's pointer. -/
def pageX (cs : List (SBool × Bool)) : Exp :=
  ⟨cs, .at h.page, ok true 8 [h.L.kR, h.L.yR, h.cR] [] [(.rcx, h.pgNo), (h.pR, .load 1 72 8),
    (.rax, h.pgOff)] []⟩

def covE : List Exp :=
  [h.overX [(h.zLo2, true), (h.zLo1, true)],
   h.overX [(h.zHi2, true), (h.zLo2, false), (h.zLo1, true)],
   failX [(h.zPg, true), (h.zHi2, false), (h.zLo2, false), (h.zLo1, true)],
   h.pageX [(h.zPg, false), (h.zHi2, false), (h.zLo2, false), (h.zLo1, true)],
   failX [(h.zPg, true), (h.zHi1, true), (h.zLo1, false)],
   h.pageX [(h.zPg, false), (h.zHi1, true), (h.zLo1, false)],
   h.overX [(h.zLo2, true), (h.zHi1, false), (h.zLo1, false)],
   h.overX [(h.zHi2, true), (h.zLo2, false), (h.zHi1, false), (h.zLo1, false)],
   failX [(h.zPg, true), (h.zHi2, false), (h.zLo2, false), (h.zHi1, false), (h.zLo1, false)],
   h.pageX [(h.zPg, false), (h.zHi2, false), (h.zLo2, false), (h.zHi1, false), (h.zLo1, false)]]

def pageE : List Exp :=
  [⟨[], .at h.cell, ok true 8 [h.L.kR, h.L.yR, h.cR] []
    [(.rax, .bin .add .W64 (.load 2 0 8) (.reg .rax))] []⟩]

/-- The cell's state is not `unwritten`. -/
def zWr : SBool := .not (.cmp .eq .W8 (.load 2 28 1) (.lit 0))

/-- The cell at RAX marked, `x` in full from `src`. -/
def cellE (src : Reg64) : List Exp :=
  [⟨[(zWr, true)], .at h.hash, ok true 8 [h.L.kR, h.L.yR] [] [(h.cR, .reg src)] []⟩,
   ⟨[(zWr, false)], .at h.hash, ok true 8 [h.L.kR, h.L.yR] [] [(h.cR, .reg src)]
    [⟨2, 28, 1, .lit 1⟩]⟩]

def hashE : List Exp :=
  [⟨[], .at h.L.grp, ok true 8 [h.L.kR, h.L.yR] [(.mm0, h2YL kY (.reg h.cR)), (.mm1, onesL)]
    [(.rax, .load 1 h.L.o 8), (.rcx, .load 1 (h.L.o + 8) 8), (.rdx, .lit 0),
      (.rsi, hashY kY (.reg h.cR)), (h.L.hR, hashY kY (.reg h.cR)), (h.L.tR, h2Y kY (.reg h.cR))] []⟩]

/-- A half's registers and offsets. -/
def wfB : Bool :=
  [h.L.kR, h.L.yR, .r14, .r15].all calleeSaved && h.L.sz == 272 && h.L.o == 152 &&
    h.L.pool == ".LCPI531_0" && !h.L.k9

end Half

/-- **`code`'s walks around a half's push have the leaves expected.** -/
structure HalfWalks (code : List Directive) (jt : List (Nat × Nat)) (h : Half) : Prop where
  wf : h.wfB = true
  cov : chk (run code jt segCuts2 h.cov h.covS) h.covE = true
  ovc : chk (run code jt segCuts2 h.ovc (bodyS 272 [] [])) h.ovcE = true
  page : chk (run code jt segCuts2 h.page (pageS 272 h.pR .rcx)) h.pageE = true
  cell : chk (run code jt segCuts2 h.cell (cellS 272 (.reg .rax))) (h.cellE h.cR) = true
  over : chk (run code jt segCuts2 h.over (cellS 272 (.reg .rax))) (h.cellE .r15) = true
  hash : chk (run code jt segCuts2 h.hash (bodyS 272 [] [])) h.hashE = true

end

end ProverX64V3Clmul.Execute.Links
