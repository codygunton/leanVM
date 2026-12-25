module

public import ProverX64V3Clmul.Execute.Links.SegStates

/-!
# `Mem::link` (x86-64): around the pushes

What `Mem::link` does before each push of a half `(x, y)`, `x` in EDX: `x` compared with `used`
(`cov`), `Mem::grow` called when it is not covered (`grc`, back at `gret`); the page's number
compared with the page count (`bnd`), past it a panic (`304`); the page's pointer (`page`) and the
cell in place (`cell`), its state byte set to `linked` when it is zero; and the hash of `x` (`hash`),
which starts the push `L`. R9 holds the hash's multiplier from the first half's hash on. `MHalf` is a
half's layout, `MHalfWalks` its walks' expected leaves.
-/

namespace ProverX64V3Clmul.Execute.Links

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.WalkMem (memGrowLabel)
open ProverX64V3Clmul.Execute.WalkMem.Spread (onesL)

@[expose] public section

/-- A slice index's panic. -/
def boundsCheckLabel : Label := "_RNvNtCskADBYZwJmSU_4core9panicking18panic_bounds_check"

/-- **A half of `Mem::link`**, `(x, y)`: its push `L`; whether RDI is `self` (`ent`, the first half);
the hash's multiplier `mK`, a literal or, in the second half, R9 (`k9`: `Mem::grow` keeps it in
R12); the cuts' directives. -/
structure MHalf where
  L : Lay
  ent : Bool
  k9 : Bool
  mK : Sym
  cov : Nat
  grc : Nat
  gret : Nat
  bnd : Nat
  page : Nat
  cell : Nat
  hash : Nat

/-- The first half, `(a, b)`. -/
def mhalfA : MHalf where
  L := memA; ent := true; k9 := false; mK := kY
  cov := 12; grc := 238; gret := 243; bnd := 14; page := 22; cell := 24; hash := 28

/-- The second half, `(b, a)`. -/
def mhalfB : MHalf where
  L := memB; ent := false; k9 := true; mK := .reg .r9
  cov := 123; grc := 245; gret := 251; bnd := 125; page := 133; cell := 135; hash := 139

/-- The cuts, with the two comparisons with `used`, the two calls' of `Mem::grow` and the panic's. -/
def memCuts2 : List Nat := memCuts ++ [12, 123, 238, 245, 304]

/-- The entry's leaf: the seven pushes, the arguments moved. -/
def mentE : List Exp :=
  [⟨[], .at 12, ok true 8 [] [] [(.rdi, .ptr 1 0), (.rbx, t32 .rsi), (.rdx, t32 .rsi),
      (.rbp, t32 .rdx)]
    [⟨0, 8, 8, .reg .rax⟩, ⟨0, 16, 8, .reg .rbx⟩, ⟨0, 24, 8, .reg .r12⟩, ⟨0, 32, 8, .reg .r13⟩,
      ⟨0, 40, 8, .reg .r14⟩, ⟨0, 48, 8, .reg .r15⟩, ⟨0, 56, 8, .reg .rbp⟩]⟩]

/-- `y` moved for the second half. -/
def mmovE : List Exp :=
  [⟨[], .at 123, ok true 8 [.rbx, .rbp, .r9] [] [(.rdx, t32 .rbp)] []⟩]

/-- The panic: an index past the pages. -/
def mfailE : List Exp := [⟨[], .call boundsCheckLabel 307, fun _ ↦ true⟩]

namespace MHalf

variable (h : MHalf)

/-- R9, where it is live before the hash. -/
def r9s : List Reg64 := if h.k9 then [.r9] else []

/-- The comparison's state. -/
def covS : SState := bodyS 768 [] [] (if h.ent then [(.rdi, .ptr 1 0)] else [])

/-- `x` not covered: `used ≤ x`. -/
def zUs : SBool :=
  .or (.cmp .ult .W64 (.load 1 736 8) (.reg .rdx)) (.cmp .eq .W64 (.load 1 736 8) (.reg .rdx))

/-- `x`'s page's number. -/
def pgNo : Sym := .bin .shr .W32 (t32 .rdx) (.lit 16)

/-- Past the pages. -/
def zPg : SBool := .not (.cmp .ult .W64 pgNo (.load 1 16 8))

/-- The registers of the cover. -/
def ck : List Reg64 := [h.L.kR, h.L.yR, .rdx] ++ h.r9s

def covE : List Exp :=
  [⟨[(zUs, true)], .at h.grc, ok true 8 h.ck [] [] []⟩,
   ⟨[(zUs, false)], .at h.bnd, ok true 8 h.ck [] [] []⟩]

def grcE : List Exp :=
  [⟨[], .call memGrowLabel h.gret, ok true 0 [h.L.kR, h.L.yR] [] ((.rdi, .ptr 1 0) ::
    (.rsi, .reg .rdx) :: (.r15, .reg .rdx) :: if h.k9 then [(.r12, .reg .r9)] else [])
    [⟨0, 0, 8, .retAddr⟩]⟩]

def gretE : List Exp :=
  [⟨[], .at h.bnd, ok true 8 [h.L.kR, h.L.yR] [] ((.rdx, .reg .r15) ::
    if h.k9 then [(.r9, .reg .r12)] else []) []⟩]

def bndE : List Exp :=
  [⟨[(zPg, true)], .at 304, ok true 8 [] [] [] []⟩,
   ⟨[(zPg, false)], .at h.page, ok true 8 h.ck [] [(.rax, .un (.zext .W16) .W32 (.reg .rdx)),
     (.rcx, .load 1 8 8), (.rdi, pgNo)] []⟩]

def pageE : List Exp :=
  [⟨[], .at h.cell, ok true 8 h.ck [] [(.rax, .bin .shl .W32 (.reg .rax) (.lit 5)),
    (.rcx, .load 2 0 8)] []⟩]

/-- The cell, at `RCX + RAX`. -/
def cellMS : SState :=
  bodyS 768 [] [32] [] [(mkAdd64 (.reg .rcx) (.reg .rax), 2, 0),
    (.bin .add .W64 (.reg .rax) (.reg .rcx), 2, 0)]

def cellE : List Exp :=
  [⟨[(Half.zWr, true)], .at h.hash, ok true 8 h.ck [] [] []⟩,
   ⟨[(Half.zWr, false)], .at h.hash, ok true 8 h.ck [] [] [⟨2, 28, 1, .lit 1⟩]⟩]

def hashE : List Exp :=
  [⟨[], .at h.L.grp, ok true 8 [h.L.kR, h.L.yR] [(.mm0, h2YL h.mK (.reg .rdx)), (.mm1, onesL)]
    ((.rax, .load 1 h.L.o 8) :: (.rcx, .load 1 (h.L.o + 8) 8) :: (.rdx, .lit 0) ::
      (.rsi, hashY h.mK (.reg .rdx)) :: (h.L.hR, hashY h.mK (.reg .rdx)) ::
      (h.L.tR, h2Y h.mK (.reg .rdx)) :: if h.L.k9 then [(.r9, h.mK)] else []) []⟩]

/-- A half's registers and offsets. -/
def wfB : Bool :=
  [h.L.kR, h.L.yR, .r12, .r14, .r15].all calleeSaved && h.L.sz == 768 && h.L.o == 696 &&
    h.L.pool == ".LCPI505_0"

end MHalf

/-- **`code`'s walks around a half's push have the leaves expected.** -/
structure MHalfWalks (code : List Directive) (jt : List (Nat × Nat)) (h : MHalf) : Prop where
  wf : h.wfB = true
  cov : chk (run code jt memCuts2 h.cov h.covS) h.covE = true
  grc : chk (run code jt memCuts2 h.grc (bodyS 768 [] [])) h.grcE = true
  gret : chk (run code jt memCuts2 h.gret (bodyS 768 [] [])) h.gretE = true
  bnd : chk (run code jt memCuts2 h.bnd (bodyS 768 [] [])) h.bndE = true
  page : chk (run code jt memCuts2 h.page (pageS 768 .rcx .rdi)) h.pageE = true
  cell : chk (run code jt memCuts2 h.cell MHalf.cellMS) h.cellE = true
  hash : chk (run code jt memCuts2 h.hash (bodyS 768 [] [])) h.hashE = true

end

end ProverX64V3Clmul.Execute.Links
