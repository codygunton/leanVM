module

public import ProverX64V3Clmul.KeccakGkr.Prove.P1666
public import ProverX64V3Clmul.KeccakGkr.Prove.RedConst

/-!
# `Witness::prove` from the segment's `eq_table` to the layer loop: its cuts (x86-64)

From `eq_table(&segment)`'s return (directive `1664`) to the layer loop's head (`c1992`): the bound
check of `segments - 1` (a stop past it), the product `eq_table(&segment)[segments - 1] ·
output.value` added to `cv` into the first claim's value (`c1669`: the entry in region `8`, the
reduction table in region `9`), `eq`'s buffer freed (`c1727`), `first.clone()` (the point's
`malloc` and `memcpy`, `c1735`, `c1742`; the weights' `malloc` and `memcpy`, `c1748`, `c1757`; the
value and `mu`'s `memcpy`, `c1765`), then `Scratch::new`: `24 / depth` (`c1780`, `c1781`), the
table's `__rust_alloc` (`c1817`), `24 / depth` again (`c1953`, `c1954`) and the pads'
`__rust_alloc_zeroed` (`c1965`).

Ghosts: `90`, `91`, `92` `eq_table(&segment)`'s `Vec` (code `576`); `93` the table's address;
`94` the entry's, `95` `3 (segments - 1)`; `96`, `97`, `98` the first claim's value's limbs (code
`1536`); `71` the point's copy, `73` the weights'; `104` the point's bytes; `105` `memcpy`'s
address; `99`, `100` and `101`, `102` AX before and after the divisions; `77`, `78` the table's
capacity and buffer; `103` `slot_log`; `80` the pads' buffer.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- `eq_table(&segment)`'s `Vec` at code offset `576` (ghosts `90` to `92`). -/
def eqSegWords : List Write := [⟨0, 592, 8, .var 90⟩, ⟨0, 600, 8, .var 91⟩, ⟨0, 608, 8, .var 92⟩]

/-- The words after `eq_table`: `1658`'s, the segment's pointer at code `0`, `eq`'s `Vec`. -/
def words1664 : List Write := words1658 ++ [⟨0, 16, 8, .var 36⟩] ++ eqSegWords

/-- The registers `1658` keeps. -/
def regs1664 : List (Reg64 × Sym) :=
  [(.r15, .var 67), (.rbp, .ptr 4 0), (.rbx, .var 66), (.r12, .var 38), (.r13, .var 31)]

/-- **After the segment's `eq_table`** (directive `1664`). -/
def c1664 : Cut2 := base 1664 regs1664 words1664

/-- `eq_table(&segment)[segments - 1]`'s address, as the code forms it: the buffer plus `8` times
`3 (segments - 1)` (ghost `95`). -/
def eqElemS : Sym := mkAdd64 (.var 91) (mkBin .mul .W64 (.var 95) (.lit 8))

/-- **Before the product** (directive `1669`), without the table's words: the entry (region `8`,
ghost `94`, born) and the reduction table (region `9`, ghost `93`). -/
def c1669e : Cut2 :=
  let c := base 1669 (regs1664 ++ [(.rdi, .var 91), (.rax, .var 95)]) words1664
  let c' : Cut2 := { c with rs := c.rs ++ [(94, 24), (93, 16)], born := [8] }
  let t : Cut := { c'.toCut with ro := c.ro ++ [8, 9], aliases := [(eqElemS, 8, 0)] }
  { c' with toCut := { t with bounds := c.bounds ++ [alignFact 9 16] } }

/-- **Before the product** (directive `1669`). -/
def c1669 : Cut2 := withRed c1669e 9

/-- The first claim's value (code `1536`, ghosts `96` to `98`). -/
def valWords : List Write := [⟨0, 1552, 8, .var 96⟩, ⟨0, 1560, 8, .var 97⟩, ⟨0, 1568, 8, .var 98⟩]

/-- The words from the value on. -/
def wordsV : List Write :=
  (words1664.filter fun w ↦ !([1552, 1560, 1568].contains w.off)) ++ valWords

/-- **The first claim's value stored** (directive `1724`, before the test of `eq`'s capacity): RDI
`eq`'s buffer (directive `1667`). -/
def c1724 : Cut2 := base 1724 [(.rdi, .var 91), (.r12, .var 38), (.r13, .var 31)] wordsV 1727

/-- **`eq`'s buffer dropped** (directive `1727`). -/
def c1727 : Cut2 := base 1727 [(.r12, .var 38), (.r13, .var 31)] wordsV 1735

/-- **After the point's `malloc`** (directive `1735`). -/
def c1735 : Cut2 :=
  base 1735 [(.rax, .var 71), (.r15, .var 104), (.r12, .var 38), (.r13, .var 31)] wordsV 1742

/-- **After the point's `memcpy`** (directive `1742`). -/
def c1742 : Cut2 := base 1742 [(.r14, .var 71), (.r13, .var 31)] wordsV 1748

/-- **After the weights' `malloc`** (directive `1748`). -/
def c1748 : Cut2 := base 1748 [(.rax, .var 73), (.r14, .var 71), (.r13, .var 31)] wordsV 1757

/-- **After the weights' `memcpy`** (directive `1757`): R15 the value's end, RBP `memcpy`. -/
def c1757 : Cut2 :=
  base 1757 [(.rbx, .var 73), (.r14, .var 71), (.r13, .var 31), (.r15, .ptr 0 1576),
    (.rbp, .label "memcpy")] wordsV 1765

/-- The clone's value (code `1080`), moved from code `1536` at directives `1757` to `1760`. -/
def cloneVal : List Write := [⟨0, 1096, 8, .var 96⟩, ⟨0, 1104, 8, .var 97⟩, ⟨0, 1112, 8, .var 98⟩]

/-- The words from the clone's value on. -/
def wordsM : List Write := wordsV ++ cloneVal

/-- **After `mu`'s `memcpy`** (directive `1765`). -/
def c1765 : Cut2 := base 1765 [(.rbx, .var 73), (.r14, .var 71), (.r13, .var 31)] wordsM 1817

/-- The clone's `Vec`s (code `1032`): the point's (capacity and length `L`, the copy `71`) and the
weights' (`1600`, the copy `73`), written at directives `1766` to `1771`. -/
def cloneWords : List Write :=
  [⟨0, 1048, 8, ptLenS⟩, ⟨0, 1056, 8, .var 71⟩, ⟨0, 1064, 8, ptLenS⟩, ⟨0, 1072, 8, .lit 1600⟩,
    ⟨0, 1080, 8, .var 73⟩, ⟨0, 1088, 8, .lit 1600⟩]

/-- The words from the clone's `Vec`s on. -/
def wordsC : List Write := wordsM ++ cloneWords

/-- `slot_log` from the division's quotient in AL (ghost `j`): `64 - lzcnt(q - 1)`. -/
def slotS (j : Nat) : Sym :=
  .bin .sub .W64 (.lit 64) (.un .clz .W64 (.bin .sub .W64 (.un (.zext .W8) .W32 (.var j)) (.lit 1)))

/-- The table's shift, `n_log + slot_log` (`0` for `depth > 12`, directive `1775`). -/
def tblT0 : Sym := .bin .add .W32 (.var 31) (.lit 0)
def tblT1 : Sym := .bin .add .W32 (.var 31) (slotS 100)

/-- `4800 << (t - 8)` as the code forms it (directives `1788` to `1790`). -/
def tblX (t : Sym) : Sym := .bin .shl .W64 (.lit 4800) (.bin .merge .W8 t (.bin .add .W8 (.lit 56) t))

/-- The table's capacity, `x + x / 2` (directives `1791` to `1793`), and its bytes. -/
def tblR (t : Sym) : Sym := .bin .add .W64 (tblX t) (.bin .shr .W64 (tblX t) (.lit 1))
def tblB (t : Sym) : Sym := .bin .mul .W64 (tblR t) (.lit 8)

/-- **Before the first division** (directive `1780`): AX `99`, DL `depth`. -/
def c1780 : Cut2 :=
  base 1780 [(.rax, .var 99), (.rdx, .var 30), (.rbx, .var 73), (.r14, .var 71), (.r13, .var 31)]
    wordsC

/-- **After it** (directive `1781`): AX `100`. -/
def c1781 : Cut2 :=
  base 1781 [(.rax, .var 100), (.rdx, .var 30), (.rbx, .var 73), (.r14, .var 71), (.r13, .var 31)]
    wordsC 1817

/-- **After the table's `__rust_alloc`** (directive `1817`). -/
def c1817 : Cut2 := base 1817 [(.rax, .var 78), (.r13, .var 77), (.r14, .lit 8)] wordsC 1965

/-- **Before the second division** (directive `1953`): AX `101`. -/
def c1953 : Cut2 :=
  base 1953 [(.rax, .var 101), (.rdx, .var 30), (.r15, .var 78), (.r13, .var 77)] wordsC

/-- **After it** (directive `1954`): AX `102`. -/
def c1954 : Cut2 :=
  base 1954 [(.rax, .var 102), (.rdx, .var 30), (.r15, .var 78), (.r13, .var 77)] wordsC 1965

/-- **After the pads' `__rust_alloc_zeroed`** (directive `1965`): R14 `slot_log`. -/
def c1965 : Cut2 :=
  base 1965 [(.rax, .var 80), (.r14, .var 103), (.r15, .var 78), (.r13, .var 77)] wordsC

end

end ProverX64V3Clmul.KeccakGkr.Prove
