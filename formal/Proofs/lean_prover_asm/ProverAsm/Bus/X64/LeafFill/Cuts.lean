module

public import Bridge.ProverX64V3Clmul.Code.Bus.LeafBlockFill
public import Elf.X64.Sym.Cfg.Call2
public import ProverAsm.Field.F192Lanes

/-!
# `LeafBlock::fill`: its cuts

`LeafBlock::fill` (`ProverX64V3Clmul.Bus.LeafBlockFill.code`) writes the leaves of the rows `z0 + i`, `i < len`, of a
block into `len` slots of 24 bytes:

- slots from `n = min len (rows - z0)` on hold the scalar one (`ones`);
- four copies of `g_pow` (`gp`) give `g^z0` to `g^(z0 + 3)`, each by square-and-multiply (`pw`);
- `posix_memalign` gives the coefficients' buffer (`am`), filled two terms a turn (`co2`) and the last one alone (`co1`);
- the lanes' loop (`lq`), four rows a turn: over the terms (`lt`) a product or a column (`lp`, `lc`), their
  coefficient times the lanes' values added unreduced (`lk`), then the reduction and the four slots (`le`);
- `free` (`fr`, `fd`), a fifth `g_pow`, and the rest of the rows, one a turn (`sh`): over the terms (`ut`) a product
  (`up`) or a column (`uc`), the accumulation (`uk`), then the reduction and the slot (`uv`).

The frame (region 0) is the six pushes, the 264 bytes of locals and the callee's return slot: 320 bytes below the
return address, RSP at its offset 8 in the body. Region 1 is the `LeafBlock`'s 88 bytes at RDI; regions 2 to 7 are the
three pools, the scalar one and the GOT slots of `posix_memalign` and `free` (`labs`), all read-only. The regions after
them are new at the cuts that have them: an output slot or four of them, a term, a coefficient, a column's entry in the
slice of columns and the words that it reads.
-/

namespace ProverAsm.Bus.X64.LeafFill

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Field.Lanes

set_option Elab.async false

@[expose] public section

/-- The frame below the return address. -/
abbrev fsz : Nat := 320

/-- The scalar one. -/
def oneL : Label := ".Lanon.94652743c5a109e45c8ff487e7f2c5e1.51"

/-- The table of the word product (`reduceNibbles64`): byte `c` is `c · 27`'s low byte. -/
def tabG0 : Nat := 0x415a776c2d361b00
def tabG1 : Nat := 0x9982afb4f5eec3d8
def tabG : List Sym := [.lit tabG0, .lit tabG1]

/-- The label regions. -/
def labs : List (Label × Nat) :=
  [(".LCPI382_0", 16), (".LCPI382_1", 32), (".LCPI382_2", 16), (oneL, 24), (gotLabel "posix_memalign", 8),
    (gotLabel "free", 8)]

/-- The label regions' words. -/
def labW : List Write :=
  [⟨2, 0, 8, .lit tabG0⟩, ⟨2, 8, 8, .lit tabG1⟩, ⟨3, 0, 8, .lit tab0⟩, ⟨3, 8, 8, .lit tab1⟩, ⟨3, 16, 8, .lit tab0⟩,
    ⟨3, 24, 8, .lit tab1⟩, ⟨4, 0, 8, .lit tab0⟩, ⟨4, 8, 8, .lit tab1⟩, ⟨5, 0, 8, .lit 1⟩, ⟨5, 8, 8, .lit 0⟩,
    ⟨6, 0, 8, .label "posix_memalign"⟩, ⟨7, 0, 8, .label "free"⟩]

/-- The pools are aligned, and the frame's 16 bytes at 112(%rsp). -/
def labB : List (Sym × Nat) := [alignFact 2 16, alignFact 3 32, alignFact 4 16, alignFactAt 0 120 16]

/-- The entry. -/
def entry : Cut2 := Cut2.entry fsz [(5, 88)] labs labW 0 [1, 2, 3, 4, 5, 6, 7] labB

/-- The pushed callee-saved registers and the return address, in the frame. -/
def pushW : List Write :=
  [⟨0, 320, 8, .var 16⟩, ⟨0, 312, 8, .var 7⟩, ⟨0, 304, 8, .var 15⟩, ⟨0, 296, 8, .var 14⟩, ⟨0, 288, 8, .var 13⟩,
    ⟨0, 280, 8, .var 12⟩, ⟨0, 272, 8, .var 1⟩]

/-- The regions every cut has. -/
def rs0 : List (Nat × Nat) := [(17, 328), (5, 88), (18, 16), (19, 32), (20, 16), (21, 24), (22, 8), (23, 8)]

/-- The label regions' places. -/
def labsAt : List (Label × Nat) :=
  [(".LCPI382_0", 2), (".LCPI382_1", 3), (".LCPI382_2", 4), (oneL, 5), (gotLabel "posix_memalign", 6),
    (gotLabel "free", 7)]

/-- A cut with no other region. -/
def flat (i : Nat) (regs : List (Reg64 × Sym)) (words : List Write) (vregs : List (RegMm × List Sym) := []) : Cut2 where
  i := i
  rs := rs0
  regs := (.rsp, .ptr 0 8) :: regs
  vregs := vregs
  words := words ++ pushW ++ labW
  dirty := [(0, 0, 320)]
  labels := labsAt
  ro := [1, 2, 3, 4, 5, 6, 7]
  bounds := labB

/-- A cut with the regions `rs`: those of `ro` read-only, those of `born` the heap's; `al` their addresses. -/
def open' (c : Cut2) (rs : List (Nat × Nat)) (ro born : List Nat) (al : List (Sym × Nat × Int))
    (bd : List (Sym × Nat) := []) : Cut2 :=
  { c with rs := rs0 ++ rs, ro := [1, 2, 3, 4, 5, 6, 7] ++ ro, born := born, aliases := al, bounds := labB ++ bd }

def add (a b : Sym) : Sym := .bin .add .W64 a b
def mulL (a : Sym) (n : Nat) : Sym := .bin .mul .W64 a (.lit n)
def shlL (a : Sym) (n : Nat) : Sym := .bin .shl .W64 a (.lit n)

/-! ## The ones -/

/-- The registers that the function keeps at its start: RBX the columns' number, R14 their slice, R11 the output. -/
def regs0 : List (Reg64 × Sym) := [(.rbx, .var 9), (.r14, .var 8), (.r11, .var 3), (.rcx, .var 2)]

/-- The words there: `z0` and the block. -/
def words0 : List Write := [⟨0, 16, 8, .var 4⟩, ⟨0, 32, 8, .ptr 1 0⟩]

/-- **The ones' loop** (`.LBB382_2`, 26): R8 `n` (30), RAX `24 i` (31), RDX `24 len` (32), the slot (33). -/
def ones : Cut2 :=
  open' (flat 26 (regs0 ++ [(.r8, .var 30), (.rax, .var 31), (.rdx, .var 32)]) words0 [(.mm0, [.lit 1, .lit 0])])
    [(33, 24)] [] [] [(add (.var 3) (.var 31), 8, 0)]

/-- After them (`.LBB382_3`, 32). -/
def od : Cut2 := flat 32 (regs0 ++ [(.r8, .var 30)]) words0

/-! ## The powers -/

/-- `pdep`'s mask, the even bits. -/
def maskN : Nat := 6148914691236517205

/-- **A copy of `g_pow`**: its loop's head, its registers, the table's, what holds beside them. -/
structure Gp where
  head : Nat
  acc : Reg64
  sq : Reg64
  lo : Reg64
  hi : Reg64
  xt : RegMm := .mm1
  regs : List (Reg64 × Sym)
  words : List Write

/-- The head: the accumulator (50), the base (51), the exponent's halves (52, 53). -/
def Gp.h (c : Gp) : Cut2 :=
  flat c.head ([(c.acc, .var 50), (c.sq, .var 51), (c.lo, .var 52), (c.hi, .var 53), (.r13, .lit maskN)] ++ c.regs) c.words
    [(.mm0, [.lit 27]), (c.xt, tabG)]

/-- The first: `g^z0` in RBP; RAX is the second's accumulator already. -/
def gp1 : Gp where
  head := 71
  acc := .rbp
  sq := .rsi
  lo := .rdx
  hi := .r10
  regs := regs0 ++ [(.rax, .lit 1)]
  words := words0 ++ [⟨0, 48, 8, .var 30⟩]

/-- The second: `g^(z0 + 1)` in RAX. -/
def gp2 : Gp where
  head := 121
  acc := .rax
  sq := .rsi
  lo := .r10
  hi := .rdx
  regs := regs0 ++ [(.rbp, .var 54)]
  words := words0 ++ [⟨0, 48, 8, .var 30⟩]

/-- The third: `g^(z0 + 2)` in R12. -/
def gp3 : Gp where
  head := 171
  acc := .r12
  sq := .r9
  lo := .rdx
  hi := .rax
  regs := regs0 ++ [(.rbp, .var 54), (.r15, .var 55)]
  words := words0 ++ [⟨0, 48, 8, .var 30⟩]

/-- The fourth: `g^(z0 + 3)` in R12. -/
def gp4 : Gp where
  head := 257
  acc := .r12
  sq := .rsi
  lo := .r10
  hi := .rdx
  regs := regs0 ++ [(.rbp, .var 54), (.rax, .var 55), (.r15, .ptr 1 0)]
  words := words0 ++ [⟨0, 48, 8, .var 30⟩, ⟨0, 72, 8, .var 56⟩]

/-- **The four powers** (`.LBB382_27`, 270). -/
def pw : Cut2 :=
  { flat 270 (regs0 ++ [(.rbp, .var 54), (.rax, .var 55), (.r12, .var 57), (.r13, .lit maskN), (.r15, .ptr 1 0)])
      (words0 ++ [⟨0, 48, 8, .var 30⟩, ⟨0, 72, 8, .var 56⟩]) with ret := 216 }

/-! ## The coefficients -/

/-- The words from the buffer's allocation on: `z0`, the terms' number (36), the output, `n`, its length. -/
def wordsA : List Write :=
  [⟨0, 16, 8, .var 4⟩, ⟨0, 24, 8, .var 36⟩, ⟨0, 40, 8, .var 3⟩, ⟨0, 48, 8, .var 30⟩, ⟨0, 104, 8, .var 2⟩]

/-- The powers' words. -/
def wordsG : List Write := [⟨0, 32, 8, .ptr 1 0⟩, ⟨0, 72, 8, .var 56⟩, ⟨0, 136, 8, .var 54⟩]

/-- The registers kept from there on: R15 the terms (35). -/
def regsA : List (Reg64 × Sym) := [(.rbx, .var 9), (.r14, .var 8), (.r15, .var 35), (.r13, .lit maskN)]

/-- **After `posix_memalign`** (216; `handle_error` would return to 886): EAX its status (34), the buffer (38) at 56(%rsp), its size (37). -/
def am : Cut2 :=
  { flat 216 (regsA ++ [(.rax, .var 34), (.r12, .var 57)])
      (wordsA ++ wordsG ++ [⟨0, 168, 8, .var 55⟩, ⟨0, 64, 8, .var 38⟩, ⟨0, 56, 8, .var 37⟩]) with ret := 886 }

/-- The registers of the copies: RDI the terms' number, RBP the buffer, R8 and R12 powers. -/
def regsC : List (Reg64 × Sym) := regsA ++ [(.rdi, .var 36), (.rbp, .var 38), (.r8, .var 55), (.r12, .var 57)]

/-- The words of the copies: the buffer's capacity (39), `0` where no buffer was asked for. -/
def wordsC : List Write := wordsA ++ wordsG ++ [⟨0, 112, 8, .var 39⟩]

/-- **The copies' loop** (`.LBB382_39`, 304): RAX the copied (40), RCX the even number of them (41), RDX
`80 + 48 RAX` (42); the two terms (43), their coefficients (44). -/
def co2 : Cut2 :=
  open' (flat 304 (regsC ++ [(.rax, .var 40), (.rcx, .var 41), (.rdx, .var 42)]) wordsC)
    [(43, 96), (44, 192)] [8] [9] [(add (.var 35) (.var 42), 8, 80), (add (.var 38) (mulL (.var 42) 2), 9, 160)]
    [alignFact 9 32]

/-- `3 x` as the code computes it. -/
def tri (x : Sym) : Sym := add x (mulL x 2)

/-- **The last copy** (`.LBB382_41`, 323): the term RAX (40). -/
def co1 : Cut2 :=
  open' (flat 323 (regsC ++ [(.rax, .var 40)]) wordsC)
    [(43, 48), (44, 96)] [8] [9]
    [(add (.var 35) (shlL (tri (.var 40)) 4), 8, 0), (add (.var 38) (shlL (tri (.var 40)) 5), 9, 0)]
    [alignFact 9 32]

/-- **The coefficients are there** (`.LBB382_42`, 334). -/
def cd : Cut2 := flat 334 regsC wordsC

/-! ## The lanes -/

/-- The block's constant (71, 72, 73) and the word with its flag (49), as the code spills them. -/
def wordsK : List Write :=
  [⟨0, 56, 8, .var 73⟩, ⟨0, 120, 8, .var 73⟩, ⟨0, 128, 8, .var 49⟩, ⟨0, 168, 8, .var 71⟩, ⟨0, 176, 8, .var 72⟩]

/-- The words of the lanes' loop: the flag (48), the constant's two first limbs on four lanes. -/
def wordsL : List Write :=
  wordsA ++ wordsK ++ [⟨0, 112, 8, .var 39⟩, ⟨0, 32, 4, .var 48⟩, ⟨0, 72, 8, .var 71⟩, ⟨0, 80, 8, .var 71⟩, ⟨0, 88, 8, .var 71⟩,
    ⟨0, 96, 8, .var 71⟩, ⟨0, 136, 8, .var 72⟩, ⟨0, 144, 8, .var 72⟩, ⟨0, 152, 8, .var 72⟩, ⟨0, 160, 8, .var 72⟩]

/-- Its registers: R9 the lanes' end (45), R12 the four slots (region 8), R10 the turn (47). -/
def regsL : List (Reg64 × Sym) :=
  regsA ++ [(.rdi, .var 36), (.rbp, .var 38), (.r9, .var 45), (.r12, .ptr 8 0), (.r10, .var 47)]

/-- Its constants: YMM0 `g^4`, YMM3 the constant's last limb, YMM4 the four powers, YMM5 the table. -/
def vregsL : List (RegMm × List Sym) :=
  [(.mm0, [.var 70, .var 70, .var 70, .var 70]), (.mm3, [.var 73, .var 73, .var 73, .var 73]),
    (.mm4, [.var 74, .var 75, .var 76, .var 77]), (.mm5, tabV4)]

/-- Four ghosts. -/
def q4 (j : Nat) : List Sym := [.var j, .var (j + 1), .var (j + 2), .var (j + 3)]

/-- The unreduced sums: for limb `c` of the leaves the low words' half (`90 + 8 c`), the high words' (`94 + 8 c`). -/
def accL : List (RegMm × List Sym) :=
  [(.mm11, q4 90), (.mm10, q4 94), (.mm9, q4 98), (.mm8, q4 102), (.mm7, q4 106), (.mm6, q4 110)]

/-- **The lanes' loop** (`.LBB382_44`, 417): the four slots (46). -/
def lq : Cut2 := open' (flat 417 regsL wordsL vregsL) [(46, 96)] [] [] []

/-- The registers over the terms: R11 the first row (80), RSI the one after the last (81), RCX `16 + 48 j` (82), RDX
the terms left (83). -/
def regsT : List (Reg64 × Sym) :=
  (regsL.filter fun q => q.1 != .rdi) ++ [(.r11, .var 80), (.rsi, .var 81), (.rcx, .var 82), (.rdx, .var 83)]

/-- Term `j`'s address, its coefficient's. -/
def alT : Sym × Nat × Int := (add (.var 35) (.var 82), 9, 16)
def alC : Sym × Nat × Int := (add (.var 38) (mulL (.var 82) 2), 10, 32)

/-- **Over the terms** (`.LBB382_52`, 470): the term (84), its coefficient (85). -/
def lt : Cut2 :=
  open' (flat 470 regsT wordsL (vregsL ++ accL)) [(46, 96), (84, 48), (85, 96)] [9] [10] [alT, alC] [alignFact 10 32]

/-- The coefficient's four lanes, each limb. -/
def coefV : List (RegMm × List Sym) := [(.mm14, q4 120), (.mm13, q4 124), (.mm12, q4 128)]

/-- Entry `v`'s address in the slice of columns. -/
def entS (v : Sym) : Sym := add (.var 8) (shlL v 4)

/-- The address of the word `z` of the column whose entry is region `r`. -/
def colS (r z : Nat) : Sym := add (.load r 0 8) (mulL (.var z) 8)

/-- **A product** (481): the column RDI (86) and the term's second, their entries (88, 89), their four words (140, 141). -/
def lp : Cut2 :=
  open' (flat 481 (regsT ++ [(.rdi, .var 86)]) wordsL (vregsL ++ accL ++ coefV))
    [(46, 96), (84, 48), (88, 16), (89, 16), (140, 32), (141, 32)] [9, 10, 11, 12, 13] []
    [alT, (entS (.var 86), 10, 0), (entS (.load 9 16 8), 11, 0), (colS 10 80, 12, 0), (colS 11 80, 13, 0)]

/-- **A column** (`.LBB382_67`, 496): RDI (86), its entry (88), its four words (140). -/
def lc : Cut2 :=
  open' (flat 496 (regsT ++ [(.rdi, .var 86)]) wordsL (vregsL ++ accL ++ coefV))
    [(46, 96), (88, 16), (140, 32)] [9, 10] [] [(entS (.var 86), 9, 0), (colS 9 80, 10, 0)]

/-- **The accumulation** (`.LBB382_71`, 454): the source's four values (132 to 135). -/
def lk : Cut2 :=
  open' (flat 454 regsT wordsL (vregsL ++ accL ++ coefV ++ [(.mm15, q4 132)])) [(46, 96)] [] [] []

/-- **The reduction** (`.LBB382_64`, 515). -/
def le : Cut2 := open' (flat 515 (regsL.filter fun q => q.1 != .rdi) wordsL (vregsL ++ accL)) [(46, 96)] [] [] []

/-! ## The buffer released -/

/-- The words after the lanes. -/
def wordsF : List Write := wordsA ++ wordsK

/-- **The lanes are done** (`.LBB382_46`, 603). -/
def fr : Cut2 := { flat 603 (regsA ++ [(.rbp, .var 38)]) (wordsF ++ [⟨0, 112, 8, .var 39⟩]) with ret := 609 }

/-- **No buffer any more** (`.LBB382_48`, 609). -/
def fd : Cut2 := flat 609 regsA wordsF

/-- The fifth copy: the rest's first power in RDX; RAX `3 n` (58), RBP the output. -/
def gp5 : Gp where
  head := 648
  acc := .rdx
  sq := .rdi
  lo := .rcx
  hi := .rsi
  xt := .mm7
  regs := [(.rbx, .var 9), (.r14, .var 8), (.r15, .var 35), (.rax, .var 58), (.rbp, .var 3)]
  words := ((wordsA.filter fun w => w.off != 48) ++ wordsK) ++ [⟨0, 48, 8, .var 59⟩]

/-! ## The rest of the rows -/

/-- The words of the rest: the rows' end (150). -/
def wordsS : List Write :=
  ((wordsA.filter fun w => w.off != 48) ++ wordsK) ++ [⟨0, 72, 8, .var 150⟩]

/-- The registers of the rest but RBP: R11 the row (151), RDX its power (152), R9 the terms' end (153), R10 the flag (154). -/
def regsS : List (Reg64 × Sym) :=
  [(.rbx, .var 9), (.r14, .var 8), (.r15, .var 35), (.r12, .lit 27), (.r9, .var 153), (.r10, .var 154)]

/-- Its tables. -/
def vregsS : List (RegMm × List Sym) := [(.mm0, tabV), (.mm7, tabG)]

/-- **The flag's extraction** (674), an instruction that the executor does not step: XMM0 the constant's last limb and
the word with the flag (49). -/
def ex : Cut2 :=
  flat 674 [(.rbx, .var 9), (.r14, .var 8), (.r15, .var 35), (.rdx, .var 152), (.rbp, .var 155), (.rsi, .var 36), (.r9, .var 153)]
    (wordsS ++ [⟨0, 48, 8, .var 59⟩]) [(.mm0, [.var 73, .var 49]), (.mm7, tabG)]

/-- **After the extraction** (675): R10 the flag's dword (60). -/
def ex2 : Cut2 := { ex with i := 675, regs := (.r10, .var 60) :: ex.regs }

/-- **The rest's loop** (`.LBB382_84`, 693): RBP the next slot (155), RSI the terms' number, RCX the rows to skip (156). -/
def sh : Cut2 :=
  flat 693 (regsS ++ [(.r11, .var 151), (.rdx, .var 152), (.rbp, .var 155), (.rsi, .var 36), (.rcx, .var 156)]) wordsS vregsS

/-- The registers in a row: RBP its slot (region 8). -/
def regsU : List (Reg64 × Sym) := regsS ++ [(.r11, .var 151), (.rdx, .var 152), (.rbp, .ptr 8 0)]

/-- The row's unreduced sums: limb `c`'s low word `160 + 2 c`, its high word `161 + 2 c`. -/
def accU : List (RegMm × List Sym) := [(.mm2, [.var 160, .var 161]), (.mm1, q4 162)]

/-- **Over the terms** (`.LBB382_92`, 720): RDI the row in the block (157), the term (158). -/
def ut : Cut2 :=
  open' (flat 720 (regsU ++ [(.rdi, .var 157), (.r13, .ptr 9 0)]) wordsS (vregsS ++ accU)) [(155, 24), (158, 48)] [9] [] []

/-- The term's address (159) and coefficient: R13, XMM3 and R8. -/
def regsV : List (Reg64 × Sym) := regsU ++ [(.rdi, .var 157), (.r13, .var 159), (.r8, .var 172)]
def coefU : List (RegMm × List Sym) := [(.mm3, [.var 170, .var 171])]

/-- **A product** (730): the column RAX (86) and the term's second, as in `lp`, one word of each. -/
def up : Cut2 :=
  open' (flat 730 ((regsV.filter fun q => q.1 != .r13) ++ [(.r13, .ptr 9 0), (.rax, .var 86)]) wordsS (vregsS ++ accU ++ coefU))
    [(155, 24), (158, 48), (88, 16), (89, 16), (140, 8), (141, 8)] [9, 10, 11, 12, 13] []
    [(entS (.var 86), 10, 0), (entS (.load 9 16 8), 11, 0), (colS 10 157, 12, 0), (colS 11 157, 13, 0)]

/-- **A column** (`.LBB382_99`, 759). -/
def uc : Cut2 :=
  open' (flat 759 (regsV ++ [(.rax, .var 86)]) wordsS (vregsS ++ accU ++ coefU))
    [(155, 24), (88, 16), (140, 8)] [9, 10] [] [(entS (.var 86), 9, 0), (colS 9 157, 10, 0)]

/-- **The accumulation** (`.LBB382_104`, 708): RCX the source's value (173). -/
def uk : Cut2 :=
  open' (flat 708 (regsV ++ [(.rcx, .var 173)]) wordsS (vregsS ++ accU ++ coefU)) [(155, 24)] [] [] []

/-- **The reduction** (`.LBB382_106`, 793): RCX, RAX the first limb's sums (160, 161). -/
def uv : Cut2 :=
  open' (flat 793 (regsU ++ [(.rcx, .var 160), (.rax, .var 161)]) wordsS (vregsS ++ [(.mm1, q4 162)])) [(155, 24)] [] [] []

/-- The cuts' directives, and those that no call reaches: a row that would be `2^64` (191, 570), and the panics (276, and from 838 on). -/
def cuts : List Nat :=
  [26, 32, 71, 121, 171, 257, 216, 304, 323, 334, 417, 470, 481, 496, 454, 515, 603, 609, 648, 674, 693,
    720, 730, 759, 708, 793, 270, 191, 570, 276,
    838, 844, 850, 854, 858, 864, 868, 871, 874, 902]

end

end ProverAsm.Bus.X64.LeafFill
