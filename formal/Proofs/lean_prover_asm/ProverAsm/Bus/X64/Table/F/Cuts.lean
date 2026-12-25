module

public import ProverAsm.Bus.X64.Table.Cuts

/-!
# `table_sumcheck::prove`'s cuts: `F`, each table's `Form::new`

Phase `F` (`drafts/TableSumcheck-plan.md`, directives 10 to 1180) allocates the `Vec<Table>`
(`malloc(1344)`, directive 33), then for each of the six inputs builds its `Form` and writes the
table's record (`.LBB336_2`). This module holds the cuts of the prologue, of the tables' loop head and
of `lin`'s collect:

- `fr` (10): `f` with the return of the `Vec<Table>`'s `malloc`;
- `pm` (34): after `malloc(1344)`, RAX the block (ghost 28);
- `th` (84, `.LBB336_3`): the tables' loop head, RDX the table `i` (ghost 32), the block (region 22,
  born); its walks run with `i` a literal (`thS`), so that the input's fields and the record are at
  fixed offsets;
- `h1` (103, `.LBB336_4`), `b1` (106): the scan for the first nonzero coefficient, RCX the coefficient
  `k`'s address (ghost 39), RAX the bytes left (40), RDX `k` (38); at the body the coefficient (region
  24, read-only);
- `p1` (122): after `malloc(128)`, RAX its result (44), the coefficient in RBX (`k`), R12, R13, R14 (its
  limbs, 41 to 43);
- `k1` (124): the block (region 24, born, 128 bytes);
- `h2` (135, `.LBB336_9`), `b2` (138): the scan for the next nonzero coefficient, R15 its address (39),
  RDX `k` (38), `lin`'s `Vec` at 704 (capacity 45, pointer 46 in RAX, length 47 in R14);
- `r2` (160): after `do_reserve_and_handle`;
- `s2` (161, `.LBB336_14`): the slot after `lin`'s terms (region 24, born, at `ptr + 32 len`);
- `eh` (217, `.LBB336_21`) and `ez` (273, `.LBB336_32`): `lin` done, the products' loop and the
  empty products, phase `F`'s next cuts.

Every cut from `th` on knows the arguments' copies (`wArgs`), the `Vec<Table>` and the argmax's
broadcast constants (`wTab`); from `h1` on the input's fields (`wIn`) and the input (region 23,
read-only, at ghost 33).

Ghosts (beyond `Table.Cuts`'): 27 `n`, 28 the `Vec<Table>`'s block (as `E.e0`'s), 32 the table `i`, 33 the input's
address, 34 its `tau`, 35 its coefficients' address, 36 their number, 37 their end, 38 `k`, 39 the
coefficient's address, 40 the bytes left, 41 to 43 the coefficient's limbs, 44 `lin`'s first block,
45 to 47 `lin`'s capacity, pointer and length, 48 `8 · n_cols`, 49 the column after the last term, 50 the next coefficient's address,
51 `k + 1`, 52 the term's column, 53 the slot.
-/

namespace ProverAsm.Bus.X64.Table

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

namespace F

/-- A cut of `F`: `cut2` with the return of the walks' call; dirty the local area, the return slot and
the born regions of its own (from 22), whole. -/
def cutF (i : Nat) (regs : List (Reg64 × Sym)) (words : List Write) (rs : List (Nat × Nat) := [])
    (al : List (Sym × Nat × Int) := []) (ro born : List Nat := []) (ret : Nat := 0) : Cut2 :=
  cut2 i regs words rs al ro born ret
    ([(9, 0, 3840), (10, 0, 8)] ++ born.map fun r => (r, 0, (rs.getD (r - 22) (0, 0)).2))

/-- `f` with the return of `malloc(1344)` (directive 34). -/
def fr : Cut2 := { f with ret := 34 }

/-- The arguments' copies: `zeta`'s length (672) and address (1712), the result (1936), the inputs
(1760), `n` (632, ghost 27). -/
def wArgs0 : List Write :=
  [⟨9, 672, 8, .var 2⟩, ⟨9, 1712, 8, .var 3⟩, ⟨9, 1936, 8, .var 5⟩, ⟨9, 1760, 8, .ptr 1 0⟩,
    ⟨9, 632, 8, .var 27⟩]

/-- And the `ProverState` at 440, stored after the `Vec<Table>`'s `malloc`. -/
def wArgs : List Write := wArgs0 ++ [⟨9, 440, 8, .var 8⟩]

/-- A 32-byte broadcast of `v` at `o` of the local area. -/
def bcast (o v : Nat) : List Write := (List.range 4).map fun j => ⟨9, o + 8 * j, 8, .lit v⟩

/-- The `Vec<Table>` (capacity 6 at 1064, its block at 1072 and 1728, length 0 at 1080) and the
argmax's broadcasts: `4` at 896, `2^63` at 1024, `8` at 1440. -/
def wTab : List Write :=
  [⟨9, 1064, 8, .lit 6⟩, ⟨9, 1072, 8, .var 28⟩, ⟨9, 1080, 8, .lit 0⟩, ⟨9, 1728, 8, .var 28⟩] ++
    bcast 896 4 ++ bcast 1024 9223372036854775808 ++ bcast 1440 8

/-- After `malloc(1344)`: RAX the block, R14 the `ProverState`. -/
def pm : Cut2 := cutF 34 [(.rax, .var 28), (.r14, .var 8)] wArgs0

/-- The `Vec<Table>`'s block (region 22, born). -/
def blkR : List (Nat × Nat) := [(28, 1344)]

/-- **The tables' loop head** (`.LBB336_3`): RDX the table `i`. -/
def th : Cut2 := cutF 84 [(.rdx, .var 32)] (wArgs ++ wTab) (rs := blkR) (born := [22])

/-- The head's state with the table `i` a literal. -/
def thS (i : Nat) : SState := th.S.setReg .rdx (some (.lit i))

/-- The input's fields the code keeps: `i` (1088), the input's address (320), `tau` (680), the
coefficients' number (352) (`wInB`); then the coefficients' end (192), `8 · n_cols` (1376), which the
products' loop overwrites. -/
def wInB : List Write :=
  [⟨9, 1088, 8, .var 32⟩, ⟨9, 320, 8, .var 33⟩, ⟨9, 680, 8, .var 34⟩, ⟨9, 352, 8, .var 36⟩]

def wIn : List Write := wInB ++ [⟨9, 192, 8, .var 37⟩, ⟨9, 1376, 8, .var 48⟩]

/-- The block and the input (region 23, read-only). -/
def inR : List (Nat × Nat) := blkR ++ [(33, 96)]

def inA : List (Sym × Nat × Int) := [(.var 33, 23, 0)]

/-- The words of a cut of `lin`'s collect. -/
def wLin : List Write := wArgs ++ wTab ++ wIn

/-- **The first scan's head** (`.LBB336_4`). -/
def h1 : Cut2 :=
  cutF 103 [(.rax, .var 40), (.rcx, .var 39), (.rdx, .var 38)] wLin (rs := inR) (al := inA) (ro := [23])
    (born := [22])

/-- **The first scan's body**: the coefficient (region 24, read-only); `malloc(128)` returns to 122. -/
def b1 : Cut2 :=
  cutF 106 [(.rax, .var 40), (.rcx, .var 39), (.rdx, .var 38)] wLin (rs := inR ++ [(39, 24)])
    (al := inA ++ [(.var 39, 24, 0)]) (ro := [23, 24]) (born := [22]) (ret := 122)

/-- The coefficient's limbs in R12, R13, R14 and `k` in RBX. -/
def limbs (rk : Reg64) : List (Reg64 × Sym) :=
  [(rk, .var 38), (.r12, .var 41), (.r13, .var 42), (.r14, .var 43)]

/-- After `malloc(128)`: RAX its result (44), R15 the next coefficient (50), `k + 1` at 480 (51). -/
def p1 : Cut2 :=
  cutF 122 ((.rax, .var 44) :: (.r15, .var 50) :: limbs .rbx) (wLin ++ [⟨9, 480, 8, .var 51⟩])
    (rs := inR) (al := inA) (ro := [23]) (born := [22])

/-- `malloc(128)`'s block (region 24, born). -/
def k1 : Cut2 :=
  cutF 124 ((.rax, .ptr 24 0) :: (.r15, .var 50) :: limbs .rbx) (wLin ++ [⟨9, 480, 8, .var 51⟩])
    (rs := inR ++ [(44, 128)]) (al := inA) (ro := [23]) (born := [22, 24])

/-- `lin`'s `Vec` at 704: capacity (45), pointer (46), length (47); at 480 the column after the last
term pushed (49), which the scan reloads into RDX after a push. -/
def wV : List Write :=
  [⟨9, 704, 8, .var 45⟩, ⟨9, 712, 8, .var 46⟩, ⟨9, 720, 8, .var 47⟩, ⟨9, 480, 8, .var 49⟩]

/-- **The second scan's head** (`.LBB336_9`): R15 the coefficient `k`'s address, RDX `k`, RAX `lin`'s
pointer, R14 its length. -/
def h2 : Cut2 :=
  cutF 135 [(.r15, .var 39), (.rdx, .var 38), (.rax, .var 46), (.r14, .var 47)] (wLin ++ wV)
    (rs := inR) (al := inA) (ro := [23]) (born := [22])

/-- **The second scan's body**: the coefficient (region 24, read-only); `do_reserve_and_handle`
returns to 160. -/
def b2 : Cut2 :=
  cutF 138 [(.r15, .var 39), (.rdx, .var 38), (.rax, .var 46), (.r14, .var 47)] (wLin ++ wV)
    (rs := inR ++ [(39, 24)]) (al := inA ++ [(.var 39, 24, 0)]) (ro := [23, 24]) (born := [22])
    (ret := 160)

/-- A term about to be pushed: R15 its column (52), RBX, R12, R13 the coefficient's limbs, the next
coefficient at 384 (50), `k + 1` at 480 (38). -/
def wT : List Write :=
  wLin ++ [⟨9, 704, 8, .var 45⟩, ⟨9, 712, 8, .var 46⟩, ⟨9, 720, 8, .var 47⟩, ⟨9, 480, 8, .var 38⟩,
    ⟨9, 384, 8, .var 50⟩]

def tRegs : List (Reg64 × Sym) :=
  [(.r15, .var 52), (.rbx, .var 41), (.r12, .var 42), (.r13, .var 43), (.r14, .var 47)]

/-- After `do_reserve_and_handle`: `lin`'s new capacity and pointer (45, 46). -/
def r2 : Cut2 := cutF 160 tRegs wT (rs := inR) (al := inA) (ro := [23]) (born := [22])

/-- The slot after `lin`'s terms. -/
def slot2 : Sym := .bin .add .W64 (.var 46) (.bin .shl .W64 (.var 47) (.lit 5))

/-- **The store** (`.LBB336_14`): the slot (region 24, born, 32 bytes at `ptr + 32 len`), RAX `lin`'s
pointer. -/
def s2 : Cut2 :=
  cutF 161 ((.rax, .var 46) :: tRegs) wT (rs := inR ++ [(53, 32)]) (al := inA ++ [(slot2, 24, 0)])
    (ro := [23]) (born := [22, 24])

/-- `lin` in the record's words: its capacity at 1408, its pointer at 544, its length at 96. -/
def wL : List Write := [⟨9, 1408, 8, .var 45⟩, ⟨9, 544, 8, .var 46⟩, ⟨9, 96, 8, .var 47⟩]

/-- **The products' loop head** (`.LBB336_21`, the products not empty): RBX the product's address
(ghost 54; region 24, read-only), its end at 480 (55), RAX the edges' pointer (56), the edges'
`Vec` at 1536 (capacity 57, pointer 56, length 58). -/
def eh : Cut2 :=
  cutF 217 [(.rbx, .var 54), (.rax, .var 56)]
    (wArgs ++ wTab ++ wInB ++ wL ++
      [⟨9, 480, 8, .var 55⟩, ⟨9, 1536, 8, .var 57⟩, ⟨9, 1544, 8, .var 56⟩, ⟨9, 1552, 8, .var 58⟩])
    (rs := inR ++ [(54, 40)]) (al := inA ++ [(.var 54, 24, 0)]) (ro := [23, 24]) (born := [22])

/-- **No edges** (`.LBB336_32`): no products, or none left nonzero; R14 `lin`'s length, the edges' `Vec`
at 1536 (capacity 57, pointer 56, length 58, which is 0). -/
def ez : Cut2 :=
  cutF 273 [(.r14, .var 47)]
    (wArgs ++ wTab ++ wInB ++ wL ++ [⟨9, 1536, 8, .var 57⟩, ⟨9, 1544, 8, .var 56⟩, ⟨9, 1552, 8, .var 58⟩])
    (rs := inR) (al := inA) (ro := [23]) (born := [22])

/-- The cuts of `lin`'s collect and the tables' head. -/
def linCuts : List Nat := [84, 103, 106, 124, 135, 138, 161, 217, 273]

/-- The stops of `F`'s walks so far: its cuts, the `malloc` failures' `handle_error` calls (5729,
5769). -/
def stops : List Nat := linCuts ++ [5729, 5769]

end F

end

end ProverAsm.Bus.X64.Table
