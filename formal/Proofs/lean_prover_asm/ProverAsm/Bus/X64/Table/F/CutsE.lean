module

public import ProverAsm.Bus.X64.Table.F.Cuts

/-!
# `table_sumcheck::prove`, phase `F`: the cuts of the edges

From `eh` (`F/Cuts`) the products' loop merges each product `(a, b, q)` into the edges, `(min, max)`
first: it searches the edges for the pair (`ef`), adds `q` to the first on it, else pushes the
product (`es`, after `grow_one` when the `Vec` is full, `eg`). Then the edges' `retain` of the nonzero
ones: a scan two edges at a time (`rp`) and the last one alone (`ro1`) for the first zero edge, then
the compaction of the others (`rc`, and `rcc` when it copies one).

- `ef` (239, `.LBB336_24`): the edge `k` (region 24, born) at RAX + RCX, RCX `40 k` (ghost 60), RDX
  `40 len` (61); the product's ends in R12 (`min`, 62) and R14 (`max`, 63), its coefficient's limbs at
  192 (65, 66) and in R15 (64);
- `es` (204, `.LBB336_20`): the slot after the edges (region 24, born, at `ptr + 40 len`);
- `eg` (259): after `grow_one`, the edges' new capacity and pointer (57, 56);
- `rp` (315, `.LBB336_40`): the edges `c` and `c + 1` (region 24, read-only, 80 bytes at ghost 70), RCX
  `c` (71), RDX the even part of the length (72);
- `ro1` (330, `.LBB336_44`): the last edge `c` (region 24, read-only), the length odd;
- `rc` (1002, `.LBB336_136`): the edge `j` (region 24, read-only, ghost 73), RCX the edges kept `w`
  (75), RDX the edges left after `j` (74);
- `rcc` (1007): and the slot `w` (region 25, born, at `ptr + 40 w`, ghost 76).

Ghosts: 54 the product's address, 55 the products' end, 56 to 58 the edges' pointer, capacity and
length, 60 to 66 as above, 67 the edge `k`'s address, 68 the slot's, 70 to 76 the `retain`'s.
-/

namespace ProverAsm.Bus.X64.Table

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

namespace F

/-- The words of the products' loop: the edges' `Vec` at 1536 (capacity 57, pointer 56, length 58),
the products' end at 480 (55). -/
def wE : List Write :=
  wArgs ++ wTab ++ wInB ++ wL ++
    [⟨9, 480, 8, .var 55⟩, ⟨9, 1536, 8, .var 57⟩, ⟨9, 1544, 8, .var 56⟩, ⟨9, 1552, 8, .var 58⟩]

/-- The product's coefficient's low limbs at 192. -/
def wQ : List Write := [⟨9, 192, 8, .var 65⟩, ⟨9, 200, 8, .var 66⟩]

/-- The product in registers: its address in RBX, its ends in R12, R14, its last limb in R15, the
edges' length in R13. -/
def pRegs : List (Reg64 × Sym) :=
  [(.rbx, .var 54), (.r12, .var 62), (.r14, .var 63), (.r15, .var 64), (.r13, .var 58)]

/-- The edge `k`'s address. -/
def edgeK : Sym := .bin .add .W64 (.var 56) (.var 60)

/-- **The search** (`.LBB336_24`): the edge `k` (region 24, born). -/
def ef : Cut2 :=
  cutF 239 ((.rax, .var 56) :: (.rcx, .var 60) :: (.rdx, .var 61) :: pRegs) (wE ++ wQ)
    (rs := inR ++ [(67, 40)]) (al := inA ++ [(edgeK, 24, 0)]) (ro := [23]) (born := [22, 24])

/-- The slot after the edges, `ptr + 40 len`, as the code computes it. -/
def slotE : Sym :=
  .bin .add .W64 (.var 56)
    (.bin .mul .W64 (.bin .add .W64 (.var 58) (.bin .mul .W64 (.var 58) (.lit 4))) (.lit 8))

/-- **The push** (`.LBB336_20`): the slot (region 24, born). -/
def es : Cut2 :=
  cutF 204 ((.rax, .var 56) :: pRegs) (wE ++ wQ) (rs := inR ++ [(68, 40)]) (al := inA ++ [(slotE, 24, 0)])
    (ro := [23]) (born := [22, 24])

/-- **After `grow_one`**: the edges' new capacity and pointer. -/
def eg : Cut2 := cutF 259 pRegs (wE ++ wQ) (rs := inR) (al := inA) (ro := [23]) (born := [22])

/-- The `retain`'s registers: RAX the edges' pointer, R15 their length, RBX `n_cols`, R14 `lin`'s
length. -/
def rRegs : List (Reg64 × Sym) :=
  [(.rax, .var 56), (.r15, .var 58), (.rbx, .var 36), (.r14, .var 47)]

/-- **The scan by pairs** (`.LBB336_40`): RSI 72 past the edge `c` (region 24, read-only, 80 bytes). -/
def rp : Cut2 :=
  cutF 315 ((.rsi, .ptr 24 72) :: (.rcx, .var 71) :: (.rdx, .var 72) :: rRegs) wE
    (rs := inR ++ [(70, 80)]) (al := inA ++ [(.var 70, 24, 0)]) (ro := [23, 24]) (born := [22])

/-- The edge `c`'s address, `ptr + 40 c`, as the code computes it. -/
def edgeC : Sym :=
  .bin .add .W64 (.var 56)
    (.bin .mul .W64 (.bin .add .W64 (.var 71) (.bin .mul .W64 (.var 71) (.lit 4))) (.lit 8))

/-- **The last edge** (`.LBB336_44`), the length odd: the edge `c` (region 24, read-only). -/
def ro1 : Cut2 :=
  cutF 330 ((.rcx, .var 71) :: rRegs) wE (rs := inR ++ [(70, 40)]) (al := inA ++ [(edgeC, 24, 0)])
    (ro := [23, 24]) (born := [22])

/-- **The compaction** (`.LBB336_136`): RSI 32 past the edge `j` (region 24, read-only), RCX the
edges kept, RDX the edges left. -/
def rc : Cut2 :=
  cutF 1002 ((.rsi, .ptr 24 32) :: (.rdx, .var 74) :: (.rcx, .var 75) :: rRegs) wE
    (rs := inR ++ [(73, 40)]) (al := inA ++ [(.var 73, 24, 0)]) (ro := [23, 24]) (born := [22])

/-- The slot `w`, `ptr + 40 w`, as the code computes it. -/
def slotW : Sym :=
  .bin .add .W64 (.var 56)
    (.bin .mul .W64 (.bin .add .W64 (.var 75) (.bin .mul .W64 (.var 75) (.lit 4))) (.lit 8))

/-- **The copy**: and the slot `w` (region 25, born). -/
def rcc : Cut2 :=
  cutF 1007 ((.rsi, .ptr 24 32) :: (.rdx, .var 74) :: (.rcx, .var 75) :: rRegs) wE
    (rs := inR ++ [(73, 40), (76, 40)]) (al := inA ++ [(.var 73, 24, 0), (slotW, 25, 0)]) (ro := [23, 24])
    (born := [22, 25])

end F

end

end ProverAsm.Bus.X64.Table
