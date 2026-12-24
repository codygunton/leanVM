module

public import Elf.X64.Sym.Cfg.Got
public import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Got
public meta import Elf.X64.Sym.Cfg.Call2
public import ProverAsm.Prove.Exec.G0.Cuts
public meta import ProverAsm.Prove.Exec.G0.Cuts
public import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution
public meta import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution

/-!
# The bus's `ξ` and `table_inputs` in `cpu::prove_execution` (B2.7, piece G5)

From `prove_balance`'s return (directive 4854, assembly line 105210; the `BusProof` at `480(%rsp)`: its forms'
`Vec`s at `528`, `552`, `576`, the point at `504`) to the call of `table_sumcheck::prove(1712(%rsp), inputs, 6,
point, 960(%rsp))` (5289, line 105658). On the way:

- `ps.sample()` (4854 to 4867): the ground's value if one waits, else `duplex(928(%rsp), 960(%rsp))`; `ξ` at
  `928`;
- `powers(296(%rsp), &ξ, 3)` (4872): the `Vec<F192>` `[1, ξ, ξ²]` at `296`;
- `malloc(576)` (4874): the six `TableInput`s' buffer (96 bytes each), at `80(%rsp)`;
- for each table `t` (`r15`, `0` to `5`, the loop's head `.LBB325_774`, 4935): its span `(start, n)` from the
  spans at `96(%rsp)` (`tableSpans`, constants), `cols[start..start + n]` checked against the columns' count at
  `144(%rsp)` (else `slice_index_fail`), `tau` from the layout's `taus` at `2008(%rsp)`; then
  `BusForm::sum` of the three sides' forms `bus.forms[s][t].scaled(pows[s])` (`BusForm::scaled` into `1344(%rsp)`
  at 4958, 4982, 5124; the bounds checks on `bus.forms[s]`, a `panic_bounds_check`): the first copied to
  `320(%rsp)`, each next one's coefficients added (`assert_eq!` on the lengths, `assert_failed` at 6812; a
  12-lane vector loop `.LBB325_788`/`.LBB325_810` and a scalar loop `.LBB325_791`/`.LBB325_813`), its constant
  added, its products appended (`do_reserve_and_handle` on the products' `Vec` at `344(%rsp)` when short, then
  `memcpy`), its two buffers freed; the `TableInput` (the form, `cols`, `n`, `tau`) stored at `96 t` of the
  inputs (`.LBB325_773`);
- the powers' buffer freed (5281).

The loop is unrolled into one set of cuts per table (`it k`), so that each table's span, its `taus` word and the
inputs' offset are literals in its walks.

Regions: `0` the frame (2952 bytes from ghost `17`, slot `o(%rsp)` at offset `o + 8`, as `G0`); `1` to `3` the
GOT slots of `free`, `malloc`, `memcpy`; `4` the spans (96 bytes, read-only, born: `G4` allocates them); from
`powers`' return `5`, the powers' buffer (72 bytes, born); from the loop on `6`, the inputs (576 bytes, born); in
a loop's cut `7` the 96 (or 24) bytes of the sum's coefficients it adds into and `8` those it adds (read-only),
born.

Ghosts past the entry's: `18` to `21` the label regions' and the spans' bases; `22` the powers' buffer, `23` the
inputs', `24` the powers' count (`powers`' memory result, `3`), `25` a `scaled` result's coefficients' capacity
(its memory result; `-1` would be `None`); `40` to `45` the layout's `taus`; a register's ghost in a loop's cuts:
`60` + its number in `rax, rbx, rcx, rdx, rsi, rdi, r8, r9, r10, r11, r12, r13, r14`; `73`, `74` XMM3's lanes
(the added form's constant's low limbs); `75`, `76` the loop regions' bases. A ghost a cut does not pin is the
leaf's value at each edge into it (`σ` from the leaf, `rg`, `lane`): what it is, is the next stage's.
-/

namespace ProverAsm.Prove.Exec.G5

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Prove.CpuProveExecution (code)
open ProverAsm.Prove.Exec (frameSize)
open ProverAsm.Prove.Exec.G0 (keepWords)

set_option Elab.async false

@[expose] public section

/-- The jumps G5's walks take (`jumpTable code` restricted to the piece's directives and the cold blocks it
reaches). -/
def jt : List (Nat × Nat) :=
  [(4858, 4864), (4863, 4868), (4876, 7891), (4882, 7896), (4890, 7907), (4907, 4935), (4934, 5274), (4942, 8009), (4944, 8009), (4946, 7552), (4960, 8018), (4968, 7547), (4985, 4910), (4999, 6806), (5001, 5069), (5010, 5050), (5016, 5023), (5022, 5050), (5047, 5035), (5049, 5069), (5065, 5069), (5068, 5057), (5072, 5078), (5086, 5250), (5089, 5099), (5103, 5107), (5110, 7579), (5112, 7573), (5127, 4910), (5141, 6806), (5143, 5210), (5152, 5191), (5158, 5165), (5164, 5191), (5188, 5176), (5190, 5210), (5206, 5210), (5209, 5198), (5213, 5221), (5228, 5262), (5231, 5241), (5245, 4908), (5249, 4908), (5261, 5090), (5273, 5232), (5279, 5282), (7551, 7581), (7578, 7584), (7898, 8005), (7900, 7912), (7909, 8005), (7911, 7946), (7914, 7554), (7956, 8016), (7964, 7998), (7970, 7584), (8004, 7576)]

/-- The GOT slots G5 calls through. -/
def syms : List Label := ["free", "malloc", "memcpy"]

/-- The spans `(start, n)` of the six tables (`tableSpans`, `.LCPI325_5` to `.LCPI325_7`). -/
def spans : List (Nat × Nat) := [(6, 15), (21, 15), (36, 8), (44, 15), (59, 14), (73, 137)]

/-- The spans' words. -/
def spanW : List Write :=
  (List.range 6).flatMap fun t => [⟨4, 16 * t, 8, .lit (spans.getD t (0, 0)).1⟩, ⟨4, 16 * t + 8, 8, .lit (spans.getD t (0, 0)).2⟩]

/-- The layout's `taus` (`2008(%rsp)`), ghosts 40 to 45. -/
def tausW : List Write := (List.range 6).map fun t => ⟨0, 2016 + 8 * t, 8, .var (40 + t)⟩

/-- The frame, the GOT slots, the spans. -/
def rs0 : List (Nat × Nat) := [(17, frameSize + 8), (18, 8), (19, 8), (20, 8), (21, 96)]

/-- The words every cut keeps: the pushes, the GOT slots, the spans and their address at `96(%rsp)`, `taus`. -/
def words0 : List Write := keepWords ++ gotWords 0 syms ++ spanW ++ [⟨0, 104, 8, .ptr 4 0⟩] ++ tausW

/-- From `powers`' return: the powers' `Vec` at `296(%rsp)` (buffer region 5, count `3`). -/
def powW : List Write := [⟨0, 312, 8, .ptr 5 0⟩, ⟨0, 320, 8, .lit 3⟩]

/-- From the loop on: the inputs at `80(%rsp)`; the powers at `464`, `472` (`+ 24`) and `1256` (`+ 48`); their count
at `920`. -/
def loopW : List Write :=
  powW ++ [⟨0, 88, 8, .ptr 6 0⟩, ⟨0, 472, 8, .ptr 5 0⟩, ⟨0, 480, 8, .ptr 5 24⟩, ⟨0, 1264, 8, .ptr 5 48⟩,
    ⟨0, 928, 8, .lit 3⟩]

/-- The frame slots G5 moves with `vmovdqa`/`vmovaps` (RSP is 16-aligned past the pushes): `928` (`ξ`), `848`
(the power `scaled` takes), `1680` (XMM3 across `free`), `368` (the sum's constant). -/
def alignB : List (Sym × Nat) := [936, 856, 1688, 376].map fun o => alignFactAt 0 o 16

/-- A cut of G5: `rs0` and `extra`, RSP and `regs`, `words0` and `ws`. -/
def mk (i : Nat) (regs : List (Reg64 × Sym)) (ws : List Write := []) (ret : Nat := 0)
    (extra : List (Nat × Nat) := []) (born : List Nat := []) (ro : List Nat := [])
    (aliases : List (Sym × Nat × Int) := []) (vregs : List (RegMm × List Sym) := [])
    (dirty : List (Nat × Nat × Nat) := []) : Cut2 where
  i := i
  ret := ret
  rs := rs0 ++ extra
  regs := (.rsp, .ptr 0 8) :: regs
  vregs := vregs
  words := words0 ++ ws
  dirty := [(0, 0, 2944)] ++ dirty
  born := 4 :: born
  labels := gotLabs syms |>.mapIdx fun j q => (q.1, 1 + j)
  ro := [1, 2, 3, 4] ++ ro
  bounds := alignB
  aliases := aliases

/-- `x + y`, an address `(%x,%y)` as the executor forms it (the index's scale `1` dropped). -/
def addIdx (x y : Nat) : Sym := .bin .add .W64 (.var x) (.var y)

/-- The vector loop's address `(%x,%y)` at region `r`'s base. -/
def idxAl (x y r : Nat) : List (Sym × Nat × Int) := [(addIdx x y, r, 0)]

/-- A cut of the loop over the tables: regions 5 (the powers) and 6 (the inputs), `loopW` and `ws`; a loop's cut
(`loopRw`) adds regions 7 (written) and 8 (read). -/
def it (i : Nat) (regs : List (Reg64 × Sym)) (ws : List Write := []) (ret : Nat := 0)
    (extra : List (Nat × Nat) := []) (aliases : List (Sym × Nat × Int) := []) (loopRw : Bool := false)
    (vregs : List (RegMm × List Sym) := []) : Cut2 :=
  mk i regs (loopW ++ ws) ret ([(22, 72), (23, 576)] ++ extra) ([5, 6] ++ if loopRw then [7, 8] else [])
    (if loopRw then [8] else []) aliases vregs
    ([(5, 0, 72), (6, 0, 576)] ++ if loopRw then [(7, 0, (extra.getD 0 (0, 0)).2)] else [])

/-! ## `ξ`, the powers, the inputs' buffer -/

/-- **`prove_balance`'s return** (4854): RBX the spans; `duplex` returns to 4868. -/
def c4854 : Cut2 := mk 4854 [(.rbx, .ptr 4 0)] (ret := 4868)

/-- **`ξ` sampled** (`.LBB325_767`, 4868); `powers` returns to 4873. -/
def c4868 : Cut2 := mk 4868 [(.rbx, .ptr 4 0)] (ret := 4873)

/-- **After `powers`**, as the call leaves it: the buffer (region 5, ghost 22) and the count (ghost 24) its memory
results; it returns where `c4873` does, so that `At2.recut` refines it. -/
def c4873r : Cut2 :=
  mk 4873 [(.rbx, .ptr 4 0)] [⟨0, 312, 8, .ptr 5 0⟩, ⟨0, 320, 8, .var 24⟩] (ret := 4875) (extra := [(22, 72)])
    (born := [5]) (dirty := [(5, 0, 72)])

/-- **After `powers`** (4873): the count `3` (`c4873r` with ghost 24 `3`); `malloc` returns to 4875. -/
def c4873 : Cut2 :=
  mk 4873 [(.rbx, .ptr 4 0)] powW (ret := 4875) (extra := [(22, 72)]) (born := [5]) (dirty := [(5, 0, 72)])

/-- **After `malloc(576)`** (4875): RAX its result (ghost 23). -/
def c4875 : Cut2 :=
  mk 4875 [(.rbx, .ptr 4 0), (.rax, .var 23)] powW (extra := [(22, 72)]) (born := [5]) (dirty := [(5, 0, 72)])

/-- **The inputs' `Vec` built** (`.LBB325_826`, 5274): R14 the inputs; `free` (the powers' buffer) returns to
5282. -/
def c5274 : Cut2 := it 5274 [(.r14, .ptr 6 0), (.rdi, .ptr 5 0)] (ret := 5282)

/-- **The call of `table_sumcheck::prove`** (`.LBB325_828`, 5282), R14 the inputs. -/
def c5282 : Cut2 := it 5282 [(.r14, .ptr 6 0)] (ret := 5290)

/-! ## The loop over the tables, one set of cuts per table -/

/-- Table 0: `h0` (directive 4935). -/
def h0 : Cut2 := it 4935 [(.r15, .lit 0), (.rbx, .ptr 4 0), (.rdi, .ptr 5 0), (.r13, .ptr 0 1352), (.r12, .ptr 0 856)] (ret := 4959)

/-- Table 0: `a10` (directive 4959). -/
def a10 : Cut2 := it 4959 [(.r15, .lit 0), (.rbx, .lit 15), (.rbp, .lit 6), (.r14, .var 40), (.r13, .ptr 0 1352), (.r12, .ptr 0 856)] (ws := [⟨0, 1352, 8, .var 25⟩]) (ret := 4983)

/-- Table 0: `a20` (directive 4983). -/
def a20 : Cut2 := it 4983 [(.r15, .lit 0), (.rbp, .lit 6), (.r13, .ptr 0 1352), (.r12, .ptr 0 856)] (ws := [⟨0, 1352, 8, .var 25⟩]) (ret := 5077)

/-- Table 0: `v10` (directive 5035). -/
def v10 : Cut2 := it 5035 [(.r15, .lit 0), (.rbp, .lit 6), (.rax, .var 60), (.rbx, .var 61), (.rcx, .var 62), (.rdx, .var 63), (.rsi, .var 64), (.rdi, .var 65), (.r8, .var 66), (.r9, .var 67), (.r10, .var 68), (.r12, .var 70), (.r13, .var 71), (.r14, .var 72)] (extra := [(75, 96), (76, 96)]) (aliases := idxAl 60 67 7 ++ idxAl 71 67 8) (loopRw := true) (vregs := [(.mm3, [.var 73, .var 74])])

/-- Table 0: `s10` (directive 5057). -/
def s10 : Cut2 := it 5057 [(.r15, .lit 0), (.rbp, .lit 6), (.rax, .var 60), (.rbx, .var 61), (.rcx, .var 62), (.rdx, .var 63), (.rsi, .var 64), (.r12, .var 70), (.r13, .var 71), (.r14, .var 72)] (extra := [(75, 24), (76, 24)]) (aliases := [(.var 64, 7, 0), (.var 63, 8, 24)]) (loopRw := true) (vregs := [(.mm3, [.var 73, .var 74])])

/-- Table 0: `j10` (directive 5069). -/
def j10 : Cut2 := it 5069 [(.r15, .lit 0), (.rbp, .lit 6), (.rbx, .var 61), (.r12, .var 70), (.r13, .var 71), (.r14, .var 72)] (vregs := [(.mm3, [.var 73, .var 74])]) (ret := 5077)

/-- Table 0: `f10` (directive 5077). -/
def f10 : Cut2 := it 5077 [(.r15, .lit 0), (.rbp, .lit 6), (.r14, .label "free"), (.rbx, .var 61), (.r12, .var 70)]

/-- Table 0: `k10` (directive 5078). -/
def k10 : Cut2 := it 5078 [(.r15, .lit 0), (.rbp, .lit 6), (.r14, .label "free"), (.rbx, .var 61), (.r12, .var 70)] (vregs := [(.mm3, [.var 73, .var 74])]) (ret := 5258)

/-- Table 0: `r10` (directive 5258). -/
def r10 : Cut2 := it 5258 [(.r15, .lit 0), (.rbp, .lit 6), (.r12, .var 70)]

/-- Table 0: `c10` (directive 5090). -/
def c10 : Cut2 := it 5090 [(.r15, .lit 0), (.rbp, .lit 6), (.r13, .ptr 0 1352), (.r14, .label "free"), (.rbx, .var 61), (.r12, .var 70)] (ret := 5099)

/-- Table 0: `m10` (directive 5099). -/
def m10 : Cut2 := it 5099 [(.r15, .lit 0), (.rbp, .lit 6), (.r13, .ptr 0 1352), (.r14, .label "free"), (.rbx, .var 61), (.r12, .var 70)] (ret := 5107)

/-- Table 0: `f20` (directive 5107). -/
def f20 : Cut2 := it 5107 [(.r15, .lit 0), (.rbp, .lit 6), (.r13, .ptr 0 1352), (.rbx, .var 61)] (ret := 5125)

/-- Table 0: `a30` (directive 5125). -/
def a30 : Cut2 := it 5125 [(.r15, .lit 0), (.rbp, .lit 6), (.r13, .ptr 0 1352), (.r12, .ptr 0 856), (.rbx, .var 61)] (ws := [⟨0, 1352, 8, .var 25⟩]) (ret := 5219)

/-- Table 0: `v20` (directive 5176). -/
def v20 : Cut2 := it 5176 [(.r15, .lit 0), (.rbp, .lit 6), (.rax, .var 60), (.rbx, .var 61), (.rcx, .var 62), (.rdx, .var 63), (.rsi, .var 64), (.rdi, .var 65), (.r8, .var 66), (.r9, .var 67), (.r10, .var 68), (.r11, .var 69), (.r12, .var 70), (.r13, .var 71), (.r14, .var 72)] (extra := [(75, 96), (76, 96)]) (aliases := idxAl 60 67 7 ++ idxAl 71 67 8) (loopRw := true) (vregs := [(.mm3, [.var 73, .var 74])])

/-- Table 0: `s20` (directive 5198). -/
def s20 : Cut2 := it 5198 [(.r15, .lit 0), (.rbp, .lit 6), (.rax, .var 60), (.rbx, .var 61), (.rcx, .var 62), (.rdx, .var 63), (.rsi, .var 64), (.r11, .var 69), (.r12, .var 70), (.r13, .var 71), (.r14, .var 72)] (extra := [(75, 24), (76, 24)]) (aliases := [(.var 64, 7, 0), (.var 63, 8, 24)]) (loopRw := true) (vregs := [(.mm3, [.var 73, .var 74])])

/-- Table 0: `j20` (directive 5210). -/
def j20 : Cut2 := it 5210 [(.r15, .lit 0), (.rbp, .lit 6), (.rbx, .var 61), (.r11, .var 69), (.r12, .var 70), (.r13, .var 71), (.r14, .var 72)] (vregs := [(.mm3, [.var 73, .var 74])]) (ret := 5219)

/-- Table 0: `f30` (directive 5219). -/
def f30 : Cut2 := it 5219 [(.r15, .lit 0), (.rbp, .lit 6), (.r14, .label "free"), (.rbx, .var 61), (.r12, .var 70), (.r13, .var 71)]

/-- Table 0: `k20` (directive 5221). -/
def k20 : Cut2 := it 5221 [(.r15, .lit 0), (.rbp, .lit 6), (.r14, .label "free"), (.rbx, .var 61), (.r11, .var 69), (.r12, .var 70)] (vregs := [(.mm3, [.var 73, .var 74])]) (ret := 5270)

/-- Table 0: `r20` (directive 5270). -/
def r20 : Cut2 := it 5270 [(.r15, .lit 0), (.rbp, .lit 6), (.r12, .var 70)]

/-- Table 0: `c20` (directive 5232). -/
def c20 : Cut2 := it 5232 [(.r15, .lit 0), (.rbp, .lit 6), (.r13, .ptr 0 1352), (.r14, .label "free"), (.rbx, .var 61), (.r12, .var 70)] (ret := 5241)

/-- Table 0: `m20` (directive 5241). -/
def m20 : Cut2 := it 5241 [(.r15, .lit 0), (.rbp, .lit 6), (.r13, .ptr 0 1352), (.r14, .label "free"), (.rbx, .var 61), (.r12, .var 70)] (ret := 5249)

/-- Table 0: `f40` (directive 5249). -/
def f40 : Cut2 := it 5249 [(.r15, .lit 0), (.rbp, .lit 6), (.r13, .ptr 0 1352)]

/-- Table 1: `h1` (directive 4935). -/
def h1 : Cut2 := it 4935 [(.r15, .lit 1), (.rbx, .ptr 4 0), (.rdi, .ptr 5 0), (.r13, .ptr 0 1352), (.r12, .ptr 0 856)] (ret := 4959)

/-- Table 1: `a11` (directive 4959). -/
def a11 : Cut2 := it 4959 [(.r15, .lit 1), (.rbx, .lit 15), (.rbp, .lit 21), (.r14, .var 41), (.r13, .ptr 0 1352), (.r12, .ptr 0 856)] (ws := [⟨0, 1352, 8, .var 25⟩]) (ret := 4983)

/-- Table 1: `a21` (directive 4983). -/
def a21 : Cut2 := it 4983 [(.r15, .lit 1), (.rbp, .lit 21), (.r13, .ptr 0 1352), (.r12, .ptr 0 856)] (ws := [⟨0, 1352, 8, .var 25⟩]) (ret := 5077)

/-- Table 1: `v11` (directive 5035). -/
def v11 : Cut2 := it 5035 [(.r15, .lit 1), (.rbp, .lit 21), (.rax, .var 60), (.rbx, .var 61), (.rcx, .var 62), (.rdx, .var 63), (.rsi, .var 64), (.rdi, .var 65), (.r8, .var 66), (.r9, .var 67), (.r10, .var 68), (.r12, .var 70), (.r13, .var 71), (.r14, .var 72)] (extra := [(75, 96), (76, 96)]) (aliases := idxAl 60 67 7 ++ idxAl 71 67 8) (loopRw := true) (vregs := [(.mm3, [.var 73, .var 74])])

/-- Table 1: `s11` (directive 5057). -/
def s11 : Cut2 := it 5057 [(.r15, .lit 1), (.rbp, .lit 21), (.rax, .var 60), (.rbx, .var 61), (.rcx, .var 62), (.rdx, .var 63), (.rsi, .var 64), (.r12, .var 70), (.r13, .var 71), (.r14, .var 72)] (extra := [(75, 24), (76, 24)]) (aliases := [(.var 64, 7, 0), (.var 63, 8, 24)]) (loopRw := true) (vregs := [(.mm3, [.var 73, .var 74])])

/-- Table 1: `j11` (directive 5069). -/
def j11 : Cut2 := it 5069 [(.r15, .lit 1), (.rbp, .lit 21), (.rbx, .var 61), (.r12, .var 70), (.r13, .var 71), (.r14, .var 72)] (vregs := [(.mm3, [.var 73, .var 74])]) (ret := 5077)

/-- Table 1: `f11` (directive 5077). -/
def f11 : Cut2 := it 5077 [(.r15, .lit 1), (.rbp, .lit 21), (.r14, .label "free"), (.rbx, .var 61), (.r12, .var 70)]

/-- Table 1: `k11` (directive 5078). -/
def k11 : Cut2 := it 5078 [(.r15, .lit 1), (.rbp, .lit 21), (.r14, .label "free"), (.rbx, .var 61), (.r12, .var 70)] (vregs := [(.mm3, [.var 73, .var 74])]) (ret := 5258)

/-- Table 1: `r11` (directive 5258). -/
def r11 : Cut2 := it 5258 [(.r15, .lit 1), (.rbp, .lit 21), (.r12, .var 70)]

/-- Table 1: `c11` (directive 5090). -/
def c11 : Cut2 := it 5090 [(.r15, .lit 1), (.rbp, .lit 21), (.r13, .ptr 0 1352), (.r14, .label "free"), (.rbx, .var 61), (.r12, .var 70)] (ret := 5099)

/-- Table 1: `m11` (directive 5099). -/
def m11 : Cut2 := it 5099 [(.r15, .lit 1), (.rbp, .lit 21), (.r13, .ptr 0 1352), (.r14, .label "free"), (.rbx, .var 61), (.r12, .var 70)] (ret := 5107)

/-- Table 1: `f21` (directive 5107). -/
def f21 : Cut2 := it 5107 [(.r15, .lit 1), (.rbp, .lit 21), (.r13, .ptr 0 1352), (.rbx, .var 61)] (ret := 5125)

/-- Table 1: `a31` (directive 5125). -/
def a31 : Cut2 := it 5125 [(.r15, .lit 1), (.rbp, .lit 21), (.r13, .ptr 0 1352), (.r12, .ptr 0 856), (.rbx, .var 61)] (ws := [⟨0, 1352, 8, .var 25⟩]) (ret := 5219)

/-- Table 1: `v21` (directive 5176). -/
def v21 : Cut2 := it 5176 [(.r15, .lit 1), (.rbp, .lit 21), (.rax, .var 60), (.rbx, .var 61), (.rcx, .var 62), (.rdx, .var 63), (.rsi, .var 64), (.rdi, .var 65), (.r8, .var 66), (.r9, .var 67), (.r10, .var 68), (.r11, .var 69), (.r12, .var 70), (.r13, .var 71), (.r14, .var 72)] (extra := [(75, 96), (76, 96)]) (aliases := idxAl 60 67 7 ++ idxAl 71 67 8) (loopRw := true) (vregs := [(.mm3, [.var 73, .var 74])])

/-- Table 1: `s21` (directive 5198). -/
def s21 : Cut2 := it 5198 [(.r15, .lit 1), (.rbp, .lit 21), (.rax, .var 60), (.rbx, .var 61), (.rcx, .var 62), (.rdx, .var 63), (.rsi, .var 64), (.r11, .var 69), (.r12, .var 70), (.r13, .var 71), (.r14, .var 72)] (extra := [(75, 24), (76, 24)]) (aliases := [(.var 64, 7, 0), (.var 63, 8, 24)]) (loopRw := true) (vregs := [(.mm3, [.var 73, .var 74])])

/-- Table 1: `j21` (directive 5210). -/
def j21 : Cut2 := it 5210 [(.r15, .lit 1), (.rbp, .lit 21), (.rbx, .var 61), (.r11, .var 69), (.r12, .var 70), (.r13, .var 71), (.r14, .var 72)] (vregs := [(.mm3, [.var 73, .var 74])]) (ret := 5219)

/-- Table 1: `f31` (directive 5219). -/
def f31 : Cut2 := it 5219 [(.r15, .lit 1), (.rbp, .lit 21), (.r14, .label "free"), (.rbx, .var 61), (.r12, .var 70), (.r13, .var 71)]

/-- Table 1: `k21` (directive 5221). -/
def k21 : Cut2 := it 5221 [(.r15, .lit 1), (.rbp, .lit 21), (.r14, .label "free"), (.rbx, .var 61), (.r11, .var 69), (.r12, .var 70)] (vregs := [(.mm3, [.var 73, .var 74])]) (ret := 5270)

/-- Table 1: `r21` (directive 5270). -/
def r21 : Cut2 := it 5270 [(.r15, .lit 1), (.rbp, .lit 21), (.r12, .var 70)]

/-- Table 1: `c21` (directive 5232). -/
def c21 : Cut2 := it 5232 [(.r15, .lit 1), (.rbp, .lit 21), (.r13, .ptr 0 1352), (.r14, .label "free"), (.rbx, .var 61), (.r12, .var 70)] (ret := 5241)

/-- Table 1: `m21` (directive 5241). -/
def m21 : Cut2 := it 5241 [(.r15, .lit 1), (.rbp, .lit 21), (.r13, .ptr 0 1352), (.r14, .label "free"), (.rbx, .var 61), (.r12, .var 70)] (ret := 5249)

/-- Table 1: `f41` (directive 5249). -/
def f41 : Cut2 := it 5249 [(.r15, .lit 1), (.rbp, .lit 21), (.r13, .ptr 0 1352)]

/-- Table 2: `h2` (directive 4935). -/
def h2 : Cut2 := it 4935 [(.r15, .lit 2), (.rbx, .ptr 4 0), (.rdi, .ptr 5 0), (.r13, .ptr 0 1352), (.r12, .ptr 0 856)] (ret := 4959)

/-- Table 2: `a12` (directive 4959). -/
def a12 : Cut2 := it 4959 [(.r15, .lit 2), (.rbx, .lit 8), (.rbp, .lit 36), (.r14, .var 42), (.r13, .ptr 0 1352), (.r12, .ptr 0 856)] (ws := [⟨0, 1352, 8, .var 25⟩]) (ret := 4983)

/-- Table 2: `a22` (directive 4983). -/
def a22 : Cut2 := it 4983 [(.r15, .lit 2), (.rbp, .lit 36), (.r13, .ptr 0 1352), (.r12, .ptr 0 856)] (ws := [⟨0, 1352, 8, .var 25⟩]) (ret := 5077)

/-- Table 2: `v12` (directive 5035). -/
def v12 : Cut2 := it 5035 [(.r15, .lit 2), (.rbp, .lit 36), (.rax, .var 60), (.rbx, .var 61), (.rcx, .var 62), (.rdx, .var 63), (.rsi, .var 64), (.rdi, .var 65), (.r8, .var 66), (.r9, .var 67), (.r10, .var 68), (.r12, .var 70), (.r13, .var 71), (.r14, .var 72)] (extra := [(75, 96), (76, 96)]) (aliases := idxAl 60 67 7 ++ idxAl 71 67 8) (loopRw := true) (vregs := [(.mm3, [.var 73, .var 74])])

/-- Table 2: `s12` (directive 5057). -/
def s12 : Cut2 := it 5057 [(.r15, .lit 2), (.rbp, .lit 36), (.rax, .var 60), (.rbx, .var 61), (.rcx, .var 62), (.rdx, .var 63), (.rsi, .var 64), (.r12, .var 70), (.r13, .var 71), (.r14, .var 72)] (extra := [(75, 24), (76, 24)]) (aliases := [(.var 64, 7, 0), (.var 63, 8, 24)]) (loopRw := true) (vregs := [(.mm3, [.var 73, .var 74])])

/-- Table 2: `j12` (directive 5069). -/
def j12 : Cut2 := it 5069 [(.r15, .lit 2), (.rbp, .lit 36), (.rbx, .var 61), (.r12, .var 70), (.r13, .var 71), (.r14, .var 72)] (vregs := [(.mm3, [.var 73, .var 74])]) (ret := 5077)

/-- Table 2: `f12` (directive 5077). -/
def f12 : Cut2 := it 5077 [(.r15, .lit 2), (.rbp, .lit 36), (.r14, .label "free"), (.rbx, .var 61), (.r12, .var 70)]

/-- Table 2: `k12` (directive 5078). -/
def k12 : Cut2 := it 5078 [(.r15, .lit 2), (.rbp, .lit 36), (.r14, .label "free"), (.rbx, .var 61), (.r12, .var 70)] (vregs := [(.mm3, [.var 73, .var 74])]) (ret := 5258)

/-- Table 2: `r12` (directive 5258). -/
def r12 : Cut2 := it 5258 [(.r15, .lit 2), (.rbp, .lit 36), (.r12, .var 70)]

/-- Table 2: `c12` (directive 5090). -/
def c12 : Cut2 := it 5090 [(.r15, .lit 2), (.rbp, .lit 36), (.r13, .ptr 0 1352), (.r14, .label "free"), (.rbx, .var 61), (.r12, .var 70)] (ret := 5099)

/-- Table 2: `m12` (directive 5099). -/
def m12 : Cut2 := it 5099 [(.r15, .lit 2), (.rbp, .lit 36), (.r13, .ptr 0 1352), (.r14, .label "free"), (.rbx, .var 61), (.r12, .var 70)] (ret := 5107)

/-- Table 2: `f22` (directive 5107). -/
def f22 : Cut2 := it 5107 [(.r15, .lit 2), (.rbp, .lit 36), (.r13, .ptr 0 1352), (.rbx, .var 61)] (ret := 5125)

/-- Table 2: `a32` (directive 5125). -/
def a32 : Cut2 := it 5125 [(.r15, .lit 2), (.rbp, .lit 36), (.r13, .ptr 0 1352), (.r12, .ptr 0 856), (.rbx, .var 61)] (ws := [⟨0, 1352, 8, .var 25⟩]) (ret := 5219)

/-- Table 2: `v22` (directive 5176). -/
def v22 : Cut2 := it 5176 [(.r15, .lit 2), (.rbp, .lit 36), (.rax, .var 60), (.rbx, .var 61), (.rcx, .var 62), (.rdx, .var 63), (.rsi, .var 64), (.rdi, .var 65), (.r8, .var 66), (.r9, .var 67), (.r10, .var 68), (.r11, .var 69), (.r12, .var 70), (.r13, .var 71), (.r14, .var 72)] (extra := [(75, 96), (76, 96)]) (aliases := idxAl 60 67 7 ++ idxAl 71 67 8) (loopRw := true) (vregs := [(.mm3, [.var 73, .var 74])])

/-- Table 2: `s22` (directive 5198). -/
def s22 : Cut2 := it 5198 [(.r15, .lit 2), (.rbp, .lit 36), (.rax, .var 60), (.rbx, .var 61), (.rcx, .var 62), (.rdx, .var 63), (.rsi, .var 64), (.r11, .var 69), (.r12, .var 70), (.r13, .var 71), (.r14, .var 72)] (extra := [(75, 24), (76, 24)]) (aliases := [(.var 64, 7, 0), (.var 63, 8, 24)]) (loopRw := true) (vregs := [(.mm3, [.var 73, .var 74])])

/-- Table 2: `j22` (directive 5210). -/
def j22 : Cut2 := it 5210 [(.r15, .lit 2), (.rbp, .lit 36), (.rbx, .var 61), (.r11, .var 69), (.r12, .var 70), (.r13, .var 71), (.r14, .var 72)] (vregs := [(.mm3, [.var 73, .var 74])]) (ret := 5219)

/-- Table 2: `f32` (directive 5219). -/
def f32 : Cut2 := it 5219 [(.r15, .lit 2), (.rbp, .lit 36), (.r14, .label "free"), (.rbx, .var 61), (.r12, .var 70), (.r13, .var 71)]

/-- Table 2: `k22` (directive 5221). -/
def k22 : Cut2 := it 5221 [(.r15, .lit 2), (.rbp, .lit 36), (.r14, .label "free"), (.rbx, .var 61), (.r11, .var 69), (.r12, .var 70)] (vregs := [(.mm3, [.var 73, .var 74])]) (ret := 5270)

/-- Table 2: `r22` (directive 5270). -/
def r22 : Cut2 := it 5270 [(.r15, .lit 2), (.rbp, .lit 36), (.r12, .var 70)]

/-- Table 2: `c22` (directive 5232). -/
def c22 : Cut2 := it 5232 [(.r15, .lit 2), (.rbp, .lit 36), (.r13, .ptr 0 1352), (.r14, .label "free"), (.rbx, .var 61), (.r12, .var 70)] (ret := 5241)

/-- Table 2: `m22` (directive 5241). -/
def m22 : Cut2 := it 5241 [(.r15, .lit 2), (.rbp, .lit 36), (.r13, .ptr 0 1352), (.r14, .label "free"), (.rbx, .var 61), (.r12, .var 70)] (ret := 5249)

/-- Table 2: `f42` (directive 5249). -/
def f42 : Cut2 := it 5249 [(.r15, .lit 2), (.rbp, .lit 36), (.r13, .ptr 0 1352)]

/-- Table 3: `h3` (directive 4935). -/
def h3 : Cut2 := it 4935 [(.r15, .lit 3), (.rbx, .ptr 4 0), (.rdi, .ptr 5 0), (.r13, .ptr 0 1352), (.r12, .ptr 0 856)] (ret := 4959)

/-- Table 3: `a13` (directive 4959). -/
def a13 : Cut2 := it 4959 [(.r15, .lit 3), (.rbx, .lit 15), (.rbp, .lit 44), (.r14, .var 43), (.r13, .ptr 0 1352), (.r12, .ptr 0 856)] (ws := [⟨0, 1352, 8, .var 25⟩]) (ret := 4983)

/-- Table 3: `a23` (directive 4983). -/
def a23 : Cut2 := it 4983 [(.r15, .lit 3), (.rbp, .lit 44), (.r13, .ptr 0 1352), (.r12, .ptr 0 856)] (ws := [⟨0, 1352, 8, .var 25⟩]) (ret := 5077)

/-- Table 3: `v13` (directive 5035). -/
def v13 : Cut2 := it 5035 [(.r15, .lit 3), (.rbp, .lit 44), (.rax, .var 60), (.rbx, .var 61), (.rcx, .var 62), (.rdx, .var 63), (.rsi, .var 64), (.rdi, .var 65), (.r8, .var 66), (.r9, .var 67), (.r10, .var 68), (.r12, .var 70), (.r13, .var 71), (.r14, .var 72)] (extra := [(75, 96), (76, 96)]) (aliases := idxAl 60 67 7 ++ idxAl 71 67 8) (loopRw := true) (vregs := [(.mm3, [.var 73, .var 74])])

/-- Table 3: `s13` (directive 5057). -/
def s13 : Cut2 := it 5057 [(.r15, .lit 3), (.rbp, .lit 44), (.rax, .var 60), (.rbx, .var 61), (.rcx, .var 62), (.rdx, .var 63), (.rsi, .var 64), (.r12, .var 70), (.r13, .var 71), (.r14, .var 72)] (extra := [(75, 24), (76, 24)]) (aliases := [(.var 64, 7, 0), (.var 63, 8, 24)]) (loopRw := true) (vregs := [(.mm3, [.var 73, .var 74])])

/-- Table 3: `j13` (directive 5069). -/
def j13 : Cut2 := it 5069 [(.r15, .lit 3), (.rbp, .lit 44), (.rbx, .var 61), (.r12, .var 70), (.r13, .var 71), (.r14, .var 72)] (vregs := [(.mm3, [.var 73, .var 74])]) (ret := 5077)

/-- Table 3: `f13` (directive 5077). -/
def f13 : Cut2 := it 5077 [(.r15, .lit 3), (.rbp, .lit 44), (.r14, .label "free"), (.rbx, .var 61), (.r12, .var 70)]

/-- Table 3: `k13` (directive 5078). -/
def k13 : Cut2 := it 5078 [(.r15, .lit 3), (.rbp, .lit 44), (.r14, .label "free"), (.rbx, .var 61), (.r12, .var 70)] (vregs := [(.mm3, [.var 73, .var 74])]) (ret := 5258)

/-- Table 3: `r13` (directive 5258). -/
def r13 : Cut2 := it 5258 [(.r15, .lit 3), (.rbp, .lit 44), (.r12, .var 70)]

/-- Table 3: `c13` (directive 5090). -/
def c13 : Cut2 := it 5090 [(.r15, .lit 3), (.rbp, .lit 44), (.r13, .ptr 0 1352), (.r14, .label "free"), (.rbx, .var 61), (.r12, .var 70)] (ret := 5099)

/-- Table 3: `m13` (directive 5099). -/
def m13 : Cut2 := it 5099 [(.r15, .lit 3), (.rbp, .lit 44), (.r13, .ptr 0 1352), (.r14, .label "free"), (.rbx, .var 61), (.r12, .var 70)] (ret := 5107)

/-- Table 3: `f23` (directive 5107). -/
def f23 : Cut2 := it 5107 [(.r15, .lit 3), (.rbp, .lit 44), (.r13, .ptr 0 1352), (.rbx, .var 61)] (ret := 5125)

/-- Table 3: `a33` (directive 5125). -/
def a33 : Cut2 := it 5125 [(.r15, .lit 3), (.rbp, .lit 44), (.r13, .ptr 0 1352), (.r12, .ptr 0 856), (.rbx, .var 61)] (ws := [⟨0, 1352, 8, .var 25⟩]) (ret := 5219)

/-- Table 3: `v23` (directive 5176). -/
def v23 : Cut2 := it 5176 [(.r15, .lit 3), (.rbp, .lit 44), (.rax, .var 60), (.rbx, .var 61), (.rcx, .var 62), (.rdx, .var 63), (.rsi, .var 64), (.rdi, .var 65), (.r8, .var 66), (.r9, .var 67), (.r10, .var 68), (.r11, .var 69), (.r12, .var 70), (.r13, .var 71), (.r14, .var 72)] (extra := [(75, 96), (76, 96)]) (aliases := idxAl 60 67 7 ++ idxAl 71 67 8) (loopRw := true) (vregs := [(.mm3, [.var 73, .var 74])])

/-- Table 3: `s23` (directive 5198). -/
def s23 : Cut2 := it 5198 [(.r15, .lit 3), (.rbp, .lit 44), (.rax, .var 60), (.rbx, .var 61), (.rcx, .var 62), (.rdx, .var 63), (.rsi, .var 64), (.r11, .var 69), (.r12, .var 70), (.r13, .var 71), (.r14, .var 72)] (extra := [(75, 24), (76, 24)]) (aliases := [(.var 64, 7, 0), (.var 63, 8, 24)]) (loopRw := true) (vregs := [(.mm3, [.var 73, .var 74])])

/-- Table 3: `j23` (directive 5210). -/
def j23 : Cut2 := it 5210 [(.r15, .lit 3), (.rbp, .lit 44), (.rbx, .var 61), (.r11, .var 69), (.r12, .var 70), (.r13, .var 71), (.r14, .var 72)] (vregs := [(.mm3, [.var 73, .var 74])]) (ret := 5219)

/-- Table 3: `f33` (directive 5219). -/
def f33 : Cut2 := it 5219 [(.r15, .lit 3), (.rbp, .lit 44), (.r14, .label "free"), (.rbx, .var 61), (.r12, .var 70), (.r13, .var 71)]

/-- Table 3: `k23` (directive 5221). -/
def k23 : Cut2 := it 5221 [(.r15, .lit 3), (.rbp, .lit 44), (.r14, .label "free"), (.rbx, .var 61), (.r11, .var 69), (.r12, .var 70)] (vregs := [(.mm3, [.var 73, .var 74])]) (ret := 5270)

/-- Table 3: `r23` (directive 5270). -/
def r23 : Cut2 := it 5270 [(.r15, .lit 3), (.rbp, .lit 44), (.r12, .var 70)]

/-- Table 3: `c23` (directive 5232). -/
def c23 : Cut2 := it 5232 [(.r15, .lit 3), (.rbp, .lit 44), (.r13, .ptr 0 1352), (.r14, .label "free"), (.rbx, .var 61), (.r12, .var 70)] (ret := 5241)

/-- Table 3: `m23` (directive 5241). -/
def m23 : Cut2 := it 5241 [(.r15, .lit 3), (.rbp, .lit 44), (.r13, .ptr 0 1352), (.r14, .label "free"), (.rbx, .var 61), (.r12, .var 70)] (ret := 5249)

/-- Table 3: `f43` (directive 5249). -/
def f43 : Cut2 := it 5249 [(.r15, .lit 3), (.rbp, .lit 44), (.r13, .ptr 0 1352)]

/-- Table 4: `h4` (directive 4935). -/
def h4 : Cut2 := it 4935 [(.r15, .lit 4), (.rbx, .ptr 4 0), (.rdi, .ptr 5 0), (.r13, .ptr 0 1352), (.r12, .ptr 0 856)] (ret := 4959)

/-- Table 4: `a14` (directive 4959). -/
def a14 : Cut2 := it 4959 [(.r15, .lit 4), (.rbx, .lit 14), (.rbp, .lit 59), (.r14, .var 44), (.r13, .ptr 0 1352), (.r12, .ptr 0 856)] (ws := [⟨0, 1352, 8, .var 25⟩]) (ret := 4983)

/-- Table 4: `a24` (directive 4983). -/
def a24 : Cut2 := it 4983 [(.r15, .lit 4), (.rbp, .lit 59), (.r13, .ptr 0 1352), (.r12, .ptr 0 856)] (ws := [⟨0, 1352, 8, .var 25⟩]) (ret := 5077)

/-- Table 4: `v14` (directive 5035). -/
def v14 : Cut2 := it 5035 [(.r15, .lit 4), (.rbp, .lit 59), (.rax, .var 60), (.rbx, .var 61), (.rcx, .var 62), (.rdx, .var 63), (.rsi, .var 64), (.rdi, .var 65), (.r8, .var 66), (.r9, .var 67), (.r10, .var 68), (.r12, .var 70), (.r13, .var 71), (.r14, .var 72)] (extra := [(75, 96), (76, 96)]) (aliases := idxAl 60 67 7 ++ idxAl 71 67 8) (loopRw := true) (vregs := [(.mm3, [.var 73, .var 74])])

/-- Table 4: `s14` (directive 5057). -/
def s14 : Cut2 := it 5057 [(.r15, .lit 4), (.rbp, .lit 59), (.rax, .var 60), (.rbx, .var 61), (.rcx, .var 62), (.rdx, .var 63), (.rsi, .var 64), (.r12, .var 70), (.r13, .var 71), (.r14, .var 72)] (extra := [(75, 24), (76, 24)]) (aliases := [(.var 64, 7, 0), (.var 63, 8, 24)]) (loopRw := true) (vregs := [(.mm3, [.var 73, .var 74])])

/-- Table 4: `j14` (directive 5069). -/
def j14 : Cut2 := it 5069 [(.r15, .lit 4), (.rbp, .lit 59), (.rbx, .var 61), (.r12, .var 70), (.r13, .var 71), (.r14, .var 72)] (vregs := [(.mm3, [.var 73, .var 74])]) (ret := 5077)

/-- Table 4: `f14` (directive 5077). -/
def f14 : Cut2 := it 5077 [(.r15, .lit 4), (.rbp, .lit 59), (.r14, .label "free"), (.rbx, .var 61), (.r12, .var 70)]

/-- Table 4: `k14` (directive 5078). -/
def k14 : Cut2 := it 5078 [(.r15, .lit 4), (.rbp, .lit 59), (.r14, .label "free"), (.rbx, .var 61), (.r12, .var 70)] (vregs := [(.mm3, [.var 73, .var 74])]) (ret := 5258)

/-- Table 4: `r14` (directive 5258). -/
def r14 : Cut2 := it 5258 [(.r15, .lit 4), (.rbp, .lit 59), (.r12, .var 70)]

/-- Table 4: `c14` (directive 5090). -/
def c14 : Cut2 := it 5090 [(.r15, .lit 4), (.rbp, .lit 59), (.r13, .ptr 0 1352), (.r14, .label "free"), (.rbx, .var 61), (.r12, .var 70)] (ret := 5099)

/-- Table 4: `m14` (directive 5099). -/
def m14 : Cut2 := it 5099 [(.r15, .lit 4), (.rbp, .lit 59), (.r13, .ptr 0 1352), (.r14, .label "free"), (.rbx, .var 61), (.r12, .var 70)] (ret := 5107)

/-- Table 4: `f24` (directive 5107). -/
def f24 : Cut2 := it 5107 [(.r15, .lit 4), (.rbp, .lit 59), (.r13, .ptr 0 1352), (.rbx, .var 61)] (ret := 5125)

/-- Table 4: `a34` (directive 5125). -/
def a34 : Cut2 := it 5125 [(.r15, .lit 4), (.rbp, .lit 59), (.r13, .ptr 0 1352), (.r12, .ptr 0 856), (.rbx, .var 61)] (ws := [⟨0, 1352, 8, .var 25⟩]) (ret := 5219)

/-- Table 4: `v24` (directive 5176). -/
def v24 : Cut2 := it 5176 [(.r15, .lit 4), (.rbp, .lit 59), (.rax, .var 60), (.rbx, .var 61), (.rcx, .var 62), (.rdx, .var 63), (.rsi, .var 64), (.rdi, .var 65), (.r8, .var 66), (.r9, .var 67), (.r10, .var 68), (.r11, .var 69), (.r12, .var 70), (.r13, .var 71), (.r14, .var 72)] (extra := [(75, 96), (76, 96)]) (aliases := idxAl 60 67 7 ++ idxAl 71 67 8) (loopRw := true) (vregs := [(.mm3, [.var 73, .var 74])])

/-- Table 4: `s24` (directive 5198). -/
def s24 : Cut2 := it 5198 [(.r15, .lit 4), (.rbp, .lit 59), (.rax, .var 60), (.rbx, .var 61), (.rcx, .var 62), (.rdx, .var 63), (.rsi, .var 64), (.r11, .var 69), (.r12, .var 70), (.r13, .var 71), (.r14, .var 72)] (extra := [(75, 24), (76, 24)]) (aliases := [(.var 64, 7, 0), (.var 63, 8, 24)]) (loopRw := true) (vregs := [(.mm3, [.var 73, .var 74])])

/-- Table 4: `j24` (directive 5210). -/
def j24 : Cut2 := it 5210 [(.r15, .lit 4), (.rbp, .lit 59), (.rbx, .var 61), (.r11, .var 69), (.r12, .var 70), (.r13, .var 71), (.r14, .var 72)] (vregs := [(.mm3, [.var 73, .var 74])]) (ret := 5219)

/-- Table 4: `f34` (directive 5219). -/
def f34 : Cut2 := it 5219 [(.r15, .lit 4), (.rbp, .lit 59), (.r14, .label "free"), (.rbx, .var 61), (.r12, .var 70), (.r13, .var 71)]

/-- Table 4: `k24` (directive 5221). -/
def k24 : Cut2 := it 5221 [(.r15, .lit 4), (.rbp, .lit 59), (.r14, .label "free"), (.rbx, .var 61), (.r11, .var 69), (.r12, .var 70)] (vregs := [(.mm3, [.var 73, .var 74])]) (ret := 5270)

/-- Table 4: `r24` (directive 5270). -/
def r24 : Cut2 := it 5270 [(.r15, .lit 4), (.rbp, .lit 59), (.r12, .var 70)]

/-- Table 4: `c24` (directive 5232). -/
def c24 : Cut2 := it 5232 [(.r15, .lit 4), (.rbp, .lit 59), (.r13, .ptr 0 1352), (.r14, .label "free"), (.rbx, .var 61), (.r12, .var 70)] (ret := 5241)

/-- Table 4: `m24` (directive 5241). -/
def m24 : Cut2 := it 5241 [(.r15, .lit 4), (.rbp, .lit 59), (.r13, .ptr 0 1352), (.r14, .label "free"), (.rbx, .var 61), (.r12, .var 70)] (ret := 5249)

/-- Table 4: `f44` (directive 5249). -/
def f44 : Cut2 := it 5249 [(.r15, .lit 4), (.rbp, .lit 59), (.r13, .ptr 0 1352)]

/-- Table 5: `h5` (directive 4935). -/
def h5 : Cut2 := it 4935 [(.r15, .lit 5), (.rbx, .ptr 4 0), (.rdi, .ptr 5 0), (.r13, .ptr 0 1352), (.r12, .ptr 0 856)] (ret := 4959)

/-- Table 5: `a15` (directive 4959). -/
def a15 : Cut2 := it 4959 [(.r15, .lit 5), (.rbx, .lit 137), (.rbp, .lit 73), (.r14, .var 45), (.r13, .ptr 0 1352), (.r12, .ptr 0 856)] (ws := [⟨0, 1352, 8, .var 25⟩]) (ret := 4983)

/-- Table 5: `a25` (directive 4983). -/
def a25 : Cut2 := it 4983 [(.r15, .lit 5), (.rbp, .lit 73), (.r13, .ptr 0 1352), (.r12, .ptr 0 856)] (ws := [⟨0, 1352, 8, .var 25⟩]) (ret := 5077)

/-- Table 5: `v15` (directive 5035). -/
def v15 : Cut2 := it 5035 [(.r15, .lit 5), (.rbp, .lit 73), (.rax, .var 60), (.rbx, .var 61), (.rcx, .var 62), (.rdx, .var 63), (.rsi, .var 64), (.rdi, .var 65), (.r8, .var 66), (.r9, .var 67), (.r10, .var 68), (.r12, .var 70), (.r13, .var 71), (.r14, .var 72)] (extra := [(75, 96), (76, 96)]) (aliases := idxAl 60 67 7 ++ idxAl 71 67 8) (loopRw := true) (vregs := [(.mm3, [.var 73, .var 74])])

/-- Table 5: `s15` (directive 5057). -/
def s15 : Cut2 := it 5057 [(.r15, .lit 5), (.rbp, .lit 73), (.rax, .var 60), (.rbx, .var 61), (.rcx, .var 62), (.rdx, .var 63), (.rsi, .var 64), (.r12, .var 70), (.r13, .var 71), (.r14, .var 72)] (extra := [(75, 24), (76, 24)]) (aliases := [(.var 64, 7, 0), (.var 63, 8, 24)]) (loopRw := true) (vregs := [(.mm3, [.var 73, .var 74])])

/-- Table 5: `j15` (directive 5069). -/
def j15 : Cut2 := it 5069 [(.r15, .lit 5), (.rbp, .lit 73), (.rbx, .var 61), (.r12, .var 70), (.r13, .var 71), (.r14, .var 72)] (vregs := [(.mm3, [.var 73, .var 74])]) (ret := 5077)

/-- Table 5: `f15` (directive 5077). -/
def f15 : Cut2 := it 5077 [(.r15, .lit 5), (.rbp, .lit 73), (.r14, .label "free"), (.rbx, .var 61), (.r12, .var 70)]

/-- Table 5: `k15` (directive 5078). -/
def k15 : Cut2 := it 5078 [(.r15, .lit 5), (.rbp, .lit 73), (.r14, .label "free"), (.rbx, .var 61), (.r12, .var 70)] (vregs := [(.mm3, [.var 73, .var 74])]) (ret := 5258)

/-- Table 5: `r15` (directive 5258). -/
def r15 : Cut2 := it 5258 [(.r15, .lit 5), (.rbp, .lit 73), (.r12, .var 70)]

/-- Table 5: `c15` (directive 5090). -/
def c15 : Cut2 := it 5090 [(.r15, .lit 5), (.rbp, .lit 73), (.r13, .ptr 0 1352), (.r14, .label "free"), (.rbx, .var 61), (.r12, .var 70)] (ret := 5099)

/-- Table 5: `m15` (directive 5099). -/
def m15 : Cut2 := it 5099 [(.r15, .lit 5), (.rbp, .lit 73), (.r13, .ptr 0 1352), (.r14, .label "free"), (.rbx, .var 61), (.r12, .var 70)] (ret := 5107)

/-- Table 5: `f25` (directive 5107). -/
def f25 : Cut2 := it 5107 [(.r15, .lit 5), (.rbp, .lit 73), (.r13, .ptr 0 1352), (.rbx, .var 61)] (ret := 5125)

/-- Table 5: `a35` (directive 5125). -/
def a35 : Cut2 := it 5125 [(.r15, .lit 5), (.rbp, .lit 73), (.r13, .ptr 0 1352), (.r12, .ptr 0 856), (.rbx, .var 61)] (ws := [⟨0, 1352, 8, .var 25⟩]) (ret := 5219)

/-- Table 5: `v25` (directive 5176). -/
def v25 : Cut2 := it 5176 [(.r15, .lit 5), (.rbp, .lit 73), (.rax, .var 60), (.rbx, .var 61), (.rcx, .var 62), (.rdx, .var 63), (.rsi, .var 64), (.rdi, .var 65), (.r8, .var 66), (.r9, .var 67), (.r10, .var 68), (.r11, .var 69), (.r12, .var 70), (.r13, .var 71), (.r14, .var 72)] (extra := [(75, 96), (76, 96)]) (aliases := idxAl 60 67 7 ++ idxAl 71 67 8) (loopRw := true) (vregs := [(.mm3, [.var 73, .var 74])])

/-- Table 5: `s25` (directive 5198). -/
def s25 : Cut2 := it 5198 [(.r15, .lit 5), (.rbp, .lit 73), (.rax, .var 60), (.rbx, .var 61), (.rcx, .var 62), (.rdx, .var 63), (.rsi, .var 64), (.r11, .var 69), (.r12, .var 70), (.r13, .var 71), (.r14, .var 72)] (extra := [(75, 24), (76, 24)]) (aliases := [(.var 64, 7, 0), (.var 63, 8, 24)]) (loopRw := true) (vregs := [(.mm3, [.var 73, .var 74])])

/-- Table 5: `j25` (directive 5210). -/
def j25 : Cut2 := it 5210 [(.r15, .lit 5), (.rbp, .lit 73), (.rbx, .var 61), (.r11, .var 69), (.r12, .var 70), (.r13, .var 71), (.r14, .var 72)] (vregs := [(.mm3, [.var 73, .var 74])]) (ret := 5219)

/-- Table 5: `f35` (directive 5219). -/
def f35 : Cut2 := it 5219 [(.r15, .lit 5), (.rbp, .lit 73), (.r14, .label "free"), (.rbx, .var 61), (.r12, .var 70), (.r13, .var 71)]

/-- Table 5: `k25` (directive 5221). -/
def k25 : Cut2 := it 5221 [(.r15, .lit 5), (.rbp, .lit 73), (.r14, .label "free"), (.rbx, .var 61), (.r11, .var 69), (.r12, .var 70)] (vregs := [(.mm3, [.var 73, .var 74])]) (ret := 5270)

/-- Table 5: `r25` (directive 5270). -/
def r25 : Cut2 := it 5270 [(.r15, .lit 5), (.rbp, .lit 73), (.r12, .var 70)]

/-- Table 5: `c25` (directive 5232). -/
def c25 : Cut2 := it 5232 [(.r15, .lit 5), (.rbp, .lit 73), (.r13, .ptr 0 1352), (.r14, .label "free"), (.rbx, .var 61), (.r12, .var 70)] (ret := 5241)

/-- Table 5: `m25` (directive 5241). -/
def m25 : Cut2 := it 5241 [(.r15, .lit 5), (.rbp, .lit 73), (.r13, .ptr 0 1352), (.r14, .label "free"), (.rbx, .var 61), (.r12, .var 70)] (ret := 5249)

/-- Table 5: `f45` (directive 5249). -/
def f45 : Cut2 := it 5249 [(.r15, .lit 5), (.rbp, .lit 73), (.r13, .ptr 0 1352)] (ret := 5282)

/-- The cuts of G5's walks. -/
def cuts : List Nat :=
  [4868, 4873, 4875, 4935, 4959, 4983, 5035, 5057, 5069, 5077, 5078, 5258, 5090, 5099, 5107, 5125, 5176, 5198,
    5210, 5219, 5221, 5270, 5232, 5241, 5249, 5274, 5282]

/-! ## The walks -/

sym_walk w4854 := run code jt cuts c4854.i c4854.S
sym_walk w4868 := run code jt cuts c4868.i c4868.S
sym_walk w4873 := run code jt cuts c4873.i c4873.S
sym_walk w4875 := run code jt cuts c4875.i c4875.S
sym_walk wh0 := run code jt cuts h0.i h0.S
sym_walk wa10 := run code jt cuts a10.i a10.S
sym_walk wa20 := run code jt cuts a20.i a20.S
sym_walk wv10 := run code jt cuts v10.i v10.S
sym_walk ws10 := run code jt cuts s10.i s10.S
sym_walk wj10 := run code jt cuts j10.i j10.S
sym_walk wf10 := run code jt cuts f10.i f10.S
sym_walk wk10 := run code jt cuts k10.i k10.S
sym_walk wr10 := run code jt cuts r10.i r10.S
sym_walk wc10 := run code jt cuts c10.i c10.S
sym_walk wm10 := run code jt cuts m10.i m10.S
sym_walk wf20 := run code jt cuts f20.i f20.S
sym_walk wa30 := run code jt cuts a30.i a30.S
sym_walk wv20 := run code jt cuts v20.i v20.S
sym_walk ws20 := run code jt cuts s20.i s20.S
sym_walk wj20 := run code jt cuts j20.i j20.S
sym_walk wf30 := run code jt cuts f30.i f30.S
sym_walk wk20 := run code jt cuts k20.i k20.S
sym_walk wr20 := run code jt cuts r20.i r20.S
sym_walk wc20 := run code jt cuts c20.i c20.S
sym_walk wm20 := run code jt cuts m20.i m20.S
sym_walk wf40 := run code jt cuts f40.i f40.S
sym_walk wh1 := run code jt cuts h1.i h1.S
sym_walk wa11 := run code jt cuts a11.i a11.S
sym_walk wa21 := run code jt cuts a21.i a21.S
sym_walk wv11 := run code jt cuts v11.i v11.S
sym_walk ws11 := run code jt cuts s11.i s11.S
sym_walk wj11 := run code jt cuts j11.i j11.S
sym_walk wf11 := run code jt cuts f11.i f11.S
sym_walk wk11 := run code jt cuts k11.i k11.S
sym_walk wr11 := run code jt cuts r11.i r11.S
sym_walk wc11 := run code jt cuts c11.i c11.S
sym_walk wm11 := run code jt cuts m11.i m11.S
sym_walk wf21 := run code jt cuts f21.i f21.S
sym_walk wa31 := run code jt cuts a31.i a31.S
sym_walk wv21 := run code jt cuts v21.i v21.S
sym_walk ws21 := run code jt cuts s21.i s21.S
sym_walk wj21 := run code jt cuts j21.i j21.S
sym_walk wf31 := run code jt cuts f31.i f31.S
sym_walk wk21 := run code jt cuts k21.i k21.S
sym_walk wr21 := run code jt cuts r21.i r21.S
sym_walk wc21 := run code jt cuts c21.i c21.S
sym_walk wm21 := run code jt cuts m21.i m21.S
sym_walk wf41 := run code jt cuts f41.i f41.S
sym_walk wh2 := run code jt cuts h2.i h2.S
sym_walk wa12 := run code jt cuts a12.i a12.S
sym_walk wa22 := run code jt cuts a22.i a22.S
sym_walk wv12 := run code jt cuts v12.i v12.S
sym_walk ws12 := run code jt cuts s12.i s12.S
sym_walk wj12 := run code jt cuts j12.i j12.S
sym_walk wf12 := run code jt cuts f12.i f12.S
sym_walk wk12 := run code jt cuts k12.i k12.S
sym_walk wr12 := run code jt cuts r12.i r12.S
sym_walk wc12 := run code jt cuts c12.i c12.S
sym_walk wm12 := run code jt cuts m12.i m12.S
sym_walk wf22 := run code jt cuts f22.i f22.S
sym_walk wa32 := run code jt cuts a32.i a32.S
sym_walk wv22 := run code jt cuts v22.i v22.S
sym_walk ws22 := run code jt cuts s22.i s22.S
sym_walk wj22 := run code jt cuts j22.i j22.S
sym_walk wf32 := run code jt cuts f32.i f32.S
sym_walk wk22 := run code jt cuts k22.i k22.S
sym_walk wr22 := run code jt cuts r22.i r22.S
sym_walk wc22 := run code jt cuts c22.i c22.S
sym_walk wm22 := run code jt cuts m22.i m22.S
sym_walk wf42 := run code jt cuts f42.i f42.S
sym_walk wh3 := run code jt cuts h3.i h3.S
sym_walk wa13 := run code jt cuts a13.i a13.S
sym_walk wa23 := run code jt cuts a23.i a23.S
sym_walk wv13 := run code jt cuts v13.i v13.S
sym_walk ws13 := run code jt cuts s13.i s13.S
sym_walk wj13 := run code jt cuts j13.i j13.S
sym_walk wf13 := run code jt cuts f13.i f13.S
sym_walk wk13 := run code jt cuts k13.i k13.S
sym_walk wr13 := run code jt cuts r13.i r13.S
sym_walk wc13 := run code jt cuts c13.i c13.S
sym_walk wm13 := run code jt cuts m13.i m13.S
sym_walk wf23 := run code jt cuts f23.i f23.S
sym_walk wa33 := run code jt cuts a33.i a33.S
sym_walk wv23 := run code jt cuts v23.i v23.S
sym_walk ws23 := run code jt cuts s23.i s23.S
sym_walk wj23 := run code jt cuts j23.i j23.S
sym_walk wf33 := run code jt cuts f33.i f33.S
sym_walk wk23 := run code jt cuts k23.i k23.S
sym_walk wr23 := run code jt cuts r23.i r23.S
sym_walk wc23 := run code jt cuts c23.i c23.S
sym_walk wm23 := run code jt cuts m23.i m23.S
sym_walk wf43 := run code jt cuts f43.i f43.S
sym_walk wh4 := run code jt cuts h4.i h4.S
sym_walk wa14 := run code jt cuts a14.i a14.S
sym_walk wa24 := run code jt cuts a24.i a24.S
sym_walk wv14 := run code jt cuts v14.i v14.S
sym_walk ws14 := run code jt cuts s14.i s14.S
sym_walk wj14 := run code jt cuts j14.i j14.S
sym_walk wf14 := run code jt cuts f14.i f14.S
sym_walk wk14 := run code jt cuts k14.i k14.S
sym_walk wr14 := run code jt cuts r14.i r14.S
sym_walk wc14 := run code jt cuts c14.i c14.S
sym_walk wm14 := run code jt cuts m14.i m14.S
sym_walk wf24 := run code jt cuts f24.i f24.S
sym_walk wa34 := run code jt cuts a34.i a34.S
sym_walk wv24 := run code jt cuts v24.i v24.S
sym_walk ws24 := run code jt cuts s24.i s24.S
sym_walk wj24 := run code jt cuts j24.i j24.S
sym_walk wf34 := run code jt cuts f34.i f34.S
sym_walk wk24 := run code jt cuts k24.i k24.S
sym_walk wr24 := run code jt cuts r24.i r24.S
sym_walk wc24 := run code jt cuts c24.i c24.S
sym_walk wm24 := run code jt cuts m24.i m24.S
sym_walk wf44 := run code jt cuts f44.i f44.S
sym_walk wh5 := run code jt cuts h5.i h5.S
sym_walk wa15 := run code jt cuts a15.i a15.S
sym_walk wa25 := run code jt cuts a25.i a25.S
sym_walk wv15 := run code jt cuts v15.i v15.S
sym_walk ws15 := run code jt cuts s15.i s15.S
sym_walk wj15 := run code jt cuts j15.i j15.S
sym_walk wf15 := run code jt cuts f15.i f15.S
sym_walk wk15 := run code jt cuts k15.i k15.S
sym_walk wr15 := run code jt cuts r15.i r15.S
sym_walk wc15 := run code jt cuts c15.i c15.S
sym_walk wm15 := run code jt cuts m15.i m15.S
sym_walk wf25 := run code jt cuts f25.i f25.S
sym_walk wa35 := run code jt cuts a35.i a35.S
sym_walk wv25 := run code jt cuts v25.i v25.S
sym_walk ws25 := run code jt cuts s25.i s25.S
sym_walk wj25 := run code jt cuts j25.i j25.S
sym_walk wf35 := run code jt cuts f35.i f35.S
sym_walk wk25 := run code jt cuts k25.i k25.S
sym_walk wr25 := run code jt cuts r25.i r25.S
sym_walk wc25 := run code jt cuts c25.i c25.S
sym_walk wm25 := run code jt cuts m25.i m25.S
sym_walk wf45 := run code jt cuts f45.i f45.S
sym_walk w5274 := run code jt cuts c5274.i c5274.S
sym_walk w5282 := run code jt cuts c5282.i c5282.S

/-! ## The edge checks

Each leaf against its target cut, in the walks' module (the kernel does not unfold another module's walk
states). A cut's register ghosts (60 on), XMM3's lanes (73, 74) and a loop's region bases (75, 76) are, at each
edge into it, the leaf's own values (`σOf`, `σV`, `σS`): what they are is the next stage's. The leaves' writes lie
in the frame, the powers, the inputs and a loop's written region (`limG`). The calls: `scaled` writes its result
at `1344(%rsp)` (72 bytes), its capacity a memory result (ghost 25); `do_reserve_and_handle` the products'
`RawVecInner` at `344(%rsp)`; `free` and `memcpy` none of the regions (`memcpy` writes the products' buffer, the
heap); `duplex` the state at `960(%rsp)` and `ξ` at `928`; `powers` its `Vec` at `296(%rsp)` and the new buffer;
`malloc` the inputs' buffer (RAX, ghost 23). Not checked here, the dead leaves: the panics and `handle_error`
(each the next stage's to rule out, or an allocation failure's stop) and the `None` of a `scaled` (`-1` at
`1344(%rsp)`, a capacity no `Vec` has). -/

/-- A leaf's register `r` (`0` if unknown). -/
def rg (S : SState) (r : Reg64) : Sym := (S.reg r).getD (.lit 0)

/-- Lane `i` of a leaf's vector register `m`. -/
def lane (S : SState) (m : RegMm) (i : Nat) : Sym := ((S.vreg m).getD []).getD i (.lit 0)

/-- The ghosts of `B`'s registers (from 60) and vector lanes, the leaf `S`'s values. -/
def σOf (B : Cut2) (S : SState) : List (Nat × Sym) :=
  (B.regs.filterMap fun p => match p.2 with
    | .var j => if 60 ≤ j then some (j, rg S p.1) else none
    | _ => none) ++
  (B.vregs.flatMap fun p => (p.2.mapIdx fun i x => (i, x)).filterMap fun q => match q.2 with
    | .var j => some (j, lane S p.1 q.1)
    | _ => none)

/-- Into a vector loop's cut: also the regions' bases, RAX + R9 and R13 + R9. -/
def σV (B : Cut2) (S : SState) : List (Nat × Sym) :=
  σOf B S ++ [(75, .bin .add .W64 (rg S .rax) (rg S .r9)), (76, .bin .add .W64 (rg S .r13) (rg S .r9))]

/-- Into a scalar loop's cut: also the regions' bases, RSI and RDX − 24. -/
def σS (B : Cut2) (S : SState) : List (Nat × Sym) :=
  σOf B S ++ [(75, rg S .rsi), (76, .bin .sub .W64 (rg S .rdx) (.lit 24))]

/-- The leaves' writes: the frame, the powers, the inputs, a loop's written region. -/
def limG : List (Nat × Nat × Nat) := [(0, 0, 2944), (5, 0, 72), (6, 0, 576), (7, 0, 96)]

/-- **`ξ`**: the ground's value moved to `928(%rsp)`, or `duplex(928(%rsp), 960(%rsp))`. -/
theorem w4854_ok : w4854.S0.reg .rdi = some (.ptr 0 936) ∧ w4854.S0.reg .rsi = some (.ptr 0 968) ∧
    callOk2 [] [] [] c4854 c4868 5 w4854.S0 limG [(0, 936, 960), (0, 968, 1208)] [] = true ∧
    edgeOk2 [] c4854 c4868 5 w4854.S1 limG = true := by
  decide +kernel

/-- **`powers(296(%rsp), &ξ, 3)`**: its buffer and count the `Vec`'s memory results. -/
theorem w4868_ok : w4868.S0.reg .rdi = some (.ptr 0 304) ∧ w4868.S0.reg .rsi = some (.ptr 0 936) ∧
    w4868.S0.reg .rdx = some (.lit 3) ∧
    callOk2 [] [] [(0, 312, 22), (0, 320, 24)] c4868 c4873r 5 w4868.S0 limG [(0, 304, 328)] [] = true := by
  decide +kernel

/-- **`malloc(576)`**, RAX its result (ghost 23). -/
theorem w4873_ok : w4873.S0.reg .rdi = some (.lit 576) ∧
    callOk2 [] [(.rax, 23)] [] c4873 c4875 6 w4873.S0 limG [] [] = true := by
  decide +kernel

/-- **To the first table's head** (the result not null; null calls `handle_error`). -/
theorem w4875_ok : edgeOk2 [] c4875 h0 6 w4875.S1 limG = true := by
  decide +kernel

/-- **The powers' buffer freed** (its capacity not `0`), or not. -/
theorem w5274_ok : edgeOk2 [] c5274 c5282 7 w5274.S0 limG = true ∧
    callOk2 [] [] [] c5274 c5282 7 w5274.S1 limG [] [] = true := by
  decide +kernel

/-- **The call of `table_sumcheck::prove(1712(%rsp), inputs, 6, point, 960(%rsp))`**: the inputs' `Vec` (`6`, the
inputs, `6`) at `1344(%rsp)`, the bus's point (its buffer and length at `512` and `520`). -/
theorem w5282_args : w5282.S0.reg .rdi = some (.ptr 0 1720) ∧ w5282.S0.reg .rsi = some (.ptr 6 0) ∧
    w5282.S0.reg .rdx = some (.load 0 520 8) ∧ w5282.S0.reg .rcx = some (.load 0 528 8) ∧
    w5282.S0.reg .r8 = some (.ptr 0 968) ∧ w5282.S0.reg .rsp = some (.ptr 0 0) := by
  decide +kernel

/-- **`h0`'s leaves** (table 0, from 4935); not checked: a panic (back at 7560), a panic (back at 8015). -/
theorem wh0_ok :
    callOk2 (σOf a10 wh0.S2) [] [(0, 1352, 25)] h0 a10 7 wh0.S2 limG [(0, 1352, 1424)] [] = true := by
  decide +kernel

/-- **`a10`'s leaves** (table 0, from 4959); not checked: a panic (back at 7590), a panic (back at 8023). -/
theorem wa10_ok :
    callOk2 (σOf a20 wa10.S2) [] [(0, 1352, 25)] a10 a20 7 wa10.S2 limG [(0, 1352, 1424)] [] = true := by
  decide +kernel

/-- **`a20`'s leaves** (table 0, from 4983); not checked: a panic (back at 6813), the `None` of `scaled` (dead). -/
theorem wa20_ok :
    edgeOk2 (σOf j10 wa20.S2) a20 j10 7 wa20.S2 limG = true ∧
    edgeOk2 (σS s10 wa20.S3) a20 s10 7 wa20.S3 limG = true ∧
    edgeOk2 (σV v10 wa20.S4) a20 v10 7 wa20.S4 limG = true ∧
    edgeOk2 (σS s10 wa20.S5) a20 s10 7 wa20.S5 limG = true := by
  decide +kernel

/-- **`v10`'s leaves** (table 0, from 5035). -/
theorem wv10_ok :
    edgeOk2 (σV v10 wv10.S0) v10 v10 7 wv10.S0 limG = true ∧
    edgeOk2 (σOf j10 wv10.S1) v10 j10 7 wv10.S1 limG = true ∧
    edgeOk2 (σS s10 wv10.S2) v10 s10 7 wv10.S2 limG = true := by
  decide +kernel

/-- **`s10`'s leaves** (table 0, from 5057). -/
theorem ws10_ok :
    edgeOk2 (σOf j10 ws10.S0) s10 j10 7 ws10.S0 limG = true ∧
    edgeOk2 (σS s10 ws10.S1) s10 s10 7 ws10.S1 limG = true ∧
    edgeOk2 (σOf j10 ws10.S1) s10 j10 7 ws10.S1 limG = true := by
  decide +kernel

/-- **`j10`'s leaves** (table 0, from 5069). -/
theorem wj10_ok :
    edgeOk2 (σOf k10 wj10.S0) j10 k10 7 wj10.S0 limG = true ∧
    callOk2 (σOf f10 wj10.S1) [] [] j10 f10 7 wj10.S1 limG [] [] = true := by
  decide +kernel

/-- **`f10`'s leaves** (table 0, from 5077). -/
theorem wf10_ok :
    edgeOk2 (σOf k10 wf10.S0) f10 k10 7 wf10.S0 limG = true := by
  decide +kernel

/-- **`k10`'s leaves** (table 0, from 5078). -/
theorem wk10_ok :
    callOk2 (σOf r10 wk10.S0) [] [] k10 r10 7 wk10.S0 limG [(0, 352, 368)] [] = true ∧
    edgeOk2 (σOf m10 wk10.S1) k10 m10 7 wk10.S1 limG = true ∧
    edgeOk2 (σOf c10 wk10.S1) k10 c10 7 wk10.S1 limG = true := by
  decide +kernel

/-- **`r10`'s leaves** (table 0, from 5258). -/
theorem wr10_ok :
    edgeOk2 (σOf c10 wr10.S0) r10 c10 7 wr10.S0 limG = true := by
  decide +kernel

/-- **`c10`'s leaves** (table 0, from 5090). -/
theorem wc10_ok :
    callOk2 (σOf m10 wc10.S0) [] [] c10 m10 7 wc10.S0 limG [] [] = true := by
  decide +kernel

/-- **`m10`'s leaves** (table 0, from 5099). -/
theorem wm10_ok :
    edgeOk2 (σOf f20 wm10.S0) m10 f20 7 wm10.S0 limG = true ∧
    callOk2 (σOf f20 wm10.S1) [] [] m10 f20 7 wm10.S1 limG [] [] = true := by
  decide +kernel

/-- **`f20`'s leaves** (table 0, from 5107); not checked: a panic (back at 7590). -/
theorem wf20_ok :
    callOk2 (σOf a30 wf20.S1) [] [(0, 1352, 25)] f20 a30 7 wf20.S1 limG [(0, 1352, 1424)] [] = true := by
  decide +kernel

/-- **`a30`'s leaves** (table 0, from 5125); not checked: a panic (back at 6813), the `None` of `scaled` (dead). -/
theorem wa30_ok :
    edgeOk2 (σOf j20 wa30.S2) a30 j20 7 wa30.S2 limG = true ∧
    edgeOk2 (σS s20 wa30.S3) a30 s20 7 wa30.S3 limG = true ∧
    edgeOk2 (σV v20 wa30.S4) a30 v20 7 wa30.S4 limG = true ∧
    edgeOk2 (σS s20 wa30.S5) a30 s20 7 wa30.S5 limG = true := by
  decide +kernel

/-- **`v20`'s leaves** (table 0, from 5176). -/
theorem wv20_ok :
    edgeOk2 (σV v20 wv20.S0) v20 v20 7 wv20.S0 limG = true ∧
    edgeOk2 (σOf j20 wv20.S1) v20 j20 7 wv20.S1 limG = true ∧
    edgeOk2 (σS s20 wv20.S2) v20 s20 7 wv20.S2 limG = true := by
  decide +kernel

/-- **`s20`'s leaves** (table 0, from 5198). -/
theorem ws20_ok :
    edgeOk2 (σOf j20 ws20.S0) s20 j20 7 ws20.S0 limG = true ∧
    edgeOk2 (σS s20 ws20.S1) s20 s20 7 ws20.S1 limG = true ∧
    edgeOk2 (σOf j20 ws20.S1) s20 j20 7 ws20.S1 limG = true := by
  decide +kernel

/-- **`j20`'s leaves** (table 0, from 5210). -/
theorem wj20_ok :
    edgeOk2 (σOf k20 wj20.S0) j20 k20 7 wj20.S0 limG = true ∧
    callOk2 (σOf f30 wj20.S1) [] [] j20 f30 7 wj20.S1 limG [] [] = true := by
  decide +kernel

/-- **`f30`'s leaves** (table 0, from 5219). -/
theorem wf30_ok :
    edgeOk2 (σOf k20 wf30.S0) f30 k20 7 wf30.S0 limG = true := by
  decide +kernel

/-- **`k20`'s leaves** (table 0, from 5221). -/
theorem wk20_ok :
    callOk2 (σOf r20 wk20.S0) [] [] k20 r20 7 wk20.S0 limG [(0, 352, 368)] [] = true ∧
    edgeOk2 (σOf m20 wk20.S1) k20 m20 7 wk20.S1 limG = true ∧
    edgeOk2 (σOf c20 wk20.S1) k20 c20 7 wk20.S1 limG = true := by
  decide +kernel

/-- **`r20`'s leaves** (table 0, from 5270). -/
theorem wr20_ok :
    edgeOk2 (σOf c20 wr20.S0) r20 c20 7 wr20.S0 limG = true := by
  decide +kernel

/-- **`c20`'s leaves** (table 0, from 5232). -/
theorem wc20_ok :
    callOk2 (σOf m20 wc20.S0) [] [] c20 m20 7 wc20.S0 limG [] [] = true := by
  decide +kernel

/-- **`m20`'s leaves** (table 0, from 5241). -/
theorem wm20_ok :
    edgeOk2 [] m20 h1 7 wm20.S0 limG = true ∧
    callOk2 (σOf f40 wm20.S1) [] [] m20 f40 7 wm20.S1 limG [] [] = true := by
  decide +kernel

/-- **`f40`'s leaves** (table 0, from 5249). -/
theorem wf40_ok :
    edgeOk2 [] f40 h1 7 wf40.S0 limG = true := by
  decide +kernel

/-- **`h1`'s leaves** (table 1, from 4935); not checked: a panic (back at 7560), a panic (back at 8015). -/
theorem wh1_ok :
    callOk2 (σOf a11 wh1.S2) [] [(0, 1352, 25)] h1 a11 7 wh1.S2 limG [(0, 1352, 1424)] [] = true := by
  decide +kernel

/-- **`a11`'s leaves** (table 1, from 4959); not checked: a panic (back at 7590), a panic (back at 8023). -/
theorem wa11_ok :
    callOk2 (σOf a21 wa11.S2) [] [(0, 1352, 25)] a11 a21 7 wa11.S2 limG [(0, 1352, 1424)] [] = true := by
  decide +kernel

/-- **`a21`'s leaves** (table 1, from 4983); not checked: a panic (back at 6813), the `None` of `scaled` (dead). -/
theorem wa21_ok :
    edgeOk2 (σOf j11 wa21.S2) a21 j11 7 wa21.S2 limG = true ∧
    edgeOk2 (σS s11 wa21.S3) a21 s11 7 wa21.S3 limG = true ∧
    edgeOk2 (σV v11 wa21.S4) a21 v11 7 wa21.S4 limG = true ∧
    edgeOk2 (σS s11 wa21.S5) a21 s11 7 wa21.S5 limG = true := by
  decide +kernel

/-- **`v11`'s leaves** (table 1, from 5035). -/
theorem wv11_ok :
    edgeOk2 (σV v11 wv11.S0) v11 v11 7 wv11.S0 limG = true ∧
    edgeOk2 (σOf j11 wv11.S1) v11 j11 7 wv11.S1 limG = true ∧
    edgeOk2 (σS s11 wv11.S2) v11 s11 7 wv11.S2 limG = true := by
  decide +kernel

/-- **`s11`'s leaves** (table 1, from 5057). -/
theorem ws11_ok :
    edgeOk2 (σOf j11 ws11.S0) s11 j11 7 ws11.S0 limG = true ∧
    edgeOk2 (σS s11 ws11.S1) s11 s11 7 ws11.S1 limG = true ∧
    edgeOk2 (σOf j11 ws11.S1) s11 j11 7 ws11.S1 limG = true := by
  decide +kernel

/-- **`j11`'s leaves** (table 1, from 5069). -/
theorem wj11_ok :
    edgeOk2 (σOf k11 wj11.S0) j11 k11 7 wj11.S0 limG = true ∧
    callOk2 (σOf f11 wj11.S1) [] [] j11 f11 7 wj11.S1 limG [] [] = true := by
  decide +kernel

/-- **`f11`'s leaves** (table 1, from 5077). -/
theorem wf11_ok :
    edgeOk2 (σOf k11 wf11.S0) f11 k11 7 wf11.S0 limG = true := by
  decide +kernel

/-- **`k11`'s leaves** (table 1, from 5078). -/
theorem wk11_ok :
    callOk2 (σOf r11 wk11.S0) [] [] k11 r11 7 wk11.S0 limG [(0, 352, 368)] [] = true ∧
    edgeOk2 (σOf m11 wk11.S1) k11 m11 7 wk11.S1 limG = true ∧
    edgeOk2 (σOf c11 wk11.S1) k11 c11 7 wk11.S1 limG = true := by
  decide +kernel

/-- **`r11`'s leaves** (table 1, from 5258). -/
theorem wr11_ok :
    edgeOk2 (σOf c11 wr11.S0) r11 c11 7 wr11.S0 limG = true := by
  decide +kernel

/-- **`c11`'s leaves** (table 1, from 5090). -/
theorem wc11_ok :
    callOk2 (σOf m11 wc11.S0) [] [] c11 m11 7 wc11.S0 limG [] [] = true := by
  decide +kernel

/-- **`m11`'s leaves** (table 1, from 5099). -/
theorem wm11_ok :
    edgeOk2 (σOf f21 wm11.S0) m11 f21 7 wm11.S0 limG = true ∧
    callOk2 (σOf f21 wm11.S1) [] [] m11 f21 7 wm11.S1 limG [] [] = true := by
  decide +kernel

/-- **`f21`'s leaves** (table 1, from 5107); not checked: a panic (back at 7590). -/
theorem wf21_ok :
    callOk2 (σOf a31 wf21.S1) [] [(0, 1352, 25)] f21 a31 7 wf21.S1 limG [(0, 1352, 1424)] [] = true := by
  decide +kernel

/-- **`a31`'s leaves** (table 1, from 5125); not checked: a panic (back at 6813), the `None` of `scaled` (dead). -/
theorem wa31_ok :
    edgeOk2 (σOf j21 wa31.S2) a31 j21 7 wa31.S2 limG = true ∧
    edgeOk2 (σS s21 wa31.S3) a31 s21 7 wa31.S3 limG = true ∧
    edgeOk2 (σV v21 wa31.S4) a31 v21 7 wa31.S4 limG = true ∧
    edgeOk2 (σS s21 wa31.S5) a31 s21 7 wa31.S5 limG = true := by
  decide +kernel

/-- **`v21`'s leaves** (table 1, from 5176). -/
theorem wv21_ok :
    edgeOk2 (σV v21 wv21.S0) v21 v21 7 wv21.S0 limG = true ∧
    edgeOk2 (σOf j21 wv21.S1) v21 j21 7 wv21.S1 limG = true ∧
    edgeOk2 (σS s21 wv21.S2) v21 s21 7 wv21.S2 limG = true := by
  decide +kernel

/-- **`s21`'s leaves** (table 1, from 5198). -/
theorem ws21_ok :
    edgeOk2 (σOf j21 ws21.S0) s21 j21 7 ws21.S0 limG = true ∧
    edgeOk2 (σS s21 ws21.S1) s21 s21 7 ws21.S1 limG = true ∧
    edgeOk2 (σOf j21 ws21.S1) s21 j21 7 ws21.S1 limG = true := by
  decide +kernel

/-- **`j21`'s leaves** (table 1, from 5210). -/
theorem wj21_ok :
    edgeOk2 (σOf k21 wj21.S0) j21 k21 7 wj21.S0 limG = true ∧
    callOk2 (σOf f31 wj21.S1) [] [] j21 f31 7 wj21.S1 limG [] [] = true := by
  decide +kernel

/-- **`f31`'s leaves** (table 1, from 5219). -/
theorem wf31_ok :
    edgeOk2 (σOf k21 wf31.S0) f31 k21 7 wf31.S0 limG = true := by
  decide +kernel

/-- **`k21`'s leaves** (table 1, from 5221). -/
theorem wk21_ok :
    callOk2 (σOf r21 wk21.S0) [] [] k21 r21 7 wk21.S0 limG [(0, 352, 368)] [] = true ∧
    edgeOk2 (σOf m21 wk21.S1) k21 m21 7 wk21.S1 limG = true ∧
    edgeOk2 (σOf c21 wk21.S1) k21 c21 7 wk21.S1 limG = true := by
  decide +kernel

/-- **`r21`'s leaves** (table 1, from 5270). -/
theorem wr21_ok :
    edgeOk2 (σOf c21 wr21.S0) r21 c21 7 wr21.S0 limG = true := by
  decide +kernel

/-- **`c21`'s leaves** (table 1, from 5232). -/
theorem wc21_ok :
    callOk2 (σOf m21 wc21.S0) [] [] c21 m21 7 wc21.S0 limG [] [] = true := by
  decide +kernel

/-- **`m21`'s leaves** (table 1, from 5241). -/
theorem wm21_ok :
    edgeOk2 [] m21 h2 7 wm21.S0 limG = true ∧
    callOk2 (σOf f41 wm21.S1) [] [] m21 f41 7 wm21.S1 limG [] [] = true := by
  decide +kernel

/-- **`f41`'s leaves** (table 1, from 5249). -/
theorem wf41_ok :
    edgeOk2 [] f41 h2 7 wf41.S0 limG = true := by
  decide +kernel

/-- **`h2`'s leaves** (table 2, from 4935); not checked: a panic (back at 7560), a panic (back at 8015). -/
theorem wh2_ok :
    callOk2 (σOf a12 wh2.S2) [] [(0, 1352, 25)] h2 a12 7 wh2.S2 limG [(0, 1352, 1424)] [] = true := by
  decide +kernel

/-- **`a12`'s leaves** (table 2, from 4959); not checked: a panic (back at 7590), a panic (back at 8023). -/
theorem wa12_ok :
    callOk2 (σOf a22 wa12.S2) [] [(0, 1352, 25)] a12 a22 7 wa12.S2 limG [(0, 1352, 1424)] [] = true := by
  decide +kernel

/-- **`a22`'s leaves** (table 2, from 4983); not checked: a panic (back at 6813), the `None` of `scaled` (dead). -/
theorem wa22_ok :
    edgeOk2 (σOf j12 wa22.S2) a22 j12 7 wa22.S2 limG = true ∧
    edgeOk2 (σS s12 wa22.S3) a22 s12 7 wa22.S3 limG = true ∧
    edgeOk2 (σV v12 wa22.S4) a22 v12 7 wa22.S4 limG = true ∧
    edgeOk2 (σS s12 wa22.S5) a22 s12 7 wa22.S5 limG = true := by
  decide +kernel

/-- **`v12`'s leaves** (table 2, from 5035). -/
theorem wv12_ok :
    edgeOk2 (σV v12 wv12.S0) v12 v12 7 wv12.S0 limG = true ∧
    edgeOk2 (σOf j12 wv12.S1) v12 j12 7 wv12.S1 limG = true ∧
    edgeOk2 (σS s12 wv12.S2) v12 s12 7 wv12.S2 limG = true := by
  decide +kernel

/-- **`s12`'s leaves** (table 2, from 5057). -/
theorem ws12_ok :
    edgeOk2 (σOf j12 ws12.S0) s12 j12 7 ws12.S0 limG = true ∧
    edgeOk2 (σS s12 ws12.S1) s12 s12 7 ws12.S1 limG = true ∧
    edgeOk2 (σOf j12 ws12.S1) s12 j12 7 ws12.S1 limG = true := by
  decide +kernel

/-- **`j12`'s leaves** (table 2, from 5069). -/
theorem wj12_ok :
    edgeOk2 (σOf k12 wj12.S0) j12 k12 7 wj12.S0 limG = true ∧
    callOk2 (σOf f12 wj12.S1) [] [] j12 f12 7 wj12.S1 limG [] [] = true := by
  decide +kernel

/-- **`f12`'s leaves** (table 2, from 5077). -/
theorem wf12_ok :
    edgeOk2 (σOf k12 wf12.S0) f12 k12 7 wf12.S0 limG = true := by
  decide +kernel

/-- **`k12`'s leaves** (table 2, from 5078). -/
theorem wk12_ok :
    callOk2 (σOf r12 wk12.S0) [] [] k12 r12 7 wk12.S0 limG [(0, 352, 368)] [] = true ∧
    edgeOk2 (σOf m12 wk12.S1) k12 m12 7 wk12.S1 limG = true ∧
    edgeOk2 (σOf c12 wk12.S1) k12 c12 7 wk12.S1 limG = true := by
  decide +kernel

/-- **`r12`'s leaves** (table 2, from 5258). -/
theorem wr12_ok :
    edgeOk2 (σOf c12 wr12.S0) r12 c12 7 wr12.S0 limG = true := by
  decide +kernel

/-- **`c12`'s leaves** (table 2, from 5090). -/
theorem wc12_ok :
    callOk2 (σOf m12 wc12.S0) [] [] c12 m12 7 wc12.S0 limG [] [] = true := by
  decide +kernel

/-- **`m12`'s leaves** (table 2, from 5099). -/
theorem wm12_ok :
    edgeOk2 (σOf f22 wm12.S0) m12 f22 7 wm12.S0 limG = true ∧
    callOk2 (σOf f22 wm12.S1) [] [] m12 f22 7 wm12.S1 limG [] [] = true := by
  decide +kernel

/-- **`f22`'s leaves** (table 2, from 5107); not checked: a panic (back at 7590). -/
theorem wf22_ok :
    callOk2 (σOf a32 wf22.S1) [] [(0, 1352, 25)] f22 a32 7 wf22.S1 limG [(0, 1352, 1424)] [] = true := by
  decide +kernel

/-- **`a32`'s leaves** (table 2, from 5125); not checked: a panic (back at 6813), the `None` of `scaled` (dead). -/
theorem wa32_ok :
    edgeOk2 (σOf j22 wa32.S2) a32 j22 7 wa32.S2 limG = true ∧
    edgeOk2 (σS s22 wa32.S3) a32 s22 7 wa32.S3 limG = true ∧
    edgeOk2 (σV v22 wa32.S4) a32 v22 7 wa32.S4 limG = true ∧
    edgeOk2 (σS s22 wa32.S5) a32 s22 7 wa32.S5 limG = true := by
  decide +kernel

/-- **`v22`'s leaves** (table 2, from 5176). -/
theorem wv22_ok :
    edgeOk2 (σV v22 wv22.S0) v22 v22 7 wv22.S0 limG = true ∧
    edgeOk2 (σOf j22 wv22.S1) v22 j22 7 wv22.S1 limG = true ∧
    edgeOk2 (σS s22 wv22.S2) v22 s22 7 wv22.S2 limG = true := by
  decide +kernel

/-- **`s22`'s leaves** (table 2, from 5198). -/
theorem ws22_ok :
    edgeOk2 (σOf j22 ws22.S0) s22 j22 7 ws22.S0 limG = true ∧
    edgeOk2 (σS s22 ws22.S1) s22 s22 7 ws22.S1 limG = true ∧
    edgeOk2 (σOf j22 ws22.S1) s22 j22 7 ws22.S1 limG = true := by
  decide +kernel

/-- **`j22`'s leaves** (table 2, from 5210). -/
theorem wj22_ok :
    edgeOk2 (σOf k22 wj22.S0) j22 k22 7 wj22.S0 limG = true ∧
    callOk2 (σOf f32 wj22.S1) [] [] j22 f32 7 wj22.S1 limG [] [] = true := by
  decide +kernel

/-- **`f32`'s leaves** (table 2, from 5219). -/
theorem wf32_ok :
    edgeOk2 (σOf k22 wf32.S0) f32 k22 7 wf32.S0 limG = true := by
  decide +kernel

/-- **`k22`'s leaves** (table 2, from 5221). -/
theorem wk22_ok :
    callOk2 (σOf r22 wk22.S0) [] [] k22 r22 7 wk22.S0 limG [(0, 352, 368)] [] = true ∧
    edgeOk2 (σOf m22 wk22.S1) k22 m22 7 wk22.S1 limG = true ∧
    edgeOk2 (σOf c22 wk22.S1) k22 c22 7 wk22.S1 limG = true := by
  decide +kernel

/-- **`r22`'s leaves** (table 2, from 5270). -/
theorem wr22_ok :
    edgeOk2 (σOf c22 wr22.S0) r22 c22 7 wr22.S0 limG = true := by
  decide +kernel

/-- **`c22`'s leaves** (table 2, from 5232). -/
theorem wc22_ok :
    callOk2 (σOf m22 wc22.S0) [] [] c22 m22 7 wc22.S0 limG [] [] = true := by
  decide +kernel

/-- **`m22`'s leaves** (table 2, from 5241). -/
theorem wm22_ok :
    edgeOk2 [] m22 h3 7 wm22.S0 limG = true ∧
    callOk2 (σOf f42 wm22.S1) [] [] m22 f42 7 wm22.S1 limG [] [] = true := by
  decide +kernel

/-- **`f42`'s leaves** (table 2, from 5249). -/
theorem wf42_ok :
    edgeOk2 [] f42 h3 7 wf42.S0 limG = true := by
  decide +kernel

/-- **`h3`'s leaves** (table 3, from 4935); not checked: a panic (back at 7560), a panic (back at 8015). -/
theorem wh3_ok :
    callOk2 (σOf a13 wh3.S2) [] [(0, 1352, 25)] h3 a13 7 wh3.S2 limG [(0, 1352, 1424)] [] = true := by
  decide +kernel

/-- **`a13`'s leaves** (table 3, from 4959); not checked: a panic (back at 7590), a panic (back at 8023). -/
theorem wa13_ok :
    callOk2 (σOf a23 wa13.S2) [] [(0, 1352, 25)] a13 a23 7 wa13.S2 limG [(0, 1352, 1424)] [] = true := by
  decide +kernel

/-- **`a23`'s leaves** (table 3, from 4983); not checked: a panic (back at 6813), the `None` of `scaled` (dead). -/
theorem wa23_ok :
    edgeOk2 (σOf j13 wa23.S2) a23 j13 7 wa23.S2 limG = true ∧
    edgeOk2 (σS s13 wa23.S3) a23 s13 7 wa23.S3 limG = true ∧
    edgeOk2 (σV v13 wa23.S4) a23 v13 7 wa23.S4 limG = true ∧
    edgeOk2 (σS s13 wa23.S5) a23 s13 7 wa23.S5 limG = true := by
  decide +kernel

/-- **`v13`'s leaves** (table 3, from 5035). -/
theorem wv13_ok :
    edgeOk2 (σV v13 wv13.S0) v13 v13 7 wv13.S0 limG = true ∧
    edgeOk2 (σOf j13 wv13.S1) v13 j13 7 wv13.S1 limG = true ∧
    edgeOk2 (σS s13 wv13.S2) v13 s13 7 wv13.S2 limG = true := by
  decide +kernel

/-- **`s13`'s leaves** (table 3, from 5057). -/
theorem ws13_ok :
    edgeOk2 (σOf j13 ws13.S0) s13 j13 7 ws13.S0 limG = true ∧
    edgeOk2 (σS s13 ws13.S1) s13 s13 7 ws13.S1 limG = true ∧
    edgeOk2 (σOf j13 ws13.S1) s13 j13 7 ws13.S1 limG = true := by
  decide +kernel

/-- **`j13`'s leaves** (table 3, from 5069). -/
theorem wj13_ok :
    edgeOk2 (σOf k13 wj13.S0) j13 k13 7 wj13.S0 limG = true ∧
    callOk2 (σOf f13 wj13.S1) [] [] j13 f13 7 wj13.S1 limG [] [] = true := by
  decide +kernel

/-- **`f13`'s leaves** (table 3, from 5077). -/
theorem wf13_ok :
    edgeOk2 (σOf k13 wf13.S0) f13 k13 7 wf13.S0 limG = true := by
  decide +kernel

/-- **`k13`'s leaves** (table 3, from 5078). -/
theorem wk13_ok :
    callOk2 (σOf r13 wk13.S0) [] [] k13 r13 7 wk13.S0 limG [(0, 352, 368)] [] = true ∧
    edgeOk2 (σOf m13 wk13.S1) k13 m13 7 wk13.S1 limG = true ∧
    edgeOk2 (σOf c13 wk13.S1) k13 c13 7 wk13.S1 limG = true := by
  decide +kernel

/-- **`r13`'s leaves** (table 3, from 5258). -/
theorem wr13_ok :
    edgeOk2 (σOf c13 wr13.S0) r13 c13 7 wr13.S0 limG = true := by
  decide +kernel

/-- **`c13`'s leaves** (table 3, from 5090). -/
theorem wc13_ok :
    callOk2 (σOf m13 wc13.S0) [] [] c13 m13 7 wc13.S0 limG [] [] = true := by
  decide +kernel

/-- **`m13`'s leaves** (table 3, from 5099). -/
theorem wm13_ok :
    edgeOk2 (σOf f23 wm13.S0) m13 f23 7 wm13.S0 limG = true ∧
    callOk2 (σOf f23 wm13.S1) [] [] m13 f23 7 wm13.S1 limG [] [] = true := by
  decide +kernel

/-- **`f23`'s leaves** (table 3, from 5107); not checked: a panic (back at 7590). -/
theorem wf23_ok :
    callOk2 (σOf a33 wf23.S1) [] [(0, 1352, 25)] f23 a33 7 wf23.S1 limG [(0, 1352, 1424)] [] = true := by
  decide +kernel

/-- **`a33`'s leaves** (table 3, from 5125); not checked: a panic (back at 6813), the `None` of `scaled` (dead). -/
theorem wa33_ok :
    edgeOk2 (σOf j23 wa33.S2) a33 j23 7 wa33.S2 limG = true ∧
    edgeOk2 (σS s23 wa33.S3) a33 s23 7 wa33.S3 limG = true ∧
    edgeOk2 (σV v23 wa33.S4) a33 v23 7 wa33.S4 limG = true ∧
    edgeOk2 (σS s23 wa33.S5) a33 s23 7 wa33.S5 limG = true := by
  decide +kernel

/-- **`v23`'s leaves** (table 3, from 5176). -/
theorem wv23_ok :
    edgeOk2 (σV v23 wv23.S0) v23 v23 7 wv23.S0 limG = true ∧
    edgeOk2 (σOf j23 wv23.S1) v23 j23 7 wv23.S1 limG = true ∧
    edgeOk2 (σS s23 wv23.S2) v23 s23 7 wv23.S2 limG = true := by
  decide +kernel

/-- **`s23`'s leaves** (table 3, from 5198). -/
theorem ws23_ok :
    edgeOk2 (σOf j23 ws23.S0) s23 j23 7 ws23.S0 limG = true ∧
    edgeOk2 (σS s23 ws23.S1) s23 s23 7 ws23.S1 limG = true ∧
    edgeOk2 (σOf j23 ws23.S1) s23 j23 7 ws23.S1 limG = true := by
  decide +kernel

/-- **`j23`'s leaves** (table 3, from 5210). -/
theorem wj23_ok :
    edgeOk2 (σOf k23 wj23.S0) j23 k23 7 wj23.S0 limG = true ∧
    callOk2 (σOf f33 wj23.S1) [] [] j23 f33 7 wj23.S1 limG [] [] = true := by
  decide +kernel

/-- **`f33`'s leaves** (table 3, from 5219). -/
theorem wf33_ok :
    edgeOk2 (σOf k23 wf33.S0) f33 k23 7 wf33.S0 limG = true := by
  decide +kernel

/-- **`k23`'s leaves** (table 3, from 5221). -/
theorem wk23_ok :
    callOk2 (σOf r23 wk23.S0) [] [] k23 r23 7 wk23.S0 limG [(0, 352, 368)] [] = true ∧
    edgeOk2 (σOf m23 wk23.S1) k23 m23 7 wk23.S1 limG = true ∧
    edgeOk2 (σOf c23 wk23.S1) k23 c23 7 wk23.S1 limG = true := by
  decide +kernel

/-- **`r23`'s leaves** (table 3, from 5270). -/
theorem wr23_ok :
    edgeOk2 (σOf c23 wr23.S0) r23 c23 7 wr23.S0 limG = true := by
  decide +kernel

/-- **`c23`'s leaves** (table 3, from 5232). -/
theorem wc23_ok :
    callOk2 (σOf m23 wc23.S0) [] [] c23 m23 7 wc23.S0 limG [] [] = true := by
  decide +kernel

/-- **`m23`'s leaves** (table 3, from 5241). -/
theorem wm23_ok :
    edgeOk2 [] m23 h4 7 wm23.S0 limG = true ∧
    callOk2 (σOf f43 wm23.S1) [] [] m23 f43 7 wm23.S1 limG [] [] = true := by
  decide +kernel

/-- **`f43`'s leaves** (table 3, from 5249). -/
theorem wf43_ok :
    edgeOk2 [] f43 h4 7 wf43.S0 limG = true := by
  decide +kernel

/-- **`h4`'s leaves** (table 4, from 4935); not checked: a panic (back at 7560), a panic (back at 8015). -/
theorem wh4_ok :
    callOk2 (σOf a14 wh4.S2) [] [(0, 1352, 25)] h4 a14 7 wh4.S2 limG [(0, 1352, 1424)] [] = true := by
  decide +kernel

/-- **`a14`'s leaves** (table 4, from 4959); not checked: a panic (back at 7590), a panic (back at 8023). -/
theorem wa14_ok :
    callOk2 (σOf a24 wa14.S2) [] [(0, 1352, 25)] a14 a24 7 wa14.S2 limG [(0, 1352, 1424)] [] = true := by
  decide +kernel

/-- **`a24`'s leaves** (table 4, from 4983); not checked: a panic (back at 6813), the `None` of `scaled` (dead). -/
theorem wa24_ok :
    edgeOk2 (σOf j14 wa24.S2) a24 j14 7 wa24.S2 limG = true ∧
    edgeOk2 (σS s14 wa24.S3) a24 s14 7 wa24.S3 limG = true ∧
    edgeOk2 (σV v14 wa24.S4) a24 v14 7 wa24.S4 limG = true ∧
    edgeOk2 (σS s14 wa24.S5) a24 s14 7 wa24.S5 limG = true := by
  decide +kernel

/-- **`v14`'s leaves** (table 4, from 5035). -/
theorem wv14_ok :
    edgeOk2 (σV v14 wv14.S0) v14 v14 7 wv14.S0 limG = true ∧
    edgeOk2 (σOf j14 wv14.S1) v14 j14 7 wv14.S1 limG = true ∧
    edgeOk2 (σS s14 wv14.S2) v14 s14 7 wv14.S2 limG = true := by
  decide +kernel

/-- **`s14`'s leaves** (table 4, from 5057). -/
theorem ws14_ok :
    edgeOk2 (σOf j14 ws14.S0) s14 j14 7 ws14.S0 limG = true ∧
    edgeOk2 (σS s14 ws14.S1) s14 s14 7 ws14.S1 limG = true ∧
    edgeOk2 (σOf j14 ws14.S1) s14 j14 7 ws14.S1 limG = true := by
  decide +kernel

/-- **`j14`'s leaves** (table 4, from 5069). -/
theorem wj14_ok :
    edgeOk2 (σOf k14 wj14.S0) j14 k14 7 wj14.S0 limG = true ∧
    callOk2 (σOf f14 wj14.S1) [] [] j14 f14 7 wj14.S1 limG [] [] = true := by
  decide +kernel

/-- **`f14`'s leaves** (table 4, from 5077). -/
theorem wf14_ok :
    edgeOk2 (σOf k14 wf14.S0) f14 k14 7 wf14.S0 limG = true := by
  decide +kernel

/-- **`k14`'s leaves** (table 4, from 5078). -/
theorem wk14_ok :
    callOk2 (σOf r14 wk14.S0) [] [] k14 r14 7 wk14.S0 limG [(0, 352, 368)] [] = true ∧
    edgeOk2 (σOf m14 wk14.S1) k14 m14 7 wk14.S1 limG = true ∧
    edgeOk2 (σOf c14 wk14.S1) k14 c14 7 wk14.S1 limG = true := by
  decide +kernel

/-- **`r14`'s leaves** (table 4, from 5258). -/
theorem wr14_ok :
    edgeOk2 (σOf c14 wr14.S0) r14 c14 7 wr14.S0 limG = true := by
  decide +kernel

/-- **`c14`'s leaves** (table 4, from 5090). -/
theorem wc14_ok :
    callOk2 (σOf m14 wc14.S0) [] [] c14 m14 7 wc14.S0 limG [] [] = true := by
  decide +kernel

/-- **`m14`'s leaves** (table 4, from 5099). -/
theorem wm14_ok :
    edgeOk2 (σOf f24 wm14.S0) m14 f24 7 wm14.S0 limG = true ∧
    callOk2 (σOf f24 wm14.S1) [] [] m14 f24 7 wm14.S1 limG [] [] = true := by
  decide +kernel

/-- **`f24`'s leaves** (table 4, from 5107); not checked: a panic (back at 7590). -/
theorem wf24_ok :
    callOk2 (σOf a34 wf24.S1) [] [(0, 1352, 25)] f24 a34 7 wf24.S1 limG [(0, 1352, 1424)] [] = true := by
  decide +kernel

/-- **`a34`'s leaves** (table 4, from 5125); not checked: a panic (back at 6813), the `None` of `scaled` (dead). -/
theorem wa34_ok :
    edgeOk2 (σOf j24 wa34.S2) a34 j24 7 wa34.S2 limG = true ∧
    edgeOk2 (σS s24 wa34.S3) a34 s24 7 wa34.S3 limG = true ∧
    edgeOk2 (σV v24 wa34.S4) a34 v24 7 wa34.S4 limG = true ∧
    edgeOk2 (σS s24 wa34.S5) a34 s24 7 wa34.S5 limG = true := by
  decide +kernel

/-- **`v24`'s leaves** (table 4, from 5176). -/
theorem wv24_ok :
    edgeOk2 (σV v24 wv24.S0) v24 v24 7 wv24.S0 limG = true ∧
    edgeOk2 (σOf j24 wv24.S1) v24 j24 7 wv24.S1 limG = true ∧
    edgeOk2 (σS s24 wv24.S2) v24 s24 7 wv24.S2 limG = true := by
  decide +kernel

/-- **`s24`'s leaves** (table 4, from 5198). -/
theorem ws24_ok :
    edgeOk2 (σOf j24 ws24.S0) s24 j24 7 ws24.S0 limG = true ∧
    edgeOk2 (σS s24 ws24.S1) s24 s24 7 ws24.S1 limG = true ∧
    edgeOk2 (σOf j24 ws24.S1) s24 j24 7 ws24.S1 limG = true := by
  decide +kernel

/-- **`j24`'s leaves** (table 4, from 5210). -/
theorem wj24_ok :
    edgeOk2 (σOf k24 wj24.S0) j24 k24 7 wj24.S0 limG = true ∧
    callOk2 (σOf f34 wj24.S1) [] [] j24 f34 7 wj24.S1 limG [] [] = true := by
  decide +kernel

/-- **`f34`'s leaves** (table 4, from 5219). -/
theorem wf34_ok :
    edgeOk2 (σOf k24 wf34.S0) f34 k24 7 wf34.S0 limG = true := by
  decide +kernel

/-- **`k24`'s leaves** (table 4, from 5221). -/
theorem wk24_ok :
    callOk2 (σOf r24 wk24.S0) [] [] k24 r24 7 wk24.S0 limG [(0, 352, 368)] [] = true ∧
    edgeOk2 (σOf m24 wk24.S1) k24 m24 7 wk24.S1 limG = true ∧
    edgeOk2 (σOf c24 wk24.S1) k24 c24 7 wk24.S1 limG = true := by
  decide +kernel

/-- **`r24`'s leaves** (table 4, from 5270). -/
theorem wr24_ok :
    edgeOk2 (σOf c24 wr24.S0) r24 c24 7 wr24.S0 limG = true := by
  decide +kernel

/-- **`c24`'s leaves** (table 4, from 5232). -/
theorem wc24_ok :
    callOk2 (σOf m24 wc24.S0) [] [] c24 m24 7 wc24.S0 limG [] [] = true := by
  decide +kernel

/-- **`m24`'s leaves** (table 4, from 5241). -/
theorem wm24_ok :
    edgeOk2 [] m24 h5 7 wm24.S0 limG = true ∧
    callOk2 (σOf f44 wm24.S1) [] [] m24 f44 7 wm24.S1 limG [] [] = true := by
  decide +kernel

/-- **`f44`'s leaves** (table 4, from 5249). -/
theorem wf44_ok :
    edgeOk2 [] f44 h5 7 wf44.S0 limG = true := by
  decide +kernel

/-- **`h5`'s leaves** (table 5, from 4935); not checked: a panic (back at 7560), a panic (back at 8015). -/
theorem wh5_ok :
    callOk2 (σOf a15 wh5.S2) [] [(0, 1352, 25)] h5 a15 7 wh5.S2 limG [(0, 1352, 1424)] [] = true := by
  decide +kernel

/-- **`a15`'s leaves** (table 5, from 4959); not checked: a panic (back at 7590), a panic (back at 8023). -/
theorem wa15_ok :
    callOk2 (σOf a25 wa15.S2) [] [(0, 1352, 25)] a15 a25 7 wa15.S2 limG [(0, 1352, 1424)] [] = true := by
  decide +kernel

/-- **`a25`'s leaves** (table 5, from 4983); not checked: a panic (back at 6813), the `None` of `scaled` (dead). -/
theorem wa25_ok :
    edgeOk2 (σOf j15 wa25.S2) a25 j15 7 wa25.S2 limG = true ∧
    edgeOk2 (σS s15 wa25.S3) a25 s15 7 wa25.S3 limG = true ∧
    edgeOk2 (σV v15 wa25.S4) a25 v15 7 wa25.S4 limG = true ∧
    edgeOk2 (σS s15 wa25.S5) a25 s15 7 wa25.S5 limG = true := by
  decide +kernel

/-- **`v15`'s leaves** (table 5, from 5035). -/
theorem wv15_ok :
    edgeOk2 (σV v15 wv15.S0) v15 v15 7 wv15.S0 limG = true ∧
    edgeOk2 (σOf j15 wv15.S1) v15 j15 7 wv15.S1 limG = true ∧
    edgeOk2 (σS s15 wv15.S2) v15 s15 7 wv15.S2 limG = true := by
  decide +kernel

/-- **`s15`'s leaves** (table 5, from 5057). -/
theorem ws15_ok :
    edgeOk2 (σOf j15 ws15.S0) s15 j15 7 ws15.S0 limG = true ∧
    edgeOk2 (σS s15 ws15.S1) s15 s15 7 ws15.S1 limG = true ∧
    edgeOk2 (σOf j15 ws15.S1) s15 j15 7 ws15.S1 limG = true := by
  decide +kernel

/-- **`j15`'s leaves** (table 5, from 5069). -/
theorem wj15_ok :
    edgeOk2 (σOf k15 wj15.S0) j15 k15 7 wj15.S0 limG = true ∧
    callOk2 (σOf f15 wj15.S1) [] [] j15 f15 7 wj15.S1 limG [] [] = true := by
  decide +kernel

/-- **`f15`'s leaves** (table 5, from 5077). -/
theorem wf15_ok :
    edgeOk2 (σOf k15 wf15.S0) f15 k15 7 wf15.S0 limG = true := by
  decide +kernel

/-- **`k15`'s leaves** (table 5, from 5078). -/
theorem wk15_ok :
    callOk2 (σOf r15 wk15.S0) [] [] k15 r15 7 wk15.S0 limG [(0, 352, 368)] [] = true ∧
    edgeOk2 (σOf m15 wk15.S1) k15 m15 7 wk15.S1 limG = true ∧
    edgeOk2 (σOf c15 wk15.S1) k15 c15 7 wk15.S1 limG = true := by
  decide +kernel

/-- **`r15`'s leaves** (table 5, from 5258). -/
theorem wr15_ok :
    edgeOk2 (σOf c15 wr15.S0) r15 c15 7 wr15.S0 limG = true := by
  decide +kernel

/-- **`c15`'s leaves** (table 5, from 5090). -/
theorem wc15_ok :
    callOk2 (σOf m15 wc15.S0) [] [] c15 m15 7 wc15.S0 limG [] [] = true := by
  decide +kernel

/-- **`m15`'s leaves** (table 5, from 5099). -/
theorem wm15_ok :
    edgeOk2 (σOf f25 wm15.S0) m15 f25 7 wm15.S0 limG = true ∧
    callOk2 (σOf f25 wm15.S1) [] [] m15 f25 7 wm15.S1 limG [] [] = true := by
  decide +kernel

/-- **`f25`'s leaves** (table 5, from 5107); not checked: a panic (back at 7590). -/
theorem wf25_ok :
    callOk2 (σOf a35 wf25.S1) [] [(0, 1352, 25)] f25 a35 7 wf25.S1 limG [(0, 1352, 1424)] [] = true := by
  decide +kernel

/-- **`a35`'s leaves** (table 5, from 5125); not checked: a panic (back at 6813), the `None` of `scaled` (dead). -/
theorem wa35_ok :
    edgeOk2 (σOf j25 wa35.S2) a35 j25 7 wa35.S2 limG = true ∧
    edgeOk2 (σS s25 wa35.S3) a35 s25 7 wa35.S3 limG = true ∧
    edgeOk2 (σV v25 wa35.S4) a35 v25 7 wa35.S4 limG = true ∧
    edgeOk2 (σS s25 wa35.S5) a35 s25 7 wa35.S5 limG = true := by
  decide +kernel

/-- **`v25`'s leaves** (table 5, from 5176). -/
theorem wv25_ok :
    edgeOk2 (σV v25 wv25.S0) v25 v25 7 wv25.S0 limG = true ∧
    edgeOk2 (σOf j25 wv25.S1) v25 j25 7 wv25.S1 limG = true ∧
    edgeOk2 (σS s25 wv25.S2) v25 s25 7 wv25.S2 limG = true := by
  decide +kernel

/-- **`s25`'s leaves** (table 5, from 5198). -/
theorem ws25_ok :
    edgeOk2 (σOf j25 ws25.S0) s25 j25 7 ws25.S0 limG = true ∧
    edgeOk2 (σS s25 ws25.S1) s25 s25 7 ws25.S1 limG = true ∧
    edgeOk2 (σOf j25 ws25.S1) s25 j25 7 ws25.S1 limG = true := by
  decide +kernel

/-- **`j25`'s leaves** (table 5, from 5210). -/
theorem wj25_ok :
    edgeOk2 (σOf k25 wj25.S0) j25 k25 7 wj25.S0 limG = true ∧
    callOk2 (σOf f35 wj25.S1) [] [] j25 f35 7 wj25.S1 limG [] [] = true := by
  decide +kernel

/-- **`f35`'s leaves** (table 5, from 5219). -/
theorem wf35_ok :
    edgeOk2 (σOf k25 wf35.S0) f35 k25 7 wf35.S0 limG = true := by
  decide +kernel

/-- **`k25`'s leaves** (table 5, from 5221). -/
theorem wk25_ok :
    callOk2 (σOf r25 wk25.S0) [] [] k25 r25 7 wk25.S0 limG [(0, 352, 368)] [] = true ∧
    edgeOk2 (σOf m25 wk25.S1) k25 m25 7 wk25.S1 limG = true ∧
    edgeOk2 (σOf c25 wk25.S1) k25 c25 7 wk25.S1 limG = true := by
  decide +kernel

/-- **`r25`'s leaves** (table 5, from 5270). -/
theorem wr25_ok :
    edgeOk2 (σOf c25 wr25.S0) r25 c25 7 wr25.S0 limG = true := by
  decide +kernel

/-- **`c25`'s leaves** (table 5, from 5232). -/
theorem wc25_ok :
    callOk2 (σOf m25 wc25.S0) [] [] c25 m25 7 wc25.S0 limG [] [] = true := by
  decide +kernel

/-- **`m25`'s leaves** (table 5, from 5241). -/
theorem wm25_ok :
    edgeOk2 [] m25 c5274 7 wm25.S0 limG = true ∧
    callOk2 (σOf f45 wm25.S1) [] [] m25 f45 7 wm25.S1 limG [] [] = true := by
  decide +kernel

/-- **`f45`'s leaves** (table 5, from 5249). -/
theorem wf45_ok :
    edgeOk2 [] f45 c5274 7 wf45.S0 limG = true := by
  decide +kernel

end

end ProverAsm.Prove.Exec.G5
