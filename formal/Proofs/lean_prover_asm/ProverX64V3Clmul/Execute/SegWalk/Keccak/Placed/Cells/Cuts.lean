module

public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Cuts
public import ProverX64V3Clmul.Execute.SegWalk.RowKit.TblCuts
public import ProverX64V3Clmul.Execute.WalkMem.Callee.ShuntNextSpec

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64), the placed write's cells: the cuts

`(0..n).map(|j| cell_at(base, j)).collect::<Result<Vec<u32>, ExecError>>()` (`n = (2c + 35) >> 4`,
two or three), then the prior words' `Vec`'s `malloc(16 n)`, directives 6768 to 7823, over
`RowKit`'s frame (region 0 the frame, 1 the segment, 2 `malloc`'s GOT slot), with `free`'s GOT
slot (region 3, read-only), the cells' block (region 4, 16 bytes) and the prior words' block
(region 5, `16 n` bytes):

| cut | directive | what |
|---|---|---|
| `entry` | 6768 (`.LBB520_1096`) | RCX the base; the placed byte `2c` at `1320`, the flags at `1080` |
| `n1` | 6788 | back from `next(1872(%rsp))`: EAX, EDX its result, the residual at `528` |
| `mret1` | 6793 | back from `malloc(16)`: RAX the block |
| `p1` | 6795 | the cells' block |
| `loopCut j` | 6813 | back from `next(1936(%rsp))`, `j` cells collected at the block's `4 i` |
| `c2 n` | 7535 (`.LBB520_1229`) | all `n` cells, the residual `Ok`: the prior words' size |
| `mret2 n` | 7550 | back from `malloc(16 n)`: RAX the block |
| `done n` | 7823 (`.LBB520_1308`) | the prior words' block |
| `frCut` | 10546 (`.LBB520_1679`) | the residual an error, before `free` of the cells' block |
| `errCut` | 10562 (`.LBB520_1681`) | back from `free` of the cells' block, the residual's error |

Ghosts: `28` `free`'s GOT slot, `40` the base (RCX), `41` the word at `1320`, `42` the flags' `u32`
at `1080`, `44`, `45` `next`'s EAX, EDX, `46` the residual's first word, `47` the cells' block,
`48` the iterator's `start` and `end` (8 bytes at `16`), `50 + i` cell `i`, `54` the prior words'
block, `55` to `57` the residual's words at `8` to `24`, `58 + i` its word at `32 + 8 i` (and
their copy at `1536 + 8 i`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Cells

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegWalk.RowKit

@[expose] public section

/-- The frame ranges the cells write beside the kit's: `96` to `120` (the cells' pointer and
capacity), `144` (the prior words' block), `472` (`n`), the residual (`528`, 104 bytes), the base
and the cells' `Vec` (`1396` to `1424`), the error's copy (`1536`, 72 bytes), the two iterators
(`1872`, `1936`). -/
def dK : List (Nat × Nat × Nat) :=
  [(0, 104, 128), (0, 152, 160), (0, 480, 488), (0, 536, 640), (0, 1404, 1432), (0, 1544, 1616),
    (0, 1880, 1912), (0, 1944, 1976)]

/-- The iterator at `o(%rsp)`: the program's pointer `&128`, the base's `&1396`, `start`/`end`
(ghost 48), the residual's `&528`. -/
def itW (o : Nat) : List Write :=
  [⟨0, o + 8, 8, .ptr 0 136⟩, ⟨0, o + 16, 8, .ptr 0 1404⟩, ⟨0, o + 24, 8, .var 48⟩,
    ⟨0, o + 32, 8, .ptr 0 536⟩]

/-- The residual's first word (ghost 46). -/
def resW : Write := ⟨0, 536, 8, .var 46⟩

/-- The base's `u32` at `1396`. -/
def baseW : Write := ⟨0, 1404, 4, .un .trunc .W32 (.var 40)⟩

/-- `free`'s GOT slot, region 3. -/
def freeW : Write := ⟨3, 0, 8, .label "free"⟩

/-- `2^60 - 1` at `1808` (`Frame.capW`), which the prior words' size test reads. -/
def capWd : Write := ⟨0, 1816, 8, .lit (2 ^ 60 - 1)⟩

/-- A cut with `free`'s GOT slot (region 3, ghost 28, read-only) and the regions `more`. -/
def mkCutF (i : Nat) (more : List (Nat × Nat)) (regs : List (Reg64 × Sym)) (ws : List Write)
    (ret : Nat := 0) : Cut2 :=
  { mkCut dK i ((28, 8) :: more) regs (freeW :: capWd :: ws) (ret := ret) (ro := [3]) with
    labels := [(gotLabel "malloc", 2), (gotLabel "free", 3)] }

/-- A cut with the cells' block too (region 4, ghost 47). -/
def mkCutB (i : Nat) (more : List (Nat × Nat)) (regs : List (Reg64 × Sym)) (ws : List Write)
    (ret : Nat := 0) : Cut2 :=
  mkCutF i ((47, 16) :: more) regs ws ret

/-- 6768, the placed write's entry. -/
def entry : Cut2 :=
  mkCutF 6768 [] [(.rcx, .var 40)] [⟨0, 1328, 8, .var 41⟩, ⟨0, 1088, 4, .var 42⟩] (ret := 6788)

/-- 6788, back from the first `next`. -/
def n1 : Cut2 :=
  mkCutF 6788 [] [(.rax, .var 44), (.rdx, .var 45)] (resW :: baseW :: itW 1872) (ret := 6793)

/-- 6793, back from `malloc(16)`. -/
def mret1 : Cut2 :=
  mkCutF 6793 [] [(.rax, .var 47), (.rbp, .un .trunc .W32 (.var 45))]
    (resW :: baseW :: itW 1872)

/-- 6795, the cells' block not null. -/
def p1 : Cut2 :=
  mkCutB 6795 [] [(.rax, .ptr 4 0), (.rbp, .un .trunc .W32 (.var 45))]
    (resW :: baseW :: itW 1872) (ret := 6813)

/-- The residual's words from `8` (ghosts 55 to 57, then `58 + i` at `32 + 8 i`). -/
def resWs : List Write :=
  [⟨0, 544, 8, .var 55⟩, ⟨0, 552, 8, .var 56⟩, ⟨0, 560, 8, .var 57⟩] ++
    (List.range 9).map fun i ↦ ⟨0, 568 + 8 * i, 8, .var (58 + i)⟩

/-- The cells collected, `i < j`, at the block's `4 i`. -/
def cellWs (j : Nat) : List Write :=
  (List.range j).map fun i ↦ ⟨4, 4 * i, 4, .var (50 + i)⟩

/-- 6813, back from `next(1936(%rsp))`, `j` cells collected. -/
def loopCut (j : Nat) : Cut2 :=
  mkCutB 6813 [] [(.rax, .var 44), (.rdx, .var 45), (.rbx, .ptr 4 0), (.rbp, .lit j)]
    (resW :: baseW :: resWs ++ ⟨0, 1408, 8, .lit 4⟩ :: ⟨0, 1416, 8, .ptr 4 0⟩ :: ⟨0, 1424, 8, .lit j⟩ ::
      itW 1936 ++ cellWs j) (ret := 6813)

/-- 7535, all `n` cells, the residual `Ok`. -/
def c2 (n : Nat) : Cut2 :=
  mkCutB 7535 [] [(.rbp, .lit n)] (⟨0, 104, 8, .ptr 4 0⟩ :: ⟨0, 120, 8, .lit 4⟩ :: cellWs n)
    (ret := 7550)

/-- 7550, back from `malloc(16 n)`. -/
def mret2 (n : Nat) : Cut2 :=
  mkCutB 7550 [] [(.rax, .var 54), (.rbp, .lit n), (.rbx, .ptr 1 0)]
    (⟨0, 104, 8, .ptr 4 0⟩ :: ⟨0, 120, 8, .lit 4⟩ :: cellWs n)

/-- 7823, the prior words' block (region 5, `16 n` bytes). -/
def done (n : Nat) : Cut2 :=
  mkCutB 7823 [(54, 16 * n)] [(.rbp, .lit n), (.rbx, .ptr 1 0)]
    (⟨0, 104, 8, .ptr 4 0⟩ :: ⟨0, 120, 8, .lit 4⟩ :: ⟨0, 152, 8, .ptr 5 0⟩ :: ⟨0, 480, 8, .lit n⟩ ::
      cellWs n)

/-- The residual's 72 bytes from `32` copied to `1536`. -/
def copyWs : List Write := (List.range 9).map fun i ↦ ⟨0, 1544 + 8 * i, 8, .var (58 + i)⟩

/-- 10546 (`.LBB520_1679`), the residual an error: RBX its first word; the cells' `Vec` at `96`. -/
def frCut : Cut2 :=
  mkCutB 10546 [] [(.rbx, .var 46)]
    (resW :: ⟨0, 104, 8, .ptr 4 0⟩ :: ⟨0, 120, 8, .lit 4⟩ :: resWs) (ret := 10562)

/-- 10562, back from `free` of the cells' block: RBX, R14, R12, R13 the residual's first words. -/
def errCut : Cut2 :=
  mkCutF 10562 [] [(.rbx, .var 46), (.r14, .var 55), (.r12, .var 56), (.r13, .var 57)]
    (resW :: resWs ++ copyWs)

/-- The jumps of the cells' paths (`jumpTable code`'s entries). -/
def jt : List (Nat × Nat) :=
  [(6773, 6826), (6789, 7518), (6794, 10701), (6803, 6809), (6814, 7527), (6817, 6805),
    (6825, 6805), (7521, 10534), (7526, 7535), (7534, 10546), (7545, 9713), (7547, 7819),
    (7553, 7823), (7554, 10709), (10545, 10562), (10558, 10562)]

/-! ## The leaves' checks -/

/-- A leaf's writes before the cells' block: the return slot and `dK`. -/
def limF : List (Nat × Nat × Nat) := (0, 0, 8) :: dK

/-- A leaf's writes with the cells' block. -/
def limB : List (Nat × Nat × Nat) := limF ++ [(4, 0, 16)]

/-- **A leaf to the cut `B`** under `σ`, its new regions from `p`, its writes in `lim`: the edge,
the frame's, the segment's and the GOT slot's ranges covered, the others born, `Gh` kept; RSP `R`
and R15 kept. -/
def nextChk (σ : List (Nat × Sym)) (A B : Cut2) (p : Nat) (S : SState)
    (lim : List (Nat × Nat × Nat)) : Bool :=
  edgeOk2 σ A B p S lim && (low (A.dirty ++ lim)).all (covered σ [] A B) &&
    highBorn A (A.dirty ++ lim) && [17, 20, 27, 33].all (fun j ↦ σ.lookup j == none) &&
    B.bounds.isEmpty && S.reg .rsp == some (.ptr 0 8) && S.reg .r15 == some (.var 15)

/-- **A call leaf to the cut `B`**: `callOk2` with the results `res`, `resM`, the callee's ranges
`clim`, the arguments `pre` and the words `pw` at the call; the ranges covered, the others born,
`Gh` kept. -/
def callChk (σ : List (Nat × Sym)) (res : List (Reg64 × Nat)) (resM : List (Nat × Nat × Nat))
    (A B : Cut2) (p : Nat) (S : SState) (lim clim : List (Nat × Nat × Nat))
    (pre : List (Reg64 × Sym)) (pw : List Write := []) : Bool :=
  callOk2 σ res resM A B p S lim clim [] && pre.all (fun q ↦ S.reg q.1 == some q.2) &&
    pw.all (wordOk [] [] A.toCut A.toCut S) &&
    (low (A.dirty ++ lim ++ clim)).all (covered σ (exOf res resM) A B) &&
    highBorn A (A.dirty ++ lim ++ clim) &&
    [17, 20, 27, 33].all (fun j ↦ σ.lookup j == none && !(exOf res resM).contains j) &&
    B.bounds.isEmpty && S.reg .rsp == some (.ptr 0 0)

/-- `next`'s results: EAX, EDX; `start`/`end` and the residual's first word. -/
def resN : List (Reg64 × Nat) := [(.rax, 44), (.rdx, 45)]

/-- `next`'s memory results at the iterator `o(%rsp)`: `start`/`end`, the residual's first word. -/
def resMN (o : Nat) : List (Nat × Nat × Nat) := [(0, o + 24, 48), (0, 536, 46)]

/-- `next`'s memory results at `1936(%rsp)`: `start`/`end`, the whole residual. -/
def resML : List (Nat × Nat × Nat) :=
  resMN 1936 ++ [(0, 544, 55), (0, 552, 56), (0, 560, 57)] ++
    (List.range 9).map fun i ↦ (0, 568 + 8 * i, 58 + i)

/-- `next`'s writes at the iterator `o(%rsp)`: `start` and the residual. -/
def climN (o : Nat) : List (Nat × Nat × Nat) := [(0, o + 24, o + 28), (0, 536, 640)]

/-- The iterator's words at `next`'s call, at `o(%rsp)`: the program's pointer, the base's, the
residual's. -/
def itPW (o : Nat) : List Write :=
  [⟨0, o + 8, 8, .ptr 0 136⟩, ⟨0, o + 16, 8, .ptr 0 1404⟩, ⟨0, o + 32, 8, .ptr 0 536⟩]

/-- The first `next`'s `end`: `(2c + 35) >> 4` from the word at `1320` (ghost 41). -/
def nS : Sym := .bin .shr .W32 (.bin .add .W32 (.lit 35) (.var 41)) (.lit 4)

/-- Cell `j`'s ghost after its store. -/
def σC (j : Nat) : List (Nat × Sym) := [(50 + j, .un .trunc .W32 (.var 45))]

/-- **The first `next`** (entry to `n1`). -/
def chkE (S : SState) : Bool :=
  callChk [] resN (resMN 1872) entry n1 4 S limF (climN 1872) [(.rdi, .ptr 0 1880), (.r15, .var 15)]
    (itPW 1872 ++ [⟨0, 1896, 4, .lit 0⟩, ⟨0, 1900, 4, nS⟩, baseW, ⟨0, 536, 8, .lit (2 ^ 64 - 1)⟩])

/-- **`malloc(16)`** (`n1` to `mret1`). -/
def chkN1 (S : SState) : Bool :=
  callChk [] [(.rax, 47)] [] n1 mret1 4 S limF [] [(.rdi, .lit 16), (.r15, .var 15)]

/-- **The cells' block** (`mret1` to `p1`). -/
def chkM1 (S : SState) : Bool := nextChk [] mret1 p1 4 S limF

/-- **The second `next`** (`p1` to `loopCut 1`), cell `0` stored. -/
def chkP1 (S : SState) : Bool :=
  callChk (σC 0) resN resML p1 (loopCut 1) 5 S limB (climN 1936)
    [(.rdi, .ptr 0 1944), (.r15, .var 15)] (itPW 1936 ++ [⟨0, 1960, 8, .var 48⟩, baseW, resW])

/-- **The residual's error** (`loopCut j` to `frCut`). -/
def chkLe (j : Nat) (S : SState) : Bool := nextChk [] (loopCut j) frCut 5 S limB

/-- **`free` of the cells' block** (`frCut` to `errCut`). -/
def chkF (S : SState) : Bool :=
  callChk [] [] [] frCut errCut 4 S limB [(4, 0, 16)] [(.rdi, .ptr 4 0), (.r15, .var 15)]

/-- **All cells** (`loopCut j` to `c2 j`). -/
def chkLc (j : Nat) (S : SState) : Bool := nextChk [] (loopCut j) (c2 j) 5 S limB

/-- **The next cell** (`loopCut j` to `loopCut (j + 1)`), cell `j` stored. -/
def chkLn (j : Nat) (S : SState) : Bool :=
  callChk (σC j) resN resML (loopCut j) (loopCut (j + 1)) 5 S limB (climN 1936)
    [(.rdi, .ptr 0 1944), (.r15, .var 15)] (itPW 1936 ++ [⟨0, 1960, 8, .var 48⟩, baseW, resW])

/-- **`malloc(16 n)`** (`c2 n` to `mret2 n`). -/
def chkC (n : Nat) (S : SState) : Bool :=
  callChk [] [(.rax, 54)] [] (c2 n) (mret2 n) 5 S limB [] [(.rdi, .lit (16 * n)), (.r15, .var 15)]

/-- **The prior words' block** (`mret2 n` to `done n`). -/
def chkR (n : Nat) (S : SState) : Bool := nextChk [] (mret2 n) (done n) 5 S limB

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Cells
