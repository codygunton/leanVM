module

public import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverAsm.Statement.Runtime
public import Bridge.ProverX64V3Clmul.Code.Whir.StackOpenOpenBatchMixedWhirStacked

/-!
# The ring switch inlined into `open_batch_mixed_whir_stacked`: the claims' cuts

The fragment of `ProverAsm.Contract.Whir.openRingLoc`, from directive 86 of
`ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked.code` (`imulq $1560, %rbx, %r12`, pinned assembly line
108 of the function) to directive 1627 (`leaq 13400(%rsp), %rdi`, line 1674). Its calls in the claims' phase,
each with the directive it returns to:

| directive | callee | back at |
| --- | --- | --- |
| 88 | `malloc(1560)` through the GOT, the states' buffer | 89 |
| 108 | `__tls_get_addr` through its PLT entry (`IN_TASK`) | 109 |
| 159 | `memcpy(10280(%rsp), slices, 1536)` through the GOT (RBX) | 160 |
| 166 | `malloc(24 len)` through the GOT, the point's copy (a point of `len > 0` coordinates) | 167 |
| 173 | `memcpy(copy, point, 24 len)` | 174 |
| 245 | `memcpy(5248(%rsp), 10280(%rsp), 1536)` | 246 |
| 131 | `memcpy(states + 24, 5248(%rsp), 1536)` | 132 |

With one claim (RBX `1`) the claims' loop runs once and leaves at `.LBB648_164` (1045), where the samples begin.
The claim's `s_hat_v` is `Some` (its capacity below `2^63`), so the branch to the claim's own fold
(`.LBB648_21`, 177) is a cut whose leaves are refuted. The exits are the panics' calls (`stopSites`): the
packed witness longer than `2^|point|` (`panic_fmt`, 3872), and `handle_error` after a failed `malloc` (4450,
4456).

The regions: 0 the enclosing frame, from the callees' return slot 8 bytes below RSP to `18008` above it, so that
frame slot `o(%rsp)` is offset `o + 8` of region 0 (`fsz = 8`: ghost 17 is RSP − 8); 1, 2 the GOT slots of
`malloc` and `memcpy`; 3 the `RingSwitchClaim` (48 bytes, ghost 20, read-only), its words the point's capacity
(21), buffer (22) and length (23), the slices' capacity (24), buffer (25) and length `64`; 4 the `ProverState`'s
sponge (240 bytes, ghost 28, at the frame word `280`), its `ground`'s tag (29) and challenge's limbs (30 to 32);
from `cN` on, 5 the states' buffer (1560 bytes, ghost 26, born). Ghost 27: the point's copy's buffer.
-/

namespace ProverAsm.Whir.X64.Ring

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The jumps of the claims' phase and of the panic blocks it reaches (`jumpTable code` restricted). -/
def jt : List (Nat × Nat) :=
  [(90, 4452), (116, 138), (137, 1045), (144, 3859), (150, 177), (152, 3868), (154, 4421), (162, 239),
    (168, 4447), (175, 241), (249, 118), (253, 118), (3867, 4490), (3873, 4490), (4428, 4490), (4451, 4490),
    (4457, 4490)]

/-- The `tls_index` of the local-dynamic access to `IN_TASK` the fragment hands to `__tls_get_addr`. -/
def inTaskLd : Label := "_RNvNCNKNvCsbEINLP2WzYj_8parallel7IN_TASK0s_023___RUST_STD_INTERNAL_VAL@TLSLD"

/-- The calls of stop entries: `assert_failed` (3866), `panic_fmt` (3872), `unwrap_failed` (4427),
`handle_error` (4450, 4456). -/
def stopSites : List Nat := [3866, 3872, 4427, 4450, 4456]

/-- The claims' phase's cuts. -/
def cuts : List Nat := [89, 91, 109, 160, 167, 174, 177, 241, 246, 132, 1045] ++ stopSites

/-- The regions up to the states' buffer: the frame, the GOT slots, the claim. -/
def rs0 : List (Nat × Nat) := [(17, 18016), (18, 8), (19, 8), (20, 48), (28, 240)]

/-- The regions from the states' buffer on. -/
def rsB : List (Nat × Nat) := rs0 ++ [(26, 1560)]

/-- The label regions. -/
def labs : List (Label × Nat) := [(gotLabel "malloc", 1), (gotLabel "memcpy", 2)]

/-- The GOT slots' words, the claim's words, the claims' buffer at `104(%rsp)` (`112` in the frame). -/
def fixedW : List Write :=
  [⟨1, 0, 8, .label "malloc"⟩, ⟨2, 0, 8, .label "memcpy"⟩, ⟨3, 0, 8, .var 21⟩, ⟨3, 8, 8, .var 22⟩,
    ⟨3, 16, 8, .var 23⟩, ⟨3, 24, 8, .var 24⟩, ⟨3, 32, 8, .var 25⟩, ⟨3, 40, 8, .lit 64⟩, ⟨0, 112, 8, .ptr 3 0⟩,
    ⟨0, 288, 8, .ptr 4 0⟩]

/-- The `ProverState`'s sponge's `ground` at the start: its tag (ghost 29) and its challenge's limbs (30 to 32). -/
def groundW : List Write := [⟨4, 0, 8, .var 29⟩, ⟨4, 8, 8, .var 30⟩, ⟨4, 16, 8, .var 31⟩, ⟨4, 24, 8, .var 32⟩]

/-- **The start** (86): RSP 8 into the frame, RBX the claims' count `1`, R13 and R14 the packed witness's end
and start, as the start's; `malloc` returns to 89. -/
def c0 : Cut2 where
  i := 86
  rs := rs0
  regs := [(.rsp, .ptr 0 8), (.rbx, .lit 1), (.r13, .var Reg64.r13.idx), (.r14, .var Reg64.r14.idx)]
  words := fixedW ++ groundW
  labels := labs
  ro := [1, 2, 3]
  ret := 89

/-- The frame's ranges `(0, lo, hi)` the claims' phase may change (`openRingLoc`'s `frame` and its results, each
`+ 8`), and the callees' return slot at `0`. -/
def dirtyC : List (Nat × Nat × Nat) :=
  [(0, 0, 8), (0, 32, 48), (0, 64, 80), (0, 104, 112), (0, 160, 184), (0, 200, 208), (0, 240, 264),
    (0, 648, 672), (0, 5256, 9864), (0, 9896, 10280), (0, 10288, 11824)]

/-- **After `malloc`** of the states' buffer (89): RAX the block (ghost 26); `__tls_get_addr` returns to 109. -/
def cM : Cut2 where
  i := 89
  rs := rs0
  regs := [(.rsp, .ptr 0 8), (.rax, .var 26), (.rbx, .lit 1), (.r13, .var Reg64.r13.idx),
    (.r14, .var Reg64.r14.idx)]
  words := fixedW ++ groundW
  dirty := dirtyC
  labels := labs
  ro := [1, 2, 3]
  ret := 109

/-- **The states' buffer, nonzero** (91): region 5, born. -/
def cN : Cut2 :=
  { cM with
    i := 91
    rs := rsB
    regs := [(.rsp, .ptr 0 8), (.rax, .ptr 5 0), (.rbx, .lit 1), (.r13, .var Reg64.r13.idx),
      (.r14, .var Reg64.r14.idx)]
    born := [5] }

/-- The states' `Vec` at `232(%rsp)` (`240` in the frame): capacity `1`, the buffer, length `0`; the buffer also
at `192`; the claims' end at `96`. -/
def vecW : List Write :=
  [⟨0, 240, 8, .lit 1⟩, ⟨0, 248, 8, .ptr 5 0⟩, ⟨0, 256, 8, .lit 0⟩, ⟨0, 200, 8, .ptr 5 0⟩, ⟨0, 104, 8, .ptr 3 48⟩]

/-- **After `__tls_get_addr`** (109): RBX the claims' buffer, R13 the packed witness's length (its end less its
start, R14); `memcpy` of the slices returns to 160. -/
def cT : Cut2 where
  i := 109
  rs := rsB
  regs := [(.rsp, .ptr 0 8), (.rbx, .ptr 3 0), (.r13, .bin .sub .W64 (.var Reg64.r13.idx) (.var Reg64.r14.idx)),
    (.r14, .var Reg64.r14.idx)]
  words := fixedW ++ groundW ++ vecW
  dirty := dirtyC
  labels := labs
  ro := [1, 2, 3]
  born := [5]
  ret := 160

/-- The claim's loop's words: the claim at `56(%rsp)` (`64`), the index `0` at `32` (`40`), the packed witness's
length at `24` (`32`). -/
def loopW : List Write :=
  [⟨0, 64, 8, .ptr 3 0⟩, ⟨0, 40, 8, .lit 0⟩, ⟨0, 32, 8, .bin .sub .W64 (.var Reg64.r13.idx) (.var Reg64.r14.idx)⟩]

/-- **After `memcpy` of the slices** to `10280(%rsp)` (160): RBX `memcpy`, RBP the claim, R12 the point's buffer,
R15 its length; `malloc` of the point's copy returns to 167. -/
def cS : Cut2 where
  i := 160
  rs := rsB
  regs := [(.rsp, .ptr 0 8), (.rbx, .label "memcpy"), (.rbp, .ptr 3 0), (.r12, .var 22), (.r15, .var 23)]
  words := fixedW ++ groundW ++ vecW ++ loopW
  dirty := dirtyC
  labels := labs
  ro := [1, 2, 3]
  born := [5]
  ret := 167

/-- The point's copy's size `24 len` as the code computes it, `8 len + 2 (8 len)`. -/
def sz24 : Sym :=
  .bin .add .W64 (.bin .mul .W64 (.var 23) (.lit 8)) (.bin .mul .W64 (.bin .mul .W64 (.var 23) (.lit 8)) (.lit 2))

/-- **After `malloc` of the point's copy** (167): RAX the block (ghost 27), R13 its size `24 len`; `memcpy` of the
point returns to 174. -/
def cP : Cut2 :=
  { cS with
    i := 167
    regs := [(.rsp, .ptr 0 8), (.rax, .var 27), (.rbx, .label "memcpy"), (.rbp, .ptr 3 0), (.r12, .var 22),
      (.r13, sz24),
      (.r15, .var 23)]
    ret := 174 }

/-- **After `memcpy` of the point** (174): R14 its copy (ghost 27). -/
def cQ : Cut2 :=
  { cS with
    i := 174
    regs := [(.rsp, .ptr 0 8), (.rbx, .label "memcpy"), (.rbp, .ptr 3 0), (.r14, .var 27), (.r15, .var 23)]
    ret := 246 }

/-- **The slices' copy** (`.LBB648_29`, 241): R14 the point's copy (ghost 27: `8` for an empty point);
`memcpy` of the slices to `5248(%rsp)` returns to 246. -/
def cJ : Cut2 := { cQ with i := 241 }

/-- **After the slices' second copy** (246); `memcpy` into the states' buffer returns to 132. -/
def cK : Cut2 := { cQ with i := 246, ret := 132 }

/-- **After `memcpy` into the states' buffer** (132): its point's `Vec` (capacity and length `len`, the copy), the
claim's end in RBP, R12 the index `0`. -/
def cB : Cut2 :=
  { cQ with
    i := 132
    regs := [(.rsp, .ptr 0 8), (.rbx, .label "memcpy"), (.rbp, .ptr 3 48), (.r12, .lit 0)]
    words := fixedW ++ groundW ++ vecW ++ loopW ++ [⟨5, 0, 8, .var 23⟩, ⟨5, 8, 8, .var 27⟩, ⟨5, 16, 8, .var 23⟩]
    ret := 0 }

/-! ## The samples -/

/-- The samples' cuts: before each sample's `duplex` (`dIdx j`, `.LBB648_(166 + 2 j)`) and after it (`rIdx j`),
the entry `.LBB648_164` (1045) and after the challenges' copy (1369). -/
def dIdx (j : Nat) : Nat := if j < 15 then 1059 + 20 * j else 1356

def rIdx (j : Nat) : Nat := if j < 15 then 1063 + 20 * j else 1360

def cutsS : List Nat := (List.range 16).map dIdx ++ (List.range 16).map rIdx ++ [1369]

/-- The words the samples keep: the GOT slots, the claim, the `ProverState`'s address, the states' `Vec` of
length `1` and its point's `Vec`. -/
def keepW : List Write :=
  fixedW ++ [⟨0, 240, 8, .lit 1⟩, ⟨0, 248, 8, .ptr 5 0⟩, ⟨0, 256, 8, .lit 1⟩, ⟨5, 0, 8, .var 23⟩,
    ⟨5, 8, 8, .var 27⟩, ⟨5, 16, 8, .var 23⟩]

/-- Challenge `i`'s limbs (ghosts `40 + 3 i` to `42 + 3 i`) at `5248 + 24 i` (`5256 + 24 i` in the frame). -/
def chW (n : Nat) : List Write :=
  (List.range n).flatMap fun i => (List.range 3).map fun k => ⟨0, 5256 + 24 * i + 8 * k, 8, .var (40 + 3 * i + k)⟩

/-- The `vmovaps` stores' alignment: `640(%rsp)` and the challenges' even slots. -/
def alignS : List (Sym × Nat) := alignFactAt 0 648 16 :: (List.range 8).map fun k => alignFactAt 0 (5256 + 48 * k) 16

/-- **Before sample `j`'s `duplex`** (`dIdx j`): RBX the `ProverState`, no challenge waiting (`ground`'s tag
`0`), challenges `0` to `j - 1` drawn; the sponge's 240 bytes (region 4) dirty, `duplex` writes them. -/
def dC (j : Nat) : Cut2 where
  i := dIdx j
  rs := rsB
  regs := [(.rsp, .ptr 0 8), (.rbx, .ptr 4 0)]
  words := keepW ++ ⟨4, 0, 8, .lit 0⟩ :: chW j
  bounds := alignS
  dirty := dirtyC ++ [(4, 0, 240)]
  labels := labs
  ro := [1, 2, 3]
  born := [5]
  ret := rIdx j

/-- **After sample `j`'s `duplex`** (`rIdx j`): its challenge at `640(%rsp)` (ghosts `40 + 3 j` to `42 + 3 j`), the
`ground`'s tag after it (ghost `90 + j`); the copy of the challenges returns to 1369. -/
def rC (j : Nat) : Cut2 :=
  { dC j with
    i := rIdx j
    words := keepW ++ ⟨4, 0, 8, .var (90 + j)⟩ :: chW j ++
      (List.range 3).map fun k => ⟨0, 648 + 8 * k, 8, .var (40 + 3 * j + k)⟩
    ret := 1369 }

/-- **The samples' entry** (`.LBB648_164`, 1045): the `ground` as at the start, the sponge as at the start. -/
def cE : Cut2 :=
  { dC 0 with
    i := 1045
    regs := [(.rsp, .ptr 0 8)]
    words := keepW ++ groundW
    dirty := dirtyC
    ret := 0 }

/-- **After the challenges' copy** (1369): `memcpy` copied the sixteen challenges from `5248(%rsp)` to
`9888(%rsp)`. -/
def cA : Cut2 :=
  { dC 0 with
    i := 1369
    regs := [(.rsp, .ptr 0 8)]
    words := keepW
    ret := 0 }

end

end ProverAsm.Whir.X64.Ring
