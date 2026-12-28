module

public import ProverX64V3Clmul.Execute.ExecOnce.Cuts7

/-!
# `execute_once` (x86-64): the cuts from `segments::run`'s call to the return (1216 to 3023)

From `c1216` (`ExecOnce.Cuts7`) `execute_once` runs `segments::run` or `walk`, and then either
returns the error or `Ok(None)` (dropping the `Run`, the `Mem` and the plan) or builds the
`Execution` into the result (the trace's `counts`, the largest of `bytecode_count`, `Mem`'s fields)
and drops the rest. Each word is in region `0` at `o(%rsp) + 8`.

- `c1241` (`.LExecuteExecuteOnce_208`): `walk`'s call; `c1230`, `c1250`: after `segments::run` and
  `walk`; the `Run`'s and `Mem`'s words the callee wrote are its memory results (ghosts 180 to 232,
  `segRes`), `run.prof`'s first word ghost 185;
- the error and `Ok(None)` path (`.LExecuteExecuteOnce_212`): `c1273`, `c1279` (frees), `c1283`
  (after `RowSet`'s drop), `c1287`, `c1290` (after `Mem`'s drop);
- the `Execution` (`.LExecuteExecuteOnce_222`, `c1320`): the largest count, `c2767` (the first, region
  12), the loops `c2805` (`.LExecuteExecuteOnce_503`, 32 counts, YMM0 to YMM3), `c2833` (`_507`, 4
  counts, XMM0), `c2846` (`_509`, one count); each loop's maxima folded in steps, a cut before each so
  that a value names its lanes once (`c2813`, `c2816`, `c2818`; `c2838`); the paths' join `c2854`
  (`_510`), the largest count in RCX; the drops: `c2916`, `c2922` (`_514`), the links' table
  `c2930` (its first group), `c2940` (`_518`), `c2944` (`_519`), `c2956` (a bucket), `c2961`,
  `c2962` (`_522`), `c2974` to `c2998` (`GPow`'s buffers);
- the join `c3005` (`.LExecuteExecuteOnce_535`), `c3011`, `c3017` (the plan's buffers), then
  `ExecOnce.Cuts`' `ret` (3023).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- `.LExecuteExecuteOnce_208` (1241): `walk`'s call; RBX the `RowSet` (`848(%rsp)`). -/
def c1241 : Cut2 where
  i := 1241
  ret := 1250
  rs := rs2
  regs := [(.rsp, .ptr 0 8), (.r13, nS), (.r14, .ptr 4 0), (.rbx, .ptr 0 856)]
  words := w1216
  bounds := frameAl
  labels := labels2
  ro := ro2
  dirty := lim0

/-- The `Run`'s words after `segments::run` or `walk`: `streams`' capacity and buffer (180, 181),
`bytecode_count` (182 to 184), `run.prof` (185, 186), the steps (187), the `RowSet` (188 to 211). -/
def runRes : List (Nat × Nat) :=
  [(808, 180), (816, 181), (832, 182), (840, 183), (848, 184), (1048, 185), (1056, 186), (1072, 187)] ++
    (List.range 24).map fun k => (856 + 8 * k, 188 + k)

/-- The `Mem`'s words after the call: `pages` (212 to 214), `unwritten_reads` (215 to 217), `g`'s
five buffers (218 to 227), the links' table (228 control, 229 mask, 230 items), `used` (231),
`counts` (232). -/
def memRes : List (Nat × Nat) :=
  [(1496, 212), (1504, 213), (1512, 214), (1520, 215), (1528, 216), (1536, 217), (1544, 218),
    (1552, 219), (1568, 220), (1576, 221), (1592, 222), (1600, 223), (1624, 224), (1632, 225),
    (1648, 226), (1656, 227), (2192, 228), (2200, 229), (2216, 230), (2232, 231), (2256, 232)]

/-- The memory results of `segments::run` and `walk`. -/
def segRes : List (Nat × Nat × Nat) := (runRes ++ memRes).map fun q => (0, q.1, q.2)

/-- Their ranges: the result (`208(%rsp)`), the `Run`, the `Mem`, `keccak_steps`. -/
def segClim : List (Nat × Nat × Nat) := [(0, 216, 320), (0, 808, 1096), (0, 1496, 2264), (4, 0, 24)]

/-- The words after the call: its memory results, and `c1216`'s outside its ranges and `walk`'s
`Stop` (`80(%rsp)`, `c1241`'s walk writes it). -/
def wSeg : List Write :=
  (runRes ++ memRes).map (fun q => (⟨0, q.1, 8, .var q.2⟩ : Write)) ++
    outside (outside (outside (outside w1216 88 96) 216 320) 808 1096) 1496 2264

/-- The dirty ranges once the result and `keccak_steps` are written: `ExecOnce.Cuts`' `ret`'s. -/
def retD : List (Nat × Nat × Nat) := [(0, 0, frameSize), (1, 0, 296), (4, 0, 24)]

/-- After `segments::run` (1230). -/
def c1230 : Cut2 where
  i := 1230
  ret := 1273
  rs := rs2
  regs := [(.rsp, .ptr 0 8), (.r13, nS), (.rbx, .ptr 0 856)]
  words := wSeg
  bounds := frameAl
  labels := labels2
  ro := ro2
  dirty := retD

/-- After `walk` (1250). -/
def c1250 : Cut2 := { c1230 with i := 1250 }

/-- The drops of the error and `Ok(None)` path (`.LExecuteExecuteOnce_212`): `streams`' buffer
(1273), `bytecode_count`'s (1279), the `RowSet` (1283), `run.prof`'s buffer (1287), the `Mem`
(1290). -/
def c1273 : Cut2 := { c1230 with i := 1273, ret := 1279 }
def c1279 : Cut2 := { c1230 with i := 1279, ret := 1283 }
def wRs : List Write := outside wSeg 856 1048
def c1283 : Cut2 := { c1230 with i := 1283, ret := 1287, words := wRs }
def c1287 : Cut2 := { c1283 with i := 1287, ret := 1290 }
def c1290 : Cut2 := { c1283 with i := 1290, ret := 0, words := outside wRs 1496 2264 }

/-- The plan's buffers: `at` (`424`, ghost 32), the lists (35, 34), `hint_streams` (69, 70). -/
def planBufW : List Write :=
  [⟨0, 424, 8, .var 32⟩, ⟨0, 624, 8, .var 35⟩, ⟨0, 632, 8, .var 34⟩, ⟨0, 648, 8, .var 69⟩,
    ⟨0, 656, 8, .var 70⟩]

/-- `.LExecuteExecuteOnce_535` (3005): every path's join; R13 `at`'s capacity `n`. -/
def c3005 : Cut2 where
  i := 3005
  ret := 3011
  rs := rs2
  regs := [(.rsp, .ptr 0 8), (.r13, nS)]
  words := frameWords ++ gotWs ++ planBufW
  bounds := frameAl
  labels := labels2
  ro := ro2
  dirty := retD

def c3011 : Cut2 := { c3005 with i := 3011, ret := 3017, regs := [(.rsp, .ptr 0 8)] }
def c3017 : Cut2 := { c3011 with i := 3017, ret := 3023 }

/-- The `RowSet` copied to `2456` (`2448(%rsp)`). -/
def rowCopy : List Write := (List.range 24).map fun k => ⟨0, 2456 + 8 * k, 8, .var (188 + k)⟩

def w1320 : List Write :=
  upd wSeg ([⟨0, 536, 8, .var 187⟩, ⟨0, 184, 8, .var 182⟩, ⟨0, 200, 8, .var 183⟩,
    ⟨0, 584, 8, .var 184⟩, ⟨0, 456, 8, .var 185⟩] ++ rowCopy)

/-- `.LExecuteExecuteOnce_222` (1320): `Ok(Some)`, the `Execution`. -/
def c1320 : Cut2 := { c1230 with i := 1320, ret := 2916 }

/-- The largest count's registers: R9 `bytecode_count`'s buffer, R10 its capacity, R11 its length,
R14 `run.prof`'s buffer, RAX `&unwritten_reads`. -/
def rMax : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.r13, nS), (.r9, .var 183), (.r10, .var 182), (.r11, .var 184),
    (.r14, .var 186), (.rax, .ptr 0 1520)]

/-- 2767: the first count (region 12, at `bytecode_count`'s buffer, ghost 183). -/
def c2767 : Cut2 where
  i := 2767
  ret := 2916
  rs := rs2 ++ [(183, 4)]
  regs := rMax.filter fun q => q.1 != .r10 && q.1 != .r9
  words := w1320
  bounds := frameAl
  aliases := [(.var 183, 12, 0)]
  labels := labels2
  ro := ro2 ++ [12]
  dirty := retD

/-- A loop's counts at index ghost `i`: the window `4 i + 4` into `bytecode_count`'s buffer. -/
def winAt (i : Nat) : List (Sym × Nat × Int) :=
  [(.bin .add .W64 (.var 183) (.bin .mul .W64 (.var i) (.lit 4)), 12, -4),
    (.bin .add .W64 (.bin .mul .W64 (.var i) (.lit 4)) (.var 183), 12, -4)]

/-- Four lanes, ghosts `j` to `j + 3`. -/
def lanesG (j : Nat) : List Sym := (List.range 4).map fun k => .var (j + k)

/-- `.LExecuteExecuteOnce_503` (2805): 32 counts a round (region 12, ghost 260, 128 bytes); RDX the
counts left (240), RDI (241), RSI the rounds' end (242), RCX the index (243), YMM0 to YMM3 the maxima
(244 to 259). -/
def c2805 : Cut2 where
  i := 2805
  ret := 2916
  rs := rs2 ++ [(260, 128)]
  regs := rMax ++ [(.rdx, .var 240), (.rdi, .var 241), (.rsi, .var 242), (.rcx, .var 243),
    (.r8, .lit 4611686018427387903)]
  vregs := [(.mm0, lanesG 244), (.mm1, lanesG 248), (.mm2, lanesG 252), (.mm3, lanesG 256)]
  words := w1320
  bounds := frameAl
  aliases := winAt 243
  labels := labels2
  ro := ro2 ++ [12]
  dirty := retD

/-- `.LExecuteExecuteOnce_507` (2833): 4 counts a round (region 12, ghost 265, 16 bytes); RDI the
rounds' end (261), RSI the index (262), XMM0 the maxima (263, 264). -/
def c2833 : Cut2 where
  i := 2833
  ret := 2916
  rs := rs2 ++ [(265, 16)]
  regs := rMax ++ [(.rdx, .var 240), (.rdi, .var 261), (.rsi, .var 262)]
  vregs := [(.mm0, [.var 263, .var 264])]
  words := w1320
  bounds := frameAl
  aliases := winAt 262
  labels := labels2
  ro := ro2 ++ [12]
  dirty := retD

/-- `.LExecuteExecuteOnce_509` (2846): one count (region 12, ghost 268); RSI the index (266), RCX the
largest so far (267). -/
def c2846 : Cut2 where
  i := 2846
  ret := 2916
  rs := rs2 ++ [(268, 4)]
  regs := rMax ++ [(.rdx, .var 240), (.rsi, .var 266), (.rcx, .var 267)]
  words := w1320
  bounds := frameAl
  aliases := winAt 266
  labels := labels2
  ro := ro2 ++ [12]
  dirty := retD

/-- The first loop's end (2813): YMM0 to YMM3 the maxima (244 to 259), RDX, RDI and RSI the loop's. -/
def c2813 : Cut2 where
  i := 2813
  rs := rs2
  regs := rMax ++ [(.rdx, .var 240), (.rdi, .var 241), (.rsi, .var 242),
    (.r8, .lit 4611686018427387903)]
  vregs := [(.mm0, lanesG 244), (.mm1, lanesG 248), (.mm2, lanesG 252), (.mm3, lanesG 256)]
  words := w1320
  bounds := frameAl
  labels := labels2
  ro := ro2
  dirty := retD

/-- 2816: the four vectors' maxima in YMM0 (269 to 272). -/
def c2816 : Cut2 := { c2813 with i := 2816, vregs := [(.mm0, lanesG 269)] }

/-- 2818: the two halves' maxima in XMM0 (273, 274). -/
def c2818 : Cut2 := { c2813 with i := 2818, vregs := [(.mm0, [.var 273, .var 274])] }

/-- The second loop's end (2838): XMM0 the maxima (263, 264), RDI the rounds' end (261). -/
def c2838 : Cut2 :=
  { c2813 with
    i := 2838
    regs := rMax ++ [(.rdx, .var 240), (.rdi, .var 261)]
    vregs := [(.mm0, [.var 263, .var 264])] }

/-- `.LExecuteExecuteOnce_510` (2854): RCX the largest count (ghost 275), `0` without one. -/
def c2854 : Cut2 :=
  { c2813 with i := 2854, ret := 2916, regs := rMax ++ [(.rcx, .var 275)], vregs := [] }

/-- After the result's writes: the trace's staging (`2640(%rsp)` on) dropped. -/
def wS2 : List Write := outside w1320 2648 2840

/-- After `run.prof`'s `free` (2916), `streams`' (2922, `.LExecuteExecuteOnce_514`). -/
def c2916 : Cut2 :=
  { c1230 with i := 2916, ret := 2922, regs := [(.rsp, .ptr 0 8), (.r13, nS)], words := wS2 }
def c2922 : Cut2 := { c2916 with i := 2922, ret := 0 }

/-- 2930: the links' first group (region 12, at the control bytes, ghost 228, aligned). -/
def c2930 : Cut2 where
  i := 2930
  rs := rs2 ++ [(228, 16)]
  regs := [(.rsp, .ptr 0 8), (.r13, nS), (.rbx, .var 229), (.r14, .var 230), (.r15, .var 228)]
  words := wS2
  bounds := frameAl ++ [alignFact 12 16]
  aliases := [(.var 228, 12, 0)]
  labels := labels2
  ro := ro2 ++ [12]
  dirty := retD

/-- The links' drop: RBX the mask, R14 the items left (233), R15 the group's buckets' end (234),
R12 the next group (235), R13 `free`. -/
def rDrop : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.rbx, .var 229), (.r14, .var 233), (.r15, .var 234), (.r12, .var 235),
    (.r13, .label "free")]

/-- `.LExecuteExecuteOnce_518` (2940): RBP the group's full slots left (236). -/
def c2940 : Cut2 where
  i := 2940
  rs := rs2
  regs := rDrop ++ [(.rbp, .var 236)]
  words := wS2
  bounds := frameAl
  labels := labels2
  ro := ro2
  dirty := retD

/-- `.LExecuteExecuteOnce_519` (2944): the next group (region 12, ghost 235, aligned). -/
def c2944 : Cut2 where
  i := 2944
  rs := rs2 ++ [(235, 16)]
  regs := rDrop
  words := wS2
  bounds := frameAl ++ [alignFact 12 16]
  aliases := [(.var 235, 12, 0)]
  labels := labels2
  ro := ro2 ++ [12]
  dirty := retD

/-- 2956: a full slot's bucket (region 12, ghost 238, 32 bytes ending at RAX, ghost 237). -/
def c2956 : Cut2 where
  i := 2956
  ret := 2961
  rs := rs2 ++ [(238, 32)]
  regs := rDrop ++ [(.rbp, .var 236), (.rax, .var 237)]
  words := wS2
  bounds := frameAl
  aliases := [(.var 237, 12, 32)]
  labels := labels2
  ro := ro2 ++ [12]
  dirty := retD

/-- After the bucket's `Vec`'s `free` (2961). -/
def c2961 : Cut2 := { c2940 with i := 2961 }

/-- `.LExecuteExecuteOnce_522` (2962): the table's `free`. -/
def c2962 : Cut2 :=
  { c2916 with i := 2962, ret := 2974, regs := [(.rsp, .ptr 0 8), (.rbx, .var 229)] }

/-- `.LExecuteExecuteOnce_524` (2974) to 2998: `GPow`'s five buffers. -/
def c2974 : Cut2 := { c2916 with i := 2974, ret := 2980 }
def c2980 : Cut2 := { c2916 with i := 2980, ret := 2986 }
def c2986 : Cut2 := { c2916 with i := 2986, ret := 2992 }
def c2992 : Cut2 := { c2916 with i := 2992, ret := 2998 }
def c2998 : Cut2 := { c2916 with i := 2998, ret := 3005 }

/-- `cuts7`, the maxima's folding (2813, 2816, 2818, 2838) and the counts' join (2854). -/
def cuts8 : List Nat := cuts7 ++ [2813, 2816, 2818, 2838, 2854]

/-- The ranges a leaf writes: the frame and the result. -/
def limE : List (Nat × Nat × Nat) := [(0, 0, frameSize), (1, 0, 296)]

/-- `e` with the ghosts `σ` gives replaced. -/
def substG (σ : List (Nat × Sym)) : Sym → Sym
  | .var j => (σ.lookup j).getD (.var j)
  | .bin o w a b => .bin o w (substG σ a) (substG σ b)
  | .un o w a => .un o w (substG σ a)
  | e => e

/-- An edge's `σ` read off the leaf `S`: ghosts from its registers `rg` and vector lanes `ln`, then
the new regions' bases `base` in terms of them. -/
def σLeaf (S : SState) (rg : List (Nat × Reg64)) (ln : List (Nat × RegMm × Nat) := [])
    (base : List (Nat × Sym) := []) : List (Nat × Sym) :=
  let σ := rg.map (fun q => (q.1, (S.reg q.2).getD (.lit 0))) ++
    ln.map (fun q => (q.1, vlaneAt ((S.vreg q.2.1).getD []) q.2.2))
  σ ++ base.map fun q => (q.1, substG σ q.2)

/-- YMM0 to YMM3's lanes, ghosts `g` on (`c2805`'s). -/
def lanes4G (g : Nat) : List (Nat × RegMm × Nat) :=
  ([.mm0, .mm1, .mm2, .mm3] : List RegMm).zipIdx.flatMap fun q =>
    (List.range 4).map fun j => (g + 4 * q.2 + j, q.1, j)

/-- A loop's window's base at index ghost `i`: `bytecode_count + 4 i + 4`. -/
def winBase (i : Nat) : Sym :=
  .bin .add .W64 (.bin .add .W64 (.var 183) (.bin .mul .W64 (.var i) (.lit 4))) (.lit 4)

end

end ProverX64V3Clmul.Execute.ExecOnce
