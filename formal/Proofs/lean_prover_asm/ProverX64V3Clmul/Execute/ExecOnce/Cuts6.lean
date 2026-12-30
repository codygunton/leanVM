module

public import ProverX64V3Clmul.Execute.ExecOnce.Cuts5

/-!
# `execute_once` (x86-64): the cuts of the marks, the plan's and `Mem`'s assembly (931 to 1192)

After the parts (`ExecOnce.Cuts4`), `Plan::new` marks each list's loop stream (`may_be_loop`: the
list's one stream popped once there with more than 21 entries), then `execute_once` frees `pops` and
`stream_of`, builds `Mem` (`GPow::new`, `memcpy` of `g` into place, `m.ensure(n0 - 1)` by
`Mem::grow`), seeds `m[0]`, `m[1]` with the public input (`m.put`, inline) and starts `Run::new`
(`bytecode_count`'s `calloc(4 n, 1)`) up to `std::env::var("DBG_PROF")` (1192).

The cuts (run P1l to P1s):
- the marks: `c954` (`.LExecuteExecuteOnce_156`, the list, region 12), its hints `c974`
  (`.LExecuteExecuteOnce_161`, the hint's stream id), `c980` (the stream's pops), `c987` (its
  `Stream`), the end `c993` (`.LExecuteExecuteOnce_167`, `pops`' `free`);
- `c1009` (`.LExecuteExecuteOnce_169`, `stream_of`'s `free`), `c1026` (`.LExecuteExecuteOnce_172`,
  `GPow::new`), `c1052` (`memcpy`), `c1070` (`Mem::grow(n0 - 1)`), `c1074`, `c3218` (`Mem::grow(0)`
  when `used = 0`, `.LExecuteExecuteOnce_566`);
- `m.put(0, pi[0])`: `c1076` (`.LExecuteExecuteOnce_175`, `pages`' first slot), `c1081` (page 0);
  `m.put(1, pi[1])`: `c1104` (`.LExecuteExecuteOnce_181`), `c3219`/`c3224` (`Mem::grow(1)`,
  `.LExecuteExecuteOnce_567`), `c1110` (`.LExecuteExecuteOnce_182`), `c1117` (page 0);
- `Run::new`: `c1137` (`.LExecuteExecuteOnce_188`), `calloc`'s return `c1145`, `c1153`
  (`.LExecuteExecuteOnce_192`), whose walk reaches `std::env::var`'s call (1192).

`m.put`'s conflict (3083, 3105) and spread (3229, 3252) blocks are leaves of `c1081` and `c1117` this
range stops at (`Mem::conflict`'s error, `Mem::spread`): `pages` is fresh (`Mem::grow`), so a cell's
state is `0` there, which their step proofs show.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

def evEnd : Sym := .bin .add .W64 (.bin .shl .W64 (.var 45) (.lit 5)) (.var 34)

def anon208 : Label := ".Lanon.fa7bb112913a791c48da4d7d7df50f96.208"

def anon209 : Label := ".Lanon.fa7bb112913a791c48da4d7d7df50f96.209"

def r954 : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.r8, .var 101), (.rcx, evEnd), (.rsi, .var 61), (.r10, .lit 4294967295),
    (.rdx, .label anon208), (.r9, .label anon209), (.r12, .var 66), (.r15, .var 70)]

def w954 : List Write := upd w893 [⟨0, 192, 8, .var 57⟩]

/-- `.LExecuteExecuteOnce_156` (954): list `r8` (region 12, ghost 101, 32 bytes). -/
def c954 : Cut2 where
  i := 954
  ret := 3039
  rs := rs2 ++ [(101, 32)]
  regs := r954 ++ [(.r13, nS)]
  words := w954
  bounds := frameAl
  aliases := [(.var 101, 12, 0)]
  labels := labels2
  ro := ro2
  dirty := lim0
  born := [12]

def r974 : List (Reg64 × Sym) :=
  r954 ++ [(.rbx, .var 102), (.r14, .var 103), (.r11, .var 104), (.rax, .lit 4294967295)]

/-- `.LExecuteExecuteOnce_161` (974): the list's hint `r14 / 4`, its stream slot (region 13, ghost
105). -/
def c974 : Cut2 where
  i := 974
  ret := 3370
  rs := rs2 ++ [(101, 32), (105, 4)]
  regs := r974
  words := w954
  bounds := frameAl
  aliases := [(.var 101, 12, 0)] ++ both (.var 102) (.var 103) 13
  labels := labels2
  ro := ro2 ++ [13]
  dirty := lim0
  born := [12, 13]

/-- 980: the stream `rdi` (ghost 106) below `pops`' length, its count (region 13, ghost 107). -/
def c980 : Cut2 where
  i := 980
  ret := 3370
  rs := rs2 ++ [(101, 32), (107, 8)]
  regs := r974 ++ [(.rdi, .var 106)]
  words := w954
  bounds := frameAl
  aliases := [(.var 101, 12, 0)] ++ both (.var 60) (.bin .mul .W64 (.var 106) (.lit 8)) 13
  labels := labels2
  ro := ro2 ++ [13]
  dirty := lim0
  born := [12, 13]

/-- 987: the stream below `streams`' length, its `Stream` (region 13, ghost 108, 40 bytes), R13
`5 rdi` (ghost 109). -/
def c987 : Cut2 where
  i := 987
  rs := rs2 ++ [(101, 32), (108, 40)]
  regs := r974 ++ [(.rdi, .var 106), (.r13, .var 109), (.rbp, .var 57)]
  words := w954
  bounds := frameAl
  aliases := [(.var 101, 12, 0)] ++ both (.var 57) (.bin .mul .W64 (.var 109) (.lit 8)) 13
  labels := labels2
  ro := ro2 ++ [13]
  dirty := lim0
  born := [12, 13]

/-- `.LExecuteExecuteOnce_167` (993): the marks set. -/
def c993 : Cut2 where
  i := 993
  ret := 1009
  rs := rs2
  regs := [(.rsp, .ptr 0 8), (.r13, nS)]
  words := w954
  bounds := frameAl
  labels := labels2
  ro := ro2
  dirty := lim0

/-- After the pops' `free` (1009): the plan's lists moved: the events' `Vec` at `1496`,
`hint_streams` at `472`, `streams`' capacity at `432`. -/
def w1009 : List Write :=
  upd w954 [⟨0, 1512, 8, .var 45⟩, ⟨0, 1496, 8, .var 35⟩, ⟨0, 1504, 8, .var 34⟩, ⟨0, 472, 8, .var 69⟩,
    ⟨0, 480, 8, .var 70⟩, ⟨0, 488, 8, .var 66⟩, ⟨0, 432, 8, .var 56⟩]

/-- `.LExecuteExecuteOnce_169` (1009). -/
def c1009 : Cut2 where
  i := 1009
  ret := 1026
  rs := rs2
  regs := [(.rsp, .ptr 0 8), (.r13, nS)]
  words := w1009
  bounds := frameAl
  labels := labels2
  ro := ro2
  dirty := lim0

/-- `.LExecuteExecuteOnce_172` (1026): R12 the program, RBX `n0 = max(main_frame, 2)` (ghost 36). -/
def c1026 : Cut2 where
  i := 1026
  ret := 1052
  rs := rs2
  regs := [(.rsp, .ptr 0 8), (.r13, nS), (.r12, .ptr 2 0), (.rbx, .var 36)]
  words := w1009
  bounds := frameAl
  labels := labels2
  ro := ro2
  dirty := lim0

/-- The plan (`Plan`, at `600`): `at` (`n`, the index table, `n`), the lists, `hint_streams`, the
program, `printing`; `streams`' place emptied (216). -/
def planW : List Write :=
  [⟨0, 600, 8, nS⟩, ⟨0, 608, 8, .var 32⟩, ⟨0, 616, 8, nS⟩, ⟨0, 624, 8, .var 35⟩, ⟨0, 632, 8, .var 34⟩,
    ⟨0, 640, 8, .var 45⟩, ⟨0, 648, 8, .var 69⟩, ⟨0, 656, 8, .var 70⟩, ⟨0, 664, 8, .var 66⟩,
    ⟨0, 672, 8, .ptr 2 0⟩, ⟨0, 216, 8, .lit 0⟩, ⟨0, 224, 8, .lit 8⟩, ⟨0, 232, 8, .lit 0⟩]

/-- Words outside `[lo, hi)` of the frame. -/
def outside (ws : List Write) (lo hi : Nat) : List Write :=
  ws.filter fun w => !(w.r == 0 && lo < w.off + w.n && w.off < hi)

def w1052 : List Write := outside (upd w1009 planW) 808 1456

/-- After `GPow::new` (1052): `g` at `808` (648 bytes, the callee's). -/
def c1052 : Cut2 where
  i := 1052
  ret := 1070
  rs := rs2
  regs := [(.rsp, .ptr 0 8), (.r13, nS), (.r12, .ptr 2 0), (.rbx, .var 36)]
  words := w1052
  bounds := frameAl
  labels := labels2
  ro := ro2
  dirty := lim0

/-- `Mem`'s fields at `1496` but `g`: `pages` (0, 8, 0), `unwritten_reads` (0, 4, 0), `links`, the
program, `used`, `counts`. -/
def memW : List Write :=
  [⟨0, 1496, 8, .lit 0⟩, ⟨0, 1504, 8, .lit 8⟩, ⟨0, 1512, 8, .lit 0⟩, ⟨0, 1520, 8, .lit 0⟩,
    ⟨0, 1528, 8, .lit 4⟩, ⟨0, 1536, 8, .lit 0⟩, ⟨0, 2192, 8, .label anon14⟩, ⟨0, 2200, 8, .lit 0⟩,
    ⟨0, 2208, 8, .lit 0⟩, ⟨0, 2216, 8, .lit 0⟩, ⟨0, 2224, 8, .ptr 2 0⟩, ⟨0, 2232, 8, .lit 0⟩,
    ⟨0, 2240, 8, .lit 0⟩, ⟨0, 2256, 8, .lit 0⟩]

def w1070 : List Write := outside (upd w1052 memW) 1544 2192

/-- After `memcpy` (1070): `Mem` assembled at `1496`. -/
def c1070 : Cut2 where
  i := 1070
  ret := 1074
  rs := rs2
  regs := [(.rsp, .ptr 0 8), (.r13, nS), (.r12, .ptr 2 0), (.rbx, .var 36)]
  words := w1070
  bounds := frameAl
  labels := labels2
  ro := ro2
  dirty := lim0

/-- Past `Mem::grow`: `Mem` the callee's. -/
def w1074 : List Write := outside w1070 1496 2264 ++ [⟨0, 1504, 8, .var 170⟩]

/-- After `Mem::grow(n0 - 1)` (1074). -/
def c1074 : Cut2 where
  i := 1074
  ret := 3218
  rs := rs2
  regs := [(.rsp, .ptr 0 8), (.r13, nS)]
  words := w1074
  bounds := frameAl
  labels := labels2
  ro := ro2
  dirty := lim0

def c3218 : Cut2 := { c1074 with i := 3218, ret := 0 }

/-- `.LExecuteExecuteOnce_175` (1076): `m.put(0, pi[0])`; `pages`' first slot (region 12, ghost 170). -/
def c1076 : Cut2 :=
  { c1074 with
    i := 1076
    ret := 0
    rs := rs2 ++ [(170, 8)]
    aliases := [(.var 170, 12, 0)]
    ro := ro2 ++ [12]
    born := [12] }

/-- 1081: page `0` (region 12, ghost 163, its first two cells). -/
def c1081 : Cut2 where
  i := 1081
  rs := rs2 ++ [(163, 64)]
  regs := [(.rsp, .ptr 0 8), (.r13, nS), (.rax, .var 163)]
  words := w1074
  bounds := frameAl
  aliases := [(.var 163, 12, 0)]
  labels := labels2
  ro := ro2
  dirty := lim0
  born := [12]

/-- `pi[1]`'s words (ghosts 164 to 166). -/
def pi1R : List (Reg64 × Sym) := [(.r15, .var 164), (.r14, .var 165), (.rbx, .var 166)]

/-- `.LExecuteExecuteOnce_181` (1104): `m.put(1, pi[1])`, RCX the public input. -/
def c1104 : Cut2 where
  i := 1104
  rs := rs2
  regs := [(.rsp, .ptr 0 8), (.r13, nS), (.rcx, .ptr 3 0)]
  words := w1074
  bounds := frameAl
  labels := labels2
  ro := ro2
  dirty := lim0

/-- `.LExecuteExecuteOnce_567` (3219): `Mem::grow(1)`. -/
def c3219 : Cut2 where
  i := 3219
  ret := 3224
  rs := rs2
  regs := [(.rsp, .ptr 0 8), (.r13, nS)] ++ pi1R
  words := w1074
  bounds := frameAl
  labels := labels2
  ro := ro2
  dirty := lim0

def c3224 : Cut2 := { c3219 with i := 3224, ret := 0 }

/-- `.LExecuteExecuteOnce_182` (1110). -/
def c1110 : Cut2 :=
  { c3219 with
    i := 1110
    ret := 0
    rs := rs2 ++ [(170, 8)]
    aliases := [(.var 170, 12, 0)]
    ro := ro2 ++ [12]
    born := [12] }

/-- 1117: page `0` (region 12, ghost 167). -/
def c1117 : Cut2 where
  i := 1117
  rs := rs2 ++ [(167, 64)]
  regs := [(.rsp, .ptr 0 8), (.r13, nS), (.rax, .var 167), (.rdx, addc (.var 167) 32)] ++ pi1R
  words := upd w1074 [⟨0, 208, 8, .ptr 3 24⟩]
  bounds := frameAl
  aliases := [(.var 167, 12, 0)]
  labels := labels2
  ro := ro2
  dirty := lim0
  born := [12]

/-- `.LExecuteExecuteOnce_188` (1137): `Run::new`'s `bytecode_count`. -/
def c1137 : Cut2 where
  i := 1137
  ret := 1145
  rs := rs2
  regs := [(.rsp, .ptr 0 8), (.r13, nS)]
  words := upd w1074 [⟨0, 208, 8, .ptr 3 24⟩]
  bounds := frameAl
  labels := labels2
  ro := ro2
  dirty := lim0

/-- After `calloc(4 n, 1)` (1145): its result (168). -/
def c1145 : Cut2 where
  i := 1145
  ret := 1150
  rs := rs2
  regs := [(.rsp, .ptr 0 8), (.r13, nS), (.rax, .var 168), (.rbx, n4S)]
  words := upd w1074 [⟨0, 208, 8, .ptr 3 24⟩]
  bounds := frameAl
  labels := labels2
  ro := ro2
  dirty := lim0

/-- `.LExecuteExecuteOnce_192` (1153): `bytecode_count`'s buffer RAX (168); its walk reaches
`std::env::var`'s call (1192, `DBG_PROF`). -/
def c1153 : Cut2 where
  i := 1153
  ret := 1193
  rs := rs2
  regs := [(.rsp, .ptr 0 8), (.r13, nS), (.rax, .var 168)]
  words := upd w1074 [⟨0, 208, 8, .ptr 3 24⟩]
  bounds := frameAl
  labels := labels2
  ro := ro2
  dirty := lim0

end

end ProverX64V3Clmul.Execute.ExecOnce
