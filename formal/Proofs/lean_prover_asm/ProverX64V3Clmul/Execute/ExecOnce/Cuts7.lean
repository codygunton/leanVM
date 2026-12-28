module

public import ProverX64V3Clmul.Execute.ExecOnce.Cuts6

/-!
# `execute_once` (x86-64): the cuts after `DBG_PROF`'s lookup (1193 to 1216)

After `std::env::var::inner("DBG_PROF")` (1192, `ExecOnce.Cuts6`'s `c1153`) `execute_once` tests the
result (its tag word at `216`, its second word at `224`), reads its `segments` flag (the stack
argument at `2904`), and goes on without the profile. `EnvVarDbgProfSpec` gives
`Err(VarError::NotPresent)`: the tag `1` (ghost 171), the second word `2 ^ 63` (ghost 172). Each word
is in region `0` at `o(%rsp) + 8`.

- `c1193`: the lookup's return;
- `c1202` (`.LExecuteExecuteOnce_199`): the tag is not `0`; the stack argument `segments` (region 12,
  ghost 174, its byte), R15 the tag;
- `c1216` (`.LExecuteExecuteOnce_202`): nothing to free; RBP the flag (ghost 175).

Dead stops, without a cut (`ExecOnce.EnvStep`): 1291 (the `je` at 1195) and 1305
(`.LExecuteExecuteOnce_219`, the `je` at 1209), the profile's (the tag is `1`); 1213
(`.LExecuteExecuteOnce_201`, the `jle` at 1212 not taken), a `NotUnicode` value's `free` (the second
word's sign is set); 1346, the profile's report (`run.prof` is `None`).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The `Run` fields `c1153`'s walk writes (`explore-execonce-p1t.txt`, `L1153 [0]`): `run.prof`
(`None`, `-1`) and the counters, `bytecode_count` (ghost 168), `n`. -/
def runW : List Write :=
  [⟨0, 1048, 8, .lit 18446744073709551615⟩] ++
  ([1040, 1032, 1016, 1008, 1000, 984, 976, 968, 952, 944, 936, 920, 912, 904, 888, 880, 872, 856, 1072].map
    fun o => (⟨0, o, 8, .lit 0⟩ : Write)) ++
  ([1024, 992, 960, 928, 896, 864].map fun o => (⟨0, o, 8, .lit 8⟩ : Write)) ++
  [⟨0, 848, 8, .var 31⟩, ⟨0, 840, 8, .var 168⟩, ⟨0, 832, 8, .var 31⟩, ⟨0, 824, 8, .var 58⟩,
    ⟨0, 816, 8, .var 57⟩, ⟨0, 808, 8, .var 56⟩,
    ⟨0, 1080, 4, .lit 0⟩, ⟨0, 1084, 4, .lit 0⟩, ⟨0, 1088, 4, .un .trunc .W32 (.var 30)⟩]

/-- After `std::env::var::inner("DBG_PROF")` (1193): the result's tag (ghost 171) and second word
(ghost 172), its memory results. -/
def c1193 : Cut2 where
  i := 1193
  rs := rs2
  regs := [(.rsp, .ptr 0 8), (.r13, nS)]
  words := upd (outside (upd c1153.words runW) 216 248)
    [⟨0, 216, 8, .var 171⟩, ⟨0, 224, 8, .var 172⟩]
  bounds := frameAl
  labels := labels2
  ro := ro2
  dirty := lim0

/-- `.LExecuteExecuteOnce_199` (1202): the stack argument `segments` (region 12, ghost 174, one
byte at `2904`, read-only), R14 `run.prof`'s `None`, R15 the tag. -/
def c1202 : Cut2 where
  i := 1202
  rs := rs2 ++ [(174, 1)]
  regs := [(.rsp, .ptr 0 8), (.r13, nS), (.r14, .lit 18446744073709551615), (.r15, .var 171)]
  words := c1193.words
  bounds := frameAl
  aliases := [(.ptr 0 2904, 12, 0)]
  labels := labels2
  ro := ro2 ++ [12]
  dirty := lim0

/-- `n` stored at `1064`, beside `run.prof` (`None`, `1048`). -/
def w1216 : List Write := upd c1193.words [⟨0, 1064, 8, nS⟩]

/-- `.LExecuteExecuteOnce_202` (1216): RBP the flag (ghost 175), R14 `keccak_steps`. Its walk
reaches `segments::run`'s call, which returns to 1230. -/
def c1216 : Cut2 where
  i := 1216
  ret := 1230
  rs := rs2
  regs := [(.rsp, .ptr 0 8), (.r13, nS), (.r14, .ptr 4 0), (.rbp, .var 175)]
  words := w1216
  bounds := frameAl
  labels := labels2
  ro := ro2
  dirty := lim0

/-- The cuts to the return: `cuts4`, the ones from the lookup on, the dead stops (1213, 1291, 1305,
1346) and `ExecOnce.Cuts`' `ret` (3023). -/
def cuts7 : List Nat :=
  cuts4 ++ [1193, 1202, 1213, 1216, 1230, 1241, 1250, 1273, 1279, 1283, 1287, 1290, 1291, 1305,
    1320, 1346, 2767, 2805, 2833, 2846, 2916, 2922, 2930, 2940, 2944, 2956, 2961, 2962, 2974, 2980,
    2986, 2992, 2998, 3005, 3011, 3017, 3023]

/-! ## The guards' conditions -/

/-- The `je`s at 1195 and 1209: the lookup's tag is `0` (`Ok`, the profile on). -/
def tagZero : SBool := .cmp .eq .W64 (.bin .and .W64 (.var 171) (.var 171)) (.lit 0)

/-- The `jle` at 1212: the lookup's second word is not positive (`NotPresent`'s niche; a
`NotUnicode` value's capacity is freed when positive). -/
def nicheLe : SBool :=
  .or (.not (.beq (.msb .W64 (.bin .and .W64 (.var 172) (.var 172))) (.lit false)))
    (.cmp .eq .W64 (.bin .and .W64 (.var 172) (.var 172)) (.lit 0))

/-- The test before the profile's report (1346): `run.prof`'s first word (ghost 185) is `None`'s. -/
def profNone : SBool := .cmp .eq .W64 (.var 185) (.lit 18446744073709551615)

/-! ## The edges' data -/

/-- The frame's ranges the code writes from `c1153` to `c1216`: a call's return address, the
lookup's result, the `Run`. -/
def envW : List (Nat × Nat) := [(0, 8), (216, 248), (808, 1096)]

/-- `envW` as ranges of region `0`. -/
def envLim : List (Nat × Nat × Nat) := envW.map fun q => (0, q.1, q.2)

/-- The lookup's memory results: the tag and the second word. -/
def envRes : List (Nat × Nat × Nat) := [(0, 216, 171), (0, 224, 172)]

/-- `c1202`'s window's base, the stack argument. -/
def σArg : List (Nat × Sym) := [(174, .ptr 0 2904)]

/-- The flag, zero-extended from its byte. -/
def σFlag : List (Nat × Sym) := [(175, .un (.zext .W8) .W32 (.load 12 0 1))]

end

end ProverX64V3Clmul.Execute.ExecOnce
