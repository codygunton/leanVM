module

public import ProverX64V3Clmul.Execute.ExecOnce.Cuts

/-!
# `execute_once` (x86-64): the cuts of part P1's first buffers (82 to 134)

Part P1 starts at `ok` (82, `.LBB475_11`, `ok.ret = 95`): `Plan::new`'s first two buffers.

- `ok` (82): `n`, the program's ops' length (the word at `16`, ghost 31); `n = 0` goes to `sz` with
  the dangling pointer `4` (ghost 32), else `calloc(4 n, 1)` (94);
- `calRet` (95): after `calloc`, its result (RAX, ghost 32); null goes to `handle_error(4, 4 n)`
  (100), an allocation failure's stop; else `sz`;
- `sz` (104, `.LExecuteExecuteOnce_15`): the index table at frame offset `424` (ghost 32); `h`, the
  hint map's items (the word at `96`, ghost 33); `h >> 59 ≠ 0` or `32 h > isize::MAX - 7` goes to
  `handle_error(0, _)` (119, capacity overflow), dead (`32 h ≤ 2^63 - 8`), else `mal`;
- `mal` (121, `.LExecuteExecuteOnce_18`): RSI `32 h`; `h = 0` goes to `hloop` with the dangling
  pointer `8` (ghost 34) and capacity `0` (ghost 35), else `malloc(32 h)` (126);
- `malRet` (127): after `malloc`, its result (RAX, ghost 34); null goes to `.LExecuteExecuteOnce_603`
  and `handle_error(8, 32 h)` (119), an allocation failure's stop; else `hloop`, capacity `h`;
- `hloop` (134, `.LExecuteExecuteOnce_22`): the events' `Vec`'s capacity (RCX, ghost 35) and buffer (RAX,
  ghost 34): the hint map's loop.

Every cut keeps R12 `4 n`, R13 `n`, R14 the program and R15 `max(main_frame, 2)` (ghost 36, the
clamp the code forms), all callee-saved across the calls. Each cut's `ret` is the directive after the one
call its walk reaches (a `handle_error` stop's included).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- `n`, the ops' length (ghost 31). -/
def nS : Sym := .var 31

/-- `4 n`, as `lea (,%r13,4)` forms it. -/
def n4S : Sym := .bin .mul .W64 (.var 31) (.lit 4)

/-- `max(main_frame, 2)` in `u32`, as `cmp $3; mov $2; cmovae` forms it: ghost 36 from `ok` on (a
cut's registers are over ghosts and region pointers, which an `ite` is not). -/
def clampS : Sym :=
  .ite (.not (.cmp .ult .W32 (.var 30) (.lit 3))) (.un .trunc .W32 (.var 30)) (.lit 2)

/-- `h`, the hint map's items (ghost 33). -/
def hS : Sym := .var 33

/-- `32 h`, as `shl $5` forms it. -/
def h32S : Sym := .bin .shl .W64 (.var 33) (.lit 5)

/-- The words of `ok`: the frame, the spills, the GOT slots. -/
def okWords : List Write := frameWords ++ argSpills ++ gotWs

/-- And the index table's pointer at frame offset `424` (ghost 32). -/
def idxWords : List Write := okWords ++ [⟨0, 424, 8, .var 32⟩]

/-- The registers every P1 cut keeps. -/
def keepRegs : List (Reg64 × Sym) := [(.r12, n4S), (.r13, nS), (.r14, .ptr 2 0), (.r15, .var 36)]

/-- After `calloc` (95): its result (ghost 32). -/
def calRet : Cut2 where
  i := 95
  ret := 101
  rs := baseRs
  regs := (.rsp, .ptr 0 8) :: (.rax, .var 32) :: keepRegs
  words := okWords
  labels := baseLabels
  ro := baseRo
  dirty := [(0, 0, frameSize)]

/-- `.LExecuteExecuteOnce_15` (104): the index table stored. -/
def sz : Cut2 where
  i := 104
  ret := 120
  rs := baseRs
  regs := (.rsp, .ptr 0 8) :: keepRegs
  words := idxWords
  labels := baseLabels
  ro := baseRo
  dirty := [(0, 0, frameSize)]

/-- `.LExecuteExecuteOnce_18` (121): `32 h` fits. -/
def mal : Cut2 where
  i := 121
  ret := 127
  rs := baseRs
  regs := (.rsp, .ptr 0 8) :: (.rsi, h32S) :: (.rbp, hS) :: keepRegs
  words := idxWords
  labels := baseLabels
  ro := baseRo
  dirty := [(0, 0, frameSize)]

/-- After `malloc(32 h)` (127): its result (ghost 34). -/
def malRet : Cut2 where
  i := 127
  ret := 120
  rs := baseRs
  regs := (.rsp, .ptr 0 8) :: (.rax, .var 34) :: (.rbp, hS) :: keepRegs
  words := idxWords
  labels := baseLabels
  ro := baseRo
  dirty := [(0, 0, frameSize)]

/-- `.LExecuteExecuteOnce_22` (134): the events' buffer (ghost 34) and capacity (ghost 35). -/
def hloop : Cut2 where
  i := 134
  rs := baseRs
  regs := (.rsp, .ptr 0 8) :: (.rax, .var 34) :: (.rcx, .var 35) :: (.rbp, hS) :: keepRegs
  words := idxWords
  labels := baseLabels
  ro := baseRo
  dirty := [(0, 0, frameSize)]

/-- The cuts of P1's first buffers. -/
def cuts1 : List Nat := [95, 104, 121, 127, 134]

end

end ProverX64V3Clmul.Execute.ExecOnce
