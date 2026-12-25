module

public import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteExecuteOnce

/-!
# `execute_once` (x86-64): the cuts of its entry (part P0)

`cpu::execute::execute_once(res, program, witness, len, public_input, keccak_steps)` (RDI, RSI, RDX,
RCX, R8, R9; `execute.rs:818`), ingested as `ProverX64V3Clmul.Execute.ExecuteExecuteOnce` (3907
directives, 459 blocks). Part P0 is its entry: the main frame's test against `MAX_CELLS`
(`OutOfMemory`) and the test that no witness stream is given twice (`Witness`), each error built by
`ExecError::new` into the result one word in (`Err`'s niche `-2` at the result's first word), then
the return.

Region 0 is the frame: a callee's return slot (offset 0; a body offset `x` from RSP is frame offset
`x + 8`), 2840 bytes of locals, six pushes, the return address at `2896`. Region 1
is the result (RDI, 296 bytes), 2 the `Program` (RSI, 216 bytes, read-only), 3 the public input (R8,
48 bytes, read-only), 4 the Keccak steps' `Vec` (R9, 24 bytes); 5 to 9 the GOT slots of `malloc`,
`calloc`, `free`, `memcpy` and `bcmp`. The witness (RDX, RCX entries of 48 bytes: a name `String`,
then its entries' `Vec`) is reached through windows of one entry each.

The ghosts past the entry's (0 to 17, then 18 to 22 the GOT slots): 23 `i`, the stream tested (from
`1`), 24 `48 i` (R15), 25 the base of entry `i` (`witness + 48 i`), 26 `48 j` (RBP, the earlier
stream compared), 27 the base of entry `j`, 28 `i`'s name's length, 29 the fault's tag (or `bcmp`'s
result), 30 `main_frame`. The cuts:

- `entry` (0): `main_frame ≥ MAX_CELLS` goes to `oom` (3046), `len < 2` to `ok` (82), else to `headI`;
- `headI` (35, `.LBB475_4`): stream `i`, `i < len` (else `slice_index_fail` at 2790, dead);
- `headJ` (52, `.LBB475_7`): stream `j < i` against `i`: lengths, then `bcmp` (58);
- `cmp` (59): after `bcmp`; equal names go to `format_inner` (71);
- `fmt` (72): after `format_inner`, the fault `Witness` (tag `5`) at `1488`;
- `errNew` (77, `.LBB475_10`): `ExecError::new(res + 8, program, 0, &fault)` (79);
- `errRet` (80): after it, `-2` at the result, then the return (`.LBB475_541`, 3023);
- `ret` (3023, `.LBB475_541`): the epilogue and `ret`, the join of every exit;
- `ok` (82, `.LBB475_11`): no stream given twice: part P1 (`ExecOnce.Cuts1`; its call returns to 95).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The frame's size below the entry's RSP. -/
abbrev frameSize : Nat := 2896

/-- The GOT slots `execute_once` calls through. -/
def gotSyms : List Label := ["malloc", "calloc", "free", "memcpy", "bcmp"]

/-- The entry's argument regions: the result, the program, the public input, the `Vec`. -/
def argRs : List (Nat × Nat) :=
  [(Reg64.rdi.idx, 296), (Reg64.rsi.idx, 216), (Reg64.r8.idx, 48), (Reg64.r9.idx, 24)]

/-- The read-only regions every cut has: the program, the public input, the GOT slots. -/
def baseRo : List Nat := [2, 3] ++ gotRo 4 gotSyms.length

/-- The entry. -/
def entry : Cut2 :=
  Cut2.entry frameSize argRs (gotLabs gotSyms) (gotWords 4 gotSyms) 0 baseRo

/-- The regions every cut has: the frame, the arguments, the GOT slots. -/
def baseRs : List (Nat × Nat) :=
  [(17, frameSize + 8), (Reg64.rdi.idx, 296), (Reg64.rsi.idx, 216), (Reg64.r8.idx, 48),
    (Reg64.r9.idx, 24), (18, 8), (19, 8), (20, 8), (21, 8), (22, 8)]

/-- The GOT slots' label regions. -/
def baseLabels : List (Label × Nat) := (gotLabs gotSyms).mapIdx fun j q => (q.1, 5 + j)

/-- The frame's words: the return address and the six pushed registers. -/
def frameWords : List Write :=
  [⟨0, 2896, 8, .var 16⟩, ⟨0, 2888, 8, .var Reg64.rbp.idx⟩, ⟨0, 2880, 8, .var Reg64.r15.idx⟩,
    ⟨0, 2872, 8, .var Reg64.r14.idx⟩, ⟨0, 2864, 8, .var Reg64.r13.idx⟩,
    ⟨0, 2856, 8, .var Reg64.r12.idx⟩, ⟨0, 2848, 8, .var Reg64.rbx.idx⟩]

/-- The GOT slots' words. -/
def gotWs : List Write := gotWords 4 gotSyms

/-- `main_frame`, the program's `u32` at `120` (ghost 30). -/
def mainFrameS : Sym := .var 30

/-- The spills of the entry past its first test: `main_frame`, the witness's pointer, the public
input, the `Vec`, the program, the result, the witness's length. -/
def argSpills : List Write :=
  [⟨0, 560, 8, mainFrameS⟩, ⟨0, 192, 8, .var Reg64.rdx.idx⟩, ⟨0, 208, 8, .ptr 3 0⟩,
    ⟨0, 688, 8, .ptr 4 0⟩, ⟨0, 568, 8, .ptr 2 0⟩, ⟨0, 400, 8, .ptr 1 0⟩,
    ⟨0, 448, 8, .var Reg64.rcx.idx⟩]

/-- `len + 1`, the outer loop's bound (spilled at `8`). -/
def lenSucc : Sym := .bin .add .W64 (.var Reg64.rcx.idx) (.lit 1)

/-- The words of the given-twice loops. -/
def loopWords : List Write := frameWords ++ argSpills ++ [⟨0, 16, 8, lenSucc⟩] ++ gotWs

/-- The registers of the loops: RSP, `bcmp`'s address, the witness. -/
def loopRegs : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.r12, .label "bcmp"), (.r13, .var Reg64.rdx.idx)]

/-- An entry's window: 48 bytes from its base. -/
def winRs (w : Nat) : List (Nat × Nat) := [(w, 48)]

/-- `48 i` as the code forms it: `16 i + 2 (16 i)`. -/
def iOff : Sym :=
  .bin .add .W64 (.bin .shl .W64 (.var 23) (.lit 4))
    (.bin .mul .W64 (.bin .shl .W64 (.var 23) (.lit 4)) (.lit 2))

/-- Entry `i`'s base, `witness + 48 i`, region 10. -/
def iAlias : Sym × Nat × Int := (.bin .add .W64 (.var Reg64.rdx.idx) iOff, 10, 0)

/-- `.LBB475_4`: stream `i` (ghost 23), R15 `48 i` (ghost 24); entry `i`'s window (region 10,
ghost 25), read-only. -/
def headI : Cut2 where
  i := 35
  rs := baseRs ++ winRs 25
  regs := (.rax, .var 23) :: (.r15, .var 24) :: loopRegs
  words := loopWords
  aliases := [iAlias]
  labels := baseLabels
  ro := baseRo ++ [10]
  dirty := [(0, 0, frameSize)]

/-- `i + 1` and `i`, spilled at `32` and `16`. -/
def iSpills : List Write :=
  [⟨0, 40, 8, .bin .add .W64 (.var 23) (.lit 1)⟩, ⟨0, 24, 8, .var 23⟩]

/-- `.LBB475_7`: stream `j` at byte offset ghost 26 against stream `i`; entry `i`'s window (region
10, ghost 25) and entry `j`'s (region 11, ghost 27), read-only. -/
def headJ : Cut2 where
  i := 52
  ret := 59
  rs := baseRs ++ winRs 25 ++ winRs 27
  regs := (.r15, .var 24) :: (.rbx, iOff) :: (.r14, .var 28) :: (.rbp, .var 26) :: loopRegs
  words := loopWords ++ iSpills
  aliases := [iAlias, (.bin .add .W64 (.var Reg64.rdx.idx) (.var 26), 11, 0)]
  labels := baseLabels
  ro := baseRo ++ [10, 11]
  dirty := [(0, 0, frameSize)]

/-- After `bcmp`: EAX its result (ghost 29). -/
def cmp : Cut2 where
  i := 59
  ret := 72
  rs := baseRs ++ winRs 25 ++ winRs 27
  regs := (.rax, .var 29) :: (.r15, .var 24) :: (.rbx, iOff) :: (.r14, .var 28) ::
    (.rbp, .var 26) :: loopRegs
  words := loopWords ++ iSpills
  aliases := headJ.aliases
  labels := baseLabels
  ro := baseRo ++ [10, 11]
  dirty := [(0, 0, frameSize)]

/-- After `format_inner`: the message's `String` at `1496` (written by the callee). -/
def fmt : Cut2 where
  i := 72
  rs := baseRs
  regs := [(.rsp, .ptr 0 8)]
  words := frameWords ++ argSpills ++ gotWs
  labels := baseLabels
  ro := baseRo
  dirty := [(0, 0, frameSize)]

/-- `.LBB475_10`: `ExecError::new`'s arguments but EDX: the error one word into the result (RDI),
RBX the result, RCX the fault at `1488` (its tag, ghost 29, at `1488`), RSI the program. -/
def errNew : Cut2 where
  i := 77
  ret := 80
  rs := baseRs
  regs := [(.rsp, .ptr 0 8), (.rdi, .ptr 1 8), (.rbx, .ptr 1 0), (.rcx, .ptr 0 1496),
    (.rsi, .ptr 2 0)]
  words := frameWords ++ [⟨0, 1496, 4, .var 29⟩] ++ gotWs
  labels := baseLabels
  ro := baseRo
  dirty := [(0, 0, frameSize)]

/-- After `ExecError::new`: RBX the result; the error written one word in. -/
def errRet : Cut2 where
  i := 80
  rs := baseRs
  regs := [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)]
  words := frameWords ++ gotWs
  labels := baseLabels
  ro := baseRo
  dirty := [(0, 0, frameSize), (1, 8, 296)]

/-- `.LBB475_11`: no stream given twice; the spills. Its walk (part P1, `ExecOnce.Cuts1`) reaches
`calloc`'s call, which returns to `95`. -/
def ok : Cut2 where
  i := 82
  ret := 95
  rs := baseRs
  regs := [(.rsp, .ptr 0 8)]
  words := frameWords ++ argSpills ++ gotWs
  labels := baseLabels
  ro := baseRo
  dirty := [(0, 0, frameSize)]

/-- `.LBB475_541` (3023): the return, every exit's join. RSP 8 into the frame; the result and the
`Vec` among the dirty ranges. -/
def ret : Cut2 where
  i := 3023
  rs := baseRs
  regs := [(.rsp, .ptr 0 8)]
  words := frameWords ++ gotWs
  labels := baseLabels
  ro := baseRo
  dirty := [(0, 0, frameSize), (1, 0, 296), (4, 0, 24)]

/-- P0's cuts: the cuts above, the dead `slice_index_fail` (2790) and the return (3023). -/
def cuts0 : List Nat := [35, 52, 59, 72, 77, 80, 82, 2790, 3023]

end

end ProverX64V3Clmul.Execute.ExecOnce
