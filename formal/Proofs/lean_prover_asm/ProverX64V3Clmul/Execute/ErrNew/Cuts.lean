module

public import Elf.X64.Sym.Cfg.Got
public meta import Elf.X64.Sym.Cfg.Got
public import ProverX64V3Clmul.Execute.SegWalk.Callees
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecErrorNew
public meta import Bridge.ProverX64V3Clmul.Code.Execute.ExecErrorNew

/-!
# `ExecError::new`'s cuts (x86-64)

`ExecError::new(out, program, pc, &fault)` (RDI, RSI, EDX, RCX), ingested as
`ProverX64V3Clmul.Execute.ExecErrorNew`: `program.site_at(pc)`, then the error's 104 bytes at
`out`. Its frame: six pushes, 88 bytes and the callees' return slot (`144`). The site's `String`
comes from one of two paths:

| cut | directive | what |
|---|---|---|
| `entry` | `0` | the frame, the fault (region 1), the GOT slots of `malloc` and `memcpy` (2, 3) |
| `hdr` | `12` | the program's 40 bytes from `32` (region 4): `pc < src_lines.len()`? |
| `line` | `14` | the line's `u32` (region 5): `0` to `noLine`; else `fn_at`'s loop, `loopL` |
| `loopL` | `32` | `fn_at`'s loop, the entry at region 4; at its end `fmt` |
| `fmt` | `41` | the name (ghosts 24, 25): `format!("{} (line {})", name, line)`, `format_inner` |
| `fmtRet` | `56` | the `String` at frame offset `24` |
| `noLine` | `57` | the program's 40 bytes (region 4); `fn_at`'s loop, `loopN` |
| `loopN` | `71` | `fn_at`'s loop; at its end `mal` (a nonempty name), `str` (an empty one) or a panic |
| `mal` | `86` | `malloc(len)` |
| `malRet` | `89` | its result (ghost 26): null to `handle_error`; else `mcp` |
| `mcp` | `91` | `memcpy(block, name, len)` |
| `str` | `96` | the `String` (block R13, length R15) |
| `tail` | `100` | the error at `out` (region 4), the `String` at frame offset `24`; `ret` |

The ghosts: `0`..`15` the registers at the entry, `16` the return address, `17` the frame's base
(`144` below the entry's RSP), `18`, `19` the GOT slots; `20` the program's 40 bytes from `32`,
`21` the line, `22` the function entry the loops look at, `23` the bytes of entries left, `24`,
`25` the name's pointer and length, `26` the new block, `27`, `28`, `29` the `String`'s
capacity, pointer and length in the frame.
-/

namespace ProverX64V3Clmul.Execute.ErrNew

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.ExecErrorNew
open ProverX64V3Clmul.Execute (unknownFnLabel)

public section

@[expose] public section

/-- The GOT slots the function calls through. -/
def syms : List Label := ["malloc", "memcpy"]

/-- The frame: six pushes, 88 bytes and the callees' return slot. -/
def fsz : Nat := 144

/-- The frame's words: the return address and the six pushed registers. -/
def frameWords : List Write :=
  [⟨0, 144, 8, .var 16⟩, ⟨0, 136, 8, .var 7⟩, ⟨0, 128, 8, .var 15⟩, ⟨0, 120, 8, .var 14⟩,
    ⟨0, 112, 8, .var 13⟩, ⟨0, 104, 8, .var 12⟩, ⟨0, 96, 8, .var 1⟩]

/-- The GOT slots' words (regions 2 and 3). -/
def slotWords : List Write := [⟨2, 0, 8, .label "malloc"⟩, ⟨3, 0, 8, .label "memcpy"⟩]

/-- `pc` (EDX) as the code zero-extends it. -/
def pcS : Sym := .un .trunc .W32 (.var 3)

/-- The registers every cut keeps: RSP 8 into the frame, RBX the fault, EBP `pc`. -/
def keepRegs : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0), (.rbp, pcS)]

/-- A cut of the function at directive `i`: the frame, the fault, the GOT slots, then the regions
`more`; all but the frame read-only unless `ro` says otherwise; R14 `out` (`r14`). -/
def mk (i : Nat) (more : List (Nat × Nat)) (regs : List (Reg64 × Sym)) (words : List Write := [])
    (aliases : List (Sym × Nat × Int) := []) (ret : Nat := 0)
    (ro : List Nat := (List.range (4 + more.length)).drop 1) (r14 : Sym := .var 5) : Cut2 where
  i := i
  rs := [(17, 152), (2, 72), (18, 8), (19, 8)] ++ more
  regs := keepRegs ++ (.r14, r14) :: regs
  words := frameWords ++ slotWords ++ words
  aliases := aliases
  dirty := [(0, 0, 144)]
  labels := [(gotLabel "malloc", 2), (gotLabel "memcpy", 3)]
  ret := ret
  ro := ro

/-- The entry: the frame, the fault (RCX, 72 bytes), the GOT slots, all but the frame read-only. -/
def entry : Cut2 := Cut2.entry fsz [(2, 72)] (gotLabs syms) (gotWords 1 syms) 0 [1, 2, 3]

/-- At `cmp 64(%rsi)` (`12`): the program's 40 bytes from `32` (region 4), RSI the program. -/
def hdr : Cut2 := mk 12 [(20, 40)] [(.rax, pcS), (.rsi, .var 4)] (aliases := [(.var 4, 4, -32)])

/-- The line's address, `lines + 4 pc`, as the code forms it. -/
def lineA : Sym := .bin .add .W64 (.load 4 24 8) (.bin .mul .W64 pcS (.lit 4))

/-- Past `pc < src_lines.len()` (`14`): the line's `u32` (region 5). -/
def line : Cut2 := mk 14 [(20, 40), (21, 4)] [(.rax, pcS), (.rsi, .var 4)]
  (aliases := [(.var 4, 4, -32), (lineA, 5, 0)])

/-- `fn_at`'s loop on the line's path (`32`): the entry (region 4), RDX the bytes left; RAX, RCX
`<unknown fn>`. -/
def loopL : Cut2 := mk 32 [(22, 32)]
  [(.rsi, .ptr 4 0), (.rdx, .var 23), (.rax, .label unknownFnLabel), (.rcx, .lit 12)]

/-- Before `format_inner`'s arguments (`41`): the name's pointer and length. -/
def fmt : Cut2 := mk 41 [] [(.rax, .var 24), (.rcx, .var 25)] (ret := 56)

/-- After `format_inner` (`56`): the `String` at frame offset `24`. -/
def fmtRet : Cut2 := mk 56 [] [] [⟨0, 24, 8, .var 27⟩, ⟨0, 32, 8, .var 28⟩, ⟨0, 40, 8, .var 29⟩]

/-- No line (`57`): the program's 40 bytes from `32` (region 4). -/
def noLine : Cut2 := mk 57 [(20, 40)] [(.rsi, .var 4)] (aliases := [(.var 4, 4, -32)])

/-- `fn_at`'s loop without a line (`71`): the entry (region 4), RCX the bytes left; R12, R15
`<unknown fn>`; its panic (`capacity_overflow`) returns to `82`. -/
def loopN : Cut2 := mk 71 [(22, 32)]
  [(.rax, .ptr 4 0), (.rcx, .var 23), (.r12, .label unknownFnLabel), (.r15, .lit 12)] (ret := 82)

/-- Before `malloc` (`86`): the name's pointer (R12) and length (R15). -/
def mal : Cut2 := mk 86 [] [(.r12, .var 24), (.r15, .var 25)] (ret := 89)

/-- After `malloc` (`89`): its result (RAX); its failure's `handle_error` returns to `127`. -/
def malRet : Cut2 := mk 89 [] [(.rax, .var 26), (.r12, .var 24), (.r15, .var 25)] (ret := 127)

/-- Before `memcpy` (`91`): the new block (RAX). -/
def mcp : Cut2 := mk 91 [] [(.rax, .var 26), (.r12, .var 24), (.r15, .var 25)] (ret := 96)

/-- The new `String`'s block (R13) and length (R15) (`96`): after `memcpy`, or an empty name. -/
def str : Cut2 := mk 96 [] [(.r13, .var 26), (.r15, .var 25)]

/-- The error's fields (`100`): `out` (region 4, writable), the `String` at frame offset `24`. -/
def tail : Cut2 := mk 100 [(5, 104)] []
  [⟨0, 24, 8, .var 27⟩, ⟨0, 32, 8, .var 28⟩, ⟨0, 40, 8, .var 29⟩] (ro := [1, 2, 3])
  (r14 := .ptr 4 0)


end

end

end ProverX64V3Clmul.Execute.ErrNew
