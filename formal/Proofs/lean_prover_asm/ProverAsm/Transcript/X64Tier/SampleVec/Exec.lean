module

public import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Transcript.ProverStateSampleVec
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Transcript.ProverStateSampleVec

/-!
# `ProverState::sample_vec`'s walks (x86-64)

`ProverStateSampleVec.code`: the six pushes and `subq $56, %rsp` (a frame of 104 bytes), `n`
checked below `384307168202282326` (else `capacity_overflow`), `malloc(24 n)` through its GOT slot
when `24 n ≠ 0` (else the dangling pointer `8` and capacity `0`), the result checked nonzero (else
`handle_error(8, 24 n)`), then `n` times: the ground tag at `(ps)` cleared, and the ground challenge
copied (tag `1`) or `duplex(tmp, ps)` called (tag `0`), the challenge stored at the next element;
then the `Vec` `(cap, ptr, n)` stored at RDI and the epilogue.

Every walk runs in the frame's environment: region 0 the 120 bytes from 112 below the entry's RSP
(the return address of a call at offset 0, the locals `8(%rsp)` to `56(%rsp)` at 16 to 64, the
pushes at 64 to 112, the entry's return address at 112). `tmp`, the challenge `duplex` writes, is
`32(%rsp)`, the frame's offset 40.
- `wEntry` from the entry, region 1 `malloc`'s GOT slot (read-only): to the call of
  `capacity_overflow`, of `malloc` (back at directive 22), or, for `n = 0`, to the loop's setup
  (directive 35) or the exit (66);
- `wAlloc` from directive 22: to the call of `handle_error`, the setup or the exit;
- `wSetup` from 35, region 1 the ground's tag: to the loop's head (57);
- `wHead` from 57, region 1 the ground (32 bytes at `ps`), region 2 the element: to the call of
  `duplex` (back at 64), or, the ground copied, to the head or the exit;
- `wDup` from 64, the same regions: to the head or the exit;
- `wExit` from 66, region 1 the `Vec`: its stores, the epilogue and `ret`.
-/

namespace ProverAsm.Transcript.X64Tier.SampleVec

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Transcript.ProverStateSampleVec

@[expose] public section

/-- At the entry: region 0 the frame, RSP its offset 112; region 1 `malloc`'s GOT slot. -/
def entryS : SState :=
  (initRo [1] [120, 8] [(.rsp, .ptr 0 112)]
    (aliases := [(.label "malloc@GOTPCREL", 1, 0)])).withKnownBytes 1 0 8 (.label "malloc")

/-- After `malloc`: RSP the frame's offset 8. -/
def allocS : SState := init [120] [(.rsp, .ptr 0 8)]

/-- At the loop's setup: region 1 the ground's tag at R15. -/
def setupS : SState := init [120, 8] [(.rsp, .ptr 0 8), (.r15, .ptr 1 0)]

/-- At the loop's head: region 1 the ground at R15 (`RBP` its challenge), region 2 the element at
R14, R13 `tmp`. -/
def headS : SState :=
  init [120, 32, 24] [(.rsp, .ptr 0 8), (.r15, .ptr 1 0), (.rbp, .ptr 1 8), (.r14, .ptr 2 0),
    (.r13, .ptr 0 40)]

/-- At the exit: region 1 the `Vec` whose address is at `24(%rsp)`. -/
def exitS : SState :=
  init [120, 24] [(.rsp, .ptr 0 8)] (aliases := [(.load 0 32 8, 1, 0)])

end

set_option Elab.async false

sym_walk wEntry := run code (jumpTable code) [35, 66] 0 entryS
sym_walk wAlloc := run code (jumpTable code) [35, 66] 22 allocS
sym_walk wSetup := run code (jumpTable code) [57] 35 setupS
sym_walk wHead := run code (jumpTable code) [57, 66] 57 headS
sym_walk wDup := run code (jumpTable code) [57, 66] 64 headS
sym_walk wExit := run code (jumpTable code) [] 66 exitS

end ProverAsm.Transcript.X64Tier.SampleVec
