module

public import ProverX64V3Clmul.Execute.SegWalk.DigitDecomposeExp.Start.Cuts

/-!
# `walk::<Segment>`'s `DigitDecomposeExp` handler (x86-64), the digits' base: the cuts

From the digits' base (`Start.bitsC`, `.LBB520_740`, directive 3949: RAX the hint, EBP the first
digit's bit `st`, the logarithm `n` at `24(%rsp)` and `144(%rsp)`): the destination's tag; on the
stack `fp + offset` at `48(%rsp)`, the run past `MAX_CELLS` to the bits' fault (`.LBB520_1565`, EAX
`6`); on the heap the pointer's cell past `MAX_CELLS` to the bits' fault, else `heap_base`
(`afterHB`, 3962), its fault (`.LBB520_1665`, the fault copied to `848(%rsp)`) or its base at
`48(%rsp)`, the run past `MAX_CELLS` to the bits' fault, else the hint read again (`reHB`, 3970);
then (`.LBB520_748`) the digit's mask at `784(%rsp)`, `ndigits = 0` to the next hint through
`.LBB520_777` (the base's `u32` at `808(%rsp)`, `exitNext`, 250), else `st` at `160(%rsp)`,
`ndigits` at `504(%rsp)`, EBP `0`, to the loop's head (`headO`, `.LBB520_753`, 4016).
The bits' fault (`errB`, `.LBB520_1666`, 10437, its tag in EAX, ghost 49): `ExecError::new`
(back at 10451, `afterErrB`), the error exit 9580 (`exitErrB`, `.LBB520_1586`).

Ghosts beside `Obs`'s: `24` the first digit's bit `st`, `35` `ndigits` (R14D), `36` `st`'s
`u64` at `160(%rsp)`, `37` the mask, `49` the bits' base; `heap_base`'s result `27`, `47`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.DigitDecomposeExp.Bits

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegWalk.DigitDecomposeExp.Obs (rs frameWords nWords mkCut)

@[expose] public section

/-- `.LBB520_1666`, the bits' fault: its tag in EAX (ghost 49); `ExecError::new` returns to
10451. -/
def errB : Cut2 := mkCut 10437 rs [(.rsp, .ptr 0 8), (.rax, .var 49)] frameWords (ret := 10451)

/-- After the bits' fault's `ExecError::new`: the error's word (ghost 40). -/
def afterErrB : Cut2 := mkCut 10451 rs [(.rsp, .ptr 0 8)] (frameWords ++ [⟨0, 200, 8, .var 40⟩])

/-- `.LBB520_1586`, the shared error exit. -/
def exitErrB : Cut2 := mkCut 9580 rs [(.rsp, .ptr 0 8)] (frameWords ++ [⟨0, 200, 8, .var 40⟩])

/-- The handler's exit to the next hint (250). -/
def exitNext : Cut2 := mkCut 250 rs [(.rsp, .ptr 0 8)] frameWords

/-- Directive 3962, back from `heap_base`: its result's tag (ghost 27) and base (ghost 47) at
`192(%rsp)`; R14 `ndigits` (ghost 35), EBP `st` (ghost 24). -/
def afterHB : Cut2 :=
  mkCut 3962 rs [(.rsp, .ptr 0 8), (.r14, .var 35), (.rbp, .var 24)]
    (frameWords ++ nWords ++ [⟨0, 200, 8, .var 27⟩, ⟨0, 204, 8, .var 47⟩])

/-- Directive 3970, the hint (region 2) read again after `heap_base`: the heap's base at
`48(%rsp)` (ghost 49), EBP `st`. -/
def reHB : Cut2 :=
  mkCut 3970 (ObsKit.rsH 24) [(.rsp, .ptr 0 8), (.rbp, .var 24)]
    (frameWords ++ nWords ++ [⟨0, 56, 8, .var 49⟩]) [(.var 50, 2, 0)] (ro := [2])

/-- `.LBB520_753`, the loop's head (4016) on entry: EBP `0`; the segment at `0(%rsp)`, the
logarithm's lanes, the bits' base at `48(%rsp)` (ghost 49), `st` at `160(%rsp)` (ghost 36),
`ndigits` at `504(%rsp)` (ghost 35), the mask at `784(%rsp)` (ghost 37), the hint at
`32(%rsp)`. -/
def headO : Cut2 :=
  mkCut 4016 rs [(.rsp, .ptr 0 8), (.rbp, .lit 0)]
    (⟨0, 8, 8, .ptr 1 0⟩ :: nWords ++
      [⟨0, 56, 8, .var 49⟩, ⟨0, 168, 8, .var 36⟩, ⟨0, 512, 8, .var 35⟩, ⟨0, 792, 8, .var 37⟩,
        ⟨0, 40, 8, .var 50⟩])

/-- The jumps of the digits' base's paths (`jumpTable code`'s entries). -/
def jt : List (Nat × Nat) :=
  [(3954, 3973), (3957, 9710), (3965, 10431), (3969, 9710), (3972, 3980), (3978, 9710),
    (3989, 4162), (3995, 4016), (4165, 250), (9712, 10437), (10451, 9580)]

end

end ProverX64V3Clmul.Execute.SegWalk.DigitDecomposeExp.Bits
