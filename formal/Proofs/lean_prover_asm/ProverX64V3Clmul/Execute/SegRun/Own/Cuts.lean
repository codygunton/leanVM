module

public import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverX64V3Clmul.Code.Execute.PredictionOwn

/-!
# `Prediction::own` (x86-64): the cuts

`Prediction::own(&self, a, b)`, ingested as `ProverX64V3Clmul.Execute.PredictionOwn`, by its cuts:

- `0`: the entry; the cursors' count `n = min(at2.cursors.len(), dcur.len())` checked below
  `2 ^ 60` (else `capacity_overflow`), then, if `n > 0`, `malloc(8 n)`;
- `33`: after the first `malloc`; `57` (`.LBB496_10`) and `129` (`.LBB496_11`): `start(a)`'s cursors,
  eight at a time, then one at a time, into the first block;
- `135`: after the second `malloc`; `153` (`.LBB496_16`) and `182` (`.LBB496_18`): `start(b)`'s
  cursors into the second block;
- `86` (`.LBB496_3`): the result's four `u32`, then, if `n > 0`, `free` of the second block and the
  tail call of `free` on the first.

Region 0 is the frame (six pushes, 72 bytes, a callee's return slot: 128 bytes below the entry's
RSP, and the return address).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Own

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The cuts. -/
def cuts : List Nat := [33, 57, 86, 129, 135, 153, 182, 103]

/-- The entry: the frame, the result at RDI (region 1), the prediction at RSI (region 2), the GOT
slots of `malloc` and `free` (regions 3, 4); RSP `8` modulo `16`, so that the spills of the frame
and `next_free` (`vmovdqa` to `32(%rsp)` and `48(%rsp)`, frame offsets `40` and `56`) are aligned. -/
def entry : Cut2 :=
  { Cut2.entryGot 128 [(Reg64.rdi.idx, 16), (Reg64.rsi.idx, 96)] ["malloc", "free"] 33 with
    bounds := [alignFactAt 0 40 16, alignFactAt 0 56 16] }

end

end ProverX64V3Clmul.Execute.SegRun.Own
