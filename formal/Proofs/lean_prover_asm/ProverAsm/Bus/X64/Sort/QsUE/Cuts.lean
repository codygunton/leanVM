module

public import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverX64V3Clmul.Code.Whir.TransposeForwardNttSparseExtClosure0Closure05

/-!
# `quicksort<(usize, F192)>`'s cuts

`quicksort(v, len, ancestor_pivot, limit)` for `transpose_forward_ntt_sparse_ext`'s
`nonzeros.sort_unstable_by_key(|&(p, _)| p)`, as the ingested code
`ProverX64V3Clmul.Whir.TransposeForwardNttSparseExtClosure0Closure05.code`: 32-byte elements, the key the word at `0`.
Six pushes and 40 bytes: the frame (region 0) is the 96 bytes below the return address, a callee's return slot at `0`,
RSP at `8`; the 32-byte copy a swap or the partition keeps at `8` (`vmovups`, unaligned). Unlike `QsP`'s, the ancestor
pivot stays in R13 across the partition.

The loop over the slice's suffix `v` (R14, ghost 20) of `n` elements (RBX, ghost 21), the limit in EBP (ghost 22), the
ancestor pivot in R13 (ghost 23):

- `lp` (45): the limit spent: `heapsort` (tail call); from `64` elements `median3_rec`, returning to `m3` (82); below,
  the median of `v[0]`, `v[4 (n / 8)]`, `v[7 (n / 8)]` (regions 1 to 3);
- `an` (86): the pivot at offset RAX (ghost 24; region 1) against the ancestor pivot (region 2): outside the slice
  the function was called on (`an`), or a pivot it placed (`anB`);
- `pl` (90), `pe` (168): the pivot to `v[0]`, `v[1]` to the copy; the partition by `is_less(x, pivot)` or by
  `!is_less(pivot, x)`. `v[0..2)` is region 1; the pivot region 2 (`plA`, `peA`) or at `0` or `32` in region 1;
- `ml` (109), `me` (188): a turn of the cyclic partition: the left count `k` (ghost 30), the gap and the next element
  (region 1, ghost 31; the next element's address ghost 44), the element at the count (region 2, ghost 36, or the gap:
  `mlS`, `meS`), the end (ghost 32), the pivot's key (33), the turns' counters (34, 35);
- `tl` (130), `te` (209): the last turn, on the copy (RDI, ghost 37, at `8` in the frame); the counters (38, 39).
  From `ml` and `me` on the copy's words are ghosts 45 to 48 (`copyW`);
- `fs` (142), `fe` (29): the pivot back to the count, `v[0]` region 1 and the element at the count region 2 (ghost 40)
  or region 1 (`fs0`, `fe0`); `fs` calls `quicksort` on the left part, returning to `rq` (163) with the pivot's
  address, the right part and its length (ghosts 41 to 43).

The small sort is a tail call from the entry, `rq` and `fe`. The slice's regions are born (`born`): the function's outer
memory holds the slice, which its recursive call writes.
-/

namespace ProverAsm.Bus.X64.Sort.QsUE

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The entry: the frame's 88 bytes below the return address. -/
def entry : Cut2 := Cut2.entry 96 [] [] []

/-- The return address and the pushed callee-saved registers. -/
def pushW : List Write :=
  [⟨0, 96, 8, .var 16⟩, ⟨0, 88, 8, .var 7⟩, ⟨0, 80, 8, .var 15⟩, ⟨0, 72, 8, .var 14⟩, ⟨0, 64, 8, .var 13⟩,
    ⟨0, 56, 8, .var 12⟩, ⟨0, 48, 8, .var 1⟩]

/-- The partition's copy of `v[1]` at `8`, its four words (ghosts 45 to 48). -/
def copyW : List Write :=
  [⟨0, 8, 8, .var 45⟩, ⟨0, 16, 8, .var 46⟩, ⟨0, 24, 8, .var 47⟩, ⟨0, 32, 8, .var 48⟩]

/-- The frame. -/
def rs0 : List (Nat × Nat) := [(17, 104)]

/-- The frame's dirty bytes. -/
def frD : List (Nat × Nat × Nat) := [(0, 0, 96)]

/-- The loop's registers: RSP and R12 the frame's base, `v`, `n`, the limit. -/
def loopR : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.r12, .ptr 0 8), (.r14, .var 20), (.rbx, .var 21), (.rbp, .var 22)]

/-- With the ancestor pivot. -/
def loopA : List (Reg64 × Sym) := loopR ++ [(.r13, .var 23)]

/-- `n / 8`. -/
def q8 : Sym := .bin .shr .W64 (.var 21) (.lit 3)

/-- `v[4 (n / 8)]`'s address. -/
def vB : Sym := .bin .add .W64 (.var 20) (.bin .shl .W64 q8 (.lit 7))

/-- `v[7 (n / 8)]`'s address. -/
def vC : Sym := .bin .add .W64 (.var 20) (.bin .mul .W64 q8 (.lit 224))

/-- The loop's head: the median's candidates `v[0]`, `v[4 (n / 8)]`, `v[7 (n / 8)]` (regions 1 to 3, read only). -/
def lp : Cut2 where
  i := 45
  rs := rs0 ++ [(20, 32), (25, 32), (26, 32)]
  regs := loopA
  words := pushW
  dirty := frD
  born := [1, 2, 3]
  ro := [1, 2, 3]
  aliases := [(.var 20, 1, 0), (vB, 2, 0), (vC, 3, 0)]
  ret := 82

/-- After `median3_rec`: RAX the pivot's address (ghost 28). -/
def m3 : Cut2 where
  i := 82
  rs := rs0
  regs := loopA ++ [(.rax, .var 28)]
  words := pushW
  dirty := frD

/-- The pivot's address as `an` and `pl` index it. -/
def pvA : Sym := .bin .add .W64 (.var 20) (.var 24)

/-- The ancestor pivot (region 2, R13) against the pivot (region 1). -/
def anC (ancBorn : Bool) : Cut2 where
  i := 86
  rs := rs0 ++ [(29, 32), (23, 32)]
  regs := loopA ++ [(.rax, .var 24)]
  words := pushW
  dirty := frD
  born := if ancBorn then [1, 2] else [1]
  ro := [1, 2]
  aliases := [(pvA, 1, 0), (.var 23, 2, 0)]

/-- The ancestor pivot outside the slice the function was called on. -/
def an : Cut2 := anC false

/-- The ancestor pivot a pivot of the function's own, in its slice. -/
def anB : Cut2 := anC true

/-- A partition's start at directive `i`: `v[0..2)` region 1; the pivot region 2, or at `0` or `32` in region 1. -/
def part (i r : Nat) (o : Int) : Cut2 where
  i := i
  rs := rs0 ++ [(20, 64)] ++ (if r = 2 then [(29, 32)] else [])
  regs := loopA ++ [(.rax, .var 24)]
  words := pushW
  dirty := frD
  born := if r = 2 then [1, 2] else [1]
  aliases := [(.var 20, 1, 0), (pvA, r, o)]

/-- The partition's start. -/
def pl (r : Nat) (o : Int) : Cut2 := part 90 r o

def pl0 : Cut2 := pl 1 0
def pl1 : Cut2 := pl 1 32
def plA : Cut2 := pl 2 0

/-- The equal partition's start. -/
def pe (r : Nat) (o : Int) : Cut2 := part 168 r o

def pe0 : Cut2 := pe 1 0
def pe1 : Cut2 := pe 1 32
def peA : Cut2 := pe 2 0

/-- `v + 32`, the partitioned slice's start. -/
def vb : Sym := .bin .add .W64 (.var 20) (.lit 32)

/-- The element at the left count `k` (ghost 30), as the turn indexes it. -/
def leftA : Sym := .bin .add .W64 vb (.bin .shl .W64 (.var 30) (.lit 5))

/-- A turn's regions: the gap and the next element (region 1); the element at the count region 2, or the gap. -/
def turnRs (same : Bool) : List (Nat × Nat) := rs0 ++ [(31, 64)] ++ (if same then [] else [(36, 32)])

def turnAl (same : Bool) : List (Sym × Nat × Int) := [(.var 44, 1, 32), (leftA, if same then 1 else 2, 0)]

/-- A partition's turn at directive `i`: `vb` in `rB`, the count in `rK`, the next element in `rN`, the pivot's key in
`rP`; the end in RDI, the counters in R11 and R8. -/
def turn (i : Nat) (rB rK rN rP : Reg64) (same : Bool) : Cut2 where
  i := i
  rs := turnRs same
  regs := loopA ++ [(rB, vb), (rK, .var 30), (rN, .var 44), (.rdi, .var 32), (rP, .var 33),
    (.r11, .var 34), (.r8, .var 35)]
  words := pushW ++ copyW
  dirty := frD
  born := if same then [1] else [1, 2]
  aliases := turnAl same

/-- The partition's turn, by `is_less(x, pivot)`. -/
def ml (same : Bool) : Cut2 := turn 109 .rax .rsi .rcx .rdx same

def mlS : Cut2 := ml true
def mlA : Cut2 := ml false

/-- The equal partition's turn. -/
def me (same : Bool) : Cut2 := turn 188 .rcx .rax .rdx .rsi same

def meS : Cut2 := me true
def meA : Cut2 := me false

/-- The last turn's regions: the gap (region 1); the element at the count region 2, or the gap. -/
def lastRs (same : Bool) : List (Nat × Nat) := rs0 ++ [(31, 32)] ++ (if same then [] else [(36, 32)])

/-- The last turn at directive `i`, on the copy: the counters in R9 and R10. -/
def last (i : Nat) (rB rK rN rP : Reg64) (same : Bool) : Cut2 where
  i := i
  rs := lastRs same
  regs := loopA ++ [(rB, vb), (rK, .var 30), (rN, .var 44), (.rdi, .var 37), (rP, .var 33),
    (.r9, .var 38), (.r10, .var 39)]
  words := pushW ++ copyW
  dirty := frD
  born := if same then [1] else [1, 2]
  aliases := turnAl same ++ [(.var 37, 0, 8)]

/-- The last turn, by `is_less(x, pivot)`. -/
def tl (same : Bool) : Cut2 := last 130 .rax .rsi .rcx .rdx same

def tlS : Cut2 := tl true
def tlA : Cut2 := tl false

/-- The equal partition's last turn. -/
def te (same : Bool) : Cut2 := last 209 .rcx .rax .rdx .rsi same

def teS : Cut2 := te true
def teA : Cut2 := te false

/-- The element at the count `k` (ghost 30), as the pivot's swap back indexes it. -/
def cntA : Sym := .bin .add .W64 (.var 20) (.bin .shl .W64 (.var 30) (.lit 5))

/-- The pivot back to the count, then the call on the left part (returning to `rq`). -/
def fs (zero : Bool) : Cut2 where
  i := 142
  rs := rs0 ++ [(20, 32)] ++ (if zero then [] else [(40, 32)])
  regs := loopA ++ [(.rsi, .var 30)]
  words := pushW
  dirty := frD
  born := if zero then [1] else [1, 2]
  aliases := [(.var 20, 1, 0), (cntA, if zero then 1 else 2, 0)]
  ret := 163

def fs0 : Cut2 := fs true
def fsA : Cut2 := fs false

/-- After the call on the left part: R13 the pivot (ghost 41), R15 the right part (42), RBX its length (43). -/
def rq : Cut2 where
  i := 163
  rs := rs0
  regs := [(.rsp, .ptr 0 8), (.r12, .ptr 0 8), (.rbp, .var 22), (.r13, .var 41), (.r15, .var 42), (.rbx, .var 43)]
  words := pushW
  dirty := frD

/-- The equal partition's pivot back to the count, RAX (ghost 30). -/
def fe (zero : Bool) : Cut2 where
  i := 29
  rs := rs0 ++ [(20, 32)] ++ (if zero then [] else [(40, 32)])
  regs := loopR ++ [(.rax, .var 30)]
  words := pushW
  dirty := frD
  born := if zero then [1] else [1, 2]
  aliases := [(.var 20, 1, 0), (cntA, if zero then 1 else 2, 0)]

def fe0 : Cut2 := fe true
def feA : Cut2 := fe false

/-- The cuts' directives. -/
def cuts : List Nat := [lp.i, m3.i, an.i, pl0.i, mlS.i, tlS.i, fs0.i, rq.i, pe0.i, meS.i, teS.i, fe0.i]

end

end ProverAsm.Bus.X64.Sort.QsUE
