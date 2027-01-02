module

public import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverX64V3Clmul.Code.Std.UsizeLt4
public import ProverAsm.Bus.X64.Sort.Qs.Base
public import Bridge.ProverAsm.Statement.Runtime.Libc

/-!
# `quicksort<usize>`'s cuts

`core::slice::sort::unstable::quicksort::quicksort(v, len, ancestor_pivot, limit)` for `usize` by `lt`, as the
ingested code `ProverX64V3Clmul.Std.UsizeLt4.code` (743 directives, `code[i]`, labels and alignments counted). Its
partition is `partition_lomuto_branchless_cyclic` unrolled by two, its small sort `small_sort_network` inlined.

The frame (region 0) is the six pushes, 328 bytes and a callee's return slot below the return address: `F = 384`
bytes, `392` with it; `x(%rsp)` is the frame's offset `x + 8`. Region 1 is `memcpy`'s GOT slot (the small sort's
`memcpy`), which every cut carries from the entry (`rs0`, `labels0`). The loop keeps `v` (ghost 20) in R12, `n`
(ghost 21) in R13, the limit (ghost 22) in EBP and the ancestor pivot (ghost 23) in R15; it spills nothing.

The cuts, with their directives:
- `entry` (0); `sm` (12, `.LBB612_4`): the small sort, fewer than `33` elements;
- `lp` (440, `.LBB612_2`): the loop's head; the limit spent, `heapsort` (tail call); from `64` elements
  `median3_rec`, returning to `m3` (513); below, the median of `v[0]`, `v[4 (n / 8)]`, `v[7 (n / 8)]` (regions 2 to 4,
  ghosts 20, 25, 26);
- `an b z` (470, `.LBB612_46`): the pivot at the offset ghost 24 against the ancestor pivot (`b`: one the function
  placed, born), then its swap to `v[0]` (region 2); the pivot region 3, or `v[0]` itself (`z`);
- `pz z` (517, `.LBB612_35`): no ancestor pivot, the pivot's swap to `v[0]`;
- `pse` (477), `psl` (523): the partitions' starts, the pivot at `v[0]`, `v[0..2)` region 2: the equal partition by
  `!(pivot < x)`, the other by `x < pivot`;
- `te1 s` (487, `.LBB612_57`), `te2 s` (494), `tl1 s` (533, `.LBB612_45`), `tl2 s` (542): the two turns of an unrolled
  step of the equal partition and the other: the gap and the turn's element (region 2, ghost 31, the element's address
  ghost 44), the element at the count `k` (ghost 30) region 3 (ghost 36) or the gap (`s`); the base `v + 8` (ghost
  34), the pivot (ghost 33) and the copy `tmp = v[1]` (ghost 37) in registers, the step's end `v + 8 n - 8` (ghost
  35). After `tl1` the count and its increment are ghosts 46, 47;
- `taE s` (610, `.LBB612_51`), `taL s` (564, `.LBB612_40`): the odd element's turn, the end `v + 8 n` (ghost 32);
- `enE s` (624, `.LBB612_53`), `enL s` (578, `.LBB612_42`): the last turn, on the copy; the gap region 2;
- `bkE z` (630), `bkL z` (584): the pivot back to the count: `v[0]` region 2, the element at the count region 3
  (ghost 40) or `v[0]` (`z`, the count `0`); `bkL` calls `quicksort` on the left part, returning to `rc` (600) with
  the pivot's address, the right part and its length (ghosts 41 to 43).

The slice's regions are born (`born`): the function's outer memory holds the slice, which its recursive call writes.
-/

namespace ProverAsm.Bus.X64.Sort.QsU

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The frame's size below the return address. -/
abbrev F : Nat := 384

/-- The GOT slot the small sort calls `memcpy` through. -/
def syms : List Label := ["memcpy"]

/-- The GOT slot's word. -/
def gotW : List Write := gotWords 0 syms

/-- The GOT slot's label region. -/
def labels0 : List (Label × Nat) := [(gotLabel "memcpy", 1)]

/-- The frame and the GOT slot. -/
def rs0 : List (Nat × Nat) := [(17, F + 8), (18, 8)]

/-- The frame's dirty bytes. -/
def frD : List (Nat × Nat × Nat) := [(0, 0, F)]

/-- The return address and the pushed callee-saved registers. -/
def pushW : List Write :=
  [⟨0, 384, 8, .var 16⟩, ⟨0, 376, 8, .var 7⟩, ⟨0, 368, 8, .var 15⟩, ⟨0, 360, 8, .var 14⟩, ⟨0, 352, 8, .var 13⟩,
    ⟨0, 344, 8, .var 12⟩, ⟨0, 336, 8, .var 1⟩]

/-- The words every cut knows. -/
def words0 : List Write := pushW ++ gotW

/-- The loop's registers: RSP the frame's base, `v`, `n`, the limit, the ancestor pivot. -/
def loopR : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.r12, .var 20), (.r13, .var 21), (.rbp, .var 22), (.r15, .var 23)]

/-- `a + b`. -/
def add64 (a b : Sym) : Sym := .bin .add .W64 a b

/-- `n / 8`, the median's runs' length. -/
def q8Of (n : Sym) : Sym := .bin .shr .W64 n (.lit 3)

/-- `v[4 (n / 8)]`'s address. -/
def vBOf (v n : Sym) : Sym := add64 v (.bin .shl .W64 (q8Of n) (.lit 5))

/-- `v[7 (n / 8)]`'s address. -/
def vCOf (v n : Sym) : Sym := add64 v (.bin .mul .W64 (q8Of n) (.lit 56))

def vB : Sym := vBOf (.var 20) (.var 21)
def vC : Sym := vCOf (.var 20) (.var 21)

/-- The pivot's address, `v` plus its offset. -/
def pvA : Sym := add64 (.var 20) (.var 24)

/-- The element at the count `k` (ghost 30) after the base `v + 8` (ghost 34), as a turn indexes it. -/
def leftA : Sym := add64 (.var 34) (.bin .mul .W64 (.var 30) (.lit 8))

/-- The element at the count `k` (ghost 30), as the pivot's swap back indexes it. -/
def cntA : Sym := add64 (.var 20) (.bin .mul .W64 (.var 30) (.lit 8))

/-- A cut with the frame and the GOT slot, its other regions `rs`. -/
def cut (i : Nat) (rs : List (Nat × Nat)) (regs : List (Reg64 × Sym)) (born : List Nat := [])
    (aliases : List (Sym × Nat × Int) := []) (ro : List Nat := [1]) (ret : Nat := 0) : Cut2 where
  i := i
  rs := rs0 ++ rs
  regs := regs
  words := words0
  dirty := frD
  born := born
  labels := labels0
  ro := ro
  aliases := aliases
  ret := ret

/-- The entry: the frame, the GOT slot. -/
def entry : Cut2 := Cut2.entryGot F [] syms

/-- The small sort: `v`, `n` below `33`. -/
def sm : Cut2 := cut 12 [] [(.rsp, .ptr 0 8), (.r12, .var 20), (.r13, .var 21)]

/-- The loop's head, the median's candidates regions 2 to 4. -/
def lp : Cut2 :=
  cut 440 [(20, 8), (25, 8), (26, 8)] loopR [2, 3, 4] [(.var 20, 2, 0), (vB, 3, 0), (vC, 4, 0)] [1, 2, 3, 4] 513

/-- After `median3_rec`, its result ghost 28. -/
def m3 : Cut2 := cut 513 [] (loopR ++ [(.rax, .var 28)])

/-- The pivot's regions: `v[0]` region 2; the pivot region 3, or `v[0]` (`z`). -/
def pivRs (z : Bool) : List (Nat × Nat) := [(20, 8)] ++ (if z then [] else [(29, 8)])

def pivAl (z : Bool) : List (Sym × Nat × Int) := [(.var 20, 2, 0), (pvA, if z then 2 else 3, 0)]

/-- The ancestor test and the pivot's swap: the ancestor pivot after the pivot's regions; born when the function
placed it (`b`). -/
def an (b z : Bool) : Cut2 :=
  let ra := if z then 3 else 4
  cut 470 (pivRs z ++ [(23, 8)]) (loopR ++ [(.rax, .var 24)])
    ((if z then [2] else [2, 3]) ++ (if b then [ra] else [])) (pivAl z ++ [(.var 23, ra, 0)]) [1, ra]

/-- No ancestor pivot: the pivot's swap. -/
def pz (z : Bool) : Cut2 := cut 517 (pivRs z) (loopR ++ [(.rax, .var 24)]) (if z then [2] else [2, 3]) (pivAl z)

/-- A partition's start at directive `i`: `v[0..2)` region 2. -/
def ps (i : Nat) : Cut2 := cut i [(20, 16)] loopR [2] [(.var 20, 2, 0)]

def pse : Cut2 := ps 477
def psl : Cut2 := ps 523

/-- A turn's regions: the gap and the turn's element (region 2, ghost 31); the element at the count region 3 (ghost
36), or the gap (`s`). -/
def turnRs (w : Nat) (s : Bool) : List (Nat × Nat) := [(31, w)] ++ (if s then [] else [(36, 8)])

def turnBorn (s : Bool) : List Nat := if s then [2] else [2, 3]

def turnAl (s : Bool) : List (Sym × Nat × Int) := [(leftA, if s then 2 else 3, 0)]

/-- The equal partition's registers: the base, the count, the pivot, the copy, the step's end. -/
def eqR : List (Reg64 × Sym) :=
  loopR ++ [(.rcx, .var 34), (.rax, .var 30), (.rsi, .var 33), (.rdx, .var 37)]

/-- The other partition's registers. -/
def ltR : List (Reg64 × Sym) :=
  loopR ++ [(.rax, .var 34), (.rsi, .var 30), (.rdx, .var 33), (.rcx, .var 37)]

/-- The first turn of a step, at directive `i`: RDI the turn's element (ghost 44, `8` into region 2). -/
def t1 (i : Nat) (R : List (Reg64 × Sym)) (s : Bool) : Cut2 :=
  cut i (turnRs 16 s) (R ++ [(.rdi, .var 44), (.r8, .var 35)]) (turnBorn s) ([(.var 44, 2, 8)] ++ turnAl s)

def te1 (s : Bool) : Cut2 := t1 487 eqR s

def tl1 (s : Bool) : Cut2 := t1 533 ltR s

/-- The second turn of the equal partition's step: RDI the gap (ghost 31). -/
def te2 (s : Bool) : Cut2 :=
  cut 494 (turnRs 16 s) (eqR ++ [(.rdi, .var 31), (.r8, .var 35)]) (turnBorn s) ([(.var 31, 2, 0)] ++ turnAl s)

/-- The second turn of the other partition's step: R9 the count (ghost 30), RSI the step's first count (ghost 46),
R10 its increment (ghost 47). -/
def tl2 (s : Bool) : Cut2 :=
  cut 542 (turnRs 16 s)
    (loopR ++ [(.rax, .var 34), (.r9, .var 30), (.rsi, .var 46), (.r10, .var 47), (.rdx, .var 33), (.rcx, .var 37),
      (.rdi, .var 31), (.r8, .var 35)]) (turnBorn s) ([(.var 31, 2, 0)] ++ turnAl s)

/-- The odd element's turn at directive `i`: R8 the gap (ghost 31), RDI the element (ghost 44), R9 the end (ghost
32). -/
def ta (i : Nat) (R : List (Reg64 × Sym)) (s : Bool) : Cut2 :=
  cut i (turnRs 16 s) (R ++ [(.r8, .var 31), (.rdi, .var 44), (.r9, .var 32)]) (turnBorn s)
    ([(.var 31, 2, 0), (.var 44, 2, 8)] ++ turnAl s)

def taE (s : Bool) : Cut2 := ta 610 eqR s

def taL (s : Bool) : Cut2 := ta 564 ltR s

/-- The last turn, on the copy, at directive `i`: R8 the gap (ghost 31), region 2. -/
def en (i : Nat) (R : List (Reg64 × Sym)) (s : Bool) : Cut2 :=
  cut i (turnRs 8 s) (R ++ [(.r8, .var 31)]) (turnBorn s) ([(.var 31, 2, 0)] ++ turnAl s)

def enE (s : Bool) : Cut2 := en 624 eqR s

def enL (s : Bool) : Cut2 := en 578 ltR s

/-- The pivot back to the count at directive `i`, the count in `r`: `v[0]` region 2; the element at the count region
3, or `v[0]` (`z`). -/
def bk (i : Nat) (r : Reg64) (z : Bool) (ret : Nat) : Cut2 :=
  cut i ([(20, 8)] ++ (if z then [] else [(40, 8)])) (loopR ++ [(r, .var 30)]) (if z then [2] else [2, 3])
    [(.var 20, 2, 0), (cntA, if z then 2 else 3, 0)] [1] ret

def bkE (z : Bool) : Cut2 := bk 630 .rax z 0

def bkL (z : Bool) : Cut2 := bk 584 .rsi z 600

/-- After the call on the left part: the pivot's address, the right part and its length. -/
def rc : Cut2 :=
  cut 600 [] [(.rsp, .ptr 0 8), (.rbp, .var 22), (.rbx, .var 41), (.r14, .var 42), (.r13, .var 43)]

/-- The code's jump table (`jumpTable code`), as a literal, which the walks' kernel checks then need not compute. -/
def jt : List (Nat × Nat) :=
  [(11, 432), (14, 711), (32, 260), (258, 387), (263, 387), (389, 742), (390, 400), (393, 711), (397, 30), (398,
    653), (404, 415), (414, 391), (419, 410), (425, 406), (429, 422), (431, 408), (435, 440), (439, 12), (442, 642),
    (451, 509), (469, 517), (474, 520), (484, 603), (502, 487), (506, 610), (507, 624), (516, 470), (530, 557), (550,
    533), (554, 564), (555, 578), (562, 578), (575, 564), (585, 742), (602, 437), (608, 624), (621, 610), (631, 742),
    (641, 437), (693, 662), (697, 720), (701, 736), (704, 740), (735, 702), (739, 705)]

/-- The cuts' directives. -/
def cuts : List Nat := [12, 440, 470, 477, 487, 494, 513, 517, 523, 533, 542, 564, 578, 584, 600, 610, 624, 630]

/-! ## The small sort's contract -/

open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Sort

/-- At the small sort: the loop's state but the ancestor pivot, fewer than `33` elements in `cur`: the slice holds
`pre ++ cur`, a permutation of `xs`, `pre` done; `cur` at ghost 20, its length ghost 21. -/
def PSm [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (xs : List Nat) (m0 : MachineData)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ (g 21).toNat < 33 ∧ ∃ σc pre cur, Qs.RtNow 8 rt S σ xs m0 σc d ∧
    ElemsAt UsizeAt 8 d.dmem (reg m0 .rdi) (pre ++ cur) ∧ (pre ++ cur).Perm xs ∧ Model.Sort.Done (· ≤ ·) pre cur ∧
    g 20 = off (reg m0 .rdi) (8 * pre.length) ∧ g 21 = BitVec.ofNat 64 cur.length

/-- **The inlined `small_sort_network`'s contract**: from `sm`, the function's end (its return with `SortPost`) or a
stop, the code placed at `k`, given `memcpy`'s contract with `Sc` bytes of stack below the frame. -/
def SmallNetSpec [Host] (k : Nat) (rt : Runtime) (S L Sc : Nat) : Prop :=
  Placed ProverX64V3Clmul.Std.UsizeLt4.code k → MemcpySpec rt Sc → Sc + F ≤ S → ∀ σ xs m0, Qs.Pre UsizeAt 8 (· ≤ ·) rt S L σ xs m0 → ∀ g st,
    Qs.AtQ 8 F k S σ xs m0 sm (PSm rt S σ xs m0) g st →
      Eventually (step1 Host.exe) (Qs.DonePS NoStop UsizeAt 8 (· ≤ ·) rt S σ xs m0) st

end

end ProverAsm.Bus.X64.Sort.QsU
