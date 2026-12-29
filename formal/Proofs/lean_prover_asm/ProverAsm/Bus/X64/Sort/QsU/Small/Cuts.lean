module

public import ProverAsm.Bus.X64.Sort.QsU.Cuts
public import ProverAsm.Model.Sort.Net
public import ProverAsm.Bus.X64.Sort.Qs.Shrink

/-!
# `quicksort<usize>`'s `small_sort_network`: the cuts of its presorting networks

`small_sort_network(v, n)`, `n ≤ 32`, inlined at `sm` (directive 12): `h = n / 2` (ghost 40); below `18` elements one
region, all of `v`; else the halves `v[0..h)` and `v[h..n)` in turn, then `bidirectional_merge` into the stack scratch
and `memcpy` back. Each region (its base RSI ghost 24, its length RDX ghost 25) is presorted, its first `13` by
`sort13_optimal` from `13` elements, else its first `9` by `sort9_optimal` from `9`, else its first `1`; then
`insertion_sort_shift_left` from the presorted count (RCX, ghost 39).

The small sort keeps in the frame `h` (`32(%rsp)`, the frame's offset `40`), `v` (`48`), `v + 8 h` (ghost 41, `56`),
`n` (`64`) and `n - h` (ghost 42, `72`) (`sw`), and reloads them after the networks.

The cuts, with their directives:
- `n6` (30, `.LBB612_6`): a region's presort;
- `s13` (33), `s9` (264): a network's start, the region's first `13` or `9` elements region 2 (born: the slice);
- `c13 k` (119, 181, 201), `c9 k` (306, 334, 354): inside a network, its values ghosts 26 to 38 in registers and the
  frame (`c13R`, `c13W`, `c9R`), the region's length spilled to `24(%rsp)` (`lenW`);
- `n9` (387, `.LBB612_9`): the presorted count;
- `ia`, `ib`, `ic`, `ie` (415, 422, 426, 408), `n20` (391, `.LBB612_20`): the insertion, in place;
- `t653` (653, `.LBB612_22`): before the merge, the whole frame; `m653` the same with the frame's top as the frame
  (`Qs.shrinkC`): the scratch `72(%rsp)` on is then the stack below the frame, its parts born regions;
- `mg` (662), `od` (720): `bidirectional_merge` of `v`'s sorted halves into the scratch, its loop and an odd `n`'s last
  element; the code checks that the ends met, else calls `panic_on_ord_violation` (740, a cut the facts rule out);
- `cp` (705): before `memcpy` back into `v`, with the frame's top, `cpF` the same with the whole frame (the callee is
  entered at the frame's base); `cr` (711): the return.

`net13` and `net9` are the networks as min/max terms (`Model.Sort.Net`), a stage per cut and the last the stores.
-/

namespace ProverAsm.Bus.X64.Sort.QsU.Small

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Model.Sort.Net
open ProverAsm.Bus.X64.Sort.QsU (cut words0)

@[expose] public section

/-- The small sort's words in the frame: `h`, `v`, `v + 8 h`, `n`, `n - h`. -/
def sw : List Write :=
  [⟨0, 40, 8, .var 40⟩, ⟨0, 48, 8, .var 20⟩, ⟨0, 56, 8, .var 41⟩, ⟨0, 64, 8, .var 21⟩, ⟨0, 72, 8, .var 42⟩]

/-- The region's length, spilled. -/
def lenW : Write := ⟨0, 32, 8, .var 25⟩

/-- A region's registers: RSP, `v`, `n`, `v + 8 h`, `h`, the region's base and length. -/
def nR : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.r12, .var 20), (.r13, .var 21), (.rbp, .var 41), (.r10, .var 40), (.rsi, .var 24),
    (.rdx, .var 25)]

/-- A small-sort cut at directive `i`: the frame's words `sw` and `ws`; the region's first `m` bytes region 2, none
for `m = 0`. -/
def scut (i m : Nat) (regs : List (Reg64 × Sym)) (ws : List Write := []) : Cut2 :=
  { cut i (if m = 0 then [] else [(24, m)]) regs (if m = 0 then [] else [2])
      (if m = 0 then [] else [(.var 24, 2, 0)]) with words := words0 ++ sw ++ ws }

def n6 : Cut2 := scut 30 0 nR

def s13 : Cut2 := scut 33 104 nR

def s9 : Cut2 := scut 264 72 nR

def n9 : Cut2 := scut 387 0 (nR ++ [(.rcx, .var 39)])

/-- Inside `sort13_optimal`: its values' registers and frame words. -/
def c13R : Fin 3 → List (Reg64 × Sym)
  | 0 => [(.rdi, .var 27), (.rbp, .var 28), (.r10, .var 30), (.r12, .var 31), (.rbx, .var 32), (.r15, .var 33),
    (.r14, .var 34), (.r9, .var 35), (.r13, .var 36), (.r8, .var 37), (.r11, .var 38)]
  | 1 => [(.r11, .var 27), (.r12, .var 28), (.r9, .var 29), (.r13, .var 30), (.rdx, .var 31), (.r15, .var 32),
    (.rbx, .var 33), (.r8, .var 34), (.rdi, .var 35), (.rbp, .var 36), (.rcx, .var 37), (.rax, .var 38)]
  | 2 => [(.r13, .var 27), (.rdi, .var 28), (.rbp, .var 29), (.r14, .var 30), (.r10, .var 31), (.rcx, .var 32),
    (.r8, .var 33), (.r11, .var 34), (.rax, .var 35), (.rbx, .var 36), (.r15, .var 38)]

def c13W : Fin 3 → List Write
  | 0 => [⟨0, 8, 8, .var 26⟩, ⟨0, 16, 8, .var 29⟩]
  | 1 => [⟨0, 24, 8, .var 26⟩, ⟨0, 16, 8, .var 37⟩]
  | 2 => [⟨0, 24, 8, .var 26⟩, ⟨0, 16, 8, .var 37⟩]

def c13 (k : Fin 3) : Cut2 :=
  scut ([119, 181, 201][k]) 104 ([(.rsp, .ptr 0 8), (.rsi, .var 24)] ++ c13R k) (lenW :: c13W k)

/-- Inside `sort9_optimal`: its values' registers; `n` and `v + 8 h` stay in R13 and RBP. -/
def c9R : Fin 3 → List (Reg64 × Sym)
  | 0 => [(.rcx, .var 26), (.r11, .var 27), (.r10, .var 28), (.r14, .var 29), (.rdx, .var 30), (.r9, .var 31),
    (.rax, .var 32), (.rbx, .var 33), (.r8, .var 34)]
  | 1 => [(.rdi, .var 26), (.rdx, .var 27), (.r15, .var 28), (.r14, .var 29), (.r8, .var 30), (.rcx, .var 31),
    (.r10, .var 32), (.rbx, .var 33), (.r9, .var 34)]
  | 2 => [(.rbx, .var 26), (.r11, .var 27), (.r8, .var 28), (.r12, .var 29), (.rax, .var 30), (.rdi, .var 31),
    (.rcx, .var 32), (.r10, .var 33), (.r9, .var 34)]

def c9 (k : Fin 3) : Cut2 :=
  scut ([306, 334, 354][k]) 72 ([(.rsp, .ptr 0 8), (.rsi, .var 24), (.r13, .var 21), (.rbp, .var 41)] ++ c9R k)
    [lenW]

/-- `sort13_optimal` as min/max terms: a stage per cut, the last the stores. -/
def net13 : List (List MM) :=
  [[.min (.at 11) (.at 5), .max (.min (.max (.at 11) (.at 5)) (.at 4)) (.min (.at 12) (.at 0)),
    .min (.min (.max (.at 11) (.at 5)) (.at 4)) (.min (.at 12) (.at 0)),
    .max (.min (.min (.at 7) (.at 3)) (.min (.at 9) (.at 2))) (.min (.min (.at 8) (.at 6)) (.min (.at 10) (.at 1))),
    .min (.min (.min (.at 7) (.at 3)) (.min (.at 9) (.at 2))) (.min (.min (.at 8) (.at 6)) (.min (.at 10) (.at 1))),
    .max (.max (.min (.at 8) (.at 6)) (.min (.at 10) (.at 1))) (.max (.min (.at 7) (.at 3)) (.min (.at 9) (.at 2))),
    .min (.max (.min (.at 8) (.at 6)) (.min (.at 10) (.at 1))) (.max (.min (.at 7) (.at 3)) (.min (.at 9) (.at 2))),
    .max (.min (.max (.at 10) (.at 1)) (.max (.at 8) (.at 6))) (.min (.max (.at 9) (.at 2)) (.max (.at 7) (.at 3))),
    .min (.min (.max (.at 10) (.at 1)) (.max (.at 8) (.at 6))) (.min (.max (.at 9) (.at 2)) (.max (.at 7) (.at 3))),
    .max (.max (.max (.at 10) (.at 1)) (.max (.at 8) (.at 6))) (.max (.max (.at 9) (.at 2)) (.max (.at 7) (.at 3))),
    .min (.max (.max (.at 10) (.at 1)) (.max (.at 8) (.at 6))) (.max (.max (.at 9) (.at 2)) (.max (.at 7) (.at 3))),
    .max (.max (.at 12) (.at 0)) (.max (.max (.at 11) (.at 5)) (.at 4)),
    .min (.max (.at 12) (.at 0)) (.max (.max (.at 11) (.at 5)) (.at 4))],
    [.max (.at 11) (.at 9), .min (.min (.at 12) (.at 7)) (.at 6), .min (.at 8) (.min (.at 5) (.at 1)),
      .max (.at 4) (.min (.min (.at 10) (.at 0)) (.at 2)), .min (.at 4) (.min (.min (.at 10) (.at 0)) (.at 2)),
      .max (.max (.min (.at 10) (.at 0)) (.at 2)) (.at 3), .min (.max (.min (.at 10) (.at 0)) (.at 2)) (.at 3),
      .max (.min (.min (.at 11) (.at 9)) (.max (.at 10) (.at 0))) (.min (.max (.at 12) (.at 7)) (.max (.at 5) (.at 1))),
        .min (.min (.min (.at 11) (.at 9)) (.max (.at 10) (.at 0))) (.min (.max (.at 12) (.at 7))
        (.max (.at 5) (.at 1))), .max (.max (.min (.at 12) (.at 7)) (.at 6)) (.max (.at 8) (.min (.at 5) (.at 1))), .min
        (.max (.min (.at 12) (.at 7)) (.at 6)) (.max (.at 8) (.min (.at 5) (.at 1))), .max
        (.max (.max (.at 12) (.at 7)) (.max (.at 5) (.at 1))) (.max (.min (.at 11) (.at 9)) (.max (.at 10) (.at 0))),
        .min (.max (.max (.at 12) (.at 7)) (.max (.at 5) (.at 1))) (.max (.min (.at 11) (.at 9))
        (.max (.at 10) (.at 0)))],
    [.at 0, .at 4, .at 9, .at 10, .max (.at 1) (.at 3), .max (.at 2) (.at 6), .max (.at 8) (.at 5),
      .min (.at 8) (.at 5), .max (.at 12) (.at 7), .min (.at 12) (.at 7),
      .max (.min (.at 2) (.at 6)) (.min (.at 1) (.at 3)), .at 11, .min (.min (.at 2) (.at 6)) (.min (.at 1) (.at 3))],
    [.at 1, .at 12, .min (.min (.at 5) (.at 4)) (.at 10),
      .min (.min (.min (.at 3) (.at 7)) (.max (.at 5) (.at 4))) (.max (.min (.at 5) (.at 4)) (.at 10)),
      .max (.min (.min (.at 3) (.at 7)) (.max (.at 5) (.at 4))) (.max (.min (.at 5) (.at 4)) (.at 10)),
      .min (.min (.max (.at 3) (.at 7)) (.min (.at 2) (.at 6))) (.max (.min (.at 3) (.at 7)) (.max (.at 5) (.at 4))),
      .max (.min (.max (.at 3) (.at 7)) (.min (.at 2) (.at 6))) (.max (.min (.at 3) (.at 7)) (.max (.at 5) (.at 4))),
      .max (.max (.at 3) (.at 7)) (.min (.at 2) (.at 6)), .min (.at 9) (.max (.at 2) (.at 6)),
      .max (.at 9) (.max (.at 2) (.at 6)), .at 8, .at 11, .at 0]]

/-- `sort9_optimal`. -/
def net9 : List (List MM) :=
  [[.min (.at 7) (.at 1), .max (.max (.at 7) (.at 1)) (.min (.at 3) (.at 0)),
    .min (.max (.at 7) (.at 1)) (.min (.at 3) (.at 0)), .max (.min (.at 8) (.at 4)) (.min (.at 5) (.at 2)),
    .min (.min (.at 8) (.at 4)) (.min (.at 5) (.at 2)), .max (.max (.at 8) (.at 4)) (.max (.at 3) (.at 0)),
    .min (.max (.at 8) (.at 4)) (.max (.at 3) (.at 0)), .max (.at 6) (.max (.at 5) (.at 2)),
    .min (.at 6) (.max (.at 5) (.at 2))],
    [.max (.at 4) (.at 2), .min (.at 4) (.at 2), .max (.at 5) (.at 1),
      .max (.min (.at 8) (.at 3)) (.min (.at 6) (.at 0)), .min (.min (.at 8) (.at 3)) (.min (.at 6) (.at 0)),
      .max (.at 7) (.max (.at 6) (.at 0)), .min (.at 7) (.max (.at 6) (.at 0)),
      .max (.min (.at 5) (.at 1)) (.max (.at 8) (.at 3)), .min (.min (.at 5) (.at 1)) (.max (.at 8) (.at 3))],
    [.at 7, .max (.at 4) (.at 1), .min (.at 4) (.at 1), .max (.at 3) (.at 0), .max (.at 8) (.at 6),
      .max (.at 2) (.at 5), .min (.at 2) (.at 5), .max (.min (.at 8) (.at 6)) (.min (.at 3) (.at 0)),
      .min (.min (.at 8) (.at 6)) (.min (.at 3) (.at 0))],
    [.at 2, .min (.at 8) (.at 1), .max (.at 8) (.at 1), .min (.min (.at 4) (.at 3)) (.at 7),
      .max (.min (.at 4) (.at 3)) (.at 7), .min (.min (.at 0) (.at 6)) (.max (.at 4) (.at 3)),
      .max (.min (.at 0) (.at 6)) (.max (.at 4) (.at 3)), .max (.at 0) (.at 6), .at 5]]

theorem net13_ok : ok01 net13 13 = true := by decide +kernel

theorem net9_ok : ok01 net9 9 = true := by decide +kernel

/-! ## The insertion -/

/-- The insertion's registers: the region's end `base + 8 len` (ghost 43), `&region[i]` (44), `8 i` (45). -/
def iR : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.r12, .var 20), (.r13, .var 21), (.rbp, .var 41), (.r10, .var 40), (.rsi, .var 24),
    (.rdx, .var 43), (.rax, .var 44), (.rcx, .var 45)]

/-- A cut of the insertion at directive `i`: one region (base ghost `b`, `m` bytes), named by `al`. -/
def icut (i : Nat) (regs : List (Reg64 × Sym)) (b m : Nat) (al : List (Sym × Nat × Int)) : Cut2 :=
  { cut i [(b, m)] regs [2] al with words := words0 ++ sw }

/-- Step `i`'s head: `region[i - 1, i + 1)` (ghost 46). -/
def ia : Cut2 := icut 415 iR 46 16 [(.var 44, 2, 8)]

/-- The hole at `p` (R8 `8 p`, ghost 47), `tmp` in RDI (48), `region[p - 1]` in R9 (49): `region[p]` (ghost 50). -/
def ib : Cut2 :=
  icut 422 (iR ++ [(.r8, .var 47), (.rdi, .var 48), (.r9, .var 49)]) 50 8 [(.bin .add .W64 (.var 24) (.var 47), 2, 0)]

/-- The hole moved to `p - 1`, before `region[p - 2]` is read: `region[p - 2]` (ghost 51). -/
def ic : Cut2 :=
  icut 426 (iR ++ [(.r8, .var 47), (.rdi, .var 48)]) 51 8 [(.bin .add .W64 (.var 24) (.var 47), 2, 16)]

/-- `tmp` into the hole at R8 (ghost 52). -/
def ie : Cut2 := icut 408 (iR ++ [(.r8, .var 52), (.rdi, .var 48)]) 52 8 [(.var 52, 2, 0)]

/-- After a region's insertion. -/
def n20 : Cut2 := scut 391 0 (nR.take 6)

/-! ## The merge -/

/-- Before the merge: `v`, `n`, `v + 8 h`, `h`; the frame and the GOT slot only, as `Qs.AtQ.shrink` takes it. -/
def t653 : Cut2 := cut 653 [] [(.rsp, .ptr 0 8), (.r12, .var 20), (.r13, .var 21), (.rbp, .var 41), (.r10, .var 40)]

/-- The frame's top: the pushes, its `48` bytes below the return address. -/
abbrev F' : Nat := 48

/-- How far the frame's top is above the frame's base. -/
abbrev dF : Nat := F - F'

/-- RSP, below the frame's top. -/
def rspT : Sym := .ptr 0 (-328)

/-- A cut of the frame's top at `i`: the GOT slot region 1, its other regions `rs` (from region 2). -/
def tcut (i : Nat) (rs : List (Nat × Nat)) (regs : List (Reg64 × Sym)) (born ro : List Nat)
    (aliases : List (Sym × Nat × Int)) (ret : Nat := 0) : Cut2 where
  i := i
  rs := [(17, F' + 8), (18, 8)] ++ rs
  regs := regs
  words := (Qs.shrinkC t653 dF F').words
  dirty := [(0, 0, F')]
  born := born
  labels := QsU.labels0
  ro := 1 :: ro
  aliases := aliases
  ret := ret

/-- The merge's start: `t653` with the frame's top as the frame. -/
def m653 : Cut2 := Qs.shrinkC t653 dF F'

/-- The output's back, as the loop's store at directive 688 forms it: `rsp + 8 n + 64` plus `8` times R9. -/
def backA : Sym :=
  .bin .add .W64 (.bin .add .W64 (.lit 64) (.bin .add .W64 rspT (.bin .mul .W64 (.var 21) (.lit 8))))
    (.bin .mul .W64 (.var 32) (.lit 8))

/-- The merge's loop: the left run's front (RDI, ghost 26) and back (RDX, 28), the right run's front (RBP, 27) and
back (RSI, 29), each a region of the slice (2 to 5, read only); the output's front (RCX, 30) and back (31, `backA`)
in the scratch (regions 6, 7); R9 minus the steps done (32), R10 minus `h` (33). -/
def mg : Cut2 :=
  tcut 662 [(26, 8), (27, 8), (28, 8), (29, 8), (30, 8), (31, 8)]
    [(.rsp, rspT), (.r12, .var 20), (.r13, .var 21), (.rdi, .var 26), (.rbp, .var 27), (.rdx, .var 28),
      (.rsi, .var 29), (.rcx, .var 30), (.r9, .var 32), (.r10, .var 33)]
    [2, 3, 4, 5, 6, 7] [2, 3, 4, 5]
    [(.var 26, 2, 0), (.var 27, 3, 0), (.var 28, 4, 0), (.var 29, 5, 0), (.var 30, 6, 0), (backA, 7, 0)]

/-- An odd `n`'s last element (directive 720, `.LBB612_25`): the fronts (RDI ghost 34, RBP 35; regions 2, 3 of the
slice, read only), the backs past their ends (RDX 36, RSI 37), the output's front (RCX 38, region 4). -/
def od : Cut2 :=
  tcut 720 [(34, 8), (35, 8), (38, 8)]
    [(.rsp, rspT), (.r12, .var 20), (.r13, .var 21), (.rdi, .var 34), (.rbp, .var 35), (.rdx, .var 36),
      (.rsi, .var 37), (.rcx, .var 38)]
    [2, 3, 4] [2, 3] [(.var 34, 2, 0), (.var 35, 3, 0), (.var 38, 4, 0)]

/-- Before `memcpy` of the scratch back into `v` (directive 705, `.LBB612_29`), with the whole frame: the call returns
to `cr`. -/
def cpF : Cut2 := cut 705 [] [(.rsp, .ptr 0 8), (.r12, .var 20), (.r13, .var 21)] [] [] [1] 711

/-- `cpF` with the frame's top as the frame, as the merge reaches it. -/
def cp : Cut2 := Qs.shrinkC cpF dF F'

/-- After `memcpy` (directive 711): the return. -/
def cr : Cut2 := cut 711 [] [(.rsp, .ptr 0 8)]

/-- The panic block, `panic_on_ord_violation`'s call (directive 740): a cut the facts rule out. -/
def panicI : Nat := 740

/-- The small sort's cuts' directives. -/
def cutsN : List Nat :=
  [12, 30, 33, 119, 181, 201, 264, 306, 334, 354, 387, 391, 408, 415, 422, 426, 653, 662, 705, 711, 720, panicI]

end

end ProverAsm.Bus.X64.Sort.QsU.Small
