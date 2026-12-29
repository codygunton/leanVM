module

public import ProverAsm.Bus.X64.Sort.IpnKey.Cuts
public import Bridge.ProverX64V3Clmul.Code.Std.UsizeLt

/-!
# `ipnsort<usize>`'s cuts

`pcs`' `sort_unstable()` on `usize`s, as the ingested code `ProverX64V3Clmul.Std.UsizeLt.code`: 8-byte elements by `<`,
without a push: the frame (region 0) is the return address alone. The scan's cuts are `IpnKey`'s (`shape`), with
their directives:
- `c0` (1);
- `dn` (8), `up` (18): RDX `i` (ghost 20), its 8 bytes region 1 (base ghost 22) at `RDI + 8 RDX` (`idxS`); RAX, RCX
  the first two elements (ghosts 18, 19), R8 the element before `i` (21);
- `fin` (30): the run is the whole slice.

The reverse of a strictly descending run swaps blocks of `8` elements, `4` to a `vpermpd`, then single elements:
- `rv` (45): the elements `8j` to `8j + 7` (region 1, ghost 26; R8 at the fifth, ghost 29) with `n - 8 - 8j` to
  `n - 1 - 8j` (region 2, ghost 27, at `R9 + 8 R10 - 32`); R9 `v + 8n - 32` (ghost 23), R10 `-8j` (24), RAX `n / 2`
  (25), RCX the blocks' end `8 ⌊n / 16⌋` (28), RDX its negation (30);
- `tl` (70): the element `t` (region 1, ghost 26; RCX at it, ghost 29) with `n - 1 - t` (region 2, ghost 27, at
  `RSI + 8 RDX`); RSI `v + 8n - 8` (ghost 23), RDX `-t` (24), RAX `-(n / 2)` (31).
-/

namespace ProverAsm.Bus.X64.Sort.IpnU

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Sort.IpnKey

@[expose] public section

/-- `x + 8 y`, an address the code computes from a base and an index. -/
def idx8 (x y : Nat) : Sym := .bin .add .W64 (.var x) (.bin .mul .W64 (.var y) (.lit 8))

/-- The scan's element `i`: `RDI + 8 RDX`. -/
def idxS : Sym := idx8 5 20

/-- The scan's cuts. -/
def shape : Shape where
  F := 0
  c0R := keyBase
  c0W := keyRetW
  scanR := keyBase ++ [(.rax, .var 18), (.rcx, .var 19), (.rdx, .var 20), (.r8, .var 21)]
  finR := keyBase ++ [(.rax, .var 18), (.rcx, .var 19)]
  words := keyRetW
  rsz := 8
  al := [(idxS, 1, 0)]
  dnI := 8
  upI := 18
  finI := 30

/-- The registers the reverse keeps: RSP at the return address, the callee-saved ones. -/
def revBase : List (Reg64 × Sym) := [(.rsp, .ptr 0 0)] ++ keySaved

/-- The reverse's blocks of `8` elements. -/
def rv : Cut2 where
  i := 45
  rs := [(17, 8), (26, 64), (27, 64)]
  regs := revBase ++ [(.rdi, .var 5), (.rsi, .var 4), (.rax, .var 25), (.rcx, .var 28), (.rdx, .var 30),
    (.r8, .var 29), (.r9, .var 23), (.r10, .var 24)]
  words := keyRetW
  dirty := [(0, 0, 0)]
  aliases := [(.var 29, 1, 32), (idx8 23 24, 2, 32)]

/-- The reverse's single elements. -/
def tl : Cut2 where
  i := 70
  rs := [(17, 8), (26, 8), (27, 8)]
  regs := revBase ++ [(.rax, .var 31), (.rcx, .var 29), (.rdx, .var 24), (.rsi, .var 23)]
  words := keyRetW
  dirty := [(0, 0, 0)]
  aliases := [(.var 29, 1, 0), (idx8 23 24, 2, 0)]

/-- The cuts' directives. -/
def cuts : List Nat := [1, 8, 18, 30, 45, 70]

end

end ProverAsm.Bus.X64.Sort.IpnU
