module

public import Elf.X64.Sym.Cfg.Cut2

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64), the input: the walks' start states

From the reads done (directive 5683, `.LBB520_910`) to the rounds (5769), the code calls
`keccak_input(528(%rsp), flags, 192(%rsp))` and pushes its lanes on `keccak_steps`. The walks start
at these states (directives of `ProverX64V3Clmul.Execute.SegmentsSegment.code`):

- `cIn` (5683): RSP at region `0`'s `8` (the frame from `R - 8`, ghost 17); the call returns to
  5697;
- `cRes` (5697): also `keccak_steps`' 24 bytes (region `1`, ghost 18, read-only), its address the
  frame's word at `1328`; the result's tag to `.LBB520_1672` (10478), the lanes copied and the
  push's room to `.LBB520_914` (5749) or `grow_one`'s call (5746);
- `cE` (10478): `{closure#20}`'s call, returning to 10485, the error exit;
- `cG` (5746): `grow_one`'s call, returning to 5749;
- `cPush` (5749): `keccak_steps`' header (region `1`) and the new element's 200 bytes (region `2`,
  ghost 19), the address the code computes from the header's pointer and RBX (`laneElA`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Input

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The frame from `R - 8` (ghost 17): the return slot, 2744 bytes of locals, six pushes. -/
def frameR : Nat × Nat := (17, 2808)

/-- **The input's entry** (5683): RSP `R`. -/
def cIn : Cut2 where
  i := 5683
  rs := [frameR]
  regs := [(.rsp, .ptr 0 8)]
  words := []
  ret := 5697

/-- **Back from `keccak_input`** (5697): `keccak_steps`' 24 bytes (ghost 18), its address at
`1328(%rsp)`. -/
def cRes : Cut2 where
  i := 5697
  rs := [frameR, (18, 24)]
  regs := [(.rsp, .ptr 0 8)]
  words := [⟨0, 1336, 8, .ptr 1 0⟩]
  ro := [1]

/-- **`{closure#20}`'s call** (10478), back at the error exit 10485. -/
def cE : Cut2 where
  i := 10478
  rs := [frameR]
  regs := [(.rsp, .ptr 0 8)]
  words := []
  ret := 10485

/-- **`grow_one`'s call** (5746), back at the push 5749. -/
def cG : Cut2 where
  i := 5746
  rs := [frameR]
  regs := [(.rsp, .ptr 0 8)]
  words := []
  ret := 5749

/-- The new lanes' element: `keccak_steps`' pointer (its `8`) plus `200` RBX. -/
def laneElA : Sym := .bin .add .W64 (.load 1 8 8) (.bin .mul .W64 (.reg .rbx) (.lit 200))

/-- **The push** (5749): `keccak_steps`' header (ghost 18), its address at `1328(%rsp)`, and the
new element's 200 bytes (ghost 19) at `laneElA`. -/
def cPush : Cut2 where
  i := 5749
  rs := [frameR, (18, 24), (19, 200)]
  regs := [(.rsp, .ptr 0 8)]
  words := [⟨0, 1336, 8, .ptr 1 0⟩]
  aliases := [(laneElA, 2, 0)]

/-- The directives the jumps go to: the result's `Err` to `.LBB520_1672`, the room to
`.LBB520_914`. -/
def jt : List (Nat × Nat) := [(5698, 10478), (5745, 5749)]

/-- `keccak_input`'s flags argument (RSI): the op's bytes `1` to `4` (`1312(%rsp)`), its `u32` at
`4` shifted by `8` (`1076`, a byte) at bit `32`, by `16` (`1080`, a byte) at `40`, by `24`
(`1320`) at `48`. -/
def inFlagsS : Sym :=
  .bin .or .W64 (.bin .shl .W64 (.load 0 1328 8) (.lit 48))
    (.bin .or .W64 (.bin .shl .W64 (.un (.zext .W8) .W32 (.load 0 1088 1)) (.lit 40))
      (.bin .add .W64 (.load 0 1320 8) (.bin .shl .W64 (.un (.zext .W8) .W32 (.load 0 1084 1))
        (.lit 32))))

/-- The result's tag is `Err` (`cmpl $1, 528(%rsp)`). -/
def errC : SBool := .cmp .eq .W32 (.load 0 536 4) (.lit 1)

/-- `keccak_steps` has room: its length (`16`) is not its capacity (`0`). -/
def roomL : SBool := (SBool.cmp .eq .W64 (.load 1 16 8) (.load 1 0 8)).not

/-- The `Ok` leaf's frame writes: the lanes back to `528(%rsp)`, their copies at `848` and
`1536`, the fill at `1792`. -/
def okLim : List (Nat × Nat × Nat) :=
  [(0, 536, 736), (0, 856, 1056), (0, 1544, 1744), (0, 1800, 1808)]

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Input
