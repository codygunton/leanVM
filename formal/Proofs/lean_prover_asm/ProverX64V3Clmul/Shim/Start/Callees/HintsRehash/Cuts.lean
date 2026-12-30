module

public import Elf.X64.Sym.Cfg.Got
public import ProverX64V3Clmul.Shim.Start.Callees.HintsRehash.Arith
public import Bridge.ProverX64V3Clmul.Code.Isa.IsaRHintClosure0

namespace ProverX64V3Clmul.Shim.Start.HintsRehash

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Isa.IsaRHintClosure0 (code)

set_option Elab.async false

/-!
# `reserve_rehash` (the hint map's copy) on the empty table: its cuts

`RawTable<(u32, Vec<RHint>)>::reserve_rehash` (`Isa.IsaRHintClosure0`) as `start` calls it: on the
empty table (the mask and the items `0`, known words of the entry) for `add ≥ 1` entries, `Fallible`
(R8 `0`). The live path is the resize with no items. The walks are `HintsRehash.lean`'s. The cuts (the frame of 112 bytes: six pushes, 56
bytes, the callee's return slot; region 1 the table's header, 32 bytes at RDI; regions 2 and 3 the GOT
slots of `malloc` and `memset`):

- `entry`; `b10` (`.LBB5_10`, the bucket count in R12, ghost `20`), `ov` (`.LBB5_52`, the capacity
  overflow: `Err(CapacityOverflow)`, or `panic_fmt` under `Infallible`);
- `pm` after `malloc` (its result ghost `21`), `ae` (`.LBB5_46`, the allocation failed:
  `Err(AllocError)`, or `handle_alloc_error` under `Infallible`);
- `pz` after `memset(ctrl, 0xFF, buckets + 16)`: the header's writes and the return.

The in-place rehash (`.LBB5_4`) and the loop over full buckets (`.LBB5_15`) are dead: `add ≥ 1` is
more than half the empty table's capacity, and it has no items.
-/

@[expose] public section

/-- The runtime functions the copy calls through the GOT. -/
def syms : List Label := ["malloc", "memset"]

/-- The entry: the frame (112 bytes), region 1 the header (RDI, 32 bytes; its mask and items `0`),
regions 2 and 3 the GOT slots. -/
def entry : Cut2 :=
  Cut2.entry 112 [(5, 32)] (gotLabs syms) (gotWords 1 syms ++ [⟨1, 8, 8, .lit 0⟩, ⟨1, 24, 8, .lit 0⟩])
    0 (gotRo 1 2)

/-- The return address and the six pushed registers. -/
def frameWords : List Write :=
  [⟨0, 112, 8, .var 16⟩, ⟨0, 104, 8, .var 7⟩, ⟨0, 96, 8, .var 15⟩, ⟨0, 88, 8, .var 14⟩,
    ⟨0, 80, 8, .var 13⟩, ⟨0, 72, 8, .var 12⟩, ⟨0, 64, 8, .var 1⟩]

/-- The GOT slots' words. -/
def slotWords : List Write := [⟨2, 0, 8, .label "malloc"⟩, ⟨3, 0, 8, .label "memset"⟩]

/-- A cut inside the function at `i`, its calls returning to `ret`, with the registers `regs` and the
frame's words `words`. -/
def mid (i ret : Nat) (regs : List (Reg64 × Sym)) (words : List Write) : Cut2 where
  i := i
  rs := [(17, 120), (5, 32), (18, 8), (19, 8)]
  regs := (.rsp, .ptr 0 8) :: regs
  words := frameWords ++ slotWords ++ words
  dirty := [(0, 0, 112)]
  labels := [(gotLabel "malloc", 2), (gotLabel "memset", 3)]
  ret := ret
  ro := [2, 3]

/-- `.LBB5_52`: the capacity overflow. -/
def ov : Cut2 := mid 91 527 [(.r8, .var 8)] []

/-- `.LBB5_10`: the buckets (ghost `20`) in R12; RBX the old mask `0`; the header's address and
the items `0` at `16(%rsp)`, `24(%rsp)`. -/
def b10 : Cut2 :=
  mid 79 100 [(.r8, .var 8), (.r12, .var 20), (.rbx, .lit 0)] [⟨0, 24, 8, .ptr 1 0⟩, ⟨0, 32, 8, .lit 0⟩]

/-- The block's size, `33 · buckets + 16`. -/
def nb : Sym := .bin .add .W64 (.bin .shl .W64 (.var 20) (.lit 5)) (.bin .add .W64 (.var 20) (.lit 16))

/-- R8D at `40(%rsp)`. -/
def r8d : Write := ⟨0, 48, 4, .un .trunc .W32 (.var 8)⟩

/-- After `malloc`: RAX its result (ghost `21`). -/
def pm : Cut2 :=
  mid 100 117 [(.rax, .var 21), (.rbx, .lit 0), (.rbp, nb), (.r12, .var 20),
    (.r13, .bin .shl .W64 (.var 20) (.lit 5)), (.r15, .bin .add .W64 (.var 20) (.lit 16))]
    [⟨0, 24, 8, .ptr 1 0⟩, ⟨0, 32, 8, .lit 0⟩, r8d]

/-- `.LBB5_46`: `malloc` failed. -/
def ae : Cut2 := mid 490 497 [] [r8d]

/-- The new control bytes, `block + 32 · buckets`. -/
def ctrlS : Sym := .bin .add .W64 (.bin .shl .W64 (.var 20) (.lit 5)) (.var 21)

/-- After `memset`: R14 the control bytes, RBP the mask, `48(%rsp)` the capacity (ghost `22`, `capS`
at the call). -/
def pz : Cut2 :=
  mid 117 0 [(.rbx, .lit 0), (.rbp, .bin .add .W64 (.var 20) (.lit 18446744073709551615)),
    (.r14, ctrlS)] [⟨0, 24, 8, .ptr 1 0⟩, ⟨0, 32, 8, .lit 0⟩, ⟨0, 56, 8, .var 22⟩]

end

end ProverX64V3Clmul.Shim.Start.HintsRehash
