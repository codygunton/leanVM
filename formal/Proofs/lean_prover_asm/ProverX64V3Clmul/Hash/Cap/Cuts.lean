module

public import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverX64V3Clmul.Code.Std.AllocGlobal

/-!
# `fallible_with_capacity`, x86v3clmul: its cuts

`hashbrown`'s `RawTableInner::fallible_with_capacity::<Global>` (`Std.AllocGlobal`). The frame is 64
bytes (six pushes, 8 bytes, the callee's return slot); region 1 the header written, 32 bytes at RDI;
regions 2 and 3 the GOT slots of `malloc` and `memset`. The cuts:

- `entry`; `bk` (`.LBB_4`, the bucket count in R13, ghost `20`); `ov` (`.LBB_16`, the capacity
  overflow's panic);
- `zero` (`.LBB_8`, a layout of 0 bytes) and `small` (`.LBB_11`, `posix_memalign` for one below 16
  bytes): dead;
- `pm` after `malloc` (its result ghost `21`); `ae` (`.LBB_15`, `handle_alloc_error`);
- `pz` after `memset(ctrl, 0xFF, buckets + 16)`: the header's writes and the return.
-/

namespace ProverX64V3Clmul.HashCap

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Std.AllocGlobal (code)

set_option Elab.async false

@[expose] public section

/-- The runtime functions the copy calls through the GOT. -/
def syms : List Label := ["malloc", "memset"]

/-- The entry: the frame (64 bytes), region 1 the header, regions 2 and 3 the GOT slots. -/
def entry : Cut2 := Cut2.entry 64 [(5, 32)] (gotLabs syms) (gotWords 1 syms) 0 (gotRo 1 2)

/-- The return address and the six pushed registers. -/
def frameWords : List Write :=
  [⟨0, 64, 8, .var 16⟩, ⟨0, 56, 8, .var 7⟩, ⟨0, 48, 8, .var 15⟩, ⟨0, 40, 8, .var 14⟩,
    ⟨0, 32, 8, .var 13⟩, ⟨0, 24, 8, .var 12⟩, ⟨0, 16, 8, .var 1⟩]

/-- The GOT slots' words. -/
def slotWords : List Write := [⟨2, 0, 8, .label "malloc"⟩, ⟨3, 0, 8, .label "memset"⟩]

/-- A cut inside the function at `i`, its calls returning to `ret`, with the registers `regs`. -/
def mid (i ret : Nat) (regs : List (Reg64 × Sym)) : Cut2 where
  i := i
  rs := [(17, 72), (5, 32), (18, 8), (19, 8)]
  regs := (.rsp, .ptr 0 8) :: (.rbx, .ptr 1 0) :: regs
  words := frameWords ++ slotWords
  dirty := [(0, 0, 64)]
  labels := [(gotLabel "malloc", 2), (gotLabel "memset", 3)]
  ret := ret
  ro := [2, 3]

/-- The buckets' bytes, rounded up to 16: `(size · buckets + 15) &&& -16`. -/
def xS : Sym :=
  .bin .and .W64 (.bin .add .W64 (.lit 15) (.bin .mul .W64 (.var 4) (.var 20))) (.lit 18446744073709551600)

/-- The control bytes' count, `buckets + 16`. -/
def nS : Sym := .bin .add .W64 (.var 20) (.lit 16)

/-- The block's size. -/
def tS : Sym := .bin .add .W64 xS nS

/-- `bucket_mask_to_capacity(buckets - 1)` as the code computes it. -/
def capS : Sym :=
  .ite (.cmp .ult .W64 (.var 20) (.lit 9)) (.bin .add .W64 (.var 20) (.lit 18446744073709551615))
    (.bin .sub .W64 (.bin .and .W64 (.var 20) (.lit 18446744073709551608))
      (.bin .shr .W64 (.var 20) (.lit 3)))

/-- The new control bytes. -/
def ctrlS : Sym := .bin .add .W64 xS (.var 21)

/-- The mask, `buckets - 1`. -/
def mS : Sym := .bin .add .W64 (.var 20) (.lit 18446744073709551615)

/-- `.LBB_4`: the buckets (ghost `20`) in R13, the entry's size in RSI. -/
def bk : Cut2 := mid 34 64 [(.r13, .var 20), (.rsi, .var 4)]

/-- `.LBB_16`: the capacity overflow. -/
def ov : Cut2 := mid 51 56 []

/-- `.LBB_8`: a layout of 0 bytes. -/
def zero : Cut2 := mid 67 97 []

/-- `.LBB_11`: a layout below 16 bytes. -/
def small : Cut2 := mid 70 76 []

/-- After `malloc`: RAX its result (ghost `21`). -/
def pm : Cut2 := mid 64 97 [(.rax, .var 21), (.r13, .var 20), (.r14, nS), (.rbp, xS)]

/-- `.LBB_15`: `malloc` failed. -/
def ae : Cut2 := mid 109 113 []

/-- After `memset`: R12 the control bytes, R15 the mask, RBP the capacity (ghost `22`, `capS` at the
call). -/
def pz : Cut2 := mid 97 0 [(.r12, ctrlS), (.r15, mS), (.rbp, .var 22)]

/-- `x · 8`. -/
def yS : Sym := .bin .shl .W64 (.var 3) (.lit 3)

/-- `x · 8 · M7 / 2^64`. -/
def hS : Sym := .bin .mulhi .W64 (.lit 2635249153387078803) yS

/-- `x · 8 / 7`, less one. -/
def uS : Sym :=
  .bin .sub .W64 (.bin .shr .W64 (.bin .add .W64 hS (.bin .shr .W64 (.bin .sub .W64 yS hS) (.lit 1))) (.lit 2))
    (.lit 1)

/-- The bucket count for `x ≥ 15`. -/
def bigS : Sym := .bin .add .W64 (.bin .shr .W64 (.lit 18446744073709551615) (.un .clz .W64 uS)) (.lit 1)

/-- The bucket count for `x < 15`. -/
def smallS : Sym :=
  .ite (SBool.cmp .ult .W64 (.var 3) (.lit 4)).not
    (.bin .add .W64 (.lit 8) (.bin .and .W32 (.un .trunc .W32 (.var 3)) (.lit 8))) (.lit 4)

/-- The layout's size as the code checks it: no carry and at most `isize::MAX - 15`. -/
def layC : SBool :=
  .cmp .eq .W8 (.bin .or .W8
    (.bin .merge .W8 (.lit 9223372036854775792)
      (.ite ((SBool.cmp .ult .W64 tS (.lit 9223372036854775792)).not.and
        (SBool.cmp .eq .W64 tS (.lit 9223372036854775792)).not) (.lit 1) (.lit 0)))
    (.bin .merge .W8 (.reg .rcx) (.ite (.cmp .addC .W64 xS nS) (.lit 1) (.lit 0)))) (.lit 0)

/-- The product's check: at most `2^64 - 16`. -/
def mulGt : SBool :=
  (SBool.cmp .ult .W64 (.bin .mul .W64 (.var 4) (.var 20)) (.lit 18446744073709551600)).not.and
    (SBool.cmp .eq .W64 (.bin .mul .W64 (.var 4) (.var 20)) (.lit 18446744073709551600)).not

end

end ProverX64V3Clmul.HashCap
