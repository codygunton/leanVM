module

public import ProverX64V3Clmul.Execute.SegWalk.GLog.States
public meta import ProverX64V3Clmul.Execute.SegWalk.GLog.States
public import ProverX64V3Clmul.Execute.SegWalk.GLog.HomeSlot
public import ProverX64V3Clmul.Execute.SegWalk.Held
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Elf.X64.Sym.WalkCmd
public import ProverX64V3Clmul.Execute.SegWalk.GLog.CacheProbe
public meta import Elf.X64.Sym.WalkCmd

/-!
# `walk::<Segment>`'s `Deref`, `a2`'s first `g_log_below` (x86-64): the walks

The copy `derefA` (`GLog.Contract`): entry `5456`, the key in RBX, the segment in RDI.

- `entry_leaves` (5456): the index's bounds panic, or the tag byte (5472);
- `tag_leaves` (5472): the tag bit clear to the cache (5491), no slots the panic, else the slots
  (5480);
- `slot_leaves` (5480): an empty slot to the cache, the key's slot to the join (6305) or the miss
  (6312) by its exponent, else the next slot;
- `cache_leaves` (5491): an empty cache to `GPow::find` (5537), else its probe (5507);
- `cache_walks` (5507, 5514, 5521): the probe's walks (`CacheWalks`);
- `find_leaves` (5537, 5543): `GPow::find`'s call; back, `None` to the miss, else the cache's
  insert;
- `ins_leaves` (5549): back from the insert, the join or the miss by the exponent.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.GLog.DerefA

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.SegmentsSegment
open ProverX64V3Clmul.Hints (gpowFindLabel)

@[expose] public section

/-- The directives the jumps of the copy's paths go to. -/
def jt : List (Nat × Nat) :=
  [(5468, 10625), (5475, 5491), (5477, 10649), (5485, 5491), (5487, 6300), (5490, 5480),
    (5494, 5537), (5513, 5527), (5522, 5552), (5526, 5514), (5532, 5537), (5536, 5507),
    (5544, 6312), (5550, 6305), (5551, 6312), (5555, 6305), (5556, 6312), (6304, 6312)]

/-- The slot's exponent (region `3`'s `8`) not below `MAX_CELLS`. -/
def bigE : SBool := (SBool.cmp .ult .W32 (.load 3 8 4) (.lit 268435456)).not

/-- The exponent (region `3`'s `8`) below `MAX_CELLS`. -/
def smallE : SBool := .cmp .ult .W32 (.load 3 8 4) (.lit 268435456)

/-- The cache has no items (the segment's `216`). -/
def emptyC : SBool := .cmp .eq .W64 (.load 1 216 8) (.lit 0)

/-- `GPow::find`'s `None` (EAX not `1`). -/
def noneF : SBool := (SBool.cmp .eq .W32 (.reg .rax) (.lit 1)).not

/-- The logarithm in R12D below `MAX_CELLS`. -/
def smallR : SBool := .cmp .ult .W32 (.reg .r12) (.lit 268435456)

/-- The registers the copy keeps. -/
def kept : List Reg64 := [.rbx, .rbp, .r13, .r14, .r15]

/-- The walks' cuts: the panics, the tag test, the index's loop, the cache's probe, its group, its
matching byte, its bucket, the call of `GPow::find`, the join and the miss. -/
def cuts : List Nat := [10625, 10649, 5472, 5480, 5491, 5507, 5514, 5521, 5537, 6305, 6312]

end

set_option Elab.async false

sym_walk wE := run code jt cuts 5456 (sNone [(.rdi, .ptr 1 0)])
sym_walk wT := run code jt cuts 5472 (sTag .r8 .rdi)
sym_walk wL := run code jt cuts 5480 (sSlot .rdx .rdi)
sym_walk wC := run code jt cuts 5491 sNone
sym_walk wG := run code jt cuts 5507 (sGrp .rdx)
sym_walk wB := run code jt cuts 5514 sNone
sym_walk wK := run code jt cuts 5521 (sBkt .r9)
sym_walk wF := run code jt cuts 5537 sNone
sym_walk wR := run code jt cuts 5543 (sNone [])
sym_walk wI := run code jt cuts 5549 (sNone [])

/-! ## Their leaves -/

/-- **The entry** (5456): the home slot past the tags' length to the panic (10625), else the tag
byte (5472) with RCX the mask, RDX the slot count, RSI the tag bit's shift, RDI the home slot, R8
the tags. -/
public theorem entry_leaves :
    run code jt cuts 5456 (sNone [(.rdi, .ptr 1 0)]) = some
      [⟨[(boundAt 2 40 64 (.reg .rbx), true)], wE.S0, .at 10625⟩,
       ⟨[(boundAt 2 40 64 (.reg .rbx), false)], wE.S1, .at 5472⟩] ∧
    Quiet wE.S1 (.r12 :: kept) ∧ wE.S1.reg .rax = some (.ptr 2 0) ∧
    wE.S1.reg .rcx = some (maskAt 2 40) ∧ wE.S1.reg .rdx = some (.load 2 40 8) ∧
    wE.S1.reg .rsi = some (shAt 2 40 (.reg .rbx)) ∧
    wE.S1.reg .rdi = some (homeAt 2 40 (.reg .rbx)) ∧
    wE.S1.reg .r8 = some (.load 2 56 8) := by
  refine ⟨wE, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- **The tag byte** (5472): the bit clear to the cache (5491), no slots the panic (10649), else
the slots (5480) with RDX the slots' pointer; RAX, RCX, RDI kept. -/
public theorem tag_leaves :
    run code jt cuts 5472 (sTag .r8 .rdi) = some
      [⟨[(clearAt 3 .rsi, true)], wT.S0, .at 5491⟩,
       ⟨[(zeroAt .rdx, true), (clearAt 3 .rsi, false)], wT.S1, .at 10649⟩,
       ⟨[(zeroAt .rdx, false), (clearAt 3 .rsi, false)], wT.S2, .at 5480⟩] ∧
    Quiet wT.S0 (.r12 :: kept) ∧ wT.S0.reg .rax = some (.ptr 2 0) ∧
    Quiet wT.S2 (.rcx :: .rdi :: .r12 :: kept) ∧ wT.S2.reg .rax = some (.ptr 2 0) ∧
    wT.S2.reg .rdx = some (.load 2 32 8) := by
  refine ⟨wT, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- **The slots** (5480): an empty slot to the cache (5491); the key's slot, its exponent in R12,
to the miss (6312) at or past `MAX_CELLS`, else to the join (6305) (one state); else the next
slot (RDI `nextAt .rdi .rcx`). -/
public theorem slot_leaves :
    run code jt cuts 5480 (sSlot .rdx .rdi) = some
      [⟨[(emptyAt 3, true)], wL.S0, .at 5491⟩,
       ⟨[(bigE, true), (keyAt 3 (.reg .rbx), true), (emptyAt 3, false)], wL.S1, .at 6312⟩,
       ⟨[(bigE, false), (keyAt 3 (.reg .rbx), true), (emptyAt 3, false)], wL.S1, .at 6305⟩,
       ⟨[(keyAt 3 (.reg .rbx), false), (emptyAt 3, false)], wL.S2, .at 5480⟩] ∧
    Quiet wL.S0 (.r12 :: kept) ∧ wL.S0.reg .rax = some (.ptr 2 0) ∧
    Quiet wL.S1 kept ∧ wL.S1.reg .rax = some (.ptr 2 0) ∧ wL.S1.reg .r12 = some (.load 3 8 4) ∧
    Quiet wL.S2 (.rcx :: .rdx :: .r12 :: kept) ∧ wL.S2.reg .rax = some (.ptr 2 0) ∧
    wL.S2.reg .rdi = some (nextAt .rdi .rcx) := by
  refine ⟨wL, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- **The cache** (5491): no items to `GPow::find` (5537), else its probe (5507) with RCX the
key's hash, RDX the control bytes, RSI the mask, RDI `0`. -/
public theorem cache_leaves :
    run code jt cuts 5491 sNone = some
      [⟨[(emptyC, true)], wC.S0, .at 5537⟩, ⟨[(emptyC, false)], wC.S1, .at 5507⟩] ∧
    Quiet wC.S0 (.r12 :: kept) ∧ wC.S0.reg .rax = some (.ptr 2 0) ∧
    Quiet wC.S1 (.r12 :: kept) ∧ wC.S1.reg .rax = some (.ptr 2 0) ∧ wC.S1.reg .rcx = some (hashOf (.reg .rbx)) ∧
    wC.S1.vreg .mm0 = some (h2Of (.reg .rbx)) ∧
    wC.S1.reg .rdx = some (.load 1 192 8) ∧ wC.S1.reg .rsi = some (.load 1 200 8) ∧
    wC.S1.reg .rdi = some (.lit 0) := by
  refine ⟨wC, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- **`GPow::find`'s call** (5537): the return address at `R - 8`; RDI the `GPow`, RSI the key,
RDX `MAX_CELLS`; R12 and the kept registers kept. Back (5543): `None` to the miss (6312), else the
cache's insert with R12 the logarithm (EDX), RDI the cache, RSI the key, RDX kept. -/
public theorem find_leaves :
    run code jt cuts 5537 sNone = some [⟨[], wF.S0, .call gpowFindLabel 5543⟩] ∧
    writesWithin wF.S0 [(0, 0, 8)] = true ∧ wF.S0.reg .rsp = some (.ptr 0 0) ∧
    wF.S0.reg .rdi = some (.ptr 2 0) ∧ wF.S0.reg .rsi = some (.reg .rbx) ∧
    wF.S0.reg .rdx = some (.lit 268435456) ∧
    (∀ r ∈ Reg64.r12 :: kept, wF.S0.reg r = some (.reg r)) ∧
    run code jt cuts 5543 (sNone []) = some
      [⟨[(noneF, true)], wR.S0, .at 6312⟩,
       ⟨[(noneF, false)], wR.S1, .call cacheInsertLabel 5549⟩] ∧
    Quiet wR.S0 (.r12 :: kept) ∧
    writesWithin wR.S1 [(0, 0, 8)] = true ∧ wR.S1.reg .rsp = some (.ptr 0 0) ∧
    wR.S1.reg .rdi = some (.ptr 1 192) ∧ wR.S1.reg .rsi = some (.reg .rbx) ∧
    wR.S1.reg .r12 = some (.un .trunc .W32 (.reg .rdx)) ∧ wR.S1.reg .rdx = some (.reg .rdx) ∧
    (∀ r ∈ kept, wR.S1.reg r = some (.reg r)) := by
  refine ⟨wF, ?_, ?_, ?_, ?_, ?_, ?_, wR, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- **Back from the insert** (5549): the logarithm below `MAX_CELLS` to the join (6305), else the
miss (6312). -/
public theorem ins_leaves :
    run code jt cuts 5549 (sNone []) = some
      [⟨[(smallR, true)], wI.S0, .at 6305⟩, ⟨[(smallR, false)], wI.S0, .at 6312⟩] ∧
    Quiet wI.S0 (.r12 :: kept) := by
  refine ⟨wI, ?_⟩
  decide +kernel

open ProverX64V3Clmul.Execute.WalkMem.Spread (grpL xL zeroOf grpMask emptyMask emptyMask1 zX)
open ProverX64V3Clmul.Pool.Fixups (zBOf clrLowOf bucketIdxOf)


/-- **The cache's probe** (5507, 5514, 5521), as `CacheWalks` has it: RDX the control bytes, RBX
the key; the bucket holding the key to the join (6305) or the miss (6312) by its exponent (one
state, R12 the exponent); every leaf quiet, RAX the `GPow`. -/
public theorem cache_walks :
    CacheWalks jt cuts cuts cuts 5507 5514 5521 5537 .rdx (.reg .rbx)
      [⟨[(smallE, true), (keyC (.reg .rbx), true)], wK.S0, .at 6305⟩,
       ⟨[(smallE, false), (keyC (.reg .rbx), true)], wK.S0, .at 6312⟩]
      wG.S0 wG.S1 wG.S2 wB.S0 wK.S1 wK.S2 wK.S3 ∧
    (∀ S ∈ [wG.S0, wG.S1, wG.S2, wB.S0, wK.S0, wK.S1, wK.S2, wK.S3],
      Quiet S kept ∧ S.reg .rax = some (.ptr 2 0)) ∧ wK.S0.reg .r12 = some (.load 3 8 4) := by
  refine ⟨⟨wG, wB, wK, fun lf hlf ↦ ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl <;> exact ⟨by decide, _, rfl⟩
  all_goals decide +kernel

end ProverX64V3Clmul.Execute.SegWalk.GLog.DerefA
