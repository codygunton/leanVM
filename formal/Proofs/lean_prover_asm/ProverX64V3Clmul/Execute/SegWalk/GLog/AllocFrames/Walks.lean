module

public import ProverX64V3Clmul.Execute.SegWalk.GLog.States
public meta import ProverX64V3Clmul.Execute.SegWalk.GLog.States
public import ProverX64V3Clmul.Execute.SegWalk.GLog.HomeSlot
public import ProverX64V3Clmul.Execute.SegWalk.Held
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Elf.X64.Sym.WalkCmd
public import ProverX64V3Clmul.Execute.SegWalk.GLog.Entry
public meta import Elf.X64.Sym.WalkCmd

/-!
# `walk::<Segment>`'s `AllocFrames`' `g_log_below` (x86-64): the walks

The copy `allocFrames` (`GLog.Contract`): entry `2433`, the key in R12, the logarithm to EBP.

- `entry_leaves` (2433): the index's bounds panic, or the tag byte (2449);
- `tag_leaves` (2449): the tag bit clear to the cache (2468), no slots the panic, else the slots
  (2457);
- `slot_leaves` (2457): an empty slot to the cache, the key's slot to the join (2539) or the
  miss (9694) by its exponent, else the next slot;
- `cache_leaves` (2468): an empty cache to `GPow::find` (2514), else its probe (2484);
- `cache_walks` (2484, 2491, 2498): the probe's walks (`CacheWalks`);
- `find_leaves` (2514, 2520): `GPow::find`'s call; back, `None` to the miss, else the
  cache's insert;
- `ins_leaves` (2526): back from the insert, the join or the miss by the exponent.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.GLog.AllocFrames

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.SegmentsSegment
open ProverX64V3Clmul.Hints (gpowFindLabel)

@[expose] public section

/-- The directives the jumps of the copy's paths go to. -/
def jt : List (Nat × Nat) :=
  [(2445, 10625), (2452, 2468), (2454, 10649), (2462, 2468), (2464, 2534), (2467, 2457), (2471, 2514), (2490, 2504), (2499, 2529), (2503, 2491), (2509, 2514), (2513, 2484), (2521, 9694), (2527, 2539), (2528, 9694), (2532, 2539), (2533, 9694), (2538, 9694)]

/-- The registers the copy keeps. -/
def kept : List Reg64 := [.rbx, .r12, .r13, .r14, .r15]

/-- The walks' cuts: the panics, the tag test, the index's loop, the cache's probe, its group, its
matching byte, its bucket, the call of `GPow::find`, the join and the miss. -/
def cuts : List Nat := [10625, 10649, 2449, 2457, 2468, 2484, 2491, 2498, 2514, 2539, 9694]

end

set_option Elab.async false

sym_walk wE := run code jt cuts 2433 (sNone [])
sym_walk wT := run code jt cuts 2449 (sTag .r8 .rdi)
sym_walk wL := run code jt cuts 2457 (sSlot .rdx .rdi)
sym_walk wC := run code jt cuts 2468 sNone
sym_walk wG := run code jt cuts 2484 (sGrp .rdx)
sym_walk wB := run code jt cuts 2491 sNone
sym_walk wK := run code jt cuts 2498 (sBkt .r9)
sym_walk wF := run code jt cuts 2514 sNone
sym_walk wR := run code jt cuts 2520 (sNone [])
sym_walk wI := run code jt cuts 2526 (sNone [])

/-! ## Their leaves -/

/-- **The entry** (2433): the home slot past the tags' length to the panic (10625), else the tag
byte (2449) with RCX the mask, RDX the slot count, RSI the tag bit's shift, RDI the home slot, R8
the tags. -/
public theorem entry_leaves :
    run code jt cuts 2433 (sNone []) = some
      [⟨[(boundAt 2 40 64 (.reg .r12), true)], wE.S0, .at 10625⟩,
       ⟨[(boundAt 2 40 64 (.reg .r12), false)], wE.S1, .at 2449⟩] ∧
    Quiet wE.S1 (.rbp :: kept) ∧ wE.S1.reg .rax = some (.ptr 2 0) ∧
    wE.S1.reg .rcx = some (maskAt 2 40) ∧ wE.S1.reg .rdx = some (.load 2 40 8) ∧
    wE.S1.reg .rsi = some (shAt 2 40 (.reg .r12)) ∧
    wE.S1.reg .rdi = some (homeAt 2 40 (.reg .r12)) ∧
    wE.S1.reg .r8 = some (.load 2 56 8) := by
  refine ⟨wE, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- **The tag byte** (2449): the bit clear to the cache (2468), no slots the panic (10649), else
the slots (2457) with RDX the slots' pointer; RAX, RCX, RDI kept. -/
public theorem tag_leaves :
    run code jt cuts 2449 (sTag .r8 .rdi) = some
      [⟨[(clearAt 3 .rsi, true)], wT.S0, .at 2468⟩,
       ⟨[(zeroAt .rdx, true), (clearAt 3 .rsi, false)], wT.S1, .at 10649⟩,
       ⟨[(zeroAt .rdx, false), (clearAt 3 .rsi, false)], wT.S2, .at 2457⟩] ∧
    Quiet wT.S0 (.rbp :: kept) ∧ wT.S0.reg .rax = some (.ptr 2 0) ∧
    Quiet wT.S2 (.rcx :: .rdi :: .rbp :: kept) ∧ wT.S2.reg .rax = some (.ptr 2 0) ∧
    wT.S2.reg .rdx = some (.load 2 32 8) := by
  refine ⟨wT, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- **The slots** (2457): an empty slot to the cache (2468); the key's slot, its exponent in
EBP, to the join (2539) or the miss (9694) by `gtC` (one state); else the next slot
(RDI `nextAt .rdi .rcx`). -/
public theorem slot_leaves :
    run code jt cuts 2457 (sSlot .rdx .rdi) = some
      [⟨[(emptyAt 3, true)], wL.S0, .at 2468⟩,
       ⟨[(gtC (.load 3 8 4), true), (keyAt 3 (.reg .r12), true), (emptyAt 3, false)], wL.S1,
         .at 9694⟩,
       ⟨[(gtC (.load 3 8 4), false), (keyAt 3 (.reg .r12), true), (emptyAt 3, false)], wL.S1,
         .at 2539⟩,
       ⟨[(keyAt 3 (.reg .r12), false), (emptyAt 3, false)], wL.S2, .at 2457⟩] ∧
    Quiet wL.S0 (.rbp :: kept) ∧ wL.S0.reg .rax = some (.ptr 2 0) ∧
    Quiet wL.S1 kept ∧ wL.S1.reg .rax = some (.ptr 2 0) ∧
    wL.S1.reg .rbp = some (.load 3 8 4) ∧
    Quiet wL.S2 (.rcx :: .rdx :: .rbp :: kept) ∧ wL.S2.reg .rax = some (.ptr 2 0) ∧
    wL.S2.reg .rdi = some (nextAt .rdi .rcx) := by
  refine ⟨wL, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- **The cache** (2468): no items to `GPow::find` (2514), else its probe (2484) with RCX the
key's hash, RDX the control bytes, RSI the mask, RDI `0`. -/
public theorem cache_leaves :
    run code jt cuts 2468 sNone = some
      [⟨[(emptyC, true)], wC.S0, .at 2514⟩, ⟨[(emptyC, false)], wC.S1, .at 2484⟩] ∧
    Quiet wC.S0 (.rbp :: kept) ∧ wC.S0.reg .rax = some (.ptr 2 0) ∧
    Quiet wC.S1 (.rbp :: kept) ∧ wC.S1.reg .rax = some (.ptr 2 0) ∧
    wC.S1.reg .rcx = some (hashOf (.reg .r12)) ∧ wC.S1.vreg .mm0 = some (h2Of (.reg .r12)) ∧
    wC.S1.reg .rdx = some (.load 1 192 8) ∧ wC.S1.reg .rsi = some (.load 1 200 8) ∧
    wC.S1.reg .rdi = some (.lit 0) := by
  refine ⟨wC, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- **`GPow::find`'s call** (2514): the return address at `R - 8`; RDI the `GPow`, RSI the key,
RDX `MAX_CELLS`; the kept registers kept. Back (2520): `None` to the miss (9694), else the
cache's insert with EBP the logarithm (EDX), RDI the cache, RSI the key, RDX kept. -/
public theorem find_leaves :
    run code jt cuts 2514 sNone = some [⟨[], wF.S0, .call gpowFindLabel 2520⟩] ∧
    (writesWithin wF.S0 [(0, 0, 8)] = true ∧ wF.S0.reg .rsp = some (.ptr 0 0) ∧
      wF.S0.reg .rdi = some (.ptr 2 0) ∧ wF.S0.reg .rsi = some (.reg .r12) ∧
      wF.S0.reg .rdx = some (.lit 268435456) ∧ ∀ r ∈ kept, wF.S0.reg r = some (.reg r)) ∧
    run code jt cuts 2520 (sNone []) = some
      [⟨[(noneF, true)], wR.S0, .at allocFrames.miss⟩,
       ⟨[(noneF, false)], wR.S1, .call cacheInsertLabel 2526⟩] ∧
    (writesWithin wR.S0 allocFrames.dst.lim = true ∧ wR.S0.reg .rsp = some (.ptr 0 8) ∧
      ∀ r ∈ kept, wR.S0.reg r = some (.reg r)) ∧
    (writesWithin wR.S1 ((0, 0, 8) :: allocFrames.dst.lim) = true ∧
      wR.S1.reg .rsp = some (.ptr 0 0) ∧ wR.S1.reg .rdi = some (.ptr 1 192) ∧
      wR.S1.reg .rsi = some (.reg .r12) ∧ wR.S1.reg .rdx = some (.reg .rdx) ∧
      ResW allocFrames.dst wR.S1 (.un .trunc .W32 (.reg .rdx)) ∧
      ∀ r ∈ kept, wR.S1.reg r = some (.reg r)) := by
  refine ⟨wF, ?_, wR, ?_, ?_⟩ <;> decide +kernel

/-- **Back from the insert** (2526): the logarithm at most `MAX_CELLS - 1` to the join (2539),
else the miss (9694). -/
public theorem ins_leaves :
    run code jt cuts 2526 (sNone []) = some
      [⟨[(leC (.reg .rbp), true)], wI.S0, .at 2539⟩,
       ⟨[(leC (.reg .rbp), false)], wI.S0, .at 9694⟩] ∧
    (wI.S0.mem = [] ∧ wI.S0.reg .rsp = some (.ptr 0 8) ∧
      ∀ r ∈ allocFrames.dst.regs ++ kept, wI.S0.reg r = some (.reg r)) := by
  refine ⟨wI, ?_⟩
  decide +kernel

open ProverX64V3Clmul.Execute.WalkMem.Spread (grpL xL zeroOf grpMask emptyMask emptyMask1 zX)
open ProverX64V3Clmul.Pool.Fixups (zBOf clrLowOf bucketIdxOf)

/-- **The cache's probe** (2484, 2491, 2498), as `CacheWalks` has it: RDX the control bytes,
R12 the key; the bucket holding the key to the join (2539) or the miss (9694) by its exponent
(one state, EBP the exponent); every leaf quiet, RAX the `GPow`. -/
public theorem cache_walks :
    CacheWalks jt cuts cuts cuts 2484 2491 2498 2514 .rdx (.reg .r12)
      [⟨[(leC (.load 3 8 4), true), (keyC (.reg .r12), true)], wK.S0, .at 2539⟩,
       ⟨[(leC (.load 3 8 4), false), (keyC (.reg .r12), true)], wK.S0, .at 9694⟩]
      wG.S0 wG.S1 wG.S2 wB.S0 wK.S1 wK.S2 wK.S3 ∧
    (∀ S ∈ [wG.S0, wG.S1, wG.S2, wB.S0, wK.S0, wK.S1, wK.S2, wK.S3],
      Quiet S kept ∧ S.reg .rax = some (.ptr 2 0)) ∧ wK.S0.reg .rbp = some (.load 3 8 4) := by
  refine ⟨⟨wG, wB, wK, fun lf hlf ↦ ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl <;> exact ⟨by decide, _, rfl⟩
  all_goals decide +kernel

end ProverX64V3Clmul.Execute.SegWalk.GLog.AllocFrames
