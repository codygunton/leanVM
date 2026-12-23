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
# `walk::<Segment>`'s `AllocArm`'s `g_log_below` (x86-64): the walks

The copy `allocArm` (`GLog.Contract`): entry `2282`, the key in RBX, the logarithm to EBP.

- `entry_leaves` (2282): the index's bounds panic, or the tag byte (2298);
- `tag_leaves` (2298): the tag bit clear to the cache (2317), no slots the panic, else the slots
  (2306);
- `slot_leaves` (2306): an empty slot to the cache, the key's slot to the join (2388) or the
  miss (9681) by its exponent, else the next slot;
- `cache_leaves` (2317): an empty cache to `GPow::find` (2363), else its probe (2333);
- `cache_walks` (2333, 2340, 2347): the probe's walks (`CacheWalks`);
- `find_leaves` (2363, 2369): `GPow::find`'s call; back, `None` to the miss, else the
  cache's insert;
- `ins_leaves` (2375): back from the insert, the join or the miss by the exponent.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.GLog.AllocArm

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.SegmentsSegment
open ProverX64V3Clmul.Hints (gpowFindLabel)

@[expose] public section

/-- The directives the jumps of the copy's paths go to. -/
def jt : List (Nat × Nat) :=
  [(2294, 10625), (2301, 2317), (2303, 10649), (2311, 2317), (2313, 2383), (2316, 2306), (2320, 2363), (2339, 2353), (2348, 2378), (2352, 2340), (2358, 2363), (2362, 2333), (2370, 9681), (2376, 2388), (2377, 9681), (2381, 2388), (2382, 9681), (2387, 9681)]

/-- The registers the copy keeps. -/
def kept : List Reg64 := [.rbx, .r12, .r13, .r14, .r15]

/-- The walks' cuts: the panics, the tag test, the index's loop, the cache's probe, its group, its
matching byte, its bucket, the call of `GPow::find`, the join and the miss. -/
def cuts : List Nat := [10625, 10649, 2298, 2306, 2317, 2333, 2340, 2347, 2363, 2388, 9681]

end

set_option Elab.async false

sym_walk wE := run code jt cuts 2282 (sNone [])
sym_walk wT := run code jt cuts 2298 (sTag .r8 .rdi)
sym_walk wL := run code jt cuts 2306 (sSlot .rdx .rdi)
sym_walk wC := run code jt cuts 2317 sNone
sym_walk wG := run code jt cuts 2333 (sGrp .rdx)
sym_walk wB := run code jt cuts 2340 sNone
sym_walk wK := run code jt cuts 2347 (sBkt .r9)
sym_walk wF := run code jt cuts 2363 sNone
sym_walk wR := run code jt cuts 2369 (sNone [])
sym_walk wI := run code jt cuts 2375 (sNone [])

/-! ## Their leaves -/

/-- **The entry** (2282): the home slot past the tags' length to the panic (10625), else the tag
byte (2298) with RCX the mask, RDX the slot count, RSI the tag bit's shift, RDI the home slot, R8
the tags. -/
public theorem entry_leaves :
    run code jt cuts 2282 (sNone []) = some
      [⟨[(boundAt 2 40 64 (.reg .rbx), true)], wE.S0, .at 10625⟩,
       ⟨[(boundAt 2 40 64 (.reg .rbx), false)], wE.S1, .at 2298⟩] ∧
    Quiet wE.S1 (.rbp :: kept) ∧ wE.S1.reg .rax = some (.ptr 2 0) ∧
    wE.S1.reg .rcx = some (maskAt 2 40) ∧ wE.S1.reg .rdx = some (.load 2 40 8) ∧
    wE.S1.reg .rsi = some (shAt 2 40 (.reg .rbx)) ∧
    wE.S1.reg .rdi = some (homeAt 2 40 (.reg .rbx)) ∧
    wE.S1.reg .r8 = some (.load 2 56 8) := by
  refine ⟨wE, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- **The tag byte** (2298): the bit clear to the cache (2317), no slots the panic (10649), else
the slots (2306) with RDX the slots' pointer; RAX, RCX, RDI kept. -/
public theorem tag_leaves :
    run code jt cuts 2298 (sTag .r8 .rdi) = some
      [⟨[(clearAt 3 .rsi, true)], wT.S0, .at 2317⟩,
       ⟨[(zeroAt .rdx, true), (clearAt 3 .rsi, false)], wT.S1, .at 10649⟩,
       ⟨[(zeroAt .rdx, false), (clearAt 3 .rsi, false)], wT.S2, .at 2306⟩] ∧
    Quiet wT.S0 (.rbp :: kept) ∧ wT.S0.reg .rax = some (.ptr 2 0) ∧
    Quiet wT.S2 (.rcx :: .rdi :: .rbp :: kept) ∧ wT.S2.reg .rax = some (.ptr 2 0) ∧
    wT.S2.reg .rdx = some (.load 2 32 8) := by
  refine ⟨wT, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- **The slots** (2306): an empty slot to the cache (2317); the key's slot, its exponent in
EBP, to the join (2388) or the miss (9681) by `gtC` (one state); else the next slot
(RDI `nextAt .rdi .rcx`). -/
public theorem slot_leaves :
    run code jt cuts 2306 (sSlot .rdx .rdi) = some
      [⟨[(emptyAt 3, true)], wL.S0, .at 2317⟩,
       ⟨[(gtC (.load 3 8 4), true), (keyAt 3 (.reg .rbx), true), (emptyAt 3, false)], wL.S1,
         .at 9681⟩,
       ⟨[(gtC (.load 3 8 4), false), (keyAt 3 (.reg .rbx), true), (emptyAt 3, false)], wL.S1,
         .at 2388⟩,
       ⟨[(keyAt 3 (.reg .rbx), false), (emptyAt 3, false)], wL.S2, .at 2306⟩] ∧
    Quiet wL.S0 (.rbp :: kept) ∧ wL.S0.reg .rax = some (.ptr 2 0) ∧
    Quiet wL.S1 kept ∧ wL.S1.reg .rax = some (.ptr 2 0) ∧
    wL.S1.reg .rbp = some (.load 3 8 4) ∧
    Quiet wL.S2 (.rcx :: .rdx :: .rbp :: kept) ∧ wL.S2.reg .rax = some (.ptr 2 0) ∧
    wL.S2.reg .rdi = some (nextAt .rdi .rcx) := by
  refine ⟨wL, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- **The cache** (2317): no items to `GPow::find` (2363), else its probe (2333) with RCX the
key's hash, RDX the control bytes, RSI the mask, RDI `0`. -/
public theorem cache_leaves :
    run code jt cuts 2317 sNone = some
      [⟨[(emptyC, true)], wC.S0, .at 2363⟩, ⟨[(emptyC, false)], wC.S1, .at 2333⟩] ∧
    Quiet wC.S0 (.rbp :: kept) ∧ wC.S0.reg .rax = some (.ptr 2 0) ∧
    Quiet wC.S1 (.rbp :: kept) ∧ wC.S1.reg .rax = some (.ptr 2 0) ∧
    wC.S1.reg .rcx = some (hashOf (.reg .rbx)) ∧ wC.S1.vreg .mm0 = some (h2Of (.reg .rbx)) ∧
    wC.S1.reg .rdx = some (.load 1 192 8) ∧ wC.S1.reg .rsi = some (.load 1 200 8) ∧
    wC.S1.reg .rdi = some (.lit 0) := by
  refine ⟨wC, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- **`GPow::find`'s call** (2363): the return address at `R - 8`; RDI the `GPow`, RSI the key,
RDX `MAX_CELLS`; the kept registers kept. Back (2369): `None` to the miss (9681), else the
cache's insert with EBP the logarithm (EDX), RDI the cache, RSI the key, RDX kept. -/
public theorem find_leaves :
    run code jt cuts 2363 sNone = some [⟨[], wF.S0, .call gpowFindLabel 2369⟩] ∧
    (writesWithin wF.S0 [(0, 0, 8)] = true ∧ wF.S0.reg .rsp = some (.ptr 0 0) ∧
      wF.S0.reg .rdi = some (.ptr 2 0) ∧ wF.S0.reg .rsi = some (.reg .rbx) ∧
      wF.S0.reg .rdx = some (.lit 268435456) ∧ ∀ r ∈ kept, wF.S0.reg r = some (.reg r)) ∧
    run code jt cuts 2369 (sNone []) = some
      [⟨[(noneF, true)], wR.S0, .at allocArm.miss⟩,
       ⟨[(noneF, false)], wR.S1, .call cacheInsertLabel 2375⟩] ∧
    (writesWithin wR.S0 allocArm.dst.lim = true ∧ wR.S0.reg .rsp = some (.ptr 0 8) ∧
      ∀ r ∈ kept, wR.S0.reg r = some (.reg r)) ∧
    (writesWithin wR.S1 ((0, 0, 8) :: allocArm.dst.lim) = true ∧
      wR.S1.reg .rsp = some (.ptr 0 0) ∧ wR.S1.reg .rdi = some (.ptr 1 192) ∧
      wR.S1.reg .rsi = some (.reg .rbx) ∧ wR.S1.reg .rdx = some (.reg .rdx) ∧
      ResW allocArm.dst wR.S1 (.un .trunc .W32 (.reg .rdx)) ∧
      ∀ r ∈ kept, wR.S1.reg r = some (.reg r)) := by
  refine ⟨wF, ?_, wR, ?_, ?_⟩ <;> decide +kernel

/-- **Back from the insert** (2375): the logarithm at most `MAX_CELLS - 1` to the join (2388),
else the miss (9681). -/
public theorem ins_leaves :
    run code jt cuts 2375 (sNone []) = some
      [⟨[(leC (.reg .rbp), true)], wI.S0, .at 2388⟩,
       ⟨[(leC (.reg .rbp), false)], wI.S0, .at 9681⟩] ∧
    (wI.S0.mem = [] ∧ wI.S0.reg .rsp = some (.ptr 0 8) ∧
      ∀ r ∈ allocArm.dst.regs ++ kept, wI.S0.reg r = some (.reg r)) := by
  refine ⟨wI, ?_⟩
  decide +kernel

open ProverX64V3Clmul.Execute.WalkMem.Spread (grpL xL zeroOf grpMask emptyMask emptyMask1 zX)
open ProverX64V3Clmul.Pool.Fixups (zBOf clrLowOf bucketIdxOf)

/-- **The cache's probe** (2333, 2340, 2347), as `CacheWalks` has it: RDX the control bytes,
RBX the key; the bucket holding the key to the join (2388) or the miss (9681) by its exponent
(one state, EBP the exponent); every leaf quiet, RAX the `GPow`. -/
public theorem cache_walks :
    CacheWalks jt cuts cuts cuts 2333 2340 2347 2363 .rdx (.reg .rbx)
      [⟨[(leC (.load 3 8 4), true), (keyC (.reg .rbx), true)], wK.S0, .at 2388⟩,
       ⟨[(leC (.load 3 8 4), false), (keyC (.reg .rbx), true)], wK.S0, .at 9681⟩]
      wG.S0 wG.S1 wG.S2 wB.S0 wK.S1 wK.S2 wK.S3 ∧
    (∀ S ∈ [wG.S0, wG.S1, wG.S2, wB.S0, wK.S0, wK.S1, wK.S2, wK.S3],
      Quiet S kept ∧ S.reg .rax = some (.ptr 2 0)) ∧ wK.S0.reg .rbp = some (.load 3 8 4) := by
  refine ⟨⟨wG, wB, wK, fun lf hlf ↦ ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl <;> exact ⟨by decide, _, rfl⟩
  all_goals decide +kernel

end ProverX64V3Clmul.Execute.SegWalk.GLog.AllocArm
