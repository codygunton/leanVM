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
# `walk::<Segment>`'s `Deref`, `a2`'s second `g_log_below` (x86-64): the walks

The copy `derefB` (`GLog.Contract`): entry `6372`, the key in R12, the logarithm stored to
`32(%rsp)` (8 bytes, region `0`'s `40`).

- `entry_leaves` (6372): the index's bounds panic, or the tag byte (6388);
- `tag_leaves` (6388): the tag bit clear to the cache (6407), no slots the panic, else the slots
  (6396);
- `slot_leaves` (6396): an empty slot to the cache, the key's slot (its exponent stored) to the
  join (6485) or the miss (9913) by it, else the next slot;
- `cache_leaves` (6407): an empty cache to `GPow::find` (6453), else its probe (6423);
- `cache_walks` (6423, 6430, 6437): the probe's walks (`CacheWalks`);
- `find_leaves` (6453, 6459): `GPow::find`'s call; back, RDX stored, `None` to the miss, else
  the cache's insert;
- `ins_leaves` (6466): back from the insert, the join or the miss by the stored exponent.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.GLog.DerefB

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.SegmentsSegment
open ProverX64V3Clmul.Hints (gpowFindLabel)

@[expose] public section

/-- The directives the jumps of the copy's paths go to. -/
def jt : List (Nat × Nat) :=
  [(6384, 10625), (6391, 6407), (6393, 10649), (6401, 6407), (6403, 6478), (6406, 6396), (6410, 6453), (6429, 6443), (6438, 6469), (6442, 6430), (6448, 6453), (6452, 6423), (6461, 9913), (6467, 6485), (6468, 9913), (6473, 6485), (6474, 9913), (6483, 9913)]

/-- The registers the copy keeps. -/
def kept : List Reg64 := [.rbx, .rbp, .r12, .r13, .r14, .r15]

/-- The walks' cuts: the panics, the tag test, the index's loop, the cache's probe, its group, its
matching byte, its bucket, the call of `GPow::find`, the join and the miss. -/
def cuts : List Nat := [10625, 10649, 6388, 6396, 6407, 6423, 6430, 6437, 6453, 6485, 9913]

end

set_option Elab.async false

sym_walk wE := run code jt cuts 6372 (sNone [])
sym_walk wT := run code jt cuts 6388 (sTag .r8 .rdi)
sym_walk wL := run code jt cuts 6396 (sSlot .rdx .rdi)
sym_walk wC := run code jt cuts 6407 sNone
sym_walk wG := run code jt cuts 6423 (sGrp .rdx)
sym_walk wB := run code jt cuts 6430 sNone
sym_walk wK := run code jt cuts 6437 (sBkt .r9)
sym_walk wF := run code jt cuts 6453 sNone
sym_walk wR := run code jt cuts 6459 (sNone [])
sym_walk wI := run code jt cuts 6466 (sNone [])

/-! ## Their leaves -/

/-- **The entry** (6372): the home slot past the tags' length to the panic (10625), else the tag
byte (6388) with RCX the mask, RDX the slot count, RSI the tag bit's shift, RDI the home slot, R8
the tags. -/
public theorem entry_leaves :
    run code jt cuts 6372 (sNone []) = some
      [⟨[(boundAt 2 40 64 (.reg .r12), true)], wE.S0, .at 10625⟩,
       ⟨[(boundAt 2 40 64 (.reg .r12), false)], wE.S1, .at 6388⟩] ∧
    Quiet wE.S1 kept ∧ wE.S1.reg .rax = some (.ptr 2 0) ∧
    wE.S1.reg .rcx = some (maskAt 2 40) ∧ wE.S1.reg .rdx = some (.load 2 40 8) ∧
    wE.S1.reg .rsi = some (shAt 2 40 (.reg .r12)) ∧
    wE.S1.reg .rdi = some (homeAt 2 40 (.reg .r12)) ∧
    wE.S1.reg .r8 = some (.load 2 56 8) := by
  refine ⟨wE, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- **The tag byte** (6388): the bit clear to the cache (6407), no slots the panic (10649), else
the slots (6396) with RDX the slots' pointer; RAX, RCX, RDI kept. -/
public theorem tag_leaves :
    run code jt cuts 6388 (sTag .r8 .rdi) = some
      [⟨[(clearAt 3 .rsi, true)], wT.S0, .at 6407⟩,
       ⟨[(zeroAt .rdx, true), (clearAt 3 .rsi, false)], wT.S1, .at 10649⟩,
       ⟨[(zeroAt .rdx, false), (clearAt 3 .rsi, false)], wT.S2, .at 6396⟩] ∧
    Quiet wT.S0 kept ∧ wT.S0.reg .rax = some (.ptr 2 0) ∧
    Quiet wT.S2 (.rcx :: .rdi :: kept) ∧ wT.S2.reg .rax = some (.ptr 2 0) ∧
    wT.S2.reg .rdx = some (.load 2 32 8) := by
  refine ⟨wT, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- **The slots** (6396): an empty slot to the cache (6407); the key's slot, its exponent stored
at `32(%rsp)`, to the miss (9913) at or past `MAX_CELLS`, else to the join (6485) (one state);
else the next slot (RDI `nextAt .rdi .rcx`). -/
public theorem slot_leaves :
    run code jt cuts 6396 (sSlot .rdx .rdi) = some
      [⟨[(emptyAt 3, true)], wL.S0, .at 6407⟩,
       ⟨[(geC (.load 3 8 4), true), (keyAt 3 (.reg .r12), true), (emptyAt 3, false)], wL.S1,
         .at 9913⟩,
       ⟨[(geC (.load 3 8 4), false), (keyAt 3 (.reg .r12), true), (emptyAt 3, false)], wL.S1,
         .at 6485⟩,
       ⟨[(keyAt 3 (.reg .r12), false), (emptyAt 3, false)], wL.S2, .at 6396⟩] ∧
    Quiet wL.S0 kept ∧ wL.S0.reg .rax = some (.ptr 2 0) ∧
    (writesWithin wL.S1 derefB.dst.lim = true ∧ wL.S1.reg .rsp = some (.ptr 0 8) ∧
      (∀ r ∈ kept, wL.S1.reg r = some (.reg r)) ∧ ResW derefB.dst wL.S1 (.load 3 8 4)) ∧
    Quiet wL.S2 (.rcx :: .rdx :: kept) ∧ wL.S2.reg .rax = some (.ptr 2 0) ∧
    wL.S2.reg .rdi = some (nextAt .rdi .rcx) := by
  refine ⟨wL, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- **The cache** (6407): no items to `GPow::find` (6453), else its probe (6423) with RCX the
key's hash, RDX the control bytes, RSI the mask, RDI `0`. -/
public theorem cache_leaves :
    run code jt cuts 6407 sNone = some
      [⟨[(emptyC, true)], wC.S0, .at 6453⟩, ⟨[(emptyC, false)], wC.S1, .at 6423⟩] ∧
    Quiet wC.S0 kept ∧ wC.S0.reg .rax = some (.ptr 2 0) ∧
    Quiet wC.S1 kept ∧ wC.S1.reg .rax = some (.ptr 2 0) ∧
    wC.S1.reg .rcx = some (hashOf (.reg .r12)) ∧ wC.S1.vreg .mm0 = some (h2Of (.reg .r12)) ∧
    wC.S1.reg .rdx = some (.load 1 192 8) ∧ wC.S1.reg .rsi = some (.load 1 200 8) ∧
    wC.S1.reg .rdi = some (.lit 0) := by
  refine ⟨wC, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- **`GPow::find`'s call** (6453): the return address at `R - 8`; RDI the `GPow`, RSI the key,
RDX `MAX_CELLS`; the kept registers kept. Back (6459): RDX stored at `32(%rsp)`; `None` to the
miss (9913), else the cache's insert with RDI the cache, RSI the key, RDX reloaded. -/
public theorem find_leaves :
    run code jt cuts 6453 sNone = some [⟨[], wF.S0, .call gpowFindLabel 6459⟩] ∧
    (writesWithin wF.S0 [(0, 0, 8)] = true ∧ wF.S0.reg .rsp = some (.ptr 0 0) ∧
      wF.S0.reg .rdi = some (.ptr 2 0) ∧ wF.S0.reg .rsi = some (.reg .r12) ∧
      wF.S0.reg .rdx = some (.lit 268435456) ∧ ∀ r ∈ kept, wF.S0.reg r = some (.reg r)) ∧
    run code jt cuts 6459 (sNone []) = some
      [⟨[(noneF, true)], wR.S0, .at derefB.miss⟩,
       ⟨[(noneF, false)], wR.S1, .call cacheInsertLabel 6466⟩] ∧
    (writesWithin wR.S0 derefB.dst.lim = true ∧ wR.S0.reg .rsp = some (.ptr 0 8) ∧
      ∀ r ∈ kept, wR.S0.reg r = some (.reg r)) ∧
    (writesWithin wR.S1 ((0, 0, 8) :: derefB.dst.lim) = true ∧
      wR.S1.reg .rsp = some (.ptr 0 0) ∧ wR.S1.reg .rdi = some (.ptr 1 192) ∧
      wR.S1.reg .rsi = some (.reg .r12) ∧ wR.S1.reg .rdx = some (.reg .rdx) ∧
      ResW derefB.dst wR.S1 (.reg .rdx) ∧ ∀ r ∈ kept, wR.S1.reg r = some (.reg r)) := by
  refine ⟨wF, ?_, wR, ?_, ?_⟩ <;> decide +kernel

/-- **Back from the insert** (6466): the stored logarithm below `MAX_CELLS` to the join (6485),
else the miss (9913). -/
public theorem ins_leaves :
    run code jt cuts 6466 (sNone []) = some
      [⟨[(ltC (.load 0 40 4), true)], wI.S0, .at 6485⟩,
       ⟨[(ltC (.load 0 40 4), false)], wI.S0, .at 9913⟩] ∧
    (wI.S0.mem = [] ∧ wI.S0.reg .rsp = some (.ptr 0 8) ∧
      ∀ r ∈ derefB.dst.regs ++ kept, wI.S0.reg r = some (.reg r)) := by
  refine ⟨wI, ?_⟩
  decide +kernel

open ProverX64V3Clmul.Execute.WalkMem.Spread (grpL xL zeroOf grpMask emptyMask emptyMask1 zX)
open ProverX64V3Clmul.Pool.Fixups (zBOf clrLowOf bucketIdxOf)

/-- **The cache's probe** (6423, 6430, 6437), as `CacheWalks` has it: RDX the control bytes, R12
the key; the bucket holding the key (its exponent stored at `32(%rsp)`) to the join (6485) or the
miss (9913) by it (one state); every other leaf quiet, RAX the `GPow`. -/
public theorem cache_walks :
    CacheWalks jt cuts cuts cuts 6423 6430 6437 6453 .rdx (.reg .r12)
      [⟨[(ltC (.load 3 8 4), true), (keyC (.reg .r12), true)], wK.S0, .at 6485⟩,
       ⟨[(ltC (.load 3 8 4), false), (keyC (.reg .r12), true)], wK.S0, .at 9913⟩]
      wG.S0 wG.S1 wG.S2 wB.S0 wK.S1 wK.S2 wK.S3 ∧
    (∀ S ∈ [wG.S0, wG.S1, wG.S2, wB.S0, wK.S1, wK.S2, wK.S3],
      Quiet S kept ∧ S.reg .rax = some (.ptr 2 0)) ∧
    (writesWithin wK.S0 derefB.dst.lim = true ∧ wK.S0.reg .rsp = some (.ptr 0 8) ∧
      (∀ r ∈ kept, wK.S0.reg r = some (.reg r)) ∧ ResW derefB.dst wK.S0 (.load 3 8 4)) := by
  refine ⟨⟨wG, wB, wK, fun lf hlf ↦ ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl <;> exact ⟨by decide, _, rfl⟩
  all_goals decide +kernel

end ProverX64V3Clmul.Execute.SegWalk.GLog.DerefB
