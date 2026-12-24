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
# `walk::<Segment>`'s `Jump`, `f`'s `g_log_below` (x86-64): the walks

The copy `jumpF` (`GLog.Contract`): entry `6860`, the key at `32(%rsp)` (region `0`'s `40`), the
logarithm stored at `124(%rsp)` (4 bytes, region `0`'s `132`); R10 the segment from the entry.

- `entry_leaves` (6860): the index's bounds panic, or the tag byte (6876);
- `tag_leaves` (6876): the tag bit clear to the cache (6895), no slots the panic, else the slots
  (6884);
- `slot_leaves` (6884): an empty slot to the cache, the key's slot (its exponent stored) to the
  join (9534) or the miss (10111) by it, else the next slot;
- `cache_leaves` (6895, R10 the segment): an empty cache to `GPow::find` (6940), else its probe
  (6909);
- `cache_walks` (6909, 6916, 6923): the probe's walks (`CacheWalks`);
- `find_leaves` (6940, 6945): `GPow::find`'s call; back, EDX stored, `None` to the miss, else the
  cache's insert;
- `ins_leaves` (6952): back from the insert, the join or the miss by the stored exponent.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.GLog.JumpF

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.SegmentsSegment
open ProverX64V3Clmul.Hints (gpowFindLabel)

@[expose] public section

/-- The directives the jumps of the copy's paths go to. -/
def jt : List (Nat × Nat) :=
  [(6872, 10625), (6879, 6895), (6881, 10649), (6889, 6895), (6891, 6956), (6894, 6884), (6897, 6940), (6915, 6930), (6925, 6953), (6929, 6916), (6935, 6940), (6939, 6909), (6947, 10111), (6952, 6961), (6955, 6959), (6963, 9534), (6964, 10111)]

/-- The registers the copy keeps. -/
def kept : List Reg64 := [.rbx, .rbp, .r12, .r13, .r14, .r15]

/-- The key, the frame's word at `32(%rsp)`. -/
def key : Sym := .load 0 40 8

/-- The cache's test's state: RAX the `GPow`, R10 the segment. -/
def sC : SState := gS [] [(.rax, .ptr 2 0), (.r10, .ptr 1 0)]

/-- The walks' cuts: the panics, the tag test, the index's loop, the cache's probe, its group, its
matching byte, its bucket, the call of `GPow::find`, the join and the miss. -/
def cuts : List Nat := [10625, 10649, 6876, 6884, 6895, 6909, 6916, 6923, 6940, 9534, 10111]

end

set_option Elab.async false

sym_walk wE := run code jt cuts 6860 (sNone [])
sym_walk wT := run code jt cuts 6876 (sTag .r8 .rdi)
sym_walk wL := run code jt cuts 6884 (sSlot .rdx .rdi)
sym_walk wC := run code jt cuts 6895 sC
sym_walk wG := run code jt cuts 6909 (sGrp .rdx)
sym_walk wB := run code jt cuts 6916 sNone
sym_walk wK := run code jt cuts 6923 (sBkt .r9)
sym_walk wF := run code jt cuts 6940 sNone
sym_walk wR := run code jt cuts 6945 (sNone [])
sym_walk wI := run code jt cuts 6952 (sNone [])

/-! ## Their leaves -/

/-- **The entry** (6860): the home slot past the tags' length to the panic (10625), else the tag
byte (6876) with RCX the mask, RDX the slot count, RSI the tag bit's shift, RDI the home slot, R8
the tags, R10 the segment. -/
public theorem entry_leaves :
    run code jt cuts 6860 (sNone []) = some
      [⟨[(boundAt 2 40 64 key, true)], wE.S0, .at 10625⟩,
       ⟨[(boundAt 2 40 64 key, false)], wE.S1, .at 6876⟩] ∧
    Quiet wE.S1 kept ∧ wE.S1.reg .rax = some (.ptr 2 0) ∧
    wE.S1.reg .rcx = some (maskAt 2 40) ∧ wE.S1.reg .rdx = some (.load 2 40 8) ∧
    wE.S1.reg .rsi = some (shAt 2 40 key) ∧ wE.S1.reg .rdi = some (homeAt 2 40 key) ∧
    wE.S1.reg .r8 = some (.load 2 56 8) ∧ wE.S1.reg .r10 = some (.ptr 1 0) := by
  refine ⟨wE, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- **The tag byte** (6876): the bit clear to the cache (6895), no slots the panic (10649), else
the slots (6884) with RDX the slots' pointer; RAX, RCX, RDI, R10 kept. -/
public theorem tag_leaves :
    run code jt cuts 6876 (sTag .r8 .rdi) = some
      [⟨[(clearAt 3 .rsi, true)], wT.S0, .at 6895⟩,
       ⟨[(zeroAt .rdx, true), (clearAt 3 .rsi, false)], wT.S1, .at 10649⟩,
       ⟨[(zeroAt .rdx, false), (clearAt 3 .rsi, false)], wT.S2, .at 6884⟩] ∧
    Quiet wT.S0 (.r10 :: kept) ∧ wT.S0.reg .rax = some (.ptr 2 0) ∧
    Quiet wT.S2 (.rcx :: .rdi :: .r10 :: kept) ∧ wT.S2.reg .rax = some (.ptr 2 0) ∧
    wT.S2.reg .rdx = some (.load 2 32 8) := by
  refine ⟨wT, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- **The slots** (6884): an empty slot to the cache (6895); the key's slot, its exponent stored
at `124(%rsp)`, to the join (9534) below `MAX_CELLS`, else to the miss (10111) (one state); else
the next slot (RDI `nextAt .rdi .rcx`). -/
public theorem slot_leaves :
    run code jt cuts 6884 (sSlot .rdx .rdi) = some
      [⟨[(emptyAt 3, true)], wL.S0, .at 6895⟩,
       ⟨[(ltC (.load 3 8 4), true), (keyAt 3 key, true), (emptyAt 3, false)], wL.S1, .at 9534⟩,
       ⟨[(ltC (.load 3 8 4), false), (keyAt 3 key, true), (emptyAt 3, false)], wL.S1, .at 10111⟩,
       ⟨[(keyAt 3 key, false), (emptyAt 3, false)], wL.S2, .at 6884⟩] ∧
    Quiet wL.S0 (.r10 :: kept) ∧ wL.S0.reg .rax = some (.ptr 2 0) ∧
    (writesWithin wL.S1 jumpF.dst.lim = true ∧ wL.S1.reg .rsp = some (.ptr 0 8) ∧
      (∀ r ∈ kept, wL.S1.reg r = some (.reg r)) ∧ ResW jumpF.dst wL.S1 (.load 3 8 4)) ∧
    Quiet wL.S2 (.rcx :: .rdx :: .r10 :: kept) ∧ wL.S2.reg .rax = some (.ptr 2 0) ∧
    wL.S2.reg .rdi = some (nextAt .rdi .rcx) := by
  refine ⟨wL, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- **The cache** (6895): no items to `GPow::find` (6940), else its probe (6909) with RCX the
key's hash, RDX the control bytes, RSI the mask, RDI `0`. -/
public theorem cache_leaves :
    run code jt cuts 6895 sC = some
      [⟨[(emptyC, true)], wC.S0, .at 6940⟩, ⟨[(emptyC, false)], wC.S1, .at 6909⟩] ∧
    Quiet wC.S0 kept ∧ wC.S0.reg .rax = some (.ptr 2 0) ∧
    Quiet wC.S1 kept ∧ wC.S1.reg .rax = some (.ptr 2 0) ∧
    wC.S1.reg .rcx = some (hashOf key) ∧ wC.S1.vreg .mm0 = some (h2Of key) ∧
    wC.S1.reg .rdx = some (.load 1 192 8) ∧ wC.S1.reg .rsi = some (.load 1 200 8) ∧
    wC.S1.reg .rdi = some (.lit 0) := by
  refine ⟨wC, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- **`GPow::find`'s call** (6940): the return address at `R - 8`; RDI the `GPow`, RSI the key,
RDX `MAX_CELLS`; the kept registers kept. Back (6945): EDX stored at `124(%rsp)`; `None` to the
miss (10111), else the cache's insert with RDI the cache, RSI the key, EDX the stored word. -/
public theorem find_leaves :
    run code jt cuts 6940 sNone = some [⟨[], wF.S0, .call gpowFindLabel 6945⟩] ∧
    (writesWithin wF.S0 [(0, 0, 8)] = true ∧ wF.S0.reg .rsp = some (.ptr 0 0) ∧
      wF.S0.reg .rdi = some (.ptr 2 0) ∧ wF.S0.reg .rsi = some key ∧
      wF.S0.reg .rdx = some (.lit 268435456) ∧ ∀ r ∈ kept, wF.S0.reg r = some (.reg r)) ∧
    run code jt cuts 6945 (sNone []) = some
      [⟨[(noneF, true)], wR.S0, .at jumpF.miss⟩,
       ⟨[(noneF, false)], wR.S1, .call cacheInsertLabel 6952⟩] ∧
    (writesWithin wR.S0 jumpF.dst.lim = true ∧ wR.S0.reg .rsp = some (.ptr 0 8) ∧
      ∀ r ∈ kept, wR.S0.reg r = some (.reg r)) ∧
    (writesWithin wR.S1 ((0, 0, 8) :: jumpF.dst.lim) = true ∧
      wR.S1.reg .rsp = some (.ptr 0 0) ∧ wR.S1.reg .rdi = some (.ptr 1 192) ∧
      wR.S1.reg .rsi = some key ∧ wR.S1.reg .rdx = some (.un .trunc .W32 (.reg .rdx)) ∧
      ResW jumpF.dst wR.S1 (.un .trunc .W32 (.reg .rdx)) ∧
      ∀ r ∈ kept, wR.S1.reg r = some (.reg r)) := by
  refine ⟨wF, ?_, wR, ?_, ?_⟩ <;> decide +kernel

/-- **Back from the insert** (6952): the stored logarithm below `MAX_CELLS` to the join (9534),
else the miss (10111). -/
public theorem ins_leaves :
    run code jt cuts 6952 (sNone []) = some
      [⟨[(ltC (.load 0 132 4), true)], wI.S0, .at 9534⟩,
       ⟨[(ltC (.load 0 132 4), false)], wI.S0, .at 10111⟩] ∧
    (wI.S0.mem = [] ∧ wI.S0.reg .rsp = some (.ptr 0 8) ∧
      ∀ r ∈ jumpF.dst.regs ++ kept, wI.S0.reg r = some (.reg r)) := by
  refine ⟨wI, ?_⟩
  decide +kernel

open ProverX64V3Clmul.Execute.WalkMem.Spread (grpL xL zeroOf grpMask emptyMask emptyMask1 zX)
open ProverX64V3Clmul.Pool.Fixups (zBOf clrLowOf bucketIdxOf)

/-- **The cache's probe** (6909, 6916, 6923), as `CacheWalks` has it: RDX the control bytes, the
key at `32(%rsp)`; the bucket holding the key (its exponent stored at `124(%rsp)`) to the join
(9534) or the miss (10111) by it (one state); every other leaf quiet, RAX the `GPow`. -/
public theorem cache_walks :
    CacheWalks jt cuts cuts cuts 6909 6916 6923 6940 .rdx key
      [⟨[(ltC (.load 3 8 4), true), (keyC key, true)], wK.S0, .at 9534⟩,
       ⟨[(ltC (.load 3 8 4), false), (keyC key, true)], wK.S0, .at 10111⟩]
      wG.S0 wG.S1 wG.S2 wB.S0 wK.S1 wK.S2 wK.S3 ∧
    (∀ S ∈ [wG.S0, wG.S1, wG.S2, wB.S0, wK.S1, wK.S2, wK.S3],
      Quiet S kept ∧ S.reg .rax = some (.ptr 2 0)) ∧
    (writesWithin wK.S0 jumpF.dst.lim = true ∧ wK.S0.reg .rsp = some (.ptr 0 8) ∧
      (∀ r ∈ kept, wK.S0.reg r = some (.reg r)) ∧ ResW jumpF.dst wK.S0 (.load 3 8 4)) := by
  refine ⟨⟨wG, wB, wK, fun lf hlf ↦ ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl <;> exact ⟨by decide, _, rfl⟩
  all_goals decide +kernel

end ProverX64V3Clmul.Execute.SegWalk.GLog.JumpF
