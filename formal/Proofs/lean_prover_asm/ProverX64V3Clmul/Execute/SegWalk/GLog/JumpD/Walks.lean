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
# `walk::<Segment>`'s `Jump`, `d`'s `g_log_below` (x86-64): the walks

The copy `jumpD` (`GLog.Contract`): entry `5155`, the key at `160(%rsp)` (region `0`'s `168`), in
RDX from the entry on; the bound, the program's length, loaded into R13 from the program's `16`
(the program at `88(%rsp)`, region `3` of the entry's walk its 8 bytes); the logarithm to EBP; R10
the segment from the entry.

- `entry_leaves` (5155): the index's bounds panic, or the tag byte (5174);
- `tag_leaves` (5174): the tag bit clear to the cache (5193), no slots the panic, else the slots
  (5182);
- `slot_leaves` (5182): an empty slot to the cache, the key's slot (its exponent in EBP) to the
  miss (10066) at or past the bound, else the join (6860), else the next slot;
- `cache_leaves` (5193, R10 the segment): an empty cache to `GPow::find` (5271), else its probe
  (5206);
- `cache_walks` (5206, 5213, 5220): the probe's walks (`CacheWalks`, the control bytes in R11),
  the matching byte's leaf reloading RDX from the frame;
- `find_leaves` (5271, 5276): `GPow::find`'s call, the bound R13; back, `None` to the miss, else
  the cache's insert with EBP the logarithm;
- `ins_leaves` (5282): back from the insert, the miss or the join by the bound.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.GLog.JumpD

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.SegmentsSegment
open ProverX64V3Clmul.Hints (gpowFindLabel)

@[expose] public section

/-- The directives the jumps of the copy's paths go to. -/
def jt : List (Nat × Nat) :=
  [(5168, 10625), (5177, 5193), (5179, 10649), (5187, 5193), (5189, 6853), (5192, 5182), (5195, 5271), (5212, 5227), (5221, 6475), (5226, 5213), (5232, 5271), (5236, 5206), (5277, 10066), (5282, 6856), (6477, 6856), (6859, 10066)]

/-- The registers the copy keeps. -/
def kept : List Reg64 := [.rbx, .r12, .r14, .r15]

/-- The key, the frame's word at `160(%rsp)`. -/
def key : Sym := .load 0 168 8

/-- The entry's state: region `3` the program's word at its `16` (the program at `88(%rsp)`). -/
def sE : SState := gS [8] [] [(.load 0 96 8, 3, -16)]

/-- The cache's test's state: RAX the `GPow`, R10 the segment. -/
def sC : SState := gS [] [(.rax, .ptr 2 0), (.r10, .ptr 1 0)]

/-- The bound R13 at most the `u32` `y` (`cmpq %rax, %r13; jbe`). -/
def bndC (y : Sym) : SBool :=
  (SBool.cmp .ult .W64 (.reg .r13) y).or (.cmp .eq .W64 (.reg .r13) y)

/-- The walks' cuts: the panics, the tag test, the index's loop, the cache's probe, its group, its
matching byte, its bucket, the call of `GPow::find`, the join and the miss. -/
def cuts : List Nat := [10625, 10649, 5174, 5182, 5193, 5206, 5213, 5220, 5271, 6860, 10066]

end

set_option Elab.async false

sym_walk wE := run code jt cuts 5155 sE
sym_walk wT := run code jt cuts 5174 (sTag .r8 .rdi)
sym_walk wL := run code jt cuts 5182 (sSlot .r8 .rdi)
sym_walk wC := run code jt cuts 5193 sC
sym_walk wG := run code jt cuts 5206 (sGrp .r11)
sym_walk wB := run code jt cuts 5213 sNone
sym_walk wK := run code jt cuts 5220 (sBkt .r9)
sym_walk wF := run code jt cuts 5271 sNone
sym_walk wR := run code jt cuts 5276 (sNone [])
sym_walk wI := run code jt cuts 5282 (sNone [])

/-! ## Their leaves -/

/-- **The entry** (5155): the home slot past the tags' length to the panic (10625), else the tag
byte (5174) with RCX the mask, R11 the slot count, RSI the tag bit's shift, RDI the home slot, R8
the tags, RDX the key, R10 the segment, R13 the bound. -/
public theorem entry_leaves :
    run code jt cuts 5155 sE = some
      [⟨[(boundAt 2 40 64 key, true)], wE.S0, .at 10625⟩,
       ⟨[(boundAt 2 40 64 key, false)], wE.S1, .at 5174⟩] ∧
    Quiet wE.S1 kept ∧ wE.S1.reg .rax = some (.ptr 2 0) ∧
    wE.S1.reg .rcx = some (maskAt 2 40) ∧ wE.S1.reg .r11 = some (.load 2 40 8) ∧
    wE.S1.reg .rsi = some (shAt 2 40 key) ∧ wE.S1.reg .rdi = some (homeAt 2 40 key) ∧
    wE.S1.reg .r8 = some (.load 2 56 8) ∧ wE.S1.reg .rdx = some key ∧
    wE.S1.reg .r10 = some (.ptr 1 0) ∧ wE.S1.reg .r13 = some (.load 3 0 8) := by
  refine ⟨wE, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- **The tag byte** (5174): the bit clear to the cache (5193), no slots the panic (10649), else
the slots (5182) with R8 the slots' pointer; RAX, RCX, RDI, RDX, R10, R13 kept. -/
public theorem tag_leaves :
    run code jt cuts 5174 (sTag .r8 .rdi) = some
      [⟨[(clearAt 3 .rsi, true)], wT.S0, .at 5193⟩,
       ⟨[(zeroAt .r11, true), (clearAt 3 .rsi, false)], wT.S1, .at 10649⟩,
       ⟨[(zeroAt .r11, false), (clearAt 3 .rsi, false)], wT.S2, .at 5182⟩] ∧
    Quiet wT.S0 (.rdx :: .r10 :: .r13 :: kept) ∧ wT.S0.reg .rax = some (.ptr 2 0) ∧
    Quiet wT.S2 (.rcx :: .rdi :: .rdx :: .r10 :: .r13 :: kept) ∧
    wT.S2.reg .rax = some (.ptr 2 0) ∧ wT.S2.reg .r8 = some (.load 2 32 8) := by
  refine ⟨wT, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- **The slots** (5182): an empty slot to the cache (5193); the key's slot, its exponent in EBP,
to the miss (10066) at or past the bound, else to the join (6860) (one state); else the next slot
(RDI `nextAt .rdi .rcx`). -/
public theorem slot_leaves :
    run code jt cuts 5182 (sSlot .r8 .rdi) = some
      [⟨[(emptyAt 3, true)], wL.S0, .at 5193⟩,
       ⟨[(bndC (.load 3 8 4), true), (keyAt 3 (.reg .rdx), true), (emptyAt 3, false)], wL.S1,
         .at 10066⟩,
       ⟨[(bndC (.load 3 8 4), false), (keyAt 3 (.reg .rdx), true), (emptyAt 3, false)], wL.S1,
         .at 6860⟩,
       ⟨[(keyAt 3 (.reg .rdx), false), (emptyAt 3, false)], wL.S2, .at 5182⟩] ∧
    Quiet wL.S0 (.rdx :: .r10 :: .r13 :: kept) ∧ wL.S0.reg .rax = some (.ptr 2 0) ∧
    Quiet wL.S1 kept ∧ wL.S1.reg .rbp = some (.load 3 8 4) ∧
    Quiet wL.S2 (.rcx :: .r8 :: .rdx :: .r10 :: .r13 :: kept) ∧ wL.S2.reg .rax = some (.ptr 2 0) ∧
    wL.S2.reg .rdi = some (nextAt .rdi .rcx) := by
  refine ⟨wL, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- **The cache** (5193): no items to `GPow::find` (5271), else its probe (5206) with RCX the
key's hash, R11 the control bytes, RSI the mask, RDI `0`; RDX and R13 kept. -/
public theorem cache_leaves :
    run code jt cuts 5193 sC = some
      [⟨[(emptyC, true)], wC.S0, .at 5271⟩, ⟨[(emptyC, false)], wC.S1, .at 5206⟩] ∧
    Quiet wC.S0 (.rdx :: .r13 :: kept) ∧ wC.S0.reg .rax = some (.ptr 2 0) ∧
    Quiet wC.S1 (.rdx :: .r13 :: kept) ∧ wC.S1.reg .rax = some (.ptr 2 0) ∧
    wC.S1.reg .rcx = some (hashOf (.reg .rdx)) ∧ wC.S1.vreg .mm0 = some (h2Of (.reg .rdx)) ∧
    wC.S1.reg .r11 = some (.load 1 192 8) ∧ wC.S1.reg .rsi = some (.load 1 200 8) ∧
    wC.S1.reg .rdi = some (.lit 0) := by
  refine ⟨wC, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- **`GPow::find`'s call** (5271): the return address at `R - 8`; RDI the `GPow`, RSI the key,
RDX the bound; R13 and the kept registers kept. Back (5276): `None` to the miss (10066), else the
cache's insert with EBP the logarithm (EDX), RDI the cache, RSI the key, RDX kept. -/
public theorem find_leaves :
    run code jt cuts 5271 sNone = some [⟨[], wF.S0, .call gpowFindLabel 5276⟩] ∧
    (writesWithin wF.S0 [(0, 0, 8)] = true ∧ wF.S0.reg .rsp = some (.ptr 0 0) ∧
      wF.S0.reg .rdi = some (.ptr 2 0) ∧ wF.S0.reg .rsi = some (.reg .rdx) ∧
      wF.S0.reg .rdx = some (.reg .r13) ∧ ∀ r ∈ Reg64.r13 :: kept, wF.S0.reg r = some (.reg r)) ∧
    run code jt cuts 5276 (sNone []) = some
      [⟨[(noneF, true)], wR.S0, .at jumpD.miss⟩,
       ⟨[(noneF, false)], wR.S1, .call cacheInsertLabel 5282⟩] ∧
    (writesWithin wR.S0 jumpD.dst.lim = true ∧ wR.S0.reg .rsp = some (.ptr 0 8) ∧
      ∀ r ∈ Reg64.r13 :: kept, wR.S0.reg r = some (.reg r)) ∧
    (writesWithin wR.S1 ((0, 0, 8) :: jumpD.dst.lim) = true ∧
      wR.S1.reg .rsp = some (.ptr 0 0) ∧ wR.S1.reg .rdi = some (.ptr 1 192) ∧
      wR.S1.reg .rsi = some key ∧ wR.S1.reg .rdx = some (.reg .rdx) ∧
      ResW jumpD.dst wR.S1 (.un .trunc .W32 (.reg .rdx)) ∧
      ∀ r ∈ Reg64.r13 :: kept, wR.S1.reg r = some (.reg r)) := by
  refine ⟨wF, ?_, wR, ?_, ?_⟩ <;> decide +kernel

/-- **Back from the insert** (5282): the bound at most the logarithm to the miss (10066), else the
join (6860). -/
public theorem ins_leaves :
    run code jt cuts 5282 (sNone []) = some
      [⟨[(bndC (.un .trunc .W32 (.reg .rbp)), true)], wI.S0, .at 10066⟩,
       ⟨[(bndC (.un .trunc .W32 (.reg .rbp)), false)], wI.S0, .at 6860⟩] ∧
    (wI.S0.mem = [] ∧ wI.S0.reg .rsp = some (.ptr 0 8) ∧
      ∀ r ∈ jumpD.dst.regs ++ Reg64.r13 :: kept, wI.S0.reg r = some (.reg r)) := by
  refine ⟨wI, ?_⟩
  decide +kernel

open ProverX64V3Clmul.Execute.WalkMem.Spread (grpL xL zeroOf grpMask emptyMask emptyMask1 zX)
open ProverX64V3Clmul.Pool.Fixups (zBOf clrLowOf bucketIdxOf)

/-- **The cache's probe** (5206, 5213, 5220), as `CacheWalks` has it: R11 the control bytes, RDX
the key; the bucket holding the key (its exponent in EBP) to the miss (10066) or the join (6860)
by the bound (one state); every leaf quiet, RAX the `GPow`, RDX kept in the group's walks and
reloaded from the frame at the bucket's other leaves. -/
public theorem cache_walks :
    CacheWalks jt cuts cuts cuts 5206 5213 5220 5271 .r11 (.reg .rdx)
      [⟨[(bndC (.load 3 8 4), true), (keyC (.reg .rdx), true)], wK.S0, .at 10066⟩,
       ⟨[(bndC (.load 3 8 4), false), (keyC (.reg .rdx), true)], wK.S0, .at 6860⟩]
      wG.S0 wG.S1 wG.S2 wB.S0 wK.S1 wK.S2 wK.S3 ∧
    (∀ S ∈ [wG.S0, wG.S1, wG.S2, wB.S0],
      Quiet S (.rdx :: .r13 :: kept) ∧ S.reg .rax = some (.ptr 2 0)) ∧
    (∀ S ∈ [wK.S1, wK.S2, wK.S3],
      Quiet S (.r13 :: kept) ∧ S.reg .rax = some (.ptr 2 0) ∧ S.reg .rdx = some key) ∧
    Quiet wK.S0 kept ∧ wK.S0.reg .rbp = some (.load 3 8 4) := by
  refine ⟨⟨wG, wB, wK, fun lf hlf ↦ ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl <;> exact ⟨by decide, _, rfl⟩
  all_goals decide +kernel

end ProverX64V3Clmul.Execute.SegWalk.GLog.JumpD
