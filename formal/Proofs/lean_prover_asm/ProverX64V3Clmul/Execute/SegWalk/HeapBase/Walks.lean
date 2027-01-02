module

public import ProverX64V3Clmul.Execute.SegWalk.HeapBase.States
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment2
public meta import ProverX64V3Clmul.Execute.SegWalk.HeapBase.States
public meta import Elf.X64.Sym.WalkCmd
public import ProverX64V3Clmul.Execute.SegWalk.GLog.CacheProbe
public import ProverX64V3Clmul.Execute.SegWalk.GLog.HomeSlot
public meta import ProverX64V3Clmul.Execute.SegWalk.GLog.CacheEnv
public meta import ProverX64V3Clmul.Execute.SegWalk.GLog.HomeSlot
import ProverAsm.Heavy

/-!
# `heap_base::<Segment>` (x86-64): the walks

Each walk runs from a cut of `HeapBase.States` (`cuts`) to the next cuts, a call or the return.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.HeapBase

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.SegmentsSegment2

set_option Elab.async false

sym_walk wEnt := run code (jumpTable code) cuts 0 entS
sym_walk wPage0 := run code (jumpTable code) cuts 21 (pageS .rdx .rax)
sym_walk wCell0 := run code (jumpTable code) cuts 24 cell0S
sym_walk wSlot := run code (jumpTable code) cuts 34 plainS
sym_walk wPage1 := run code (jumpTable code) cuts 59 (pageS .rsi .rcx)
sym_walk wOver := run code (jumpTable code) cuts 48 plainS
sym_walk wCell := run code (jumpTable code) cuts 60 cellS
sym_walk wCallO := run code (jumpTable code) cuts 47 plainS
sym_walk wCallG := run code (jumpTable code) cuts 237 plainS
sym_walk wGrown := run code (jumpTable code) cuts 238 plainS
sym_walk wPush := run code (jumpTable code) cuts 84 pushS
sym_walk wNotK := run code (jumpTable code) cuts 99 plainS
sym_walk wKey := run code (jumpTable code) cuts 114 gpowS
sym_walk wTag := run code (jumpTable code) cuts 131 tagS
sym_walk wLoop := run code (jumpTable code) cuts 139 loopS
sym_walk wCache := run code (jumpTable code) cuts 150 cacheS
sym_walk wGrp := run code (jumpTable code) cuts 164 grpS
sym_walk wBit := run code (jumpTable code) cuts 171 bitS
sym_walk wBkt := run code (jumpTable code) cuts 178 bktS
sym_walk wFind := run code (jumpTable code) cuts 193 plainS
sym_walk wFound := run code (jumpTable code) cuts 197 plainS
sym_walk wIns := run code (jumpTable code) cuts 204 insS

/-! ## The leaves' shapes -/

public section

/-- The entry's leaves: the pushes done. -/
theorem wEnt_leaf : pushOk wEnt.S0 = true ∧ pushOk wEnt.S1 = true ∧ pushOk wEnt.S2 = true ∧
    pushOk wEnt.S3 = true := by heavy_decide

/-- The entry's leaf into `own.0` (`21`): RAX the page, RCX the cell, RDX the page table. -/
theorem wEnt_S3 : wEnt.S3.reg .rax = some (.bin .shr .W32 (.un .trunc .W32 (.reg .rdx)) (.lit 16)) ∧
    wEnt.S3.reg .rcx = some (.un .trunc .W32 (.reg .rdx)) ∧
    wEnt.S3.reg .rdx = some (.load 1 72 8) := by heavy_decide

/-- The page's pointer read: RAX the page, RCX the cell's offset in it. -/
theorem wPage0_leaf : quietOk wPage0.S0 = true ∧ wPage0.S0.reg .r12 = some (.ptr 1 0) ∧
    wPage0.S0.reg .rax = some (.load 3 0 8) ∧
    wPage0.S0.reg .rcx = some (.bin .shl .W32 (.un (.zext .W16) .W32 (.reg .rcx)) (.lit 5)) := by
  heavy_decide

/-- `own.0`'s cell read: its limbs in R13, RBP, RBX; a linked one given up on. -/
theorem wCell0_leaf : quietOk wCell0.S0 = true ∧ wCell0.S0.reg .r12 = some (.ptr 1 0) ∧
    wCell0.S0.reg .r13 = some (.load 3 0 8) ∧ wCell0.S0.reg .rbp = some (.load 3 8 8) ∧
    wCell0.S0.reg .rbx = some (.load 3 16 8) ∧
    wCell0.S1.reg .rsp = some (.ptr 0 8) ∧ wCell0.S1.reg .r14 = some (.ptr 2 0) ∧
    wCell0.S1.reg .r12 = some (.ptr 1 0) ∧ wCell0.S1.mem = [⟨1, 264, 1, .lit 1⟩] ∧
    wCell0.S1.reg .r13 = some (.load 3 0 8) ∧ wCell0.S1.reg .rbp = some (.load 3 8 8) ∧
    wCell0.S1.reg .rbx = some (.load 3 16 8) := by heavy_decide

/-- `GPow::find`'s call: RSI the key (R13), RDX `MAX_CELLS`, RDI kept. -/
theorem wFind_leaf : callOk wFind.S0 = true ∧ wFind.S0.reg .r12 = some (.ptr 1 0) ∧
    wFind.S0.reg .rsi = some (.reg .r13) ∧ wFind.S0.reg .rdi = some (.reg .rdi) ∧
    wFind.S0.reg .rdx = some (.lit 268435456) ∧ wFind.S0.reg .r13 = some (.reg .r13) := by
  heavy_decide

/-- After `GPow::find`: `None`'s `NotAGPower` and return; `Some`'s insert into the cache (RDI the
cache at `192`, RSI the key, EDX the exponent kept in EBP). -/
theorem wFound_leaf : retOk wFound.S0 = true ∧
    (∀ i < 4, findWrite 2 i wFound.S0.mem = some (.lit 3, i)) ∧
    callOk wFound.S1 = true ∧ wFound.S1.reg .rdi = some (.ptr 1 192) ∧
    wFound.S1.reg .rsi = some (.reg .r13) ∧ wFound.S1.reg .rdx = some (.reg .rdx) ∧
    wFound.S1.reg .rbp = some (.un .trunc .W32 (.reg .rdx)) ∧
    wFound.S1.reg .r13 = some (.reg .r13) := by heavy_decide

/-- After the insert: `Ok` of EBP, or `NotAGPower`, and return. -/
theorem wIns_leaf : retOk wIns.S0 = true ∧
    (∀ i < 4, findWrite 2 i wIns.S0.mem = some (.lit 4294967295, i)) ∧
    (∀ i < 4, findWrite 2 (4 + i) wIns.S0.mem = some (.un .trunc .W32 (.reg .rbp), i)) ∧
    retOk wIns.S1 = true ∧ (∀ i < 4, findWrite 2 i wIns.S1.mem = some (.lit 3, i)) := by
  heavy_decide

/-! ## A cell outside `own.0` -/

/-- From `34`: the cell in `own.1` past the page count panics (`240`), else its page (`59`); a
cell outside `own.1` calls `Segment::over` (`47`). R15 the flag, the frame's `8`, `16` written. -/
theorem wSlot_run : run code (jumpTable code) cuts 34 plainS = some
    [⟨[(pageOut, true), (flagNot1, true)], wSlot.S0, .at 240⟩,
     ⟨[(pageOut, false), (flagNot1, true)], wSlot.S1, .at 59⟩,
     ⟨[(flagNot1, false)], wSlot.S2, .at 47⟩] := wSlot

theorem wSlot_leaf : quietOk wSlot.S0 = true ∧ wSlot.S0.reg .r12 = some (.ptr 1 0) ∧
    quietOk wSlot.S1 = true ∧ wSlot.S1.reg .r12 = some (.ptr 1 0) ∧
    wSlot.S1.reg .rdx = some (.reg .rdx) ∧ wSlot.S1.reg .r15 = some flagS ∧
    wSlot.S1.reg .rcx = some pageOf ∧ wSlot.S1.reg .rsi = some (.load 1 72 8) ∧
    wSlot.S1.reg .rax = some offOf ∧
    quietOk wSlot.S2 = true ∧ wSlot.S2.reg .r12 = some (.ptr 1 0) ∧
    wSlot.S2.reg .rdx = some (.reg .rdx) ∧ wSlot.S2.reg .r15 = some flagS ∧
    wSlot.S2.reg .rdi = some (.ptr 1 0) ∧ wSlot.S2.reg .rsi = some (.un .trunc .W32 (.reg .rdx)) ∧
    wSlot.S2.reg .rbx = some (.un .trunc .W32 (.reg .rdx)) := by heavy_decide

/-- `own.1`'s page (`59`): RAX the cell's address. -/
theorem wPage1_leaf : quietOk wPage1.S0 = true ∧ wPage1.S0.reg .r12 = some (.ptr 1 0) ∧
    wPage1.S0.reg .rax = some (.bin .add .W64 (.load 3 0 8) (.reg .rax)) ∧
    wPage1.S0.reg .rdx = some (.reg .rdx) ∧ wPage1.S0.reg .r15 = some (.reg .r15) ∧
    wPage1.S0.mem = [] := by
  heavy_decide

/-- `Segment::over`'s call (`47`). -/
theorem wCallO_leaf : callOk wCallO.S0 = true ∧ wCallO.S0.reg .rdi = some (.reg .rdi) ∧
    wCallO.S0.reg .rsi = some (.reg .rsi) ∧ wCallO.S0.reg .rbx = some (.reg .rbx) ∧
    wCallO.S0.reg .r15 = some (.reg .r15) ∧ wCallO.S0.reg .r12 = some (.ptr 1 0) := by
  heavy_decide

/-- Back from `Segment::over` (`48`): EDX the cell again (EBX). -/
theorem wOver_leaf : quietOk wOver.S0 = true ∧ wOver.S0.reg .r12 = some (.ptr 1 0) ∧
    wOver.S0.reg .rdx = some (.un .trunc .W32 (.reg .rbx)) ∧ wOver.S0.reg .r15 = some (.reg .r15) ∧
    wOver.S0.reg .rax = some (.reg .rax) ∧ wOver.S0.mem = [] := by heavy_decide

/-- **The cell at RAX** (`60`): its state, its owner (R15B), `next` and the events' room decide
`observe`'s end: the end's word test (`114`, `99`) with the machine kept (`S0`) or given up
(`S3`); an event (`84`), the events' `Vec` grown first when full (`237`). -/
theorem wCell_run : run code (jumpTable code) cuts 60 cellS = some
    [⟨[(inKC, true), (ownC, true), (unwrC, true)], wCell.S0, .at 114⟩,
     ⟨[(inKC, false), (ownC, true), (unwrC, true)], wCell.S0, .at 99⟩,
     ⟨[(fullC, true), (ownC, false), (unwrC, true)], wCell.S1, .at 237⟩,
     ⟨[(fullC, false), (ownC, false), (unwrC, true)], wCell.S2, .at 84⟩,
     ⟨[(inKC, true), (notLinkC, true), (unwrC, false)], wCell.S0, .at 114⟩,
     ⟨[(inKC, false), (notLinkC, true), (unwrC, false)], wCell.S0, .at 99⟩,
     ⟨[(inKC.not, true), (ownC, true), (notLinkC, false), (unwrC, false)], wCell.S3, .at 99⟩,
     ⟨[(inKC.not, false), (ownC, true), (notLinkC, false), (unwrC, false)], wCell.S3, .at 114⟩,
     ⟨[(fullC, true), (belowNext, true), (ownC, false), (notLinkC, false), (unwrC, false)],
       wCell.S1, .at 237⟩,
     ⟨[(fullC, false), (belowNext, true), (ownC, false), (notLinkC, false), (unwrC, false)],
       wCell.S2, .at 84⟩,
     ⟨[(fullC, true), (pastNext, true), (belowNext, false), (ownC, false), (notLinkC, false),
       (unwrC, false)], wCell.S1, .at 237⟩,
     ⟨[(fullC, false), (pastNext, true), (belowNext, false), (ownC, false), (notLinkC, false),
       (unwrC, false)], wCell.S2, .at 84⟩,
     ⟨[(inKC, true), (pastNext, false), (belowNext, false), (ownC, false), (notLinkC, false),
       (unwrC, false)], wCell.S3, .at 114⟩,
     ⟨[(inKC, false), (pastNext, false), (belowNext, false), (ownC, false), (notLinkC, false),
       (unwrC, false)], wCell.S3, .at 99⟩] := wCell

/-- The cell's leaves: R13, RBP, RBX its limbs; `S0` quiet, `S3` giving up, `S1` the grow's
(EDX at the frame's `28`, RDI the segment), `S2` the event's (R15 the events' length). -/
theorem wCell_leaf : quietOk wCell.S0 = true ∧ wCell.S0.reg .r12 = some (.ptr 1 0) ∧
    wCell.S0.reg .r13 = some (.load 3 0 8) ∧ wCell.S0.reg .rbp = some (.load 3 8 8) ∧
    wCell.S0.reg .rbx = some (.load 3 16 8) ∧
    wCell.S3.reg .rsp = some (.ptr 0 8) ∧ wCell.S3.reg .r14 = some (.ptr 2 0) ∧
    wCell.S3.reg .r12 = some (.ptr 1 0) ∧ wCell.S3.mem = [⟨1, 264, 1, .lit 1⟩] ∧
    wCell.S3.reg .r13 = some (.load 3 0 8) ∧ wCell.S3.reg .rbp = some (.load 3 8 8) ∧
    wCell.S3.reg .rbx = some (.load 3 16 8) ∧
    quietOk wCell.S1 = true ∧ wCell.S1.reg .r12 = some (.ptr 1 0) ∧
    wCell.S1.reg .rdi = some (.ptr 1 0) ∧ wCell.S1.reg .r15 = some (.load 1 16 8) ∧
    wCell.S1.mem = [⟨0, 28, 4, .un .trunc .W32 (.reg .rdx)⟩] ∧
    wCell.S1.reg .r13 = some (.load 3 0 8) ∧ wCell.S1.reg .rbp = some (.load 3 8 8) ∧
    wCell.S1.reg .rbx = some (.load 3 16 8) ∧
    quietOk wCell.S2 = true ∧ wCell.S2.reg .r12 = some (.ptr 1 0) ∧
    wCell.S2.reg .rdx = some (.reg .rdx) ∧ wCell.S2.reg .r15 = some (.load 1 16 8) ∧
    wCell.S2.reg .r13 = some (.load 3 0 8) ∧ wCell.S2.reg .rbp = some (.load 3 8 8) ∧
    wCell.S2.reg .rbx = some (.load 3 16 8) := by heavy_decide

/-- `grow_one<Event>`'s call (`237`): R12 the segment, RDI, R13, RBP, RBX, R15 kept. -/
theorem wCallG_leaf : callOk wCallG.S0 = true ∧ wCallG.S0.reg .rdi = some (.reg .rdi) ∧
    wCallG.S0.reg .r12 = some (.ptr 1 0) ∧ wCallG.S0.reg .r13 = some (.reg .r13) ∧
    wCallG.S0.reg .rbp = some (.reg .rbp) ∧ wCallG.S0.reg .rbx = some (.reg .rbx) ∧
    wCallG.S0.reg .r15 = some (.reg .r15) := by
  heavy_decide

/-- Back from `grow_one` (`238`): EDX the cell from the frame's `28`. -/
theorem wGrown_leaf : quietOk wGrown.S0 = true ∧ wGrown.S0.reg .r12 = some (.ptr 1 0) ∧
    wGrown.S0.reg .rdx = some (.load 0 28 4) ∧ wGrown.S0.reg .r15 = some (.reg .r15) ∧
    wGrown.S0.reg .r13 = some (.reg .r13) ∧ wGrown.S0.reg .rbp = some (.reg .rbp) ∧
    wGrown.S0.reg .rbx = some (.reg .rbx) := by heavy_decide

/-- The event's push (`84`), then the end's word test (`114`, `99`). -/
theorem wPush_run : run code (jumpTable code) cuts 84 pushS = some
    [⟨[(inKR, true)], wPush.S0, .at 114⟩, ⟨[(inKR, false)], wPush.S0, .at 99⟩] := wPush

/-- The push: the length plus one at the segment's `16`, `Unwritten(cell)` in the element. -/
theorem wPush_leaf : wPush.S0.reg .rsp = some (.ptr 0 8) ∧ wPush.S0.reg .r14 = some (.ptr 2 0) ∧
    wPush.S0.reg .r12 = some (.ptr 1 0) ∧ wPush.S0.reg .r13 = some (.reg .r13) ∧
    wPush.S0.reg .rbp = some (.reg .rbp) ∧ wPush.S0.reg .rbx = some (.reg .rbx) ∧
    wPush.S0.mem = [⟨1, 16, 8, .bin .add .W64 (.reg .r15) (.lit 1)⟩,
      ⟨3, 4, 4, .un .trunc .W32 (.reg .rdx)⟩, ⟨3, 0, 4, .lit 2⟩] ∧
    (∀ i < 8, findWrite 1 (16 + i) wPush.S0.mem = some (.bin .add .W64 (.reg .r15) (.lit 1), i)) ∧
    (∀ i < 4, findWrite 3 (0 + i) wPush.S0.mem = some (.lit 2, i)) ∧
    (∀ i < 4, findWrite 3 (4 + i) wPush.S0.mem = some (.un .trunc .W32 (.reg .rdx), i)) := by
  heavy_decide

/-- The cell's save before `grow_one` (`S1`'s write at the frame's `28`). -/
theorem wCell_save : ∀ i < 4, findWrite 0 (28 + i) wCell.S1.mem = some (.un .trunc .W32 (.reg .rdx), i) := by
  heavy_decide

/-- The entry's leaves: the cell below or past `own.0` to `34`, else past the pages (`240`), else
`own.0`'s page (`21`). -/
theorem wEnt_run : run code (jumpTable code) cuts 0 entS = some
    [⟨[(belowOwn0, true)], wEnt.S0, .at 34⟩,
     ⟨[(pastOwn0, true), (belowOwn0, false)], wEnt.S1, .at 34⟩,
     ⟨[(pageOut, true), (pastOwn0, false), (belowOwn0, false)], wEnt.S2, .at 240⟩,
     ⟨[(pageOut, false), (pastOwn0, false), (belowOwn0, false)], wEnt.S3, .at 21⟩] := wEnt

theorem wEnt_regs : wEnt.S0.reg .rdx = some (.reg .rdx) ∧ wEnt.S1.reg .rdx = some (.reg .rdx) := by
  heavy_decide

/-! ## The index's probe -/

/-- The `GPow`'s index read (`114`): the home slot past the tags panics (`245`), else the tag test. -/
theorem wKey_run : run code (jumpTable code) cuts 114 gpowS = some
    [⟨[(GLog.boundAt 3 40 64 (.reg .r13), true)], wKey.S0, .at 245⟩,
     ⟨[(GLog.boundAt 3 40 64 (.reg .r13), false)], wKey.S1, .at 131⟩] := wKey

/-- The `GPow`'s index read (`114`): the bounds check's panic (`245`), else the tag byte (`131`),
RAX the home slot, RDX the mask, R8 the slot count, RSI the tags, R9 the tag bit's shift, RDI the
`GPow`, RCX `Fold`'s multiplier. -/
theorem wKey_leaf : quietOk wKey.S0 = true ∧ wKey.S0.reg .r12 = some (.ptr 1 0) ∧
    quietOk wKey.S1 = true ∧ wKey.S1.reg .r12 = some (.ptr 1 0) ∧
    wKey.S1.reg .r13 = some (.reg .r13) ∧
    wKey.S1.reg .rax = some (GLog.homeAt 3 40 (.reg .r13)) ∧
    wKey.S1.reg .rdx = some (GLog.maskAt 3 40) ∧ wKey.S1.reg .r8 = some (.load 3 40 8) ∧
    wKey.S1.reg .rsi = some (.load 3 56 8) ∧ wKey.S1.reg .r9 = some (GLog.shAt 3 40 (.reg .r13)) ∧
    wKey.S1.reg .rdi = some (.load 1 184 8) ∧
    wKey.S1.reg .rcx = some (.lit 11400714819323198485) := by heavy_decide

/-- The tag test (`131`), as `GLog.index_probe` has it: the bit clear to the cache (`150`), no
slots the panic (`249`), else the slots (`139`). -/
theorem wTag_run : run code (jumpTable code) cuts 131 tagS = some
    [⟨[(GLog.clearAt 4 .r9, true)], wTag.S0, .at 150⟩,
     ⟨[(GLog.zeroAt .r8, true), (GLog.clearAt 4 .r9, false)], wTag.S1, .at 249⟩,
     ⟨[(GLog.zeroAt .r8, false), (GLog.clearAt 4 .r9, false)], wTag.S2, .at 139⟩] := wTag

/-- The tag test's leaves: quiet, RSI the slots at the end. -/
theorem wTag_leaf : keepK wTag.S0 = true ∧ wTag.S0.mem = [] ∧
    (∀ r ∈ [Reg64.rdi, .r13, .rcx], wTag.S0.reg r = some (.reg r)) ∧
    quietOk wTag.S1 = true ∧ wTag.S1.reg .r12 = some (.ptr 1 0) ∧
    keepK wTag.S2 = true ∧ wTag.S2.mem = [] ∧
    (∀ r ∈ [Reg64.rdx, .rax, .rdi, .r13, .rcx], wTag.S2.reg r = some (.reg r)) ∧
    wTag.S2.reg .rsi = some (.load 3 32 8) := by heavy_decide

/-- The slots (`139`), as `GLog.index_probe` has them: an empty slot to the cache (`150`), the
key's slot returns `Ok` or `NotAGPower` by its exponent, else the next slot. -/
theorem wLoop_run : run code (jumpTable code) cuts 139 loopS = some
    (⟨[(GLog.emptyAt 4, true)], wLoop.S0, .at 150⟩ ::
      [⟨[(smallE 4, true), (GLog.keyAt 4 (.reg .r13), true), (GLog.emptyAt 4, false)], wLoop.S1,
          .ret (.load 0 80 8)⟩,
        ⟨[(smallE 4, false), (GLog.keyAt 4 (.reg .r13), true), (GLog.emptyAt 4, false)], wLoop.S2,
          .ret (.load 0 80 8)⟩] ++
      [⟨[(GLog.keyAt 4 (.reg .r13), false), (GLog.emptyAt 4, false)], wLoop.S3, .at 139⟩]) := wLoop

/-- The slots' leaves: quiet to the cache and to the next slot (RAX `(RAX + 1) & RDX`); the
returns of `Ok` (the slot's exponent) and of `NotAGPower`. -/
theorem wLoop_leaf : keepK wLoop.S0 = true ∧ wLoop.S0.mem = [] ∧
    (∀ r ∈ [Reg64.rdi, .r13, .rcx], wLoop.S0.reg r = some (.reg r)) ∧
    keepK wLoop.S3 = true ∧ wLoop.S3.mem = [] ∧
    (∀ r ∈ [Reg64.rdx, .rsi, .rdi, .r13, .rcx], wLoop.S3.reg r = some (.reg r)) ∧
    wLoop.S3.reg .rax = some (GLog.nextAt .rax .rdx) ∧
    retOk wLoop.S1 = true ∧ (∀ i < 4, findWrite 2 i wLoop.S1.mem = some (.lit 4294967295, i)) ∧
    (∀ i < 4, findWrite 2 (4 + i) wLoop.S1.mem = some (.load 4 8 4, i)) ∧
    retOk wLoop.S2 = true ∧ (∀ i < 4, findWrite 2 i wLoop.S2.mem = some (.lit 3, i)) := by
  heavy_decide

/-! ## The cache's probe -/

/-- Before the cache's probe (`150`): no items to `GPow::find` (`193`), else the first group
(`164`). -/
theorem wCache_run : run code (jumpTable code) cuts 150 cacheS = some
    [⟨[(noItems, true)], wCache.S0, .at 193⟩, ⟨[(noItems, false)], wCache.S1, .at 164⟩] := wCache

/-- Before the cache's probe: quiet; at the first group RAX the key's hash, RCX the control bytes,
RDX the mask, RSI zero, XMM0 the key's `h2`, XMM1 all ones. -/
theorem wCache_leaf : keepC wCache.S0 = true ∧ keepC wCache.S1 = true ∧
    wCache.S1.reg .rax = some (GLog.hashOf (.reg .r13)) ∧ wCache.S1.reg .rcx = some (.load 1 192 8) ∧
    wCache.S1.reg .rdx = some (.load 1 200 8) ∧ wCache.S1.reg .rsi = some (.lit 0) ∧
    wCache.S1.vreg .mm0 = some (GLog.h2Of (.reg .r13)) ∧
    wCache.S1.vreg .mm1 = some ProverX64V3Clmul.Execute.WalkMem.Spread.onesL := by heavy_decide

/-- The bucket's hits: `NotAGPower` past `MAX_CELLS - 1`, else `Ok`. -/
@[expose] def bktHits : List Leaf :=
  [⟨[(bigE 3, true), (GLog.keyC (.reg .r13), true)], wBkt.S0, .ret (.load 0 80 8)⟩,
   ⟨[(bigE 3, false), (GLog.keyC (.reg .r13), true)], wBkt.S1, .ret (.load 0 80 8)⟩]

/-- **The cache's probe** (`164`, `171`, `178`) as `GLog.CacheWalksG` has it: RAX the position,
RSI the stride, RDX the mask, RCX the control bytes, XMM2 the group, R13 the key. -/
theorem cache_walks [Host] : GLog.CacheWalksG code (jumpTable code) cuts cuts cuts 164 171 178 193 .rax .rsi
    .rdx .rcx .mm2 (.reg .r13) bktHits grpS bitS bktS wGrp.S0 wGrp.S1 wGrp.S2 wBit.S0 wBkt.S2
    wBkt.S3 wBkt.S4 :=
  ⟨wGrp, wBit, wBkt, fun lf hlf ↦ by
    simp only [bktHits, List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl <;> exact ⟨by decide, fun _ _ ↦ trivial⟩,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The cache's probe's leaves: quiet, XMM1 all ones; the bucket's hits return `NotAGPower` or
`Ok` (the bucket's exponent). -/
theorem cache_leaf : (∀ S ∈ [wGrp.S0, wGrp.S1, wGrp.S2, wBit.S0, wBkt.S2, wBkt.S3, wBkt.S4],
      keepX S = true) ∧
    retOk wBkt.S0 = true ∧ (∀ i < 4, findWrite 2 i wBkt.S0.mem = some (.lit 3, i)) ∧
    retOk wBkt.S1 = true ∧ (∀ i < 4, findWrite 2 i wBkt.S1.mem = some (.lit 4294967295, i)) ∧
    (∀ i < 4, findWrite 2 (4 + i) wBkt.S1.mem = some (.load 3 8 4, i)) := by
  heavy_decide

/-- The word outside `K`: `NotInK` and return. -/
theorem wNotK_leaf : retOk wNotK.S0 = true ∧
    (∀ i < 4, findWrite 2 i wNotK.S0.mem = some (.lit 2, i)) := by heavy_decide

end

end ProverX64V3Clmul.Execute.SegWalk.HeapBase
