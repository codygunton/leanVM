module

public import ProverX64V3Clmul.Execute.WalkMem.E3.Set.States
public import ProverX64V3Clmul.Execute.WalkMem.Jt
public import ProverX64V3Clmul.Execute.WalkMem.E3.Common
public import ProverX64V3Clmul.Execute.WalkMem.E3.ErrExit
public meta import ProverX64V3Clmul.Execute.WalkMem.E3.Set.States
public meta import ProverX64V3Clmul.Execute.WalkMem.Jt
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `walk::<Mem>`'s `Set` handler (x86-64): the walks (`Set.States`)
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E3.Set

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem

set_option Elab.async false

sym_walk wEnt := run code jt [3653, 6716, 3673] 3490 sNone
/-- `a = fp + o`, as the entry computes it: R9 plus `fp` (`48(%rsp)`). -/
@[expose] public def aSym : Sym := .bin .add .W64 (.reg .r9) (.load 0 56 8)

/-- The entry's leaves: none stores on the error's path; on the others `k`'s lanes spilled at
`1024(%rsp)`, R15 `a` in 32 bits. -/
public theorem ent_leaves : wEnt.S0.mem = [] ∧ wEnt.S0.reg .rsp = some (.ptr 0 8) ∧
    wEnt.S1.mem = [⟨0, 1048, 8, .reg .r14⟩, ⟨0, 1040, 8, .reg .rbp⟩, ⟨0, 1032, 8, .reg .rbx⟩] ∧
    wEnt.S1.reg .r15 = some (.un .trunc .W32 aSym) ∧ wEnt.S1.reg .rsp = some (.ptr 0 8) ∧
    wEnt.S1.reg .rax = some (.ptr 2 0) := by
  decide +kernel

/-- The entry's spills: `k`'s lanes (RBX, RBP, R14, kept) to the frame's `1024`, `1032`, `1040`
(region `0`'s `[1032, 1056)`), off the locals and what `Held` reads (`frameFree`). -/
public theorem ent_spills : writesWithin wEnt.S1 [(0, 1032, 1056)] = true ∧
    frameFree false [] [(0, 1032, 1056)] = true ∧
    (∀ i < 8, findWrite 0 (1032 + i) wEnt.S1.mem = some (.reg .rbx, i)) ∧
    (∀ i < 8, findWrite 0 (1040 + i) wEnt.S1.mem = some (.reg .rbp, i)) ∧
    (∀ i < 8, findWrite 0 (1048 + i) wEnt.S1.mem = some (.reg .r14, i)) ∧
    wEnt.S1.reg .rbx = some (.reg .rbx) ∧ wEnt.S1.reg .rbp = some (.reg .rbp) ∧
    wEnt.S1.reg .r14 = some (.reg .r14) ∧ wEnt.S1.reg .rdx = some aSym := by
  decide +kernel

sym_walk wErr := run code jt [] 3653 sNone
sym_walk wErrRet := run code jt [7658, 3665] 3661 sNone

/-- `ExecError::new(144(%rsp), program, pc, &OutOfMemory)`: the return address at `R - 8`, the
fault's tag `6` (`OutOfMemory`) at `464(%rsp)`; RDI `144(%rsp)`, RSI the program (`72(%rsp)`), EDX
the pc (`80(%rsp)`), RCX `464(%rsp)`. -/
public theorem err_leaf : writesWithin wErr.S0 [(0, 0, 8), (0, 472, 476)] = true ∧
    frameFree false [] [(0, 0, 8), (0, 472, 476)] = true ∧
    (∀ i < 4, findWrite 0 (472 + i) wErr.S0.mem = some (.lit 6, i)) ∧
    wErr.S0.reg .rsp = some (.ptr 0 0) ∧ wErr.S0.reg .rdi = some (.ptr 0 152) ∧
    wErr.S0.reg .rcx = some (.ptr 0 472) ∧ wErr.S0.reg .rsi = some (.load 0 80 8) ∧
    wErr.S0.reg .rdx = some (.load 0 88 4) := by
  decide +kernel

/-- **`wErr`'s leaf, as `WalkMem.oom_exit` takes it**: the call of `ExecError::new` into slot `144`
with the fault at slot `464` (its tag `6`), the program from slot `72`; the return address pushed. -/
public theorem oom_leaf : wErr.S0.mem = [⟨0, 0, 8, .retAddr⟩, ⟨0, 472, 4, .lit 6⟩] ∧
    wErr.S0.reg .rdi = some (.ptr 0 152) ∧ wErr.S0.reg .rcx = some (.ptr 0 472) ∧
    wErr.S0.reg .rsi = some (.load 0 80 8) ∧ wErr.S0.reg .rsp = some (.ptr 0 0) ∧
    writesWithin wErr.S0 [(0, 0, 8), (0, 472, 476)] = true ∧
    frameFree true [] [(0, 0, 8), (0, 472, 476)] = true ∧
    dxOk wErr.S0 = true := by
  decide +kernel

/-- **`wErrRet`'s error leaf, as `WalkMem.oom_exit` takes it** (7658): the result's 104 bytes copied
from slot `144`; RSP back. -/
public theorem oomRet_leaf : copiesAt wErrRet.S0.mem 1 0 104 152 = true ∧
    writesWithin wErrRet.S0 [(1, 0, 104)] = true ∧ wErrRet.S0.reg .rsp = some (.ptr 0 8) := by
  decide +kernel

/-- The error's copy to the result (`.LBB484_1048`): its 104 bytes from `144(%rsp)`. -/
public theorem errRet_leaf : writesWithin wErrRet.S0 [(1, 0, 104)] = true ∧
    copyOk wErrRet.S0 1 0 152 104 = true ∧ wErrRet.S0.reg .rsp = some (.ptr 0 8) := by
  decide +kernel
sym_walk wGrow := run code jt [] 6716 sNone
sym_walk wGrowRet := run code jt [3673] 6721 sNone
sym_walk wLook := run code jt [8083, 6689, 3703] 3673 s3673
/-- The `linked` flag the store leaves in CL: the state byte, its low byte `state == 1`. -/
@[expose] public def lkRcx : Sym :=
  .bin .merge .W8 (.un (.zext .W8) .W32 (.load 6 28 1))
    (.ite (.cmp .eq .W8 (.un (.zext .W8) .W32 (.load 6 28 1)) (.lit 1)) (.lit 1) (.lit 0))

/-- The lookup's store leaves (`S1`): the cell's lanes from `1024(%rsp)`, its state `2`, its count
untouched; CL the old state's `linked`. -/
public theorem look_store : writesWithin wLook.S1 [(6, 0, 32)] = true ∧
    (∀ i < 8, findWrite 6 (0 + i) wLook.S1.mem = some (.load 0 1032 8, i)) ∧
    (∀ i < 8, findWrite 6 (8 + i) wLook.S1.mem = some (.load 0 1040 8, i)) ∧
    (∀ i < 8, findWrite 6 (16 + i) wLook.S1.mem = some (.load 0 1048 8, i)) ∧
    (∀ i < 4, findWrite 6 (24 + i) wLook.S1.mem = none) ∧
    findWrite 6 28 wLook.S1.mem = some (.lit 2, 0) ∧ wLook.S1.reg .rsp = some (.ptr 0 8) ∧
    wLook.S1.reg .r15 = some (.reg .r15) ∧ wLook.S1.reg .rbx = some (.reg .rbx) ∧
    wLook.S1.reg .rbp = some (.reg .rbp) ∧ wLook.S1.reg .r14 = some (.reg .r14) ∧
    wLook.S1.reg .rcx = some lkRcx := by
  decide +kernel

/-- The lookup's store leaves: R12 `a`'s page, R13 `a`'s index in it, as the bump reads them. -/
public theorem look_page : wLook.S1.reg .r12 = some pageS ∧
    wLook.S1.reg .r13 = some (.un (.zext .W16) .W32 (.reg .r15)) := by
  decide +kernel

/-- The lookup's conflict leaves (`S2`, `S3`, `S4`): no store; RSP, R15 and `k`'s lanes kept. -/
public theorem look_conf : ∀ S ∈ [wLook.S2, wLook.S3, wLook.S4], S.mem = [] ∧
    S.reg .rsp = some (.ptr 0 8) ∧ S.reg .r15 = some (.reg .r15) ∧
    S.reg .rbx = some (.reg .rbx) ∧ S.reg .rbp = some (.reg .rbp) ∧
    S.reg .r14 = some (.reg .r14) := by
  decide +kernel

sym_walk wConf := run code jt [] 6689 sNone
sym_walk wConfRet := run code jt [3703, 8094] 6696 sNone
sym_walk wPost := run code jt [6722, 6734, 3709] 3703 sNone
sym_walk wSpread := run code jt [] 6722 sNone
sym_walk wSpreadRet := run code jt [8113, 3709, 6734] 6728 sNone

/-- `Mem::conflict(144(%rsp), ma, a, &k)` and `Mem::spread`'s call (6689, 6722): the return address
at `R - 8`; RDI `144(%rsp)`, EDX R15 `a`, RCX `1024(%rsp)` (`k`'s spill); R12, R13, R15 and `k`'s
lanes kept. RSI is `ma` at `Mem::conflict`'s call and kept at `Mem::spread`'s. -/
public theorem errCall_leaf : ∀ S ∈ [wConf.S0, wSpread.S0],
    writesWithin S [(0, 0, 8)] = true ∧ frameFree false [] [(0, 0, 8)] = true ∧
    S.reg .rsp = some (.ptr 0 0) ∧ S.reg .rdi = some (.ptr 0 152) ∧
    S.reg .rdx = some (.un .trunc .W32 (.reg .r15)) ∧ S.reg .rcx = some (.ptr 0 1032) ∧
    S.reg .r15 = some (.reg .r15) ∧ S.reg .rbx = some (.reg .rbx) ∧
    S.reg .rbp = some (.reg .rbp) ∧ S.reg .r14 = some (.reg .r14) ∧
    S.reg .r12 = some (.reg .r12) ∧ S.reg .r13 = some (.reg .r13) := by
  decide +kernel

/-- RSI at the two calls: `ma` at `Mem::conflict`'s, kept at `Mem::spread`'s. -/
public theorem errCall_rsi : wConf.S0.reg .rsi = some (.ptr 2 0) ∧
    wSpread.S0.reg .rsi = some (.reg .rsi) := by
  decide +kernel

/-- **The errors staged** (`wConfRet` at 8094, `wSpreadRet` at 8113): RAX the result's first word,
RCX its byte `8`, RDX `rdxS`. -/
public theorem errStage_leaf : ∀ S ∈ [wConfRet.S1, wSpreadRet.S0],
    S.reg .rax = some (.load 0 152 8) ∧ S.reg .rcx = some (.un (.zext .W8) .W32 (.load 0 160 1)) ∧
    S.reg .rdx = some E3.rdxS ∧ S.reg .rsp = some (.ptr 0 8) := by
  decide +kernel

/-- The conflict's staging at `464(%rsp)` (region `0`'s `472`). -/
public theorem confStage_leaf : copiesAt wConfRet.S1.mem 0 472 92 164 = true ∧
    writesWithin wConfRet.S1 [(0, 472, 564)] = true ∧ frameFree true [] [(0, 472, 564)] = true := by
  decide +kernel

/-- The spread's error staged at `752(%rsp)` (region `0`'s `760`). -/
public theorem spreadStage_leaf : copiesAt wSpreadRet.S0.mem 0 760 92 164 = true ∧
    writesWithin wSpreadRet.S0 [(0, 760, 852)] = true ∧ frameFree true [] [(0, 760, 852)] = true := by
  decide +kernel

/-- `Mem::spread`'s `Ok` (3709, 6734): no store; RSP `R`, RSI `ma`; R12, R13, R15 and `k`'s
lanes kept. -/
public theorem spreadOk_leaf : wSpreadRet.S1.mem = [] ∧ wSpreadRet.S1.reg .rsp = some (.ptr 0 8) ∧
    wSpreadRet.S1.reg .rsi = some (.ptr 2 0) ∧ wSpreadRet.S1.reg .r15 = some (.reg .r15) ∧
    wSpreadRet.S1.reg .rbx = some (.reg .rbx) ∧ wSpreadRet.S1.reg .rbp = some (.reg .rbp) ∧
    wSpreadRet.S1.reg .r14 = some (.reg .r14) ∧ wSpreadRet.S1.reg .r12 = some (.reg .r12) ∧
    wSpreadRet.S1.reg .r13 = some (.reg .r13) := by
  decide +kernel

/-- After the store (3703 to 6722, 6734, 3709): no store; RSP `R`, RSI `ma`; RCX, R12, R13, R15
and `k`'s lanes kept. -/
public theorem post_leaf : ∀ S ∈ [wPost.S0, wPost.S1], S.mem = [] ∧ S.reg .rsp = some (.ptr 0 8) ∧
    S.reg .rsi = some (.ptr 2 0) ∧ S.reg .r15 = some (.reg .r15) ∧
    S.reg .rbx = some (.reg .rbx) ∧ S.reg .rbp = some (.reg .rbp) ∧
    S.reg .r14 = some (.reg .r14) ∧ S.reg .r12 = some (.reg .r12) ∧
    S.reg .r13 = some (.reg .r13) ∧ S.reg .rcx = some (.reg .rcx) := by
  decide +kernel

/-- `Mem::grow(ma, a)`'s call (6716): the return address at `R - 8`; RDI the `Mem`, RSI R15 `a`,
R15 and `k`'s lanes kept. (The other call, 6734, is not reached: `a < used` after the store.) -/
public theorem grow_leaf : ∀ S ∈ [wGrow.S0], writesWithin S [(0, 0, 8)] = true ∧
    frameFree false [] [(0, 0, 8)] = true ∧ S.reg .rsp = some (.ptr 0 0) ∧
    S.reg .rdi = some (.ptr 2 0) ∧ S.reg .rsi = some (.reg .r15) ∧
    S.reg .r15 = some (.reg .r15) ∧ S.reg .rbx = some (.reg .rbx) ∧
    S.reg .rbp = some (.reg .rbp) ∧ S.reg .r14 = some (.reg .r14) := by
  decide +kernel

/-- The return from `Mem::grow` (6721): no store, RSP `R`, R15 and `k`'s lanes kept. -/
public theorem growRet_leaf : ∀ S ∈ [wGrowRet.S0], S.mem = [] ∧
    S.reg .rsp = some (.ptr 0 8) ∧ S.reg .r15 = some (.reg .r15) ∧
    S.reg .rbx = some (.reg .rbx) ∧ S.reg .rbp = some (.reg .rbp) ∧
    S.reg .r14 = some (.reg .r14) := by
  decide +kernel
sym_walk wBump := run code jt [8083, 3955, 3976] 3709 s3709
/-- The cell's count one more, in 32 bits. -/
@[expose] public def cntS : Sym := .un .trunc .W32 (.bin .add .W64 (.load 6 24 4) (.lit 1))

/-- The `Mem`'s largest count, raised to `cntS` (`cmova`). -/
@[expose] public def maxS : Sym :=
  .un .trunc .W32 (.ite (.and (.not (.cmp .ult .W32 cntS (.load 2 760 4)))
    (.not (.cmp .eq .W32 cntS (.load 2 760 4)))) cntS (.load 2 760 4))

/-- The bump's leaves past the bounds check (`S1` at 3955, `S2` at 3976): the cell's count and the
`Mem`'s largest written; R14 the old count. -/
public theorem bump_leaves : ∀ S ∈ [wBump.S1, wBump.S2],
    writesWithin S [(2, 760, 764), (6, 24, 28)] = true ∧
    (∀ i < 4, findWrite 6 (24 + i) S.mem = some (cntS, i)) ∧
    (∀ i < 4, findWrite 2 (760 + i) S.mem = some (maxS, i)) ∧
    S.reg .rsp = some (.ptr 0 8) ∧ S.reg .r14 = some (.load 6 24 4) := by
  decide +kernel

/-- The bump's last chunk's leaf: RBX the chunks' count, R12 their pointer. -/
public theorem bump_last : wBump.S2.reg .rbx = some (.load 0 1576 8) ∧
    wBump.S2.reg .r12 = some (.load 0 1568 8) := by
  decide +kernel

/-- The bounds panic's leaf: no store. -/
public theorem bump_panic : wBump.S0.mem = [] := by decide +kernel

sym_walk wMalloc := run code jt [] 3955 s3955
sym_walk wMallocRet := run code jt [8304, 3966, 3968] 3960 sNone
sym_walk wOuter := run code jt [] 3966 sNone
sym_walk wNull := run code jt [] 8304 sNone
sym_walk wHdr := run code jt [3976] 3968 s3968
sym_walk wLast := run code jt [3981] 3976 sNone
sym_walk wRow := run code jt [3984, 5720] 3981 s3981

/-- The last chunk's header (3976 to 3981): RBX the header `24` below `R12 + 8 · 3 RBX` (the
chunks' count nonzero), R13 `3 RBX`; no store. -/
public theorem last_leaf : wLast.S0.mem = [] ∧ wLast.S0.reg .rsp = some (.ptr 0 8) ∧
    wLast.S0.reg .rbx = some (.ite (.not (.cmp .eq .W64 (.bin .and .W64 (.reg .rbx) (.reg .rbx)) (.lit 0)))
      (.bin .add .W64 (.bin .add .W64 (.reg .r12) (.bin .mul .W64
        (.bin .add .W64 (.reg .rbx) (.bin .mul .W64 (.reg .rbx) (.lit 2))) (.lit 8)))
        (.lit 18446744073709551592)) (.reg .rbx)) ∧
    wLast.S0.reg .r13 = some (.bin .add .W64 (.reg .rbx) (.bin .mul .W64 (.reg .rbx) (.lit 2))) ∧
    wLast.S0.reg .r12 = some (.reg .r12) ∧ wLast.S0.reg .r14 = some (.reg .r14) := by
  decide +kernel

/-- **The row** (3981 to 5720, the last chunk not full): the row count (`1576(%rsp)`) and the
chunk's length one more; the row's `pc` (`20(%rsp)`), `fp` (`92(%rsp)`), R14 the cell's count,
the bytecode count before (`1264(%rsp)`); EDI the pc. -/
public theorem row_leaf : writesWithin wRow.S0 [(0, 1584, 1592), (5, 16, 24), (6, 0, 16)] = true ∧
    (∀ i < 8, findWrite 0 (1584 + i) wRow.S0.mem =
      some (.bin .add .W64 (.load 0 1584 8) (.lit 1), i)) ∧
    (∀ i < 8, findWrite 5 (16 + i) wRow.S0.mem = some (.bin .add .W64 (.load 5 16 8) (.lit 1), i)) ∧
    (∀ i < 4, findWrite 6 (0 + i) wRow.S0.mem = some (.load 0 28 4, i)) ∧
    (∀ i < 4, findWrite 6 (4 + i) wRow.S0.mem = some (.load 0 100 4, i)) ∧
    (∀ i < 4, findWrite 6 (8 + i) wRow.S0.mem = some (.un .trunc .W32 (.reg .r14), i)) ∧
    (∀ i < 4, findWrite 6 (12 + i) wRow.S0.mem = some (.un .trunc .W32 (.load 0 1272 8), i)) ∧
    wRow.S0.reg .rsp = some (.ptr 0 8) ∧ wRow.S0.reg .rdi = some (.load 0 28 4) := by
  decide +kernel

/-- **`malloc`'s call leaf** (3955 to the call, back at 3960): RSP `R - 8`, only the return
address written, RDI `Srow`'s chunk bytes `16 · 16384`. -/
public theorem malloc_leaf : wMalloc.S0.reg .rsp = some (.ptr 0 0) ∧
    writesWithin wMalloc.S0 [(0, 0, 8)] = true ∧ frameFree false [5] [(0, 0, 8)] = true ∧
    wMalloc.S0.reg .rdi = some (.lit 262144) := by
  decide +kernel

/-- `malloc`'s call (3955) keeps R14 (the cell's count before the bump). -/
public theorem malloc_r14 : wMalloc.S0.reg .r14 = some (.reg .r14) := by
  decide +kernel

/-- **`malloc`'s null result** (3960 to 8304): no store, RSP `R`. -/
public theorem null_leaf : wMallocRet.S0.mem = [] ∧ wMallocRet.S0.reg .rsp = some (.ptr 0 8) := by
  decide +kernel

/-- `handle_error` gets a layout's alignment in RDI. -/
public theorem null_rdi : ∃ v, wNull.S0.reg .rdi = some (.lit v) ∧ BitVec.ofNat 64 v ≠ 0 := ⟨_, rfl, by decide⟩

/-- **`malloc`'s return, not null** (3960 to 3966 or 3968): no store; RSP `R`, RBX the chunks'
count (`1568(%rsp)`), R15 the new chunk; R14 kept. -/
public theorem mret_leaf : wMallocRet.S1.mem = [] ∧ wMallocRet.S1.reg .rsp = some (.ptr 0 8) ∧
    wMallocRet.S1.reg .rbx = some (.load 0 1576 8) ∧ wMallocRet.S1.reg .r15 = some (.reg .rax) ∧
    wMallocRet.S1.reg .r14 = some (.reg .r14) := by
  decide +kernel

/-- **The chunks' `Vec` full: `grow_one(&table.0)`'s call** (3966, back at 3968): the return
address at `R - 8`, RDI the table (`1552(%rsp)`); RBX, R14, R15 kept. -/
public theorem outer_leaf : wOuter.S0.reg .rsp = some (.ptr 0 0) ∧
    writesWithin wOuter.S0 [(0, 0, 8)] = true ∧ frameFree false [] [(0, 0, 8)] = true ∧
    wOuter.S0.reg .rdi = some (.ptr 0 1560) ∧ wOuter.S0.reg .rbx = some (.reg .rbx) ∧
    wOuter.S0.reg .r15 = some (.reg .r15) ∧ wOuter.S0.reg .r14 = some (.reg .r14) := by
  decide +kernel

/-- **The new chunk's header** (3968 to 3976): `(CHUNK, R15, 0)` in region `5`, the chunks' count
one more (`1568(%rsp)`); RBX that count, R12 the chunks' pointer (`1560(%rsp)`). -/
public theorem hdr_leaf : writesWithin wHdr.S0 [(0, 1576, 1584), (5, 0, 24)] = true ∧
    (∀ i < 8, findWrite 0 (1576 + i) wHdr.S0.mem = some (.bin .add .W64 (.reg .rbx) (.lit 1), i)) ∧
    (∀ i < 8, findWrite 5 (0 + i) wHdr.S0.mem = some (.lit 16384, i)) ∧
    (∀ i < 8, findWrite 5 (8 + i) wHdr.S0.mem = some (.reg .r15, i)) ∧
    (∀ i < 8, findWrite 5 (16 + i) wHdr.S0.mem = some (.lit 0, i)) ∧
    wHdr.S0.reg .rsp = some (.ptr 0 8) ∧ wHdr.S0.reg .rbx = some (.bin .add .W64 (.reg .rbx) (.lit 1)) ∧
    wHdr.S0.reg .r12 = some (.load 0 1568 8) ∧ wHdr.S0.reg .r14 = some (.reg .r14) := by
  decide +kernel

end ProverX64V3Clmul.Execute.WalkMem.E3.Set
