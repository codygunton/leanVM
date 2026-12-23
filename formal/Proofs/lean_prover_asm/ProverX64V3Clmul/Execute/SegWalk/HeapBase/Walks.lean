module

public import ProverX64V3Clmul.Execute.SegWalk.HeapBase.States
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment2
public meta import ProverX64V3Clmul.Execute.SegWalk.HeapBase.States
public meta import Elf.X64.Sym.WalkCmd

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
sym_walk wCache := run code (jumpTable code) cuts 150 plainS
sym_walk wGrp := run code (jumpTable code) cuts 164 grpS
sym_walk wBit := run code (jumpTable code) cuts 171 bitS
sym_walk wFind := run code (jumpTable code) cuts 193 plainS
sym_walk wFound := run code (jumpTable code) cuts 197 plainS
sym_walk wIns := run code (jumpTable code) cuts 204 insS
sym_walk wP240 := run code (jumpTable code) cuts 240 panicS
sym_walk wP245 := run code (jumpTable code) cuts 245 panicS
sym_walk wP249 := run code (jumpTable code) cuts 249 panicS

/-! ## The leaves' shapes -/

public section

/-- The entry's leaves: the pushes done. -/
theorem wEnt_leaf : pushOk wEnt.S0 = true ∧ pushOk wEnt.S1 = true ∧ pushOk wEnt.S2 = true ∧
    pushOk wEnt.S3 = true := by decide +kernel

/-- The entry's leaf into `own.0` (`21`): RAX the page, RCX the cell, RDX the page table. -/
theorem wEnt_S3 : wEnt.S3.reg .rax = some (.bin .shr .W32 (.un .trunc .W32 (.reg .rdx)) (.lit 16)) ∧
    wEnt.S3.reg .rcx = some (.un .trunc .W32 (.reg .rdx)) ∧
    wEnt.S3.reg .rdx = some (.load 1 72 8) := by decide +kernel

/-- The page's pointer read: RAX the page, RCX the cell's offset in it. -/
theorem wPage0_leaf : quietOk wPage0.S0 = true ∧ wPage0.S0.reg .r12 = some (.ptr 1 0) ∧
    wPage0.S0.reg .rax = some (.load 3 0 8) ∧
    wPage0.S0.reg .rcx = some (.bin .shl .W32 (.un (.zext .W16) .W32 (.reg .rcx)) (.lit 5)) := by
  decide +kernel

/-- `own.0`'s cell read: its limbs in R13, RBP, RBX; a linked one given up on. -/
theorem wCell0_leaf : quietOk wCell0.S0 = true ∧ wCell0.S0.reg .r12 = some (.ptr 1 0) ∧
    wCell0.S0.reg .r13 = some (.load 3 0 8) ∧ wCell0.S0.reg .rbp = some (.load 3 8 8) ∧
    wCell0.S0.reg .rbx = some (.load 3 16 8) ∧
    wCell0.S1.reg .rsp = some (.ptr 0 8) ∧ wCell0.S1.reg .r14 = some (.ptr 2 0) ∧
    wCell0.S1.reg .r12 = some (.ptr 1 0) ∧ wCell0.S1.mem = [⟨1, 264, 1, .lit 1⟩] ∧
    wCell0.S1.reg .r13 = some (.load 3 0 8) ∧ wCell0.S1.reg .rbp = some (.load 3 8 8) ∧
    wCell0.S1.reg .rbx = some (.load 3 16 8) := by decide +kernel

/-- `GPow::find`'s call: RSI the key (R13), RDX `MAX_CELLS`, RDI kept. -/
theorem wFind_leaf : callOk wFind.S0 = true ∧ wFind.S0.reg .r12 = some (.ptr 1 0) ∧
    wFind.S0.reg .rsi = some (.reg .r13) ∧ wFind.S0.reg .rdi = some (.reg .rdi) ∧
    wFind.S0.reg .rdx = some (.lit 268435456) ∧ wFind.S0.reg .r13 = some (.reg .r13) := by
  decide +kernel

/-- After `GPow::find`: `None`'s `NotAGPower` and return; `Some`'s insert into the cache (RDI the
cache at `192`, RSI the key, EDX the exponent kept in EBP). -/
theorem wFound_leaf : retOk wFound.S0 = true ∧
    (∀ i < 4, findWrite 2 i wFound.S0.mem = some (.lit 3, i)) ∧
    callOk wFound.S1 = true ∧ wFound.S1.reg .rdi = some (.ptr 1 192) ∧
    wFound.S1.reg .rsi = some (.reg .r13) ∧ wFound.S1.reg .rdx = some (.reg .rdx) ∧
    wFound.S1.reg .rbp = some (.un .trunc .W32 (.reg .rdx)) ∧
    wFound.S1.reg .r13 = some (.reg .r13) := by decide +kernel

/-- After the insert: `Ok` of EBP, or `NotAGPower`, and return. -/
theorem wIns_leaf : retOk wIns.S0 = true ∧
    (∀ i < 4, findWrite 2 i wIns.S0.mem = some (.lit 4294967295, i)) ∧
    (∀ i < 4, findWrite 2 (4 + i) wIns.S0.mem = some (.un .trunc .W32 (.reg .rbp), i)) ∧
    retOk wIns.S1 = true ∧ (∀ i < 4, findWrite 2 i wIns.S1.mem = some (.lit 3, i)) := by
  decide +kernel

/-- The word outside `K`: `NotInK` and return. -/
theorem wNotK_leaf : retOk wNotK.S0 = true ∧
    (∀ i < 4, findWrite 2 i wNotK.S0.mem = some (.lit 2, i)) := by decide +kernel

end

end ProverX64V3Clmul.Execute.SegWalk.HeapBase
