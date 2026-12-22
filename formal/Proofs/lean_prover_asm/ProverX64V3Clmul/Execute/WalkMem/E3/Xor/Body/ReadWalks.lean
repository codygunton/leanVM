module

public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Prefix.WalkRead
public import ProverX64V3Clmul.Execute.WalkMem.E3.Set.Walks
public import ProverX64V3Clmul.Execute.WalkMem.ReadPush
public import ProverX64V3Clmul.Execute.WalkMem.E3.Xor.States
public import ProverX64V3Clmul.Execute.WalkMem.Jt
public meta import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Prefix.WalkRead
public meta import ProverX64V3Clmul.Execute.WalkMem.E3.Set.Walks
public meta import ProverX64V3Clmul.Execute.WalkMem.ReadPush
public meta import ProverX64V3Clmul.Execute.WalkMem.E3.Xor.States
public meta import ProverX64V3Clmul.Execute.WalkMem.Jt
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `walk::<Mem>`'s `Xor`/`Mul` handler (x86-64): the reads' walks
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E3.Xor

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem

@[expose] public section

/-- RAX `used` (the `Mem`'s `736`). -/
def sUsed : SState := handlerS [] [] [(.rax, .load 2 736 8)] []

/-- RDI the `Mem`. -/
def sRdi : SState := handlerS [] [] [(.rdi, .ptr 2 0)] []

/-- A read of the cell in `r` (`e` its `u32` as the page's shift takes it), its word spilled to the 16-aligned frame offset `o`: region `5` the
page's entry (read-only), `6` the cell. -/
def sRead (e : Sym) (r : Reg64) (o : Nat) : SState :=
  handlerS [8, 32] [5] [] [] [(E4.Deref.entryOf e, 5, 0),
    (E4.Deref.cellOf 5 (.reg r), 6, 0)] [] [alignFactAt 0 o 16]

end

set_option Elab.async false

sym_walk rA0 := run code jt [5403, 6335] 5400 sUsed
sym_walk rGA := run code jt [] 6335 sNone
sym_walk rGARet := run code jt [5403] 6340 sNone
sym_walk rA := run code jt [5434, 5437, 5443, 8083] 5403 (sRead (.un .trunc .W32 (.reg .rbp)) .rbp 104)
sym_walk rGOA := run code jt [] 5434 sNone
sym_walk rPushA := run code jt [5443] 5437 (pushS .rbx)
sym_walk rB0 := run code jt [5446, 6677] 5443 sRdi
sym_walk rGB := run code jt [] 6677 sNone
sym_walk rGBRet := run code jt [5446] 6682 sNone
sym_walk rB := run code jt [5475, 5478, 5484, 8083] 5446 (sRead (.reg .r12) .r12 56)
sym_walk rGOB := run code jt [] 5475 sNone
sym_walk rPushB := run code jt [5484] 5478 (pushS .r12)

/-! ## The leaves -/

/-- The registers the reads keep across their quiet walks and calls. -/
@[expose] public def keep6 : List Reg64 := [.rbx, .rbp, .r12, .r13, .r14, .r15]

/-- **The ensures' tests** (`rA0`, `rB0`): nothing written, RSP `R`, the six kept. -/
public theorem ens_leaves : ∀ S ∈ [rA0.S0, rB0.S0, rGARet.S0, rGBRet.S0], S.mem = [] ∧
    S.reg .rsp = some (.ptr 0 8) ∧ ∀ r ∈ keep6, S.reg r = some (.reg r) := by
  decide +kernel

/-- **`Mem::grow`'s calls** (`rGA` with RSI `aa` in RBP, `rGB` with `ab` in R12): the return address
the only write, RDI the `Mem`, the six kept. -/
public theorem grow_leaves : (∀ S ∈ [rGA.S0, rGB.S0], writesWithin S [(0, 0, 8)] = true ∧
    frameFree false [] [(0, 0, 8)] = true ∧ S.reg .rsp = some (.ptr 0 0) ∧
    S.reg .rdi = some (.ptr 2 0) ∧ ∀ r ∈ keep6, S.reg r = some (.reg r)) ∧
    rGA.S0.reg .rsi = some (.reg .rbp) ∧ rGB.S0.reg .rsi = some (.reg .r12) := by
  decide +kernel

/-- **`RawVec<u32>::grow_one`'s calls** (`rGOA`, `rGOB`): the return address the only write, RDI the
unwritten reads' `Vec` (the `Mem`'s `24`), the six kept. -/
public theorem go_leaves : ∀ S ∈ [rGOA.S0, rGOB.S0], writesWithin S [(0, 0, 8)] = true ∧
    frameFree false [] [(0, 0, 8)] = true ∧ S.reg .rsp = some (.ptr 0 0) ∧
    S.reg .rdi = some (.ptr 2 24) ∧ ∀ r ∈ keep6, S.reg r = some (.reg r) := by
  decide +kernel

/-- **The pushes** (`rPushA`: R14 `aa`, the length in RBX; `rPushB`: R13 `ab`, the length in R12). -/
public theorem push_leaves :
    (writesWithin rPushA.S0 [(2, 40, 48), (5, 0, 4)] = true ∧
      (∀ i < 8, findWrite 2 (40 + i) rPushA.S0.mem = some (.bin .add .W64 (.reg .rbx) (.lit 1), i)) ∧
      (∀ i < 4, findWrite 5 i rPushA.S0.mem = some (.un .trunc .W32 (.reg .r14), i)) ∧
      rPushA.S0.reg .rsp = some (.ptr 0 8) ∧
      ∀ r ∈ [Reg64.rbp, .r12, .r13, .r14, .r15], rPushA.S0.reg r = some (.reg r)) ∧
    (writesWithin rPushB.S0 [(2, 40, 48), (5, 0, 4)] = true ∧
      (∀ i < 8, findWrite 2 (40 + i) rPushB.S0.mem = some (.bin .add .W64 (.reg .r12) (.lit 1), i)) ∧
      (∀ i < 4, findWrite 5 i rPushB.S0.mem = some (.un .trunc .W32 (.reg .r13), i)) ∧
      rPushB.S0.reg .rsp = some (.ptr 0 8) ∧
      ∀ r ∈ [Reg64.rbx, .rbp, .r13, .r14, .r15], rPushB.S0.reg r = some (.reg r)) := by
  decide +kernel

/-- `aa`'s read's spills and `counts`, the cell's count and state. -/
@[expose] public def limA : List (Nat × Nat × Nat) := [(0, 104, 120), (0, 456, 464)]

/-- **`aa`'s read's store leaves** (`rA.S1` written, `rA.S2` not): the cell's count one more, its
state `written`, `counts` their maximum; its word's lanes at `96(%rsp)`, `104(%rsp)`, RBP, the old
count at `448(%rsp)`; R12 to R15 kept; RDI the `Mem`; `S2`'s RBX the unwritten reads' length. -/
public theorem readA_leaves : ∀ S ∈ [rA.S1, rA.S2],
    writesWithin S (limA ++ [(2, 760, 764), (6, 24, 29)]) = true ∧
    slotFree [5] limA = true ∧
    (∀ i < 4, findWrite 6 (24 + i) S.mem = some (E4.Deref.cntS, i)) ∧
    findWrite 6 28 S.mem = some (.lit 2, 0) ∧
    (∀ i < 4, findWrite 2 (760 + i) S.mem = some (E4.Deref.maxS, i)) ∧
    (∀ i < 8, findWrite 0 (104 + i) S.mem = some (.load 6 0 8, i)) ∧
    (∀ i < 8, findWrite 0 (112 + i) S.mem = some (.load 6 8 8, i)) ∧
    (∀ i < 8, findWrite 0 (456 + i) S.mem = some (.load 6 24 4, i)) ∧
    S.reg .rsp = some (.ptr 0 8) ∧ S.reg .rbp = some (.load 6 16 8) ∧
    S.reg .rdi = some (.ptr 2 0) ∧
    ∀ r ∈ [Reg64.r12, .r13, .r14, .r15], S.reg r = some (.reg r) := by
  decide +kernel

public theorem readA_len : rA.S2.reg .rbx = some (.load 2 40 8) := by decide +kernel

public theorem readA_panic : rA.S0.mem = [] := by decide +kernel

/-- `ab`'s read's spills. -/
@[expose] public def limB : List (Nat × Nat × Nat) := [(0, 56, 72)]

/-- **`ab`'s read's store leaves** (`rB.S1` written, `rB.S2` not): as `readA_leaves`, the count
`32`-bit truncated (`Set.cntS`); the word's lanes at `48(%rsp)`, `56(%rsp)`, RBX, the old count in
R14; RBP, R13, R15 kept; `S2`'s R12 the unwritten reads' length. -/
public theorem readB_leaves : ∀ S ∈ [rB.S1, rB.S2],
    writesWithin S (limB ++ [(2, 760, 764), (6, 24, 29)]) = true ∧ slotFree [5] limB = true ∧
    (∀ i < 4, findWrite 6 (24 + i) S.mem = some (Set.cntS, i)) ∧
    findWrite 6 28 S.mem = some (.lit 2, 0) ∧
    (∀ i < 4, findWrite 2 (760 + i) S.mem = some (Set.maxS, i)) ∧
    (∀ i < 8, findWrite 0 (56 + i) S.mem = some (.load 6 0 8, i)) ∧
    (∀ i < 8, findWrite 0 (64 + i) S.mem = some (.load 6 8 8, i)) ∧
    S.reg .rsp = some (.ptr 0 8) ∧ S.reg .rbx = some (.load 6 16 8) ∧
    S.reg .r14 = some (.load 6 24 4) ∧
    ∀ r ∈ [Reg64.rbp, .r13, .r15], S.reg r = some (.reg r) := by
  decide +kernel

public theorem readB_len : rB.S2.reg .r12 = some (.load 2 40 8) := by decide +kernel

public theorem readB_panic : rB.S0.mem = [] := by decide +kernel

end ProverX64V3Clmul.Execute.WalkMem.E3.Xor
