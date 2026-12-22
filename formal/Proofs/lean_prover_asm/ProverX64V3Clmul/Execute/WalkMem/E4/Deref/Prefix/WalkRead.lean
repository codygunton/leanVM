module

public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Prefix.Stage
public meta import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Prefix.Stage
public meta import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.States
public meta import ProverX64V3Clmul.Execute.WalkMem.Jt
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `walk::<Mem>`'s `Deref` handler (x86-64): the read's walks

- `pRead` (3410, `s3410`): `read(a1)` inlined, R15 `a1`: the page past the table (8083); the cell's
  count one more, its state `written`, `counts` their maximum, the old count spilled to
  `720(%rsp)`, `p`'s limbs in RBP, `96(%rsp)`, R15; written: on to the pointer (3451); else the
  unwritten reads' `Vec` full (3442) or not (3445). Its store leaves are `ReadLeaf`s.
- `pGO` (3442): `RawVec<u32>::grow_one` on it, back at 3445.
- `pPush` (3445, `s3445`): `a1` pushed (`push_leaf`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E4.Deref

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem

@[expose] public section

/-! ## The stores' terms -/

/-- The count one more, as the code computes it (`incl %esi`). -/
def cntS : Sym := .bin .add .W32 (.load 6 24 4) (.lit 1)

/-- `counts`' new value (`cmova`): the count one more where it is above. -/
def maxS : Sym :=
  .un .trunc .W32 (.ite ((SBool.cmp .ult .W32 cntS (.load 2 760 4)).not.and
    (SBool.cmp .eq .W32 cntS (.load 2 760 4)).not) cntS (.load 2 760 4))

/-- The read's writes: the spills (`96(%rsp)`, `720(%rsp)`), `counts`, the cell's count and state. -/
def readLim : List (Nat × Nat × Nat) := [(0, 104, 112), (0, 728, 736), (2, 760, 764), (6, 24, 29)]

/-- **The read's store leaves** (`pRead`'s `S1`, `S2` and `S3`): the writes and the registers. -/
structure ReadLeaf (S : SState) : Prop where
  within : writesWithin S readLim = true
  free : frameFree false [] [(0, 104, 112), (0, 728, 736)] = true
  miss : pstMiss readLim [8, 32] = true
  w96 : ∀ i < 8, findWrite 0 (104 + i) S.mem = some (.load 6 8 8, i)
  w720 : ∀ i < 8, findWrite 0 (728 + i) S.mem = some (.load 6 24 4, i)
  wcnt : ∀ i < 4, findWrite 6 (24 + i) S.mem = some (cntS, i)
  wst : findWrite 6 28 S.mem = some (.lit 2, 0)
  wmax : ∀ i < 4, findWrite 2 (760 + i) S.mem = some (maxS, i)
  lanes : ∀ i < 24, findWrite 6 i S.mem = none
  rsp : S.reg .rsp = some (.ptr 0 8)
  rbp : S.reg .rbp = some (.load 6 0 8)
  r15 : S.reg .r15 = some (.load 6 16 8)
  keep : ∀ r ∈ [Reg64.rbx, .r13, .r14], S.reg r = some (.reg r)

end

set_option Elab.async false

sym_walk pRead := run code jt [3442, 3445, 3451, 8083] 3410 s3410
sym_walk pGO := run code jt [] 3442 sNone
sym_walk pPush := run code jt [3451] 3445 s3445

/-- **The read's leaves**: the stores (`S1` written, to 3451; `S2` not, to 3445 or, the `Vec`
full, 3442), R12 the `Vec`'s length where it is not written; the page past the table (`S0`) stores
nothing. -/
public theorem read_leaves : ReadLeaf pRead.S1 ∧ ReadLeaf pRead.S2 ∧
    pRead.S2.reg .r12 = some (.load 2 40 8) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> decide +kernel

/-- **`grow_one`'s call** (3442): only the return address written, RSP `R - 8`, RDI the unwritten
reads' `Vec` (the `Mem`'s `24`); RBX, RBP, R12 to R15 kept. -/
public theorem go_leaf :
    writesWithin pGO.S0 [(0, 0, 8)] = true ∧ frameFree false [] [(0, 0, 8)] = true ∧
    pGO.S0.reg .rsp = some (.ptr 0 0) ∧ pGO.S0.reg .rdi = some (.ptr 2 24) ∧
    (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], pGO.S0.reg r = some (.reg r)) := by
  decide +kernel

/-- **The push** (3445): the length (the `Mem`'s `40`) R12 plus one, the slot (region `5`) `a1`'s
low 32 bits (R14); RSP `R`; RBX, RBP, R13 to R15 kept. -/
public theorem push_leaf :
    writesWithin pPush.S0 [(2, 40, 48), (5, 0, 4)] = true ∧
    (∀ i < 8, findWrite 2 (40 + i) pPush.S0.mem = some (.bin .add .W64 (.reg .r12) (.lit 1), i)) ∧
    (∀ i < 4, findWrite 5 i pPush.S0.mem = some (.un .trunc .W32 (.reg .r14), i)) ∧
    pPush.S0.reg .rsp = some (.ptr 0 8) ∧
    (∀ r ∈ [Reg64.rbx, .rbp, .r13, .r14, .r15], pPush.S0.reg r = some (.reg r)) := by
  decide +kernel

end ProverX64V3Clmul.Execute.WalkMem.E4.Deref
