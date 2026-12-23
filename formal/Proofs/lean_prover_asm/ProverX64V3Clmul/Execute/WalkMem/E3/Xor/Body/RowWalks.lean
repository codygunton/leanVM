module

public import ProverX64V3Clmul.Execute.WalkMem.E3.Xor.Body.Kit
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail.Walks
public meta import ProverX64V3Clmul.Execute.WalkMem.E3.Xor.Body.Kit
public meta import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail.Walks

/-!
# `walk::<Mem>`'s `Xor`/`Mul` handler (x86-64): the row's walks

From the result's bump (`5590`, `.LBB484_836`) to the back edge (`5720`):

- `rB`: `Machine::bump` of `ac` (R12 its page, R13 its index, as `Set`'s bump at 3709); the bounds
  panic (8083); then R15's tag: `Mul` to its `Drow` table (`1520(%rsp)`, table `1`), a new chunk
  (`5620`) or the last chunk (`5641`); `Xor` to its table (`1488(%rsp)`, table `0`), `5670` or
  `5691`.
- `rM0`, `rM1`, `rM2` (from `5641`) and `rX0`, `rX1`, `rX2` (from `5691`): the last chunk's header,
  its length against its capacity, the row (as `Deref`'s `w5330`, `w5335`, `w5340`).
- `nM0`, `nM1`, `nM2` (from `5620`) and `nX0`, `nX1`, `nX2` (from `5670`): `malloc`, its result
  (`grow_one` of the table's chunks when full), the new chunk's header (as `Deref`'s `w5309`,
  `w5314`, `w5322`).

`mulPush` and `xorPush` name the two copies of the push (`PushCode`, R13 the chunks' pointer, RBP `3 n`, R14 kept); `rowWalks_mul`,
`newChunkWalks_mul`, `rowWalks_xor` and `newChunkWalks_xor` are their walks' facts.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E3.Xor

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.WalkMem.E4.Deref ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail

set_option Elab.async false

sym_walk rB := run code jt [8083, 5620, 5641, 5670, 5691] 5590 E3.Set.s3709

/-- **The result's bump** (`rB`), past the bounds check (`S1`–`S4`): the cell's count and the
`Mem`'s largest written (`BumpLeaf`); R12 the count before, R14 kept; at the last chunk (`S2`, Xor's
table at `1488(%rsp)`; `S4`, Mul's at `1520(%rsp)`) R13 the chunks' pointer, RBX their count. -/
public theorem rB_leaves : ∀ S ∈ [rB.S1, rB.S2, rB.S3, rB.S4],
    BumpLeaf S ∧ S.reg .rsp = some (.ptr 0 8) ∧ S.reg .r14 = some (.reg .r14) := by
  decide +kernel

public theorem rB_last : rB.S2.reg .r13 = some (.load 0 1504 8) ∧
    rB.S2.reg .rbx = some (.load 0 1512 8) ∧ rB.S4.reg .r13 = some (.load 0 1536 8) ∧
    rB.S4.reg .rbx = some (.load 0 1544 8) := by
  decide +kernel

/-- The bounds panic's leaf: no store. -/
public theorem rB_panic : rB.S0.mem = [] := by decide +kernel

sym_walk rM0 := run code jt [5646] 5641 E3.Set.sNone
sym_walk rM1 := run code jt [5651] 5646 (s5335 .r13 .rbp)
sym_walk rM2 := run code jt [5720] 5651 (s5340 .r13 .rbp)
sym_walk nM0 := run code jt [5625] 5620 s5309
sym_walk nM1 := run code jt [8304, 5633] 5625 E3.Set.sNone
sym_walk nM2 := run code jt [5641] 5633 (s5322 1520)

sym_walk rX0 := run code jt [5696] 5691 E3.Set.sNone
sym_walk rX1 := run code jt [5701] 5696 (s5335 .r13 .rbp)
sym_walk rX2 := run code jt [5720] 5701 (s5340 .r13 .rbp)
sym_walk nX0 := run code jt [5675] 5670 s5309
sym_walk nX1 := run code jt [8304, 5683] 5675 E3.Set.sNone
sym_walk nX2 := run code jt [5691] 5683 (s5322 1488)

/-- `Mul`'s copy of the push: its `Drow` table (`1`, `1520(%rsp)`), from `5620` and `5641`. -/
@[expose] public def mulPush : PushCode :=
  { j := 1, iM := 5620, iR := 5625, iH := 5633, i0 := 5641, i1 := 5646, i2 := 5651, iE := 5720,
    rP := .r13, rN := .rbp, rK := .r14 }

/-- `Xor`'s copy of the push: its `Drow` table (`0`, `1488(%rsp)`), from `5670` and `5691`. -/
@[expose] public def xorPush : PushCode :=
  { j := 0, iM := 5670, iR := 5675, iH := 5683, i0 := 5691, i1 := 5696, i2 := 5701, iE := 5720,
    rP := .r13, rN := .rbp, rK := .r14 }

/-- `Mul`'s push into the last chunk of its table. -/
public theorem rowWalks_mul : RowWalksAt mulPush :=
  ⟨⟨_, rM0, by decide +kernel⟩, ⟨_, _, _, rM1, by decide +kernel⟩,
    ⟨_, rM2, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by
        intro o ho
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with rfl | rfl | rfl | rfl
        · exact ⟨.load 0 456 8, by decide +kernel⟩
        · exact ⟨.reg .r14, by decide +kernel⟩
        · exact ⟨.reg .r12, by decide +kernel⟩
        · exact ⟨.load 0 1272 8, by decide +kernel⟩⟩⟩

/-- `Mul`'s push into a new chunk of its table. -/
public theorem newChunkWalks_mul : NewChunkWalksAt mulPush :=
  ⟨⟨_, nM0, by decide +kernel⟩, ⟨_, _, _, nM1, by decide +kernel⟩, ⟨_, nM2, by decide +kernel⟩⟩

/-- `Xor`'s push into the last chunk of its table. -/
public theorem rowWalks_xor : RowWalksAt xorPush :=
  ⟨⟨_, rX0, by decide +kernel⟩, ⟨_, _, _, rX1, by decide +kernel⟩,
    ⟨_, rX2, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by
        intro o ho
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with rfl | rfl | rfl | rfl
        · exact ⟨.load 0 456 8, by decide +kernel⟩
        · exact ⟨.reg .r14, by decide +kernel⟩
        · exact ⟨.reg .r12, by decide +kernel⟩
        · exact ⟨.load 0 1272 8, by decide +kernel⟩⟩⟩

/-- `Xor`'s push into a new chunk of its table. -/
public theorem newChunkWalks_xor : NewChunkWalksAt xorPush :=
  ⟨⟨_, nX0, by decide +kernel⟩, ⟨_, _, _, nX1, by decide +kernel⟩, ⟨_, nX2, by decide +kernel⟩⟩

end ProverX64V3Clmul.Execute.WalkMem.E3.Xor
