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
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E3.Xor

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.WalkMem.E4.Deref ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail

/-- The last chunk's length against its capacity (`cmpq -24(%r13,%rbp,8), %r15`). -/
@[expose] public def fullC : SBool := .not (.cmp .eq .W64 (.load 5 16 8) (.load 5 0 8))

/-- **A push into the last chunk's walks** (`i0` the header, `i1` the capacity test, `i2` the row,
to the back edge `5720`), the table's 32 bytes at slot `t` (its row count at region `0`'s
`t + 32`), as `Deref`'s `w5330`, `w5335`, `w5340`: the last chunk's header in RBX (`lastHdr`,
RBP `3 n`); not full, R15 its length; the row's six `u32`s (the pc, `fp`, three values, a fourth),
the chunk's length and the row count one more, EDI the pc. -/
@[expose] public def RowWalksAt (i0 i1 i2 t : Nat) : Prop :=
  (∃ S, run code jt [i1] i0 E3.Set.sNone = some [⟨[], S, .at i1⟩] ∧
    S.mem = [] ∧ S.reg .rsp = some (.ptr 0 8) ∧
    S.reg .rbx = some (.ite (SBool.not (.cmp .eq .W64 (.bin .and .W64 (.reg .rbx) (.reg .rbx))
      (.lit 0))) lastHdr (.reg .rbx)) ∧
    S.reg .rbp = some (.bin .add .W64 (.reg .rbx) (.bin .mul .W64 (.reg .rbx) (.lit 2))) ∧
    S.reg .r13 = some (.reg .r13)) ∧
  (∃ S S' l, run code jt [i2] i1 s5335 = some [⟨[(fullC, true)], S, .at i2⟩,
      ⟨[(fullC, false)], S', .call l i2⟩] ∧
    S.mem = [] ∧ S.reg .rsp = some (.ptr 0 8) ∧ S.reg .r15 = some (.load 5 16 8) ∧
    S.reg .rbx = some (.ptr 5 0) ∧ S.reg .r13 = some (.reg .r13) ∧
    S.reg .rbp = some (.reg .rbp)) ∧
  (∃ S, run code jt [5720] i2 s5340 = some [⟨[], S, .at 5720⟩] ∧
    writesWithin S [(0, t + 32, t + 40), (5, 16, 24), (6, 0, 24)] = true ∧
    S.reg .rsp = some (.ptr 0 8) ∧ S.reg .rdi = some (.load 0 28 4) ∧
    (∀ i < 8, findWrite 0 (t + 32 + i) S.mem =
      some (.bin .add .W64 (.load 0 (t + 32) 8) (.lit 1), i)) ∧
    (∀ i < 8, findWrite 5 (16 + i) S.mem = some (.bin .add .W64 (.reg .r15) (.lit 1), i)) ∧
    (∀ i < 4, findWrite 6 i S.mem = some (.load 0 28 4, i)) ∧
    (∀ i < 4, findWrite 6 (4 + i) S.mem = some (.load 0 100 4, i)) ∧
    ∀ o ∈ [8, 12, 16, 20], ∃ v, ∀ i < 4, findWrite 6 (o + i) S.mem = some (.un .trunc .W32 v, i))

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
sym_walk rM1 := run code jt [5651] 5646 s5335
sym_walk rM2 := run code jt [5720] 5651 s5340

sym_walk rX0 := run code jt [5696] 5691 E3.Set.sNone
sym_walk rX1 := run code jt [5701] 5696 s5335
sym_walk rX2 := run code jt [5720] 5701 s5340

/-- `Mul`'s push into the last chunk of its table (`1520(%rsp)`). -/
public theorem rowWalks_mul : RowWalksAt 5641 5646 5651 1520 :=
  ⟨⟨_, rM0, by decide +kernel⟩, ⟨_, _, _, rM1, by decide +kernel⟩,
    ⟨_, rM2, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by
        intro o ho
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with rfl | rfl | rfl | rfl
        · exact ⟨.load 0 456 8, by decide +kernel⟩
        · exact ⟨.reg .r14, by decide +kernel⟩
        · exact ⟨.reg .r12, by decide +kernel⟩
        · exact ⟨.load 0 1272 8, by decide +kernel⟩⟩⟩

/-- `Xor`'s push into the last chunk of its table (`1488(%rsp)`). -/
public theorem rowWalks_xor : RowWalksAt 5691 5696 5701 1488 :=
  ⟨⟨_, rX0, by decide +kernel⟩, ⟨_, _, _, rX1, by decide +kernel⟩,
    ⟨_, rX2, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by
        intro o ho
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with rfl | rfl | rfl | rfl
        · exact ⟨.load 0 456 8, by decide +kernel⟩
        · exact ⟨.reg .r14, by decide +kernel⟩
        · exact ⟨.reg .r12, by decide +kernel⟩
        · exact ⟨.load 0 1272 8, by decide +kernel⟩⟩⟩

end ProverX64V3Clmul.Execute.WalkMem.E3.Xor
