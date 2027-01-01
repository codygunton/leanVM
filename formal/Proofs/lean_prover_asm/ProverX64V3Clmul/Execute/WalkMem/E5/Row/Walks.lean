module

public import ProverX64V3Clmul.Execute.WalkMem.AlignLit
public import ProverX64V3Clmul.Execute.WalkMem.E5.Out.Walks
public import ProverX64V3Clmul.Execute.WalkMem.E2.PutStates
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail.Walks
public meta import ProverX64V3Clmul.Execute.WalkMem.E5.Out.Walks
public meta import ProverX64V3Clmul.Execute.WalkMem.E2.PutStates
public meta import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail.Walks

/-!
# `walk::<Mem>`'s `KECCAK` handler (x86-64): the row's walks

The `Krow` push, from the write's end (`6557`, `.LBB484_961`) to the back edge (`5720`). The `Krow`
table is table `5` of the `RowSet`, at `1648(%rsp)` (its chunks' `Vec`: capacity `1648`, pointer
`1656`, length `1664`; the row count `1672`). Past the staging, the push is `Deref`'s code with
176-byte rows (`kPush`: R14 the chunks' pointer, R12 `3 n`, R13 kept):

| directive | what |
|---|---|
| `6557` (`.LBB484_961`) | `wStage`: the row's first 152 bytes staged at `464(%rsp)` from `2176(%rsp)` (the placed fills, then the counts from `2208(%rsp)`); the row count's low 14 bits zero: a new chunk (`6575`); else the chunks' pointer to R14 and their count to RBX (`6596`) |
| `6575`, `6580`, `6588` (`.LBB484_963`, `.LBB484_966`) | a new chunk: `malloc(CHUNK · 176)`; null: `handle_error` (8397, `kNull`); the chunks' `Vec` full: `grow_one` (back at 6588); the header `(CHUNK, R15, 0)` and the chunks' count (`kNewChunkWalks`) |
| `6596`, `6601` (`.LBB484_967`) | the last chunk's header, its length against its capacity (`k0_ok`, `k1_ok`) |
| `6606` (`.LBB484_969`) | `wRow`: the row at the last chunk's pointer plus `176` times its length R15: the staged 152 bytes at `0`, the fill (`2072(%rsp)`) at `152`, the pc and `fp` at `160`, `164`, the bytecode count (`1264(%rsp)`'s `u32`) at `168`; the chunk's length and the row count one more; on to `5720` |

`krow_layout` composes the staging and the row's stores: the row's byte `o < 152` is
`2176(%rsp) + o` at `6557`, so the placed fills (`2176(%rsp)`, `z_leaf`) are at `0` and the counts
(`2208(%rsp)`, the written cells' from `2276(%rsp)`, `cntLim`) at `32` (`rowFields`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E5.Row

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.WalkMem.E2 (isStop hasC)
open ProverX64V3Clmul.Execute.WalkMem.E5.Pre (sNone)
open ProverX64V3Clmul.Execute.WalkMem.E4.Deref (s5309 s5322 s5335 endA)
open ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail (PushCode lastHdr chunkRoomC)

@[expose] public section

/-- `KECCAK`'s copy of the push: the `Krow` table (`5`, `1648(%rsp)`), from `6575` and `6596` to the
back edge; R14 the chunks' pointer, R12 `3 n`, R13 kept. Its row is not `PushCode`'s three counts
(its walks are `krowWalk`'s), so the count sources `c0`, `c1` are only the shared walks' fields. -/
def kPush : PushCode :=
  { j := 5, iM := 6575, iR := 6580, iH := 6588, i0 := 6596, i1 := 6601, i2 := 6606, iE := 5720,
    rP := .r14, rN := .r12, rK := .r13, c0 := 0, c1 := none }

/-- The word `v` (8 bytes) at region `r`'s `o`. -/
def wordAtR (S : SState) (r o : Nat) (v : Sym) : Bool :=
  (List.range 8).all fun t ↦ findWrite r (o + t) S.mem == some (v, t)

/-- The `u32` `v` at region `r`'s `o`. -/
def word4AtR (S : SState) (r o : Nat) (v : Sym) : Bool :=
  (List.range 4).all fun t ↦ findWrite r (o + t) S.mem == some (v, t)

/-- The end of the chunks' headers (`leaq (%r14,%r12,8)`): R14 the chunks' pointer, R12 `3 n`. -/
def endS : Sym := endA .r14 .r12

/-- The row (`(%rax,%rcx)`): the last chunk's pointer plus `176` times its length R15. -/
def rowS : Sym := .bin .add .W64 (.load 5 8 8) (.bin .mul .W64 (.reg .r15) (.lit 176))

/-- At the row (`6606`): RBX the last chunk's header, region `5` (`endS` `24` past it); region `6`
the row. -/
def s6606 : SState := handlerS [24, 176] [] [(.rbx, .ptr 5 0)] [] [(endS, 5, 24), (rowS, 6, 0)]

/-- The row count's low 14 bits zero (`movzwl 1672(%rsp)`; `testl $16383`): a new chunk. -/
def chunkZ : SBool :=
  .cmp .eq .W32 (.bin .and .W32 (.un (.zext .W16) .W32 (.load 0 1680 2)) (.lit 16383)) (.lit 0)

/-- **The staging's leaves**: the row's first 152 bytes staged at `464(%rsp)` from `2176(%rsp)`,
nothing else written, RSP `R`, R13 kept; a new chunk (`6575`), or the last chunk (`6596`) with R14
the chunks' pointer and RBX their count. -/
def stagedOk (lf : Leaf) : Bool :=
  writesWithin lf.S [(0, 472, 624)] && lf.S.reg .rsp == some (.ptr 0 8) &&
    lf.S.reg .r13 == some (.reg .r13) &&
    (List.range 19).all (fun k ↦ wordAtR lf.S 0 (472 + 8 * k) (.load 0 (2184 + 8 * k) 8)) &&
    ((isStop lf (.at 6575) && hasC lf.conds (chunkZ, true)) ||
      (isStop lf (.at 6596) && hasC lf.conds (chunkZ, false) &&
        lf.S.reg .r14 == some (.load 0 1664 8) && lf.S.reg .rbx == some (.load 0 1672 8)))

/-- **The row's stores**: the staged bytes from `464(%rsp)` at `0`, the fill from `2072(%rsp)` at
`152`, the pc and `fp` at `160`, `164`; the chunk's length and the row count one more; nothing else
written; RSP `R`, EDI the pc, R13 kept; the bytecode count's `u32` (`1264(%rsp)`) at `168`. -/
def rowOk (S : SState) : Bool :=
  (List.range 19).all (fun k ↦ wordAtR S 6 (8 * k) (.load 0 (472 + 8 * k) 8)) &&
    wordAtR S 6 152 (.load 0 2080 8) && word4AtR S 6 160 (.load 0 28 4) &&
    word4AtR S 6 164 (.load 0 100 4) &&
    wordAtR S 0 1680 (.bin .add .W64 (.load 0 1680 8) (.lit 1)) &&
    wordAtR S 5 16 (.bin .add .W64 (.reg .r15) (.lit 1)) &&
    writesWithin S [(0, 1680, 1688), (5, 16, 24), (6, 0, 176)] &&
    S.reg .rsp == some (.ptr 0 8) && S.reg .rdi == some (.load 0 28 4) &&
    S.reg .r13 == some (.reg .r13) && word4AtR S 6 168 (.un .trunc .W32 (.load 0 1272 8))

/-- **The push into a new chunk's walks** (`6575`, `6580`, `6588`, to `6596`), as
`NewChunkWalksAt kPush` with `KECCAK`'s `malloc(CHUNK · 176)` and its null branch (8397):
`malloc`; null, on to `handle_error`; the chunks' `Vec` with room, on; full, `grow_one` of the
table's `RawVecInner` (RDI `1648(%rsp)`); then the new chunk's header `(CHUNK, R15, 0)`, the chunks'
count one more (RBX too), R14 the chunks' pointer; R13 kept throughout. -/
def kNewChunkWalks : Prop :=
  (∃ S, run code jt [6580] 6575 s5309 = some [⟨[], S, .call "malloc" 6580⟩] ∧
    writesWithin S [(0, 0, 8)] = true ∧ S.reg .rsp = some (.ptr 0 0) ∧
    S.reg .rdi = some (.lit 2883584) ∧ S.reg .r13 = some (.reg .r13)) ∧
  (∃ S0 S1 S2, run code jt [8397, 6588] 6580 E4.Deref.sNone =
      some [⟨[(E4.Deref.Tail.nullC, true)], S0, .at 8397⟩,
      ⟨[(E4.Deref.Tail.roomC 1648, true), (E4.Deref.Tail.nullC, false)], S1, .at 6588⟩,
      ⟨[(E4.Deref.Tail.roomC 1648, false), (E4.Deref.Tail.nullC, false)], S2,
        .call ProverAsm.Runtime.X64.GrowOneCopies.drowVecGrowOneSym 6588⟩] ∧
    S0.mem = [] ∧ S0.reg .rsp = some (.ptr 0 8) ∧
    S1.mem = [] ∧ S1.reg .rsp = some (.ptr 0 8) ∧
    S1.reg .rbx = some (.load 0 (1648 + 16 + 8) 8) ∧ S1.reg .r15 = some (.reg .rax) ∧
    S1.reg .r13 = some (.reg .r13) ∧
    writesWithin S2 [(0, 0, 8)] = true ∧ S2.reg .rsp = some (.ptr 0 0) ∧
    S2.reg .rdi = some (.ptr 0 ((1648 + 8 : Nat) : Int)) ∧
    S2.reg .rbx = some (.load 0 (1648 + 16 + 8) 8) ∧ S2.reg .r15 = some (.reg .rax) ∧
    S2.reg .r13 = some (.reg .r13)) ∧
  (∃ S, run code jt [6596] 6588 (s5322 1648) = some [⟨[], S, .at 6596⟩] ∧
    writesWithin S [(0, 1648 + 16 + 8, 1648 + 16 + 16), (5, 0, 24)] = true ∧
    S.reg .rsp = some (.ptr 0 8) ∧
    (∀ i < 8, findWrite 0 (1648 + 16 + 8 + i) S.mem =
      some (.bin .add .W64 (.reg .rbx) (.lit 1), i)) ∧
    (∀ i < 8, findWrite 5 (0 + i) S.mem = some (.lit 16384, i)) ∧
    (∀ i < 8, findWrite 5 (8 + i) S.mem = some (.reg .r15, i)) ∧
    (∀ i < 8, findWrite 5 (16 + i) S.mem = some (.lit 0, i)) ∧
    S.reg .rbx = some (.bin .add .W64 (.reg .rbx) (.lit 1)) ∧
    S.reg .r14 = some (.load 0 (1648 + 8 + 8) 8) ∧ S.reg .r13 = some (.reg .r13))

end

set_option Elab.async false

sym_walk wStage := run code jt [6575, 6596] 6557 sNone
sym_walk wRow := run code jt [5720] 6606 s6606
-- The row is there, before the jump to the back edge.
sym_walk wRowIn := run code jt [6631] 6606 s6606
sym_walk wK0 := run code jt [6601] 6596 E4.Deref.sNone
sym_walk wK1 := run code jt [6606] 6601 (s5335 .r14 .r12)
sym_walk wKM := run code jt [6580] 6575 s5309
sym_walk wKR := run code jt [8397, 6588] 6580 E4.Deref.sNone
sym_walk wKN := run code jt [] 8397 E4.Deref.sNone
sym_walk wKH := run code jt [6596] 6588 (s5322 1648)

/-- **The staging's walk meets `stagedOk`.** -/
public theorem stage_ok : ∃ lv, run code jt [6575, 6596] 6557 sNone = some lv ∧
    lv.all stagedOk = true :=
  ⟨_, wStage, by decide +kernel⟩

/-- **The row's walk to the directive `i`**: one leaf, its stores `rowOk`. -/
@[expose] public def RowEnd (i : Nat) : Prop := ∃ S, run code jt [i] 6606 s6606 = some [⟨[], S, .at i⟩] ∧ rowOk S = true

/-- **The row's walk** to the back edge. -/
public theorem row_ok : RowEnd 5720 :=
  ⟨_, wRow, by decide +kernel⟩

/-- **The row's walk to the jump** to the back edge (6631): the row is there. -/
public theorem row_in : RowEnd 6631 :=
  ⟨_, wRowIn, by decide +kernel⟩

/-- **The last chunk's header** (`6596`): RBX it (`lastHdr`, RBX `n` chunks), R12 `3 n`; nothing
written; R14 and R13 kept. -/
public theorem k0_ok : ∃ S, run code jt [6601] 6596 E4.Deref.sNone = some [⟨[], S, .at 6601⟩] ∧
    S.mem = [] ∧ S.reg .rsp = some (.ptr 0 8) ∧
    S.reg .rbx = some (.ite (SBool.not (.cmp .eq .W64 (.bin .and .W64 (.reg .rbx) (.reg .rbx))
      (.lit 0))) (lastHdr .r14) (.reg .rbx)) ∧
    S.reg .r12 = some (.bin .add .W64 (.reg .rbx) (.bin .mul .W64 (.reg .rbx) (.lit 2))) ∧
    S.reg .r14 = some (.reg .r14) ∧ S.reg .r13 = some (.reg .r13) :=
  ⟨_, wK0, by decide +kernel⟩

/-- **The last chunk's length against its capacity** (`6601`): with room, on to the row (`6606`),
R15 the length; full, `grow_one`. Nothing written; R14, R12, R13 kept. -/
public theorem k1_ok : ∃ S S' l, run code jt [6606] 6601 (s5335 .r14 .r12) =
    some [⟨[(chunkRoomC, true)], S, .at 6606⟩, ⟨[(chunkRoomC, false)], S', .call l 6606⟩] ∧
    S.mem = [] ∧ S.reg .rsp = some (.ptr 0 8) ∧ S.reg .r15 = some (.load 5 16 8) ∧
    S.reg .rbx = some (.ptr 5 0) ∧ S.reg .r14 = some (.reg .r14) ∧
    S.reg .r12 = some (.reg .r12) ∧ S.reg .r13 = some (.reg .r13) :=
  ⟨_, _, _, wK1, by decide +kernel⟩

/-- `KECCAK`'s push into a new chunk of its table. -/
public theorem newChunkWalks_keccak : kNewChunkWalks :=
  ⟨⟨_, wKM, by decide +kernel⟩, ⟨_, _, _, wKR, by decide +kernel⟩, ⟨_, wKH, by decide +kernel⟩⟩

/-- **`malloc`'s null result** (8397): a stop's call, nothing written. -/
public theorem kNull : ∃ i S, run code jt [] 8397 E4.Deref.sNone =
    some [⟨[], S, .call "_RNvNtCsgFX3jaOk65H_5alloc7raw_vec12handle_error" i⟩] :=
  ⟨_, _, wKN⟩

/-- RDI there is an alignment. -/
public theorem kNull_align : alignLit wKN.S0 = true := by decide +kernel

/-- **`Krow`'s layout, from the asm**: at `6557`, `2176(%rsp) + o` for `o < 152` is staged at
`464(%rsp) + o`, which the row's stores put at the row's `o`; the placed fills (`2176(%rsp)`) at
`0..32`, the counts (`2208(%rsp)`) at `32..152`, the fill at `152`. -/
public theorem krow_layout :
    (∃ lv, run code jt [6575, 6596] 6557 sNone = some lv ∧ ∀ lf ∈ lv, ∀ k < 19,
      wordAtR lf.S 0 (472 + 8 * k) (.load 0 (2184 + 8 * k) 8) = true) ∧
    (∃ S, run code jt [5720] 6606 s6606 = some [⟨[], S, .at 5720⟩] ∧
      (∀ k < 19, wordAtR S 6 (8 * k) (.load 0 (472 + 8 * k) 8) = true) ∧
      wordAtR S 6 152 (.load 0 2080 8) = true) := by
  obtain ⟨lv, h, hok⟩ := stage_ok
  obtain ⟨S, hS, hrow⟩ := row_ok
  refine ⟨⟨lv, h, fun lf hlf k hk ↦ ?_⟩, ⟨S, hS, fun k hk ↦ ?_, ?_⟩⟩
  · have := List.all_eq_true.1 hok lf hlf
    simp only [stagedOk, Bool.and_eq_true, List.all_eq_true, List.mem_range] at this
    exact this.1.2 k hk
  · simp only [rowOk, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hrow
    exact hrow.1.1.1.1.1.1.1.1.1.1 k hk
  · simp only [rowOk, Bool.and_eq_true] at hrow
    exact hrow.1.1.1.1.1.1.1.1.1.2

end ProverX64V3Clmul.Execute.WalkMem.E5.Row
