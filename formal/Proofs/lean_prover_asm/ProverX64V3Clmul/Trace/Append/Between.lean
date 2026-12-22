module

public import ProverX64V3Clmul.Trace.Append.Resize
public import ProverX64V3Clmul.KeccakGkr.Frame
public import ProverX64V3Clmul.Runtime.Publish
public meta import ProverX64V3Clmul.Trace.Append.Resize

/-!
# From a table's join to the next table's dispatch, in `RowSet::append` (x86-64)

After a table's join (`Join.lean` for `SET`), at `.LBB507_311` for `SET`, `Rows::append` ends:
`IN_TASK` cleared, each chunk from `len >> CHUNK_LOG` on given its rows below `end` (`set_len`:
`min(end - c·CHUNK, CHUNK)`), the table's length set to `end`, `dst` and the tasks' `Vec` dropped
(`free`, each when its capacity is not `0`). Then the next table's dispatch starts (`.LBB507_321`,
`DEREF`'s first block, for `SET`).

The `XOR`, `MUL`, `SET`, `DEREF` and `JUMP` tables run the same code but for the table's place in the
`RowSet` (`BTab.H`) and the labels (`BTab`); `KECCAK`'s, the function's end, is `Epilogue.lean`'s. A
table's segment (`BTab.seg`, eleven blocks, the last the next table's first) and `.LBB507_403`'s
(`BTab.lseg`, two blocks), in `SET`'s labels:

- `.LBB507_311` (directive 0): the TLS byte cleared; the table's chunks' pointer, count and old length
  loaded; with `len >> 14 ≠ 0`, on to `.LBB507_403`, which goes to `.LBB507_317` when `len >> 14` is
  past the chunks, else to the loop at chunk `len >> 14`; with `len >> 14 = 0`, with no chunk to
  `.LBB507_317` (41), else to the loop at chunk `0`;
- the loop's first chunk (`.LBB507_314`, 16) and its next ones (`.LBB507_316`, 33): chunk `c`'s
  length word `min(end - 16384 c, 16384)` (`clen`);
- `.LBB507_317` (41): the table's length stored, `dst` freed; `.LBB507_319` (48): the tasks freed;
  the next table's first block (54).

A walk's leaves are the `SET` table's (`b311L`, ...), adapted to the table (`BTab.Ok`, which each
table's walks check).

**`between_spec`**: from `.LBB507_311` with what the step reads (`BHyp`, the values `BCtx`), under
`free`'s contract, the machine reaches the next table's first block with the frame kept, the TLS
byte `0`, the table's length `end`, chunks `len >> 14` to the last set (`BMem`), and the runtime as
the two `free`s leave it (`BPost.rt`: a `Frame` from `.LBB507_311`, the blocks freed no longer
live).
-/

namespace ProverX64V3Clmul.Trace.Append

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

/-! ## The `SET` table's segments and walks -/

/-- `.LBB507_311` to `.LBB507_321`, blocks `b381` to `b391`. -/
def setBSeg : List Directive :=
  b381 ++ (b382 ++ (b383 ++ (b384 ++ (b385 ++ (b386 ++ (b387 ++ (b388 ++ (b389 ++ (b390 ++ b391)))))))))

theorem setBSeg_in_code : setBSeg.IsInfixAt code b381Offset := by
  have h390 := isInfixAt_append_of' b390_in_code b390_next b391_in_code
  have h389 := isInfixAt_append_of' b389_in_code b389_next h390
  have h388 := isInfixAt_append_of' b388_in_code b388_next h389
  have h387 := isInfixAt_append_of' b387_in_code b387_next h388
  have h386 := isInfixAt_append_of' b386_in_code b386_next h387
  have h385 := isInfixAt_append_of' b385_in_code b385_next h386
  have h384 := isInfixAt_append_of' b384_in_code b384_next h385
  have h383 := isInfixAt_append_of' b383_in_code b383_next h384
  have h382 := isInfixAt_append_of' b382_in_code b382_next h383
  exact isInfixAt_append_of' b381_in_code b381_next h382

/-- `.LBB507_403`, blocks `b482` and `b483`. -/
def setLSeg : List Directive := b482 ++ b483

theorem setLSeg_in_code : setLSeg.IsInfixAt code b482Offset :=
  isInfixAt_append_of' b482_in_code b482_next b483_in_code

/-- The cuts: the loop's first chunk, its next ones, the length's store, the second `free`, the next
table; `a` the directives (an `.align`) before the loop's next chunks' label. -/
def cutsB (a : Nat) : List Nat := [16, 33 + a, 41 + a, 48 + a, 54 + a]

/-- A directive of the `SET` table's step in a table's with `a` more directives before the loop's
next chunks. -/
def sh (a i : Nat) : Nat := if 33 ≤ i then i + a else i

/-- `.LBB507_311`, the table's `Rows` at `H`: region 0 the frame, region 1 the table's chunks'
pointer, count and length (the `RowSet` at the frame's word at 80), region 2 the TLS byte (the frame's
word at 8). -/
def b311S (H : Nat) : SState :=
  init [176, 24, 1] [(.rsp, .ptr 0 8)] [] [] [(.load 0 88 8, 1, -((H + 8 : Nat) : Int)), (.load 0 16 8, 2, 0)]

/-- `.LBB507_403`: the frame. -/
def b403S : SState := init [176] [(.rsp, .ptr 0 8)]

/-- `.LBB507_314`: region 1 the chunk's length word (R8 its `Vec`). -/
def b314S : SState := init [176, 8] [(.rsp, .ptr 0 8)] [] [] [(.reg .r8, 1, -16)]

/-- `.LBB507_316`: region 1 the chunk's length word (RSI its `Vec`). -/
def b316S : SState := init [176, 8] [(.rsp, .ptr 0 8)] [] [] [(.reg .rsi, 1, -16)]

/-- `.LBB507_317`: region 1 the table's length (RBX the `RowSet`), region 2 `free`'s GOT slot. -/
def b317S (H : Nat) : SState :=
  (initRo [2] [176, 8, 8] [(.rsp, .ptr 0 8)] [] []
    [(.reg .rbx, 1, -((H + 24 : Nat) : Int)), (.label "free@GOTPCREL", 2, 0)]).withKnownBytes 2 0 8 (.label "free")

/-- `.LBB507_319`: region 1 `free`'s GOT slot. -/
def b319S : SState :=
  (initRo [1] [176, 8] [(.rsp, .ptr 0 8)] [] [] [(.label "free@GOTPCREL", 1, 0)]).withKnownBytes 1 0 8 (.label "free")

end

set_option Elab.async false

sym_walk wB311 := run setBSeg (jumpTable setBSeg) (cutsB 0) 0 (b311S 64)
sym_walk wB403 := run setLSeg (jumpTable setLSeg) [] 0 b403S
sym_walk wB314 := run setBSeg (jumpTable setBSeg) (cutsB 0) 16 b314S
sym_walk wB316 := run setBSeg (jumpTable setBSeg) (cutsB 0) 33 b316S
sym_walk wB317 := run setBSeg (jumpTable setBSeg) (cutsB 0) 41 (b317S 64)
sym_walk wB319 := run setBSeg (jumpTable setBSeg) (cutsB 0) 48 b319S

@[expose] public section

/-! ## A table's walks -/

/-- `.LBB507_311`'s leaves for the table at `H`, `.LBB507_403`'s analogue `l403`. -/
def b311L (H : Nat) (l403 : Label) (sa : Nat) : List Leaf :=
  match (run setBSeg (jumpTable setBSeg) (cutsB 0) 0 (b311S 64)).getD [] with
  | [a, b, c] => [(a.withAl (b311S H).aliases).withStop (.out l403), (b.withAl (b311S H).aliases).reAt (sh sa),
      c.withAl (b311S H).aliases]
  | l => l

/-- `.LBB507_403`'s leaves, to `.LBB507_317`'s and `.LBB507_314`'s analogues. -/
def b403L (l317 l314 : Label) : List Leaf :=
  match (run setLSeg (jumpTable setLSeg) [] 0 b403S).getD [] with
  | [a, b] => [a.withStop (.out l317), b.withStop (.out l314)]
  | l => l

def b314L (sa : Nat) : List Leaf := ((run setBSeg (jumpTable setBSeg) (cutsB 0) 16 b314S).getD []).map (·.reAt (sh sa))

def b316L (sa : Nat) : List Leaf := ((run setBSeg (jumpTable setBSeg) (cutsB 0) 33 b316S).getD []).map (·.reAt (sh sa))

/-- `.LBB507_317`'s leaves for the table at `H`. -/
def b317L (H sa : Nat) : List Leaf :=
  ((run setBSeg (jumpTable setBSeg) (cutsB 0) 41 (b317S 64)).getD []).map fun lf ↦
    (lf.withAl (b317S H).aliases).reAt (sh sa)

def b319L (sa : Nat) : List Leaf := ((run setBSeg (jumpTable setBSeg) (cutsB 0) 48 b319S).getD []).map (·.reAt (sh sa))

/-- **A table's step**: its segment `seg` at `off` from `.LBB507_311`'s analogue, eleven blocks, the
last the next table's first, at `nxt`; `.LBB507_403`'s analogue `lseg` at `loff`; the table's `Rows`
at `H` in the `RowSet`; the labels the walks leave to. -/
structure BTab where
  seg : List Directive
  off : Nat
  lseg : List Directive
  loff : Nat
  nxt : Nat
  a : Nat
  H : Nat
  l403 : Label
  l314 : Label
  l317 : Label

/-- **A table's step's facts**: its segments in the code, its walks the `SET` table's adapted. -/
structure BTab.Ok (T : BTab) : Prop where
  seg : T.seg.IsInfixAt code T.off
  lseg : T.lseg.IsInfixAt code T.loff
  segNe : T.seg ≠ []
  lsegNe : T.lseg ≠ []
  nxt : T.off + (54 + T.a) = T.nxt
  w311 : run T.seg (jumpTable T.seg) (cutsB T.a) 0 (b311S T.H) = some (b311L T.H T.l403 T.a)
  w403 : run T.lseg (jumpTable T.lseg) [] 0 b403S = some (b403L T.l317 T.l314)
  w314 : run T.seg (jumpTable T.seg) (cutsB T.a) 16 b314S = some (b314L T.a)
  w316 : run T.seg (jumpTable T.seg) (cutsB T.a) (33 + T.a) b316S = some (b316L T.a)
  w317 : run T.seg (jumpTable T.seg) (cutsB T.a) (41 + T.a) (b317S T.H) = some (b317L T.H T.a)
  w319 : run T.seg (jumpTable T.seg) (cutsB T.a) (48 + T.a) b319S = some (b319L T.a)
  l403 : T.lseg[0]? = some (.label T.l403)
  l314 : T.seg[16]? = some (.label T.l314)
  l317 : T.seg[41 + T.a]? = some (.label T.l317)

/-- The `SET` table's step. -/
def setBT : BTab :=
  ⟨setBSeg, b381Offset, setLSeg, b482Offset, b391Offset, 0, 64, ".LRowSetAppend_403", ".LRowSetAppend_314",
    ".LRowSetAppend_317"⟩

end

public theorem setBT_ok : setBT.Ok where
  seg := setBSeg_in_code
  lseg := setLSeg_in_code
  segNe := append_ne_nil (ne_nil_of_length b381_length (by decide))
  lsegNe := append_ne_nil (ne_nil_of_length b482_length (by decide))
  nxt := rfl
  w311 := wB311.trans (by unfold b311L; rw [wB311]; rfl)
  w403 := wB403.trans (by unfold b403L; rw [wB403]; rfl)
  w314 := wB314.trans (by unfold b314L; rw [wB314]; rfl)
  w316 := wB316.trans (by unfold b316L; rw [wB316]; rfl)
  w317 := wB317.trans (by unfold b317L; rw [wB317]; rfl)
  w319 := wB319.trans (by unfold b319L; rw [wB319]; rfl)
  l403 := rfl
  l314 := rfl
  l317 := rfl

/-! ## The other tables' steps -/

@[expose] public section

/-- The `XOR` table's step: `.LBB507_95` to the next table's first block. -/
def xorBSeg : List Directive :=
  b119 ++ (b120 ++ (b121 ++ (b122 ++ (b123 ++ (b124 ++ (b125 ++ (b126 ++ (b127 ++ (b128 ++ (b129))))))))))

theorem xorBSeg_in_code : xorBSeg.IsInfixAt code b119Offset := by
  have h128 := isInfixAt_append_of' b128_in_code b128_next b129_in_code
  have h127 := isInfixAt_append_of' b127_in_code b127_next h128
  have h126 := isInfixAt_append_of' b126_in_code b126_next h127
  have h125 := isInfixAt_append_of' b125_in_code b125_next h126
  have h124 := isInfixAt_append_of' b124_in_code b124_next h125
  have h123 := isInfixAt_append_of' b123_in_code b123_next h124
  have h122 := isInfixAt_append_of' b122_in_code b122_next h123
  have h121 := isInfixAt_append_of' b121_in_code b121_next h122
  have h120 := isInfixAt_append_of' b120_in_code b120_next h121
  exact isInfixAt_append_of' b119_in_code b119_next h120

/-- `.LBB507_187`. -/
def xorLSeg : List Directive := b221 ++ b222

theorem xorLSeg_in_code : xorLSeg.IsInfixAt code b221Offset :=
  isInfixAt_append_of' b221_in_code b221_next b222_in_code

/-- The `XOR` table's step. -/
def xorBT : BTab :=
  ⟨xorBSeg, b119Offset, xorLSeg, b221Offset, b129Offset, 1, 0, ".LRowSetAppend_187", ".LRowSetAppend_98",
    ".LRowSetAppend_101"⟩

/-- The `MUL` table's step: `.LBB507_203` to the next table's first block. -/
def mulBSeg : List Directive :=
  b250 ++ (b251 ++ (b252 ++ (b253 ++ (b254 ++ (b255 ++ (b256 ++ (b257 ++ (b258 ++ (b259 ++ (b260))))))))))

theorem mulBSeg_in_code : mulBSeg.IsInfixAt code b250Offset := by
  have h259 := isInfixAt_append_of' b259_in_code b259_next b260_in_code
  have h258 := isInfixAt_append_of' b258_in_code b258_next h259
  have h257 := isInfixAt_append_of' b257_in_code b257_next h258
  have h256 := isInfixAt_append_of' b256_in_code b256_next h257
  have h255 := isInfixAt_append_of' b255_in_code b255_next h256
  have h254 := isInfixAt_append_of' b254_in_code b254_next h255
  have h253 := isInfixAt_append_of' b253_in_code b253_next h254
  have h252 := isInfixAt_append_of' b252_in_code b252_next h253
  have h251 := isInfixAt_append_of' b251_in_code b251_next h252
  exact isInfixAt_append_of' b250_in_code b250_next h251

/-- `.LBB507_295`. -/
def mulLSeg : List Directive := b352 ++ b353

theorem mulLSeg_in_code : mulLSeg.IsInfixAt code b352Offset :=
  isInfixAt_append_of' b352_in_code b352_next b353_in_code

/-- The `MUL` table's step. -/
def mulBT : BTab :=
  ⟨mulBSeg, b250Offset, mulLSeg, b352Offset, b260Offset, 1, 32, ".LRowSetAppend_295", ".LRowSetAppend_206",
    ".LRowSetAppend_209"⟩

/-- The `DEREF` table's step: `.LBB507_419` to the next table's first block. -/
def derefBSeg : List Directive :=
  b511 ++ (b512 ++ (b513 ++ (b514 ++ (b515 ++ (b516 ++ (b517 ++ (b518 ++ (b519 ++ (b520 ++ (b521))))))))))

theorem derefBSeg_in_code : derefBSeg.IsInfixAt code b511Offset := by
  have h520 := isInfixAt_append_of' b520_in_code b520_next b521_in_code
  have h519 := isInfixAt_append_of' b519_in_code b519_next h520
  have h518 := isInfixAt_append_of' b518_in_code b518_next h519
  have h517 := isInfixAt_append_of' b517_in_code b517_next h518
  have h516 := isInfixAt_append_of' b516_in_code b516_next h517
  have h515 := isInfixAt_append_of' b515_in_code b515_next h516
  have h514 := isInfixAt_append_of' b514_in_code b514_next h515
  have h513 := isInfixAt_append_of' b513_in_code b513_next h514
  have h512 := isInfixAt_append_of' b512_in_code b512_next h513
  exact isInfixAt_append_of' b511_in_code b511_next h512

/-- `.LBB507_511`. -/
def derefLSeg : List Directive := b612 ++ b613

theorem derefLSeg_in_code : derefLSeg.IsInfixAt code b612Offset :=
  isInfixAt_append_of' b612_in_code b612_next b613_in_code

/-- The `DEREF` table's step. -/
def derefBT : BTab :=
  ⟨derefBSeg, b511Offset, derefLSeg, b612Offset, b521Offset, 1, 96, ".LRowSetAppend_511", ".LRowSetAppend_422",
    ".LRowSetAppend_425"⟩

/-- The `JUMP` table's step: `.LBB507_527` to the next table's first block. -/
def jumpBSeg : List Directive :=
  b641 ++ (b642 ++ (b643 ++ (b644 ++ (b645 ++ (b646 ++ (b647 ++ (b648 ++ (b649 ++ (b650 ++ (b651))))))))))

theorem jumpBSeg_in_code : jumpBSeg.IsInfixAt code b641Offset := by
  have h650 := isInfixAt_append_of' b650_in_code b650_next b651_in_code
  have h649 := isInfixAt_append_of' b649_in_code b649_next h650
  have h648 := isInfixAt_append_of' b648_in_code b648_next h649
  have h647 := isInfixAt_append_of' b647_in_code b647_next h648
  have h646 := isInfixAt_append_of' b646_in_code b646_next h647
  have h645 := isInfixAt_append_of' b645_in_code b645_next h646
  have h644 := isInfixAt_append_of' b644_in_code b644_next h645
  have h643 := isInfixAt_append_of' b643_in_code b643_next h644
  have h642 := isInfixAt_append_of' b642_in_code b642_next h643
  exact isInfixAt_append_of' b641_in_code b641_next h642

/-- `.LBB507_618`. -/
def jumpLSeg : List Directive := b744 ++ b745

theorem jumpLSeg_in_code : jumpLSeg.IsInfixAt code b744Offset :=
  isInfixAt_append_of' b744_in_code b744_next b745_in_code

/-- The `JUMP` table's step. -/
def jumpBT : BTab :=
  ⟨jumpBSeg, b641Offset, jumpLSeg, b744Offset, b651Offset, 1, 128, ".LRowSetAppend_618", ".LRowSetAppend_530",
    ".LRowSetAppend_533"⟩

end

sym_walk xorB311 := run xorBSeg (jumpTable xorBSeg) (cutsB 1) 0 (b311S 0)
sym_walk xorB403 := run xorLSeg (jumpTable xorLSeg) [] 0 b403S
sym_walk xorB314 := run xorBSeg (jumpTable xorBSeg) (cutsB 1) 16 b314S
sym_walk xorB316 := run xorBSeg (jumpTable xorBSeg) (cutsB 1) 34 b316S
sym_walk xorB317 := run xorBSeg (jumpTable xorBSeg) (cutsB 1) 42 (b317S 0)
sym_walk xorB319 := run xorBSeg (jumpTable xorBSeg) (cutsB 1) 49 b319S
sym_walk mulB311 := run mulBSeg (jumpTable mulBSeg) (cutsB 1) 0 (b311S 32)
sym_walk mulB403 := run mulLSeg (jumpTable mulLSeg) [] 0 b403S
sym_walk mulB314 := run mulBSeg (jumpTable mulBSeg) (cutsB 1) 16 b314S
sym_walk mulB316 := run mulBSeg (jumpTable mulBSeg) (cutsB 1) 34 b316S
sym_walk mulB317 := run mulBSeg (jumpTable mulBSeg) (cutsB 1) 42 (b317S 32)
sym_walk mulB319 := run mulBSeg (jumpTable mulBSeg) (cutsB 1) 49 b319S
sym_walk derefB311 := run derefBSeg (jumpTable derefBSeg) (cutsB 1) 0 (b311S 96)
sym_walk derefB403 := run derefLSeg (jumpTable derefLSeg) [] 0 b403S
sym_walk derefB314 := run derefBSeg (jumpTable derefBSeg) (cutsB 1) 16 b314S
sym_walk derefB316 := run derefBSeg (jumpTable derefBSeg) (cutsB 1) 34 b316S
sym_walk derefB317 := run derefBSeg (jumpTable derefBSeg) (cutsB 1) 42 (b317S 96)
sym_walk derefB319 := run derefBSeg (jumpTable derefBSeg) (cutsB 1) 49 b319S
sym_walk jumpB311 := run jumpBSeg (jumpTable jumpBSeg) (cutsB 1) 0 (b311S 128)
sym_walk jumpB403 := run jumpLSeg (jumpTable jumpLSeg) [] 0 b403S
sym_walk jumpB314 := run jumpBSeg (jumpTable jumpBSeg) (cutsB 1) 16 b314S
sym_walk jumpB316 := run jumpBSeg (jumpTable jumpBSeg) (cutsB 1) 34 b316S
sym_walk jumpB317 := run jumpBSeg (jumpTable jumpBSeg) (cutsB 1) 42 (b317S 128)
sym_walk jumpB319 := run jumpBSeg (jumpTable jumpBSeg) (cutsB 1) 49 b319S

public theorem xorBT_ok : xorBT.Ok where
  seg := xorBSeg_in_code
  lseg := xorLSeg_in_code
  segNe := append_ne_nil (ne_nil_of_length b119_length (by decide))
  lsegNe := append_ne_nil (ne_nil_of_length b221_length (by decide))
  nxt := rfl
  w311 := xorB311.trans (by unfold b311L; rw [wB311]; rfl)
  w403 := xorB403.trans (by unfold b403L; rw [wB403]; rfl)
  w314 := xorB314.trans (by unfold b314L; rw [wB314]; rfl)
  w316 := xorB316.trans (by unfold b316L; rw [wB316]; rfl)
  w317 := xorB317.trans (by unfold b317L; rw [wB317]; rfl)
  w319 := xorB319.trans (by unfold b319L; rw [wB319]; rfl)
  l403 := rfl
  l314 := rfl
  l317 := rfl

public theorem mulBT_ok : mulBT.Ok where
  seg := mulBSeg_in_code
  lseg := mulLSeg_in_code
  segNe := append_ne_nil (ne_nil_of_length b250_length (by decide))
  lsegNe := append_ne_nil (ne_nil_of_length b352_length (by decide))
  nxt := rfl
  w311 := mulB311.trans (by unfold b311L; rw [wB311]; rfl)
  w403 := mulB403.trans (by unfold b403L; rw [wB403]; rfl)
  w314 := mulB314.trans (by unfold b314L; rw [wB314]; rfl)
  w316 := mulB316.trans (by unfold b316L; rw [wB316]; rfl)
  w317 := mulB317.trans (by unfold b317L; rw [wB317]; rfl)
  w319 := mulB319.trans (by unfold b319L; rw [wB319]; rfl)
  l403 := rfl
  l314 := rfl
  l317 := rfl

public theorem derefBT_ok : derefBT.Ok where
  seg := derefBSeg_in_code
  lseg := derefLSeg_in_code
  segNe := append_ne_nil (ne_nil_of_length b511_length (by decide))
  lsegNe := append_ne_nil (ne_nil_of_length b612_length (by decide))
  nxt := rfl
  w311 := derefB311.trans (by unfold b311L; rw [wB311]; rfl)
  w403 := derefB403.trans (by unfold b403L; rw [wB403]; rfl)
  w314 := derefB314.trans (by unfold b314L; rw [wB314]; rfl)
  w316 := derefB316.trans (by unfold b316L; rw [wB316]; rfl)
  w317 := derefB317.trans (by unfold b317L; rw [wB317]; rfl)
  w319 := derefB319.trans (by unfold b319L; rw [wB319]; rfl)
  l403 := rfl
  l314 := rfl
  l317 := rfl

public theorem jumpBT_ok : jumpBT.Ok where
  seg := jumpBSeg_in_code
  lseg := jumpLSeg_in_code
  segNe := append_ne_nil (ne_nil_of_length b641_length (by decide))
  lsegNe := append_ne_nil (ne_nil_of_length b744_length (by decide))
  nxt := rfl
  w311 := jumpB311.trans (by unfold b311L; rw [wB311]; rfl)
  w403 := jumpB403.trans (by unfold b403L; rw [wB403]; rfl)
  w314 := jumpB314.trans (by unfold b314L; rw [wB314]; rfl)
  w316 := jumpB316.trans (by unfold b316L; rw [wB316]; rfl)
  w317 := jumpB317.trans (by unfold b317L; rw [wB317]; rfl)
  w319 := jumpB319.trans (by unfold b319L; rw [wB319]; rfl)
  l403 := rfl
  l314 := rfl
  l317 := rfl


/-! ## The step's values -/

@[expose] public section

/-- A chunk's rows below `end` `E`: `min(E - 16384 c, 16384)`. -/
def clen (E c : Nat) : Nat := min (E - 16384 * c) 16384

/-- The values at `.LBB507_311`: the frame `F`; the frame's words, `IN_TASK`'s TLS address `tls`,
the `RowSet` `sf`, the parts `pp`, `end` `E`, `dst`'s capacity `dcap` and pointer `dptr`, the tasks'
capacity `tcap` and pointer `tptr`; the table's `Rows` at `H` in the `RowSet`, its `C` chunk `Vec`s at
`cp` and its old length `start`. -/
structure BCtx where
  F : BitVec 64
  tls : BitVec 64
  sf : BitVec 64
  pp : BitVec 64
  H : Nat
  E : Nat
  start : Nat
  cp : BitVec 64
  C : Nat
  dcap : Nat
  dptr : BitVec 64
  tcap : Nat
  tptr : BitVec 64

namespace BCtx

variable (X : BCtx)

/-- The table's chunks' pointer, count and length, from `sf + H + 8`. -/
def r1 : BitVec 64 := X.sf + BitVec.ofNat 64 (X.H + 8)

/-- The table's length. -/
def lenA : BitVec 64 := X.sf + BitVec.ofNat 64 (X.H + 24)

/-- The first chunk the step sets, `len >> 14`. -/
def j0 : Nat := X.start / 16384

/-- Chunk `c`'s length word. -/
def lenW (c : Nat) : BitVec 64 := centry X.cp c + 16#64

/-- The bytes the step writes: the TLS byte, the table's length, the length words of the chunks
from `j0`. -/
def W (q : BitVec 64) : Prop :=
  InRange X.tls 1 q ∨ InRange X.lenA 8 q ∨ ∃ c, X.j0 ≤ c ∧ c < X.C ∧ InRange (X.lenW c) 8 q

/-- `dst`'s block, freed when its capacity is not `0`. -/
def Freed1 (q : BitVec 64) : Prop := X.dcap ≠ 0 ∧ InRange X.dptr (8 * X.dcap) q

/-- The blocks the step gives back: `dst`'s and the tasks', each when its capacity is not `0`. -/
def Freed (q : BitVec 64) : Prop := X.Freed1 q ∨ (X.tcap ≠ 0 ∧ InRange X.tptr (32 * X.tcap) q)

/-- The live blocks after `dst`'s `free`. -/
def live1 (l : List (BitVec 64 × Nat)) : List (BitVec 64 × Nat) :=
  if X.dcap = 0 then l else l.erase (X.dptr, 8 * X.dcap)

/-- The live blocks after the step. -/
def liveAfter (l : List (BitVec 64 × Nat)) : List (BitVec 64 × Nat) :=
  if X.tcap = 0 then X.live1 l else (X.live1 l).erase (X.tptr, 32 * X.tcap)

end BCtx

/-- The bytes a `free` leaves to the caller: not the runtime's, in no block freed, off the stack below
the frame (`S + 8` bytes), data memory. -/
def BKeep (σ : RtState) (X : BCtx) (S : Nat) (m : MachineData) (q : BitVec 64) : Prop :=
  ¬ σ.own q ∧ ¬ X.Freed q ∧ ¬ scratch m (S + 8) q ∧ (m.dmem.get? q).isSome

public section
variable [Kraken.Labels]

/-- **What the step takes at `.LBB507_311`**, memory `m`, the runtime at `σ`: RSP the frame; the
frame's words and the table's (`BCtx`); `end`'s chunks the table's, `start ≤ end`; the frame's place;
the table's words, the TLS byte and the chunks' `Vec`s data memory that does not wrap, apart from the
frame and from each other; the frame apart from the GOT slots; the runtime's precondition for a call
with `S` bytes of stack below the return slot; the bytes the step writes and the frame's kept by a
`free` (`BKeep`), the step's none of the GOT slots; the stack in no block freed; `dst` and the tasks'
block live and different when their capacities are not `0`. -/
structure BHyp (rt : Runtime) (S : Nat) (σ : RtState) (X : BCtx) (m : MachineData) : Prop where
  rsp : reg m .rsp = X.F
  df : m.df = false
  wtls : WordAt m.dmem (slot X.F 8) 8 X.tls.toNat
  wsf : WordAt m.dmem (slot X.F 80) 8 X.sf.toNat
  wpp : WordAt m.dmem (slot X.F 88) 8 X.pp.toNat
  wend : WordAt m.dmem (slot X.F 16) 8 X.E
  wdcap : WordAt m.dmem (slot X.F 104) 8 X.dcap
  wdptr : WordAt m.dmem (slot X.F 112) 8 X.dptr.toNat
  wtcap : WordAt m.dmem (slot X.F 56) 8 X.tcap
  wtptr : WordAt m.dmem (slot X.F 64) 8 X.tptr.toNat
  wcp : WordAt m.dmem X.r1 8 X.cp.toNat
  wC : WordAt m.dmem (X.r1 + BitVec.ofNat 64 8) 8 X.C
  wstart : WordAt m.dmem X.lenA 8 X.start
  hC : X.C = chunksOf X.E
  hstart : X.start ≤ X.E
  hE : X.E < 2 ^ 62
  frame : FrameFit S X.F
  frameMapped : Mapped m.dmem (X.F - 8#64) 176
  hdrNw : X.sf.toNat + X.H + 32 ≤ 2 ^ 64
  hdrMapped : Mapped m.dmem X.r1 24
  tlsMapped : (m.dmem.get? X.tls).isSome
  tlsNw : X.tls.toNat + 1 ≤ 2 ^ 64
  cpNw : X.cp.toNat + 24 * X.C ≤ 2 ^ 64
  cpMapped : Mapped m.dmem X.cp (24 * X.C)
  apR1 : Apart (X.F - 8#64) 176 X.r1 24
  apTls : Apart (X.F - 8#64) 176 X.tls 1
  apCp : 0 < X.C → Apart (X.F - 8#64) 176 X.cp (24 * X.C)
  r1Tls : Apart X.r1 24 X.tls 1
  r1Cp : 0 < X.C → Apart X.r1 24 X.cp (24 * X.C)
  tlsCp : 0 < X.C → Apart X.tls 1 X.cp (24 * X.C)
  gotF : GotApart (X.F - 8#64) 176
  pre : RtPre rt (S + 8) σ m
  wKeep : ∀ q, X.W q → BKeep σ X S m q
  gotW : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ X.W (gotAddr l + BitVec.ofNat 64 i)
  frameKeep : ∀ q, InRange X.F 168 q → BKeep σ X S m q
  stackFree : ∀ q, scratchRet m (S + 8) q → ¬ X.Freed q
  dLive : X.dcap ≠ 0 → (X.dptr, 8 * X.dcap) ∈ σ.live
  tLive : X.tcap ≠ 0 → (X.tptr, 32 * X.tcap) ∈ σ.live
  dt : X.dcap ≠ 0 → X.tcap ≠ 0 → (X.tptr, 32 * X.tcap) ≠ (X.dptr, 8 * X.dcap)

/-- **Before the frees**, memory `d` from `m`: RSP the frame; memory changed only at the step's
bytes; the TLS byte `0`; chunks `j0` to `j` set; the register `rS` the `RowSet`. -/
structure BMid0 (rS : Reg64) (X : BCtx) (j : Nat) (m d : MachineData) : Prop where
  rsp : reg d .rsp = X.F
  df : d.df = false
  kept : Kept m.dmem d.dmem
  same : SameOutside m.dmem d.dmem X.W
  tls : d.dmem.get? X.tls = some 0
  done : ∀ c, X.j0 ≤ c → c < j → WordAt d.dmem (X.lenW c) 8 (clen X.E c)
  rs : reg d rS = X.sf

/-- `BMid0`, RBX the `RowSet`, R10 `end` and R14 the parts. -/
structure BMid (X : BCtx) (j : Nat) (m d : MachineData) : Prop extends BMid0 .rbx X j m d where
  r10 : reg d .r10 = BitVec.ofNat 64 X.E
  r14 : reg d .r14 = X.pp

/-- **The step's memory**, `d` from `m`: the frame as at `m`, the TLS byte `0`, the table's length
`end`, chunk `c` from `j0` on `clen end c` rows. -/
structure BMem (X : BCtx) (m d : DataMem) : Prop where
  frame : ∀ q, InRange X.F 168 q → d.get? q = m.get? q
  tls : d.get? X.tls = some 0
  len : WordAt d X.lenA 8 X.E
  chunks : ∀ c, X.j0 ≤ c → c < X.C → WordAt d (X.lenW c) 8 (clen X.E c)

end

public section
variable [Host]

/-- At the loop's first chunk (`.LBB507_314`), chunk `j0`. -/
def B314 (kb : Nat) (X : BCtx) (m : MachineData) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (kb + 16) ∧ BMid X X.j0 m st.data ∧ X.j0 < X.C ∧
    reg st.data .r8 = centry X.cp X.j0 ∧ reg st.data .rdi = BitVec.ofNat 64 (16384 * X.j0) ∧
    reg st.data .rax = BitVec.ofNat 64 X.j0 ∧ reg st.data .rcx = X.cp ∧
    reg st.data .rdx = BitVec.ofNat 64 X.C

/-- At the loop's chunk `j` past the first (`.LBB507_316`). -/
def B316 (kb a : Nat) (X : BCtx) (m : MachineData) (j : Nat) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (kb + (33 + a)) ∧ BMid X j m st.data ∧ X.j0 < j ∧ j < X.C ∧
    reg st.data .rsi = centry X.cp j ∧ reg st.data .rax = BitVec.ofNat 64 (X.E - 16384 * j) ∧
    reg st.data .rdi = BitVec.ofNat 64 (X.E - 16384 * j) ∧ reg st.data .rdx = BitVec.ofNat 64 16384 ∧
    reg st.data .rcx = centry X.cp X.C

/-- At the length's store (`.LBB507_317`), every chunk from `j0` set. -/
def B317 (kb a : Nat) (X : BCtx) (m : MachineData) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (kb + (41 + a)) ∧ BMid X X.C m st.data

end

/-! ## Arithmetic -/

theorem clen_lt {E c : Nat} : clen E c < 2 ^ 64 := by
  unfold clen
  omega

theorem lt_of_lt_chunksOf {E c : Nat} (h : c < chunksOf E) : 16384 * c < E := by
  unfold chunksOf at h
  omega

theorem chunksOf_le {E : Nat} (h : E < 2 ^ 62) : 24 * chunksOf E < 2 ^ 63 := by
  unfold chunksOf
  omega

theorem and_not_add (x m : BitVec 64) : (x &&& ~~~m) + (x &&& m) = x := by
  have h0 : (x &&& ~~~m) &&& (x &&& m) = 0 := by ext i; simp; intro _ b _; exact b
  rw [BitVec.add_eq_or_of_and_eq_zero _ _ h0]
  ext i; simp; by_cases h : m[i] <;> simp [h]

/-- `len & !(CHUNK - 1)`, the first chunk's first row. -/
theorem mask_apply {s : Nat} (hs : s < 2 ^ 64) :
    BinOp.apply .and .W64 (BitVec.ofNat 64 s) (BitVec.ofNat 64 18446744073709535232) =
      BitVec.ofNat 64 (16384 * (s / 16384)) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  have h1 : BitVec.ofNat 64 18446744073709535232 = ~~~ (BitVec.ofNat 64 16383) := by decide
  have h2 : BitVec.ofNat 64 s &&& BitVec.ofNat 64 16383 = BitVec.ofNat 64 (s % 16384) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt hs, show 16383 % 2 ^ 64 = 2 ^ 14 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt (show s % 16384 < 2 ^ 64 by omega)]
  have h3 := and_not_add (BitVec.ofNat 64 s) (BitVec.ofNat 64 16383)
  rw [h2, ← h1] at h3
  rw [BitVec.eq_sub_iff_add_eq.mpr h3]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt (show s % 16384 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show 16384 * (s / 16384) < 2 ^ 64 by omega),
    show 2 ^ 64 - s % 16384 + s = 2 ^ 64 + 16384 * (s / 16384) by omega, Nat.add_mod_left,
    Nat.mod_eq_of_lt (show 16384 * (s / 16384) < 2 ^ 64 by omega)]

theorem sub_apply (a b : BitVec 64) : BinOp.apply .sub .W64 a b = a - b := by
  simp only [BinOp.apply, low_W64, ext_W64]

theorem eqv_apply (a b : BitVec 64) : CmpOp.apply .eq .W64 a b = decide (a = b) := by
  simp only [CmpOp.apply, low_W64]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]

/-- The loop's length value, `min(E - 16384 c, 16384)`, from the remaining rows `E - 16384 c`. -/
theorem clen_ite {E c : Nat} (hc : 16384 * c < E) (hE : E < 2 ^ 64) :
    (if (!CmpOp.apply .ult .W64 (BitVec.ofNat 64 (E - 16384 * c)) (BitVec.ofNat 64 16384)) = true then
      BitVec.ofNat 64 16384 else BitVec.ofNat 64 (E - 16384 * c)) = BitVec.ofNat 64 (clen E c) := by
  rw [ult_apply (by omega) (by decide)]
  unfold clen
  by_cases h : E - 16384 * c < 16384
  · simp only [h, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    congr 1
    omega
  · simp only [h, decide_false, Bool.not_false, ↓reduceIte]
    congr 1
    omega

/-- `x - 16384`, `x ≥ 16384`, as the code computes it: `x + (2^64 - 16384)`. -/
theorem add_neg16384_apply {x : Nat} (hx : 16384 ≤ x) (hx' : x < 2 ^ 64) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709535232) (BitVec.ofNat 64 x) =
      BitVec.ofNat 64 (x - 16384) := by
  rw [add_ofNat_apply, show 18446744073709535232 + x = (x - 16384) + 2 ^ 64 by omega, BitVec.ofNat_add,
    show BitVec.ofNat 64 (2 ^ 64) = 0#64 by decide, BitVec.add_zero]

theorem centry_toNat' {cp : BitVec 64} {C c : Nat} (hnw : cp.toNat + 24 * C < 2 ^ 64) (hc : c ≤ C) :
    (centry cp c).toNat = cp.toNat + 24 * c := by
  unfold centry
  rw [toNat_add_ofNat _ _ (by omega)]

theorem centry_eq_iff {cp : BitVec 64} {C i j : Nat} (hC : C ≤ 2 ^ 48) (hnw : cp.toNat + 24 * C ≤ 2 ^ 64)
    (hi : i ≤ C) (hj : j ≤ C) : centry cp i = centry cp j ↔ i = j := by
  constructor
  · intro h
    have e := congrArg BitVec.toNat h
    unfold centry at e
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show 24 * i < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show 24 * j < 2 ^ 64 by omega)] at e
    -- Each sum is at most `2^64`; its remainder is itself or `0`.
    have hm : ∀ x, x ≤ 2 ^ 64 → x % 2 ^ 64 = if x = 2 ^ 64 then 0 else x := fun x hx ↦ by
      split
      · next h => rw [h, Nat.mod_self]
      · next h => exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_ne hx h)
    have hi' : cp.toNat + 24 * i ≤ 2 ^ 64 := by omega
    have hj' : cp.toNat + 24 * j ≤ 2 ^ 64 := by omega
    rw [hm _ hi', hm _ hj'] at e
    by_cases e1 : cp.toNat + 24 * i = 2 ^ 64 <;> by_cases e2 : cp.toNat + 24 * j = 2 ^ 64 <;>
      simp only [e1, e2, if_true, if_false] at e <;> omega
  · intro h; rw [h]

theorem centry_add24 (cp : BitVec 64) (c : Nat) : centry cp c + BitVec.ofNat 64 24 = centry cp (c + 1) := by
  unfold centry
  rw [add_ofNat_add_ofNat]
  congr 2

/-- `cp + (n + 2 n)·8`, as the code computes chunk `n`'s `Vec`. -/
theorem centry_apply (cp : BitVec 64) (n : Nat) :
    BinOp.apply .add .W64 cp (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 n)
      (BinOp.apply .mul .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = centry cp n := by
  rw [mul_apply, add_ofNat_apply, mul_apply, add_apply]
  unfold centry
  congr 2
  omega

theorem lenW_ptr (X : BCtx) (c : Nat) : X.lenW c + BitVec.ofInt 64 (-16) = centry X.cp c := by
  unfold BCtx.lenW
  rw [BitVec.add_assoc, show (16#64 : BitVec 64) + BitVec.ofInt 64 (-16) = 0#64 by decide, BitVec.add_zero]

theorem lenW_toNat (X : BCtx) {c : Nat} (hc : c < X.C) (hnw : X.cp.toNat + 24 * X.C ≤ 2 ^ 64) :
    (X.lenW c).toNat = X.cp.toNat + (24 * c + 16) := by
  unfold BCtx.lenW centry
  rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, add_ofNat_add_ofNat,
    toNat_add_ofNat _ _ (by omega)]

theorem BCtx.r1_toNat (X : BCtx) (h : X.sf.toNat + X.H + 32 ≤ 2 ^ 64) : X.r1.toNat = X.sf.toNat + X.H + 8 := by
  unfold BCtx.r1
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

theorem BCtx.lenA_toNat (X : BCtx) (h : X.sf.toNat + X.H + 32 ≤ 2 ^ 64) :
    X.lenA.toNat = X.sf.toNat + X.H + 24 := by
  unfold BCtx.lenA
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

theorem BCtx.lenA_eq (X : BCtx) : X.lenA = X.r1 + BitVec.ofNat 64 16 := by
  unfold BCtx.lenA BCtx.r1
  rw [add_ofNat_add_ofNat]

theorem BCtx.sf_r1 (X : BCtx) : X.sf = X.r1 + BitVec.ofInt 64 (-((X.H + 8 : Nat) : Int)) := by
  unfold BCtx.r1
  rw [BitVec.add_assoc, show BitVec.ofNat 64 (X.H + 8) + BitVec.ofInt 64 (-((X.H + 8 : Nat) : Int)) = 0#64 by
    rw [← BitVec.ofInt_natCast, ← BitVec.ofInt_add]; simp, BitVec.add_zero]

theorem BCtx.sf_lenA (X : BCtx) : X.sf = X.lenA + BitVec.ofInt 64 (-((X.H + 24 : Nat) : Int)) := by
  unfold BCtx.lenA
  rw [BitVec.add_assoc, show BitVec.ofNat 64 (X.H + 24) + BitVec.ofInt 64 (-((X.H + 24 : Nat) : Int)) = 0#64 by
    rw [← BitVec.ofInt_natCast, ← BitVec.ofInt_add]; simp, BitVec.add_zero]

/-- `InRange` from the numbers. -/
theorem inRange_of_toNat {b a : BitVec 64} {n : Nat} (h1 : b.toNat ≤ a.toNat) (h2 : a.toNat < b.toNat + n) :
    InRange b n a := by
  unfold InRange
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact h1)]
  omega

theorem toNat_of_inRange {b a : BitVec 64} {n : Nat} (hnw : b.toNat + n ≤ 2 ^ 64) (h : InRange b n a) :
    b.toNat ≤ a.toNat ∧ a.toNat < b.toNat + n :=
  (ProverX64V3Clmul.Runtime.inRange_iff hnw).mp h

/-- A byte of the chunks' `Vec`s: there is one. -/
theorem cpos_of {a q : BitVec 64} {n : Nat} (h : InRange a (24 * n) q) : 0 < n := by
  unfold InRange at h; omega

/-- A chunk's length word is a byte of the chunks' `Vec`s. -/
theorem lenW_in (X : BCtx) {c : Nat} (hc : c < X.C) (hnw : X.cp.toNat + 24 * X.C ≤ 2 ^ 64) {q : BitVec 64}
    (h : InRange (X.lenW c) 8 q) : InRange X.cp (24 * X.C) q := by
  have e := lenW_toNat X hc hnw
  have := toNat_of_inRange (by rw [e]; omega) h
  rw [e] at this
  exact inRange_of_toNat (by omega) (by omega)

/-- Two chunks' length words share no byte. -/
theorem lenW_apart (X : BCtx) {c c' : Nat} (hc : c < X.C) (hc' : c' < X.C) (hne : c ≠ c')
    (hnw : X.cp.toNat + 24 * X.C ≤ 2 ^ 64) {q : BitVec 64} (h : InRange (X.lenW c) 8 q) :
    ¬ InRange (X.lenW c') 8 q := fun h' ↦ by
  have e := lenW_toNat X hc hnw
  have e' := lenW_toNat X hc' hnw
  have h1 := toNat_of_inRange (by rw [e]; omega) h
  have h2 := toNat_of_inRange (by rw [e']; omega) h'
  rw [e] at h1
  rw [e'] at h2
  omega

theorem lenW_noWrap (X : BCtx) {c : Nat} (hc : c < X.C) (hnw : X.cp.toNat + 24 * X.C ≤ 2 ^ 64) :
    (X.lenW c).toNat + 8 ≤ 2 ^ 64 := by
  rw [lenW_toNat X hc hnw]
  omega

/-- `Apart` from the numbers. -/
theorem apart_of_not {a b : BitVec 64} {n n' : Nat} (hn'' : n' < 2 ^ 64)
    (h : ∀ q, InRange a n q → ¬ InRange b n' q) (hn : 0 < n) (hn' : 0 < n') : Apart a n b n' :=
  apart_of_not_inRange hn hn' fun _ hi hin ↦ h _ hin (inRange_off0 hi hn'')

/-! ## Memory after a walk -/

public section
variable [Kraken.Labels]

/-- Memory after a walk whose writes are at offset `0` of their regions: outside the written
regions' first bytes, the start's. -/
theorem get?_of_writes0 {env : Env} {S : SState} {d : MachineData} (hm : Match env S d) (hwf : env.WFRo)
    {R : BitVec 64 → Prop}
    (hR : ∀ w ∈ S.mem, w.off = 0 ∧ ∀ b sz, env.regions[w.r]? = some (b, sz) → ∀ a,
      b.toNat ≤ a.toNat → a.toNat < b.toNat + w.n → R a) :
    ∀ a, ¬ R a → d.dmem.get? a = env.mem0.get? a :=
  fun a ha ↦ hm.get?_mem0_ro hwf fun ⟨w, hw, b, sz, hb, h1, h2⟩ ↦ by
    obtain ⟨h0, hr⟩ := hR w hw
    rw [h0] at h1 h2
    exact ha (hr b sz hb a (by omega) (by omega))

/-- A word a walk wrote at offset `0` of region `r`. -/
theorem wordAt_written {env : Env} {S : SState} {d : MachineData} (hm : Match env S d) {r : Nat}
    {b : BitVec 64} {sz : Nat} (hb : env.regions[r]? = some (b, sz)) (h8 : 8 ≤ sz) {v : Sym}
    (hw : wroteAt r 0 8 v S.mem = true) {x : Nat} (hv : v.eval env = BitVec.ofNat 64 x) (hx : x < 2 ^ 64) :
    WordAt d.dmem b 8 x := by
  have := wordAt_of_bytesAt (hm.bytesAt_write hb (o := 0) (by omega) (wroteAt_get hw))
  rw [add_ofNat_zero, hv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx] at this
  exact this

/-- The word a walk's only write, at offset `0` of region `r`, left. -/
theorem wordAt_written1 {env : Env} {S : SState} {d : MachineData} (hm : Match env S d) {r : Nat}
    {b : BitVec 64} {sz : Nat} (hb : env.regions[r]? = some (b, sz)) (h8 : 8 ≤ sz) {v : Sym}
    (hmem : S.mem = [{ r := r, off := 0, n := 8, v := v }]) {x : Nat} (hv : v.eval env = BitVec.ofNat 64 x)
    (hx : x < 2 ^ 64) : WordAt d.dmem b 8 x := by
  have := wordAt_of_bytesAt (hm.bytesAt_write hb (o := 0) (n := 8) (v := v) (by omega) fun i hi ↦ by
    rw [hmem]
    simp [findWrite]; omega)
  rw [add_ofNat_zero, hv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx] at this
  exact this

/-- A zero byte a walk wrote at offset `0` of region `r`. -/
theorem byte_written {env : Env} {S : SState} {d : MachineData} (hm : Match env S d) {r : Nat}
    {b : BitVec 64} {sz : Nat} (hb : env.regions[r]? = some (b, sz)) (h1 : 1 ≤ sz)
    (hw : wroteAt r 0 1 (.lit 0) S.mem = true) : d.dmem.get? b = some 0 := by
  have := hm.bytesAt_write hb (o := 0) (n := 1) (by omega) (wroteAt_get hw) 0 (by simp)
  rw [add_ofNat_zero, add_ofNat_zero] at this
  rw [this]
  simp [Sym.eval, byteOf]

/-- `free`'s GOT slot's bytes, as a walk's known bytes. -/
theorem got_bytes {σ : RtState} {d : DataMem} (h : GotSlots σ d) :
    ∀ i < 8, d.get? (gotAddr "free" + BitVec.ofNat 64 i) =
      some (byteOf (Kraken.Labels.label! "free").toBitVec i) := fun i hi ↦ by
  rw [((h.1 "free" (by simp [runtimeSyms])).1.byte hi), byteOf, Nat.pow_mul]

end

/-! ## The step's bytes -/

public section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {X : BCtx} {m : MachineData}

theorem BHyp.frameNw (h : BHyp rt S σ X m) : (X.F - 8#64).toNat + 176 ≤ 2 ^ 64 := h.frame.noWrap

theorem BHyp.tls_W (_ : BHyp rt S σ X m) : X.W X.tls := .inl (inRange_of_toNat (Nat.le_refl _) (by omega))

theorem BHyp.len_W (_ : BHyp rt S σ X m) {i : Nat} (hi : i < 8) : X.W (X.lenA + BitVec.ofNat 64 i) :=
  .inr (.inl (inRange_off0 hi (by decide)))

theorem BHyp.chunk_W (_ : BHyp rt S σ X m) {c i : Nat} (h0 : X.j0 ≤ c) (hc : c < X.C) (hi : i < 8) :
    X.W (X.lenW c + BitVec.ofNat 64 i) :=
  .inr (.inr ⟨c, h0, hc, inRange_off0 hi (by decide)⟩)

/-- A byte of the step's lies in the TLS byte, the table's header or the chunks' `Vec`s. -/
theorem BHyp.W_in (h : BHyp rt S σ X m) {q : BitVec 64} (hq : X.W q) :
    InRange X.tls 1 q ∨ (X.r1.toNat + 16 ≤ q.toNat ∧ q.toNat < X.r1.toNat + 24) ∨ InRange X.cp (24 * X.C) q := by
  have hnw := h.hdrNw
  have hr := X.r1_toNat hnw
  have hl := X.lenA_toNat hnw
  rcases hq with hq | hq | ⟨c, -, hc, hq⟩
  · exact .inl hq
  · have := toNat_of_inRange (by omega) hq
    exact .inr (.inl (by omega))
  · exact .inr (.inr (lenW_in X hc h.cpNw hq))

/-- No byte of the frame is the step's. -/
theorem BHyp.notW_frame (h : BHyp rt S σ X m) {q : BitVec 64} (hq : InRange (X.F - 8#64) 176 q) : ¬ X.W q :=
  fun hw ↦ by
  have hr := X.r1_toNat h.hdrNw
  have hf := toNat_of_inRange h.frameNw hq
  rcases h.W_in hw with h1 | h1 | h1
  · exact ProverX64V3Clmul.Runtime.not_inRange_of_apart h.apTls h.frameNw h.tlsNw h1 hq
  · obtain ⟨h3, h4⟩ := h1
    obtain ⟨hf1, hf2⟩ := hf
    have := h.apR1
    unfold Apart at this
    omega
  · exact ProverX64V3Clmul.Runtime.not_inRange_of_apart (h.apCp (cpos_of h1)) h.frameNw
      (by have := h.cpNw; unfold NoWrap; omega) h1 hq

/-- No byte of the table's chunks' pointer and count is the step's. -/
theorem BHyp.notW_hdr (h : BHyp rt S σ X m) {q : BitVec 64} (h1 : X.r1.toNat ≤ q.toNat)
    (h2 : q.toNat < X.r1.toNat + 16) : ¬ X.W q := fun hw ↦ by
  have hh := h.hdrNw
  have hr := X.r1_toNat hh
  have hq : InRange X.r1 24 q := inRange_of_toNat h1 (by omega)
  have hnw : NoWrap X.r1 24 := by unfold NoWrap; omega
  rcases h.W_in hw with h3 | h3 | h3
  · exact ProverX64V3Clmul.Runtime.not_inRange_of_apart (apart_symm h.r1Tls) h.tlsNw hnw hq h3
  · omega
  · exact ProverX64V3Clmul.Runtime.not_inRange_of_apart (h.r1Cp (cpos_of h3)) hnw
      (by have := h.cpNw; unfold NoWrap; omega) h3 hq

omit [Kraken.Labels] in
/-- A word of `m` none of whose bytes the step writes, at a state `BMid` describes. -/
theorem BMid0.word {rS : Reg64} {j : Nat} {d : MachineData} (hb : BMid0 rS X j m d) {a : BitVec 64} {n v : Nat}
    (hw : WordAt m.dmem a n v) (hn : ∀ i < n, ¬ X.W (a + BitVec.ofNat 64 i)) : WordAt d.dmem a n v :=
  hw.of_agree fun i hi ↦ hb.same _ (hn i hi)

theorem BHyp.slot_notW (h : BHyp rt S σ X m) {o : Nat} (ho : o + 8 ≤ 168) :
    ∀ i < 8, ¬ X.W (slot X.F o + BitVec.ofNat 64 i) := fun i hi ↦
  h.notW_frame (by rw [← slot_add]; exact inRange_off0 (by omega) (by decide))

end

/-! ## The walks before the frees -/

public section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {X : BCtx} {m : MachineData}

/-- **`.LBB507_403`'s analogue**: chunk `j0` past the chunks, to `.LBB507_317`; else the loop's
first chunk. -/
theorem b403_spec {T : BTab} (hT : T.Ok) {kb kl : Nat} (hp : Placed T.seg kb) (hpl : Placed T.lseg kl)
    (h : BHyp rt S σ X m) {st : MachineState} (hpc : st.pc = Kraken.Labels.label! T.l403)
    (hb : BMid0 .rbx X X.j0 m st.data) (hrax : reg st.data .rax = BitVec.ofNat 64 X.j0)
    (hrcx : reg st.data .rcx = X.cp) (hrdx : reg st.data .rdx = BitVec.ofNat 64 X.C)
    (hrdi : reg st.data .rdi = BitVec.ofNat 64 X.start) :
    Eventually (step1 Host.exe) (fun st' ↦ B314 kb X m st' ∨ B317 kb T.a X m st') st := by
  have hE := h.hE
  have hs := h.hstart
  have hCE : X.C ≤ 2 ^ 48 := by rw [h.hC]; unfold chunksOf; omega
  let env : Env := Env.ofMachine st.data [(X.F - 8#64, 176)]
  have hwf : env.WF := Env.wf_of ⟨⟨fun i hi ↦ hb.kept _ (h.frameMapped i hi), h.frameNw⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hm0 : Match env b403S st.data := by
    refine match_ofMachine ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
    show reg st.data .rsp = X.F - 8#64 + BitVec.ofInt 64 8
    rw [hb.rsp, fb_add8]
  have hw := hT.w403
  unfold b403L at hw
  rw [wB403, Option.getD_some] at hw
  have hpc0 : st.pc = Host.addrOf (kl + 0) := hpc.trans (hpl.label hT.l403)
  have hdm : ∀ {S' : SState} {d : MachineData}, Match env S' d → S'.mem = [] → d.dmem = st.data.dmem :=
    fun hm' h0 ↦ hm'.dmem_eq hwf h0
  have Lend : env.load 0 24 8 = BitVec.ofNat 64 X.E :=
    frame_load (o := 16) rfl rfl (hb.word h.wend (h.slot_notW (by omega)))
  have Lpp : env.load 0 96 8 = X.pp := by
    rw [frame_load (o := 88) rfl rfl (hb.word h.wpp (h.slot_notW (by omega))), ofNat_toNat']
  have Ec : (SBool.cmp .ult .W64 (.reg .rax) (.reg .rdx)).eval env = decide (X.j0 < X.C) := by
    show CmpOp.apply .ult .W64 (reg st.data .rax) (reg st.data .rdx) = _
    rw [hrax, hrdx, ult_apply (by unfold BCtx.j0; omega) (by omega)]
  -- The leaves share registers but RAX..RDI's and R10, R14's.
  have mid : ∀ {S' : SState} {d : MachineData}, Match env S' d → S'.mem = [] →
      S'.reg .rsp = some (.ptr 0 8) → S'.reg .rbx = some (.reg .rbx) → S'.reg .r10 = some (.load 0 24 8) →
      S'.reg .r14 = some (.load 0 96 8) → ∀ j, (∀ c, X.j0 ≤ c → c < j → False) → BMid X j m d :=
    fun {S' d} hm' h0 hsp hbx h10 h14 j hj ↦ by
      have hd := hdm hm' h0
      exact ⟨⟨(hm'.regs .rsp _ hsp).trans (fb_add8 _), hm'.df.trans hb.df, by rw [hd]; exact hb.kept,
        fun q hq ↦ by rw [hd]; exact hb.same q hq, by rw [hd]; exact hb.tls, fun c h1 h2 ↦ (hj c h1 h2).elim,
        (hm'.regs .rbx _ hbx).trans hb.rs⟩, (hm'.regs .r10 _ h10).trans Lend, (hm'.regs .r14 _ h14).trans Lpp⟩
  refine walk_then hpl hw hwf.toWFRo ⟨trivial, trivial, trivial⟩ hpc0 hm0 ⟨?_, ?_, trivial⟩
  · -- `j0 ≥ C`: to `.LBB507_317`.
    refine fun st' ⟨hm', hc', hpc'⟩ ↦ .done _ (.inr ⟨?_, ?_⟩)
    · exact (show st'.pc = Kraken.Labels.label! T.l317 from hpc').trans (hp.label hT.l317)
    · have hc0 : (!decide (X.j0 < X.C)) = true := by rw [← Ec]; exact hc'.1
      simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at hc0
      exact mid hm' rfl rfl rfl rfl rfl X.C fun c h1 h2 ↦ hc0 (by omega)
  · -- The loop from chunk `j0`.
    refine fun st' ⟨hm', hc', hpc'⟩ ↦ .done _ (.inl ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩)
    · exact (show st'.pc = Kraken.Labels.label! T.l314 from hpc').trans (hp.label hT.l314)
    · exact mid hm' rfl rfl rfl rfl rfl X.j0 fun c h1 h2 ↦ by omega
    · have hc0 : (!decide (X.j0 < X.C)) = false := by rw [← Ec]; exact hc'.1
      simpa using hc0
    · refine (hm'.regs .r8 _ rfl).trans ?_
      show BinOp.apply .add .W64 (reg st.data .rcx) (BinOp.apply .mul .W64 (BinOp.apply .add .W64
        (reg st.data .rax) (BinOp.apply .mul .W64 (reg st.data .rax) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = _
      rw [hrax, hrcx, centry_apply]
    · refine (hm'.regs .rdi _ rfl).trans ?_
      show BinOp.apply .and .W64 (reg st.data .rdi) (BitVec.ofNat 64 18446744073709535232) = _
      rw [hrdi, mask_apply (by omega)]
      rfl
    · exact (hm'.regs .rax _ rfl).trans hrax
    · exact (hm'.regs .rcx _ rfl).trans hrcx
    · exact (hm'.regs .rdx _ rfl).trans hrdx

/-- **`.LBB507_311`'s analogue**: the TLS byte cleared; with `j0 ≠ 0`, `.LBB507_403`'s analogue; with
`j0 = 0`, no chunk to `.LBB507_317`, else the loop's first chunk. -/
theorem b311_spec {T : BTab} (hT : T.Ok) {kb kl : Nat} (hp : Placed T.seg kb) (hpl : Placed T.lseg kl)
    (hH : X.H = T.H) {st : MachineState} (h : BHyp rt S σ X st.data) (hpc : st.pc = Host.addrOf (kb + 0)) :
    Eventually (step1 Host.exe) (fun st' ↦ B314 kb X st.data st' ∨ B317 kb T.a X st.data st') st := by
  obtain ⟨m, pc0⟩ := st
  change BHyp rt S σ X m at h
  change pc0 = _ at hpc
  show Eventually _ (fun st' ↦ B314 kb X m st' ∨ B317 kb T.a X m st') ⟨m, pc0⟩
  have hE := h.hE
  have hs := h.hstart
  have hCE : X.C ≤ 2 ^ 48 := by rw [h.hC]; unfold chunksOf; omega
  have hhn := h.hdrNw
  have hr1 := X.r1_toNat hhn
  have htn := h.tlsNw
  let env : Env := Env.ofMachine m [(X.F - 8#64, 176), (X.r1, 24), (X.tls, 1)]
  have hwf : env.WF := by
    refine Env.wf_of ⟨⟨h.frameMapped, h.frameNw⟩, ⟨h.hdrMapped, show X.r1.toNat + 24 ≤ 2 ^ 64 by omega⟩,
      ⟨fun i hi ↦ by rw [show i = 0 by omega, add_ofNat_zero]; exact h.tlsMapped, show X.tls.toNat + 1 ≤ 2 ^ 64 by omega⟩,
      trivial⟩ ?_
    refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.pairwise_singleton _ _))
    · intro b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact h.apR1
      · exact h.apTls
    · intro b hb
      rw [List.mem_singleton] at hb
      subst hb
      exact h.r1Tls
  have hb1 : env.regions[1]? = some (X.r1, 24) := rfl
  have hb2 : env.regions[2]? = some (X.tls, 1) := rfl
  have Lsf : env.load 0 88 8 = X.sf := by
    rw [frame_load (o := 80) rfl rfl h.wsf, ofNat_toNat']
  have Ltls : env.load 0 16 8 = X.tls := by
    rw [frame_load (o := 8) rfl rfl h.wtls, ofNat_toNat']
  have Lend : env.load 0 24 8 = BitVec.ofNat 64 X.E := frame_load (o := 16) rfl rfl h.wend
  have Lpp : env.load 0 96 8 = X.pp := by
    rw [frame_load (o := 88) rfl rfl h.wpp, ofNat_toNat']
  have Lcp : env.load 1 0 8 = X.cp := by
    rw [eval_load (v := X.cp.toNat) (by rw [show env.base 1 = X.r1 from rfl, add_ofNat_zero]; exact h.wcp),
      ofNat_toNat']
  have LC : env.load 1 8 8 = BitVec.ofNat 64 X.C := eval_load h.wC
  have Ls : env.load 1 16 8 = BitVec.ofNat 64 X.start :=
    eval_load (by rw [show env.base 1 = X.r1 from rfl, ← X.lenA_eq]; exact h.wstart)
  have hsT : X.start < 2 ^ 64 := by omega
  have Ej0 : BinOp.apply .shr .W64 (env.load 1 16 8) (BitVec.ofNat 64 14) = BitVec.ofNat 64 X.j0 := by
    rw [Ls, shr_apply hsT 14 (by decide)]
    rfl
  have hj0 : X.j0 < 2 ^ 64 := by unfold BCtx.j0; omega
  have hm0 : Match env (b311S T.H) m := by
    refine match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial ⟨?_, ?_, trivial⟩
    · show reg m .rsp = X.F - 8#64 + BitVec.ofInt 64 8
      rw [h.rsp, fb_add8]
    · show env.load 0 88 8 = X.r1 + BitVec.ofInt 64 (-((T.H + 8 : Nat) : Int))
      rw [Lsf, ← hH]
      exact X.sf_r1
    · show env.load 0 16 8 = X.tls + BitVec.ofInt 64 0
      rw [Ltls, add_ofInt_zero]
  have hw := hT.w311
  unfold b311L at hw
  rw [wB311, Option.getD_some] at hw
  -- After the walk: the TLS byte cleared, nothing else.
  have mid : ∀ {S' : SState} {d : MachineData}, Match env S' d →
      S'.mem = [{ r := 2, off := 0, n := 1, v := .lit 0 }] → S'.reg .rsp = some (.ptr 0 8) →
      S'.reg .rbx = some (.load 0 88 8) → ∀ j, (∀ c, X.j0 ≤ c → c < j → False) → BMid0 .rbx X j m d :=
    fun {S' d} hm' hmem hsp hbx j hj ↦ by
      refine ⟨(hm'.regs .rsp _ hsp).trans (fb_add8 _), hm'.df.trans h.df, hm'.kept hwf, ?_, ?_,
        fun c h1 h2 ↦ (hj c h1 h2).elim, (hm'.regs .rbx _ hbx).trans Lsf⟩
      · refine get?_of_writes0 hm' hwf.toWFRo (R := X.W) (fun w hw' ↦ ?_)
        rw [hmem, List.mem_singleton] at hw'
        subst hw'
        refine ⟨rfl, fun b sz hb a h1 h2 ↦ ?_⟩
        cases hb
        exact .inl (inRange_of_toNat h1 h2)
      · exact byte_written hm' hb2 (by decide) (by rw [hmem]; rfl)
  refine walk_then hp hw hwf.toWFRo ⟨trivial, trivial, trivial, trivial⟩ hpc hm0 ⟨?_, ?_, ?_, trivial⟩
  · -- `j0 ≠ 0`: `.LBB507_403`'s analogue.
    refine fun st' ⟨hm', hc', hpc'⟩ ↦ b403_spec hT hp hpl h hpc' (mid hm' rfl rfl rfl X.j0 fun c h1 h2 ↦ by omega)
      ?_ ?_ ?_ ?_
    · exact (hm'.regs .rax _ rfl).trans Ej0
    · exact (hm'.regs .rcx _ rfl).trans Lcp
    · exact (hm'.regs .rdx _ rfl).trans LC
    · exact (hm'.regs .rdi _ rfl).trans Ls
  · -- No chunk: to `.LBB507_317`'s analogue.
    refine fun st' ⟨hm', hc', hpc'⟩ ↦ .done _ (.inr ⟨hpc', ?_⟩)
    have h0 : (BitVec.ofNat 64 X.C &&& BitVec.ofNat 64 X.C) = BitVec.ofNat 64 0 := by
      have := hc'.1
      simp only [SBool.eval, Sym.eval, LC, CmpOp.apply, BinOp.apply, low_W64, ext_W64, beq_iff_eq] at this
      exact this
    rw [BitVec.and_self] at h0
    have hC0 : X.C = 0 := by
      have := congrArg BitVec.toNat h0
      simp only [BitVec.toNat_ofNat] at this
      omega
    exact ⟨mid hm' rfl rfl rfl X.C fun c h1 h2 ↦ by omega, (hm'.regs .r10 _ rfl).trans Lend,
      (hm'.regs .r14 _ rfl).trans Lpp⟩
  · -- The loop from chunk `0`.
    refine fun st' ⟨hm', hc', hpc'⟩ ↦ ?_
    have hj00 : X.j0 = 0 := by
      have := hc'.2.1
      simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, Bool.not_eq_false', beq_iff_eq] at this
      rw [Ej0] at this
      have := congrArg BitVec.toNat this
      simp only [BitVec.toNat_ofNat] at this
      omega
    have hC0 : X.C ≠ 0 := by
      have := hc'.1
      simp only [SBool.eval, Sym.eval, LC, CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self] at this
      intro e
      rw [e] at this
      exact absurd this (by decide)
    refine .done _ (.inl ⟨hpc', ⟨mid hm' rfl rfl rfl X.j0 fun c h1 h2 ↦ by omega, (hm'.regs .r10 _ rfl).trans Lend,
      (hm'.regs .r14 _ rfl).trans Lpp⟩, by omega, ?_, ?_, ?_, ?_, ?_⟩)
    · rw [hj00]
      refine (hm'.regs .r8 _ rfl).trans (Lcp.trans ?_)
      unfold centry
      rw [add_ofNat_zero]
    · rw [hj00]
      exact hm'.regs .rdi _ rfl
    · exact (hm'.regs .rax _ rfl).trans Ej0
    · exact (hm'.regs .rcx _ rfl).trans Lcp
    · exact (hm'.regs .rdx _ rfl).trans LC

/-! ## The `set_len` loop -/

omit [Host] in
theorem mapped_of_inRange {d : DataMem} {a q : BitVec 64} {n : Nat} (hm : Mapped d a n) (hq : InRange a n q) :
    (d.get? q).isSome := by
  rw [addr_of_sub a q]
  exact hm _ hq

/-- A chunk's length word is data memory of `m`, apart from the frame and the TLS byte. -/
theorem BHyp.lenW_ok (h : BHyp rt S σ X m) {c : Nat} (hc : c < X.C) :
    Mapped m.dmem (X.lenW c) 8 ∧ (X.lenW c).toNat + 8 ≤ 2 ^ 64 ∧ Apart (X.F - 8#64) 176 (X.lenW c) 8 ∧
      ¬ InRange (X.lenW c) 8 X.tls := by
  have hcp := h.cpNw
  have hin : ∀ q, InRange (X.lenW c) 8 q → InRange X.cp (24 * X.C) q := fun q hq ↦ lenW_in X hc hcp hq
  refine ⟨fun i hi ↦ mapped_of_inRange h.cpMapped (hin _ (inRange_off0 hi (by decide))),
    lenW_noWrap X hc hcp, apart_of_not (by decide) (fun q hq hq' ↦ ?_) (by decide) (by decide), fun hq ↦ ?_⟩
  · exact ProverX64V3Clmul.Runtime.not_inRange_of_apart (h.apCp (by omega)) h.frameNw (by unfold NoWrap; omega)
      (hin q hq') hq
  · exact ProverX64V3Clmul.Runtime.not_inRange_of_apart (h.tlsCp (by omega)) h.tlsNw (by unfold NoWrap; omega)
      (hin _ hq)
      (inRange_of_toNat (Nat.le_refl _) (by omega))

/-- **A chunk set**: from `BMid0 .rbx X j` at `s`, memory `d` changed only at chunk `j`'s length word,
which holds `clen E j`, is `BMid0 .rbx X (j + 1)`. -/
theorem BMid0.step (h : BHyp rt S σ X m) {rS : Reg64} {j : Nat} {s d : MachineData} (hb : BMid0 rS X j m s)
    (hj0 : X.j0 ≤ j)
    (hj : j < X.C) (hk : Kept s.dmem d.dmem) (hs : SameOutside s.dmem d.dmem (InRange (X.lenW j) 8))
    (hw : WordAt d.dmem (X.lenW j) 8 (clen X.E j)) (hrsp : reg d .rsp = X.F) (hdf : d.df = false)
    (hrbx : reg d rS = X.sf) : BMid0 rS X (j + 1) m d := by
  have hcp := h.cpNw
  refine ⟨hrsp, hdf, fun q hq ↦ hk q (hb.kept q hq), fun q hq ↦ ?_, ?_, fun c h1 h2 ↦ ?_, hrbx⟩
  · rw [hs q fun h' ↦ hq (.inr (.inr ⟨j, hj0, hj, h'⟩))]
    exact hb.same q hq
  · rw [hs _ (h.lenW_ok hj).2.2.2]
    exact hb.tls
  · by_cases e : c = j
    · subst e
      exact hw
    · refine (hb.done c h1 (by omega)).of_agree fun i hi ↦ hs _ ?_
      exact lenW_apart X (by omega) hj e hcp (inRange_off0 hi (by decide))

/-- The walk's environment over chunk `c`'s length word, from a state `s` that `BMid0` describes. -/
theorem lenW_wf (h : BHyp rt S σ X m) {rS : Reg64} {j : Nat} {s : MachineData} (hb : BMid0 rS X j m s) {c : Nat}
    (hc : c < X.C) : (Env.ofMachine s [(X.F - 8#64, 176), (X.lenW c, 8)]).WF := by
  obtain ⟨hmc, hnw, hap, -⟩ := h.lenW_ok hc
  exact Env.wf_of ⟨⟨fun i hi ↦ hb.kept _ (h.frameMapped i hi), h.frameNw⟩,
    ⟨fun i hi ↦ hb.kept _ (hmc i hi), hnw⟩, trivial⟩ (List.Pairwise.cons (by simpa using hap)
      (List.pairwise_singleton _ _))

/-- **A chunk's length word written** by a walk at offset `0` of region 1 (the word), RSP the frame:
`BMid0.step` from the walk's leaf. -/
theorem lenW_leaf (h : BHyp rt S σ X m) {rS : Reg64} {j : Nat} {s : MachineData} (hb : BMid0 rS X j m s)
    (hj0 : X.j0 ≤ j)
    (hj : j < X.C) {S' : SState} {d : MachineData} (hm' : Match (Env.ofMachine s [(X.F - 8#64, 176), (X.lenW j, 8)]) S' d)
    {v : Sym} (hmem : S'.mem = [{ r := 1, off := 0, n := 8, v := v }])
    (hv : v.eval (Env.ofMachine s [(X.F - 8#64, 176), (X.lenW j, 8)]) = BitVec.ofNat 64 (clen X.E j))
    (hsp : S'.reg .rsp = some (.ptr 0 8)) (hbx : S'.reg rS = some (.reg rS)) : BMid0 rS X (j + 1) m d := by
  have hwf := lenW_wf h hb hj
  refine hb.step h hj0 hj (hm'.kept hwf) ?_ ?_ ((hm'.regs .rsp _ hsp).trans (fb_add8 _)) (hm'.df.trans hb.df)
    ((hm'.regs rS _ hbx).trans hb.rs)
  · refine get?_of_writes0 hm' hwf.toWFRo (fun w hw' ↦ ?_)
    rw [hmem, List.mem_singleton] at hw'
    subst hw'
    refine ⟨rfl, fun b sz hb' a h1 h2 ↦ ?_⟩
    cases hb'
    exact inRange_of_toNat h1 h2
  · exact wordAt_written1 hm' (r := 1) rfl (by decide) hmem hv clen_lt

end

public section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {X : BCtx} {m : MachineData}

omit [Host] in
theorem sub_ofNat_eq {a b : Nat} (hb : b ≤ a) (ha : a < 2 ^ 64) :
    BinOp.apply .sub .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a - b) :=
  sub_ofNat_apply hb ha

/-- **The loop's first chunk** (`.LBB507_314`): chunk `j0` set; on to `.LBB507_316` with chunk
`j0 + 1`, or to `.LBB507_317` after the last. -/
theorem b314_spec {T : BTab} (hT : T.Ok) {kb : Nat} (hp : Placed T.seg kb) (h : BHyp rt S σ X m)
    {st : MachineState} (hst : B314 kb X m st) :
    Eventually (step1 Host.exe) (fun st' ↦ B316 kb T.a X m (X.j0 + 1) st' ∨ B317 kb T.a X m st') st := by
  obtain ⟨hpc, hb, hjC, hr8, hrdi, hrax, hrcx, hrdx⟩ := hst
  have hE := h.hE
  have hC := h.hC
  have hcp := h.cpNw
  have hlt : 16384 * X.j0 < X.E := lt_of_lt_chunksOf (hC ▸ hjC)
  have hCE : X.C ≤ 2 ^ 48 := by rw [hC]; unfold chunksOf; omega
  let env : Env := Env.ofMachine st.data [(X.F - 8#64, 176), (X.lenW X.j0, 8)]
  have hwf : env.WF := lenW_wf h hb.toBMid0 hjC
  have hm0 : Match env b314S st.data := by
    refine match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial ⟨?_, trivial⟩
    · show reg st.data .rsp = X.F - 8#64 + BitVec.ofInt 64 8
      rw [hb.rsp, fb_add8]
    · show reg st.data .r8 = X.lenW X.j0 + BitVec.ofInt 64 (-16)
      rw [hr8, lenW_ptr]
  have hr10 : env.regs .r10 = BitVec.ofNat 64 X.E := hb.r10
  have hrdi' : env.regs .rdi = BitVec.ofNat 64 (16384 * X.j0) := hrdi
  have hrax' : env.regs .rax = BitVec.ofNat 64 X.j0 := hrax
  have hrcx' : env.regs .rcx = X.cp := hrcx
  have hrdx' : env.regs .rdx = BitVec.ofNat 64 X.C := hrdx
  have hr8' : env.regs .r8 = centry X.cp X.j0 := hr8
  have hv : (Sym.ite (.not (.cmp .ult .W64 (.bin .sub .W64 (.reg .r10) (.reg .rdi)) (.lit 16384))) (.lit 16384)
      (.bin .sub .W64 (.reg .r10) (.reg .rdi))).eval env = BitVec.ofNat 64 (clen X.E X.j0) := by
    have e1 := sub_ofNat_eq (a := X.E) (b := 16384 * X.j0) (by omega) (by omega)
    simp only [Sym.eval, SBool.eval, hr10, hrdi', e1]
    exact clen_ite hlt (by omega)
  have Ec : (SBool.cmp .eq .W64 (.bin .add .W64 (.reg .r8) (.lit 24)) (.bin .add .W64 (.reg .rcx)
      (.bin .mul .W64 (.bin .add .W64 (.reg .rdx) (.bin .mul .W64 (.reg .rdx) (.lit 2))) (.lit 8)))).eval env =
      decide (X.j0 + 1 = X.C) := by
    simp only [SBool.eval, Sym.eval]
    rw [hr8', hrcx', hrdx', centry_apply, add_apply, centry_add24, eqv_apply]
    simp only [centry_eq_iff hCE hcp (i := X.j0 + 1) (j := X.C) (by omega) (Nat.le_refl _)]
  have hw := hT.w314
  unfold b314L at hw
  rw [wB314, Option.getD_some] at hw
  refine walk_then hp hw hwf.toWFRo ⟨trivial, trivial, trivial⟩ (by rw [hpc]) hm0 ⟨?_, ?_, trivial⟩
  · -- The last chunk.
    refine fun st' ⟨hm', hc', hpc'⟩ ↦ .done _ (.inr ⟨hpc', ⟨?_, (hm'.regs .r10 _ rfl).trans hr10,
      (hm'.regs .r14 _ rfl).trans hb.r14⟩⟩)
    have e : X.j0 + 1 = X.C := by
      have := hc'.1
      dsimp only at this
      rw [Ec] at this
      simpa using this
    rw [← e]
    exact lenW_leaf h hb.toBMid0 (Nat.le_refl _) hjC hm' rfl hv rfl rfl
  · -- The next chunk.
    refine fun st' ⟨hm', hc', hpc'⟩ ↦ ?_
    have e : X.j0 + 1 ≠ X.C := by
      have := hc'.1
      dsimp only at this
      rw [Ec] at this
      simpa using this
    have hlt1 : 16384 * (X.j0 + 1) < X.E := lt_of_lt_chunksOf (hC ▸ (show X.j0 + 1 < X.C by omega))
    have hrem : BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709535232) (BinOp.apply .sub .W64
        (env.regs .r10) (BinOp.apply .shl .W64 (env.regs .rax) (BitVec.ofNat 64 14))) =
        BitVec.ofNat 64 (X.E - 16384 * (X.j0 + 1)) := by
      rw [hr10, hrax', shl_apply _ _ (by decide), sub_ofNat_eq (by omega) (by omega),
        add_neg16384_apply (by omega) (by omega)]
      exact congrArg (BitVec.ofNat 64) (by omega)
    refine .done _ (.inl ⟨hpc', ⟨lenW_leaf h hb.toBMid0 (Nat.le_refl _) hjC hm' rfl hv rfl rfl,
      (hm'.regs .r10 _ rfl).trans hr10, (hm'.regs .r14 _ rfl).trans hb.r14⟩, by unfold BCtx.j0; omega, by omega,
      ?_, (hm'.regs .rax _ rfl).trans hrem, (hm'.regs .rdi _ rfl).trans hrem, hm'.regs .rdx _ rfl, ?_⟩)
    · refine (hm'.regs .rsi _ rfl).trans ?_
      show BinOp.apply .add .W64 (env.regs .r8) (BitVec.ofNat 64 24) = _
      rw [hr8', add_apply, centry_add24]
    · refine (hm'.regs .rcx _ rfl).trans ?_
      show BinOp.apply .add .W64 (env.regs .rcx) (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (env.regs .rdx)
        (BinOp.apply .mul .W64 (env.regs .rdx) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = _
      rw [hrcx', hrdx', centry_apply]

/-- `.LBB507_316`'s length value. -/
def b316V : Sym := Sym.ite (.not (.cmp .ult .W64 (.reg .rax) (.lit 16384))) (.reg .rdx) (.reg .rdi)

/-- **A later chunk** (`.LBB507_316`): chunk `j` set; on to chunk `j + 1`, or to `.LBB507_317`
after the last. -/
theorem b316_spec {T : BTab} (hT : T.Ok) {kb : Nat} (hp : Placed T.seg kb) (h : BHyp rt S σ X m) {j : Nat}
    {st : MachineState} (hst : B316 kb T.a X m j st) :
    Eventually (step1 Host.exe) (fun st' ↦ B316 kb T.a X m (j + 1) st' ∨ B317 kb T.a X m st') st := by
  obtain ⟨hpc, hb, hj0, hjC, hrsi, hrax, hrdi, hrdx, hrcx⟩ := hst
  have hE := h.hE
  have hC := h.hC
  have hcp := h.cpNw
  have hlt : 16384 * j < X.E := lt_of_lt_chunksOf (hC ▸ hjC)
  have hCE : X.C ≤ 2 ^ 48 := by rw [hC]; unfold chunksOf; omega
  let env : Env := Env.ofMachine st.data [(X.F - 8#64, 176), (X.lenW j, 8)]
  have hwf : env.WF := lenW_wf h hb.toBMid0 hjC
  have hm0 : Match env b316S st.data := by
    refine match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial ⟨?_, trivial⟩
    · show reg st.data .rsp = X.F - 8#64 + BitVec.ofInt 64 8
      rw [hb.rsp, fb_add8]
    · show reg st.data .rsi = X.lenW j + BitVec.ofInt 64 (-16)
      rw [hrsi, lenW_ptr]
  have hrax' : env.regs .rax = BitVec.ofNat 64 (X.E - 16384 * j) := hrax
  have hrdi' : env.regs .rdi = BitVec.ofNat 64 (X.E - 16384 * j) := hrdi
  have hrdx' : env.regs .rdx = BitVec.ofNat 64 16384 := hrdx
  have hrcx' : env.regs .rcx = centry X.cp X.C := hrcx
  have hrsi' : env.regs .rsi = centry X.cp j := hrsi
  have hv : b316V.eval env = BitVec.ofNat 64 (clen X.E j) := by
    simp only [b316V, Sym.eval, SBool.eval, hrax', hrdx', hrdi']
    exact clen_ite hlt (by omega)
  have Ec : (SBool.not (.cmp .eq .W64 (.bin .add .W64 (.lit 24) (.reg .rsi)) (.reg .rcx))).eval env =
      decide (j + 1 ≠ X.C) := by
    simp only [SBool.eval, Sym.eval]
    rw [hrsi', hrcx', add_apply, BitVec.add_comm, centry_add24, eqv_apply, decide_not]
    simp only [centry_eq_iff hCE hcp (i := j + 1) (j := X.C) (by omega) (Nat.le_refl _)]
  have hw := hT.w316
  unfold b316L at hw
  rw [wB316, Option.getD_some] at hw
  have hm2 : ∀ {S' : SState} {d : MachineData}, Match env S' d →
      S'.mem = [{ r := 1, off := 0, n := 8, v := b316V }] → S'.reg .rsp = some (.ptr 0 8) → S'.reg .rbx = some (.reg .rbx) →
      S'.reg .r10 = some (.reg .r10) → S'.reg .r14 = some (.reg .r14) → BMid X (j + 1) m d :=
    fun hm' hmem hsp hbx h10 h14 ↦ ⟨lenW_leaf h hb.toBMid0 (by omega) hjC hm' hmem hv hsp hbx,
      (hm'.regs .r10 _ h10).trans hb.r10, (hm'.regs .r14 _ h14).trans hb.r14⟩
  refine walk_then hp hw hwf.toWFRo ⟨trivial, trivial, trivial⟩ (by rw [hpc]) hm0 ⟨?_, ?_, trivial⟩
  · -- The next chunk.
    refine fun st' ⟨hm', hc', hpc'⟩ ↦ ?_
    have e : j + 1 ≠ X.C := by
      have := hc'.1
      dsimp only at this
      rw [Ec] at this
      simpa using this
    have hlt1 : 16384 * (j + 1) < X.E := lt_of_lt_chunksOf (hC ▸ (show j + 1 < X.C by omega))
    have hrem : BinOp.apply .sub .W64 (env.regs .rax) (BitVec.ofNat 64 16384) =
        BitVec.ofNat 64 (X.E - 16384 * (j + 1)) := by
      rw [hrax', sub_ofNat_eq (by omega) (by omega)]
      exact congrArg (BitVec.ofNat 64) (by omega)
    refine .done _ (.inl ⟨hpc', hm2 hm' rfl rfl rfl rfl rfl, by omega, by omega, ?_,
      (hm'.regs .rax _ rfl).trans hrem, (hm'.regs .rdi _ rfl).trans hrem, (hm'.regs .rdx _ rfl).trans hrdx',
      (hm'.regs .rcx _ rfl).trans hrcx'⟩)
    refine (hm'.regs .rsi _ rfl).trans ?_
    show BinOp.apply .add .W64 (BitVec.ofNat 64 24) (env.regs .rsi) = _
    rw [hrsi', add_apply, BitVec.add_comm, centry_add24]
  · -- The last chunk.
    refine fun st' ⟨hm', hc', hpc'⟩ ↦ .done _ (.inr ⟨hpc', ?_⟩)
    have e : j + 1 = X.C := by
      have := hc'.1
      dsimp only at this
      rw [Ec] at this
      simpa using this
    rw [← e]
    exact hm2 hm' rfl rfl rfl rfl rfl

/-- **The loop to `.LBB507_317`'s analogue.** -/
theorem b316_loop {T : BTab} (hT : T.Ok) {kb : Nat} (hp : Placed T.seg kb) (h : BHyp rt S σ X m) :
    ∀ n j, X.C - j = n → ∀ st, B316 kb T.a X m j st → Eventually (step1 Host.exe) (B317 kb T.a X m) st
  | 0, j, hn, st, hst => absurd hst.2.2.2.1 (by omega)
  | n + 1, j, hn, st, hst => Eventually.bind (b316_spec hT hp h hst) fun st' h' ↦ h'.elim
      (fun h1 ↦ b316_loop hT hp h n (j + 1) (by omega) st' h1) (fun h2 ↦ .done _ h2)

/-- **`.LBB507_311`'s analogue to `.LBB507_317`'s**: every chunk from `j0` set. -/
theorem to317 {T : BTab} (hT : T.Ok) {kb kl : Nat} (hp : Placed T.seg kb) (hpl : Placed T.lseg kl)
    (hH : X.H = T.H) {st : MachineState} (h : BHyp rt S σ X st.data) (hpc : st.pc = Host.addrOf (kb + 0)) :
    Eventually (step1 Host.exe) (B317 kb T.a X st.data) st :=
  Eventually.bind (b311_spec hT hp hpl hH h hpc) fun _ h1 ↦ h1.elim
    (fun h1 ↦ Eventually.bind (b314_spec hT hp h h1) fun st2 h2 ↦ h2.elim
      (fun h2 ↦ b316_loop hT hp h _ _ rfl st2 h2) (fun h2 ↦ .done _ h2))
    (fun h1 ↦ .done _ h1)

end

/-! ## The frees -/

public section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σ' : RtState} {X : BCtx} {m p : MachineData}

/-- **The caller's own writes**, anywhere the runtime does not own and off its GOT slots: the
runtime's state is unchanged. -/
theorem frame_of_same {T : Nat} {W : BitVec 64 → Prop} (h : RtPre rt T σ m) (hk : Kept m.dmem p.dmem)
    (hw : SameOutside m.dmem p.dmem W) (hown : ∀ q, W q → ¬ σ.own q)
    (hgot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ W (gotAddr l + BitVec.ofNat 64 i)) :
    KeccakGkr.Frame rt σ σ W (fun _ ↦ False) m p :=
  ⟨hk, rt.inv_frame σ _ _ h.2.1 fun q hq ↦ hw q fun h' ↦ hown q h' hq, LiveApart.of_kept h.2.2.1 hk,
    fun q hq ↦ hw q fun h' ↦ hq (.inr (.inl h')), fun _ hq ↦ .inl hq,
    GotSlots.of_sameOutside h.2.2.2.2.1 hw hgot⟩

/-- **The runtime's precondition after a run**, at a state with a smaller stack inside the old
one, where the blocks given back are off the old stack. -/
theorem RtPre.of_frame' {T S' : Nat} {W G : BitVec 64 → Prop} (h : RtPre rt T σ m)
    (hf : KeccakGkr.Frame rt σ σ' W G m p) (hS : S' ≤ (rspOf p).toNat) (htop : (rspOf p).toNat + 8 ≤ 2 ^ 64)
    (hin : ∀ q, scratchRet p S' q → scratchRet m T q) (hG : ∀ q, G q → ¬ scratchRet m T q) :
    RtPre rt S' σ' p := by
  obtain ⟨⟨hT, htop0, hmap⟩, -, -, hsc, -, hgo⟩ := h
  obtain ⟨hk, hinv, hla, -, ho, hgs⟩ := hf
  have hmap0 : ∀ q, scratchRet m T q → (m.dmem.get? q).isSome = true := fun q hq ↦ by
    unfold scratchRet InRange at hq
    have := hmap _ hq
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this
  refine ⟨⟨hS, htop, fun i hi ↦ hk _ (hmap0 _ (hin _ ?_))⟩, hinv, hla, fun q hq ho' ↦ ?_, hgs,
    fun l hl i hi hq ↦ hgo l hl i hi (hin _ hq)⟩
  · rw [KeccakGkr.scratchRet_iff hS htop, KeccakGkr.toNat_add_of_lt (by
      rw [KeccakGkr.toNat_sub_of_le hS]; omega), KeccakGkr.toNat_sub_of_le hS]
    omega
  · have hq0 := hin q hq
    rcases ho q ho' with h' | h' | h'
    · exact hsc q hq0 h'
    · exact KeccakGkr.not_isNone_of_isSome (hmap0 q hq0) h'
    · exact hG q h' hq0

/-- A byte the frees leave: not owned at a later state of the runtime. -/
theorem BKeep.not_own {W G : BitVec 64 → Prop} {q : BitVec 64} (hq : BKeep σ X S m q)
    (hf : KeccakGkr.Frame rt σ σ' W G m p) (hG : ∀ q, G q → X.Freed q) : ¬ σ'.own q := fun ho ↦ by
  rcases hf.2.2.2.2.1 q ho with h' | h' | h'
  · exact hq.1 h'
  · exact KeccakGkr.not_isNone_of_isSome hq.2.2.2 h'
  · exact hq.2.1 (hG q h')

/-- **The step's memory across a free**: kept at a byte the frees leave. -/
theorem BMem.of_frame {σa σb : RtState} {W G Wf Gf : BitVec 64 → Prop} {s : MachineData}
    (h : BHyp rt S σ X m) (hb : BMem X m.dmem p.dmem) (hf0 : KeccakGkr.Frame rt σ σa W G m p)
    (hG : ∀ q, G q → X.Freed q) (hf : KeccakGkr.Frame rt σa σb Wf Gf p s)
    (hWf : ∀ q, Wf q → scratch m (S + 8) q) (hGf : ∀ q, Gf q → X.Freed q) : BMem X m.dmem s.dmem := by
  have key : ∀ q, BKeep σ X S m q → s.dmem.get? q = p.dmem.get? q := fun q hq ↦
    hf.get_eq (hq.not_own hf0 hG) (fun h' ↦ hq.2.2.1 (hWf q h')) (fun h' ↦ hq.2.1 (hGf q h'))
      (hf0.1 q hq.2.2.2)
  refine ⟨fun q hq ↦ (key q (h.frameKeep q hq)).trans (hb.frame q hq), (key _ (h.wKeep _ h.tls_W)).trans hb.tls,
    hb.len.of_agree fun i hi ↦ key _ (h.wKeep _ (h.len_W hi)),
    fun c h1 h2 ↦ (hb.chunks c h1 h2).of_agree fun i hi ↦ key _ (h.wKeep _ (h.chunk_W h1 h2 hi))⟩

end

public section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {X : BCtx} {m : MachineData}

/-- The writes before the frees: the step's bytes and the stack below the frame. -/
def BCtx.W1 (X : BCtx) (S : Nat) (m : MachineData) (q : BitVec 64) : Prop := X.W q ∨ scratch m (S + 8) q

/-- **Before a free** (at `.LBB507_319`'s analogue or the second `free`'s return): RSP the frame,
RBX the `RowSet`, R14 the parts; the step's memory; the runtime a `Frame` from `m` giving back the
blocks `G`, which are blocks freed, live `l`. -/
structure BAt0 (rt : Runtime) (S : Nat) (σ : RtState) (X : BCtx) (m : MachineData) (G : BitVec 64 → Prop)
    (l : List (BitVec 64 × Nat)) (d : MachineData) : Prop where
  rsp : reg d .rsp = X.F
  df : d.df = false
  mem : BMem X m.dmem d.dmem
  rt : ∃ σ', KeccakGkr.Frame rt σ σ' (X.W1 S m) G m d ∧ σ'.live = l
  freed : ∀ q, G q → X.Freed q

/-- `BAt0`, RBX the `RowSet` and R14 the parts. -/
structure BAt (rt : Runtime) (S : Nat) (σ : RtState) (X : BCtx) (m : MachineData) (G : BitVec 64 → Prop)
    (l : List (BitVec 64 × Nat)) (d : MachineData) : Prop extends BAt0 rt S σ X m G l d where
  rbx : reg d .rbx = X.sf
  r14 : reg d .r14 = X.pp

omit [Host] in
theorem scratch_push {m p : MachineData} {S : Nat} (hF : (S + 8) ≤ (rspOf m).toNat)
    (hr : rspOf p = rspOf m - 8#64) {q : BitVec 64} (h : scratch p S q) : scratch m (S + 8) q := by
  have e : (rspOf p).toNat = (rspOf m).toNat - 8 := by
    rw [hr]; exact KeccakGkr.toNat_sub_of_le (S := 8) (by omega)
  rw [KeccakGkr.scratch_iff (by omega), e] at h
  rw [KeccakGkr.scratch_iff hF]
  omega

/-- **A `free` of a live block** `(b, n)`, from its call (RSP 8 below the frame, the return address
`ret`): back at `ret` with the block given back. -/
theorem free_step0 (hfree : FreeSpec rt S) (h : BHyp rt S σ X m) {G : BitVec 64 → Prop}
    {l : List (BitVec 64 × Nat)} {b : BitVec 64} {n : Nat} {st : MachineState}
    (hpc : st.pc = Kraken.Labels.label! "free") (hrsp : rspOf st.data = X.F - 8#64)
    (hdf : st.data.df = false)
    (hmem : BMem X m.dmem st.data.dmem) (hrt : ∃ σ', KeccakGkr.Frame rt σ σ' (X.W1 S m) G m st.data ∧ σ'.live = l)
    (hG : ∀ q, G q → X.Freed q) (hrdi : reg st.data .rdi = b) (hl : (b, n) ∈ l)
    (hb : ∀ q, InRange b n q → X.Freed q) {R : MachineState → Prop}
    (cont : ∀ st', st'.pc = retOf st.data → Saved st.data st'.data →
      BAt0 rt S σ X m (fun q ↦ G q ∨ InRange b n q) (l.erase (b, n)) st'.data → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨σ1, hf, hlive⟩ := hrt
  have hF := h.frame
  have hm := h.rsp
  have hrm : rspOf m = X.F := hm
  have hlo := hF.lo
  have hhi := hF.hi
  have hpre : RtPre rt S σ1 st.data := by
    refine RtPre.of_frame' h.pre hf (by rw [hrsp, KeccakGkr.toNat_sub_of_le (by omega)]; omega)
      (by rw [hrsp, KeccakGkr.toNat_sub_of_le (by omega)]; omega) (fun q hq ↦ ?_) (fun q hq hs ↦ h.stackFree q hs (hG q hq))
    rw [KeccakGkr.scratchRet_iff (by rw [hrsp, KeccakGkr.toNat_sub_of_le (by omega)]; omega)
      (by rw [hrsp, KeccakGkr.toNat_sub_of_le (by omega)]; omega), hrsp, KeccakGkr.toNat_sub_of_le (by omega)] at hq
    rw [KeccakGkr.scratchRet_iff (by rw [hrm]; omega) (by rw [hrm]; omega), hrm]
    omega
  refine KeccakGkr.free_call (n := n) hfree hpc hpre hdf (by rw [hrdi, hlive]; exact hl)
    fun st3 σ' hpc3 hrsp3 hsv3 hdf3 hf3 hl3 ↦ cont st3 hpc3 hsv3 ?_
  rw [hrdi] at hf3 hl3
  have hf' := (hf.trans hf3).mono (W' := X.W1 S m) (G' := fun q ↦ G q ∨ InRange b n q)
    (fun q hq ↦ hq.elim id fun h' ↦ .inr (scratch_push (by rw [hrm]; omega) (hrsp.trans (by rw [hrm])) h'))
    (fun q hq ↦ hq)
  have hrsp3' : rspOf st3.data = X.F := by rw [hrsp3, hrsp, BitVec.sub_add_cancel]
  refine ⟨hrsp3', hdf3,
    BMem.of_frame h hmem hf hG hf3 (fun q hq ↦ scratch_push (by rw [hrm]; omega) (hrsp.trans (by rw [hrm])) hq)
      (fun q hq ↦ hb q hq), ⟨σ', hf', by rw [hl3, hlive]⟩, fun q hq ↦ hq.elim (hG q) (hb q)⟩

/-- **A `free` of a live block**, RBX and R14 kept: `free_step0` with `BAt`. -/
theorem free_step (hfree : FreeSpec rt S) (h : BHyp rt S σ X m) {G : BitVec 64 → Prop}
    {l : List (BitVec 64 × Nat)} {b : BitVec 64} {n : Nat} {st : MachineState}
    (hpc : st.pc = Kraken.Labels.label! "free") (hrsp : rspOf st.data = X.F - 8#64)
    (hdf : st.data.df = false) (hrbx : reg st.data .rbx = X.sf) (hr14 : reg st.data .r14 = X.pp)
    (hmem : BMem X m.dmem st.data.dmem) (hrt : ∃ σ', KeccakGkr.Frame rt σ σ' (X.W1 S m) G m st.data ∧ σ'.live = l)
    (hG : ∀ q, G q → X.Freed q) (hrdi : reg st.data .rdi = b) (hl : (b, n) ∈ l)
    (hb : ∀ q, InRange b n q → X.Freed q) {R : MachineState → Prop}
    (cont : ∀ st', st'.pc = retOf st.data → BAt rt S σ X m (fun q ↦ G q ∨ InRange b n q) (l.erase (b, n)) st'.data →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st :=
  free_step0 hfree h hpc hrsp hdf hmem hrt hG hrdi hl hb fun st' hpc' hsv hat ↦
    cont st' hpc' ⟨hat, (hsv.1 .rbx rfl).trans hrbx, (hsv.1 .r14 rfl).trans hr14⟩

end

/-! ## `.LBB507_317`'s and `.LBB507_319`'s analogues -/

public section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σ0 σ' : RtState} {X : BCtx} {m s p : MachineData}

/-- `frame_of_same` at a state a `Frame` reached. -/
theorem frame_of_same' {W0 G0 W : BitVec 64 → Prop} (h0 : KeccakGkr.Frame rt σ0 σ W0 G0 m s)
    (hk : Kept s.dmem p.dmem) (hw : SameOutside s.dmem p.dmem W) (hown : ∀ q, W q → ¬ σ.own q)
    (hgot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ W (gotAddr l + BitVec.ofNat 64 i)) :
    KeccakGkr.Frame rt σ σ W (fun _ ↦ False) s p :=
  ⟨hk, rt.inv_frame σ _ _ h0.2.1 fun q hq ↦ hw q fun h' ↦ hown q h' hq, LiveApart.of_kept h0.2.2.1 hk,
    fun q hq ↦ hw q fun h' ↦ hq (.inr (.inl h')), fun _ hq ↦ .inl hq,
    GotSlots.of_sameOutside h0.2.2.2.2.2 hw hgot⟩

theorem BHyp.lenA_r1 (h : BHyp rt S σ X m) {q : BitVec 64} (hq : InRange X.lenA 8 q) : InRange X.r1 24 q := by
  have hh := h.hdrNw
  have e1 := X.r1_toNat hh
  have e2 := X.lenA_toNat hh
  have := toNat_of_inRange (by omega) hq
  exact inRange_of_toNat (by omega) (by omega)

theorem BHyp.ret_frame (h : BHyp rt S σ X m) {q : BitVec 64} (hq : InRange (X.F - 8#64) 8 q) :
    InRange (X.F - 8#64) 176 q := by
  have hn := h.frameNw
  have := toNat_of_inRange (by omega) hq
  exact inRange_of_toNat (by omega) (by omega)

theorem BHyp.ret_scratch (h : BHyp rt S σ X m) {q : BitVec 64} (hq : InRange (X.F - 8#64) 8 q) :
    scratch m (S + 8) q := by
  have hF := h.frame
  have hlo := hF.lo
  have hhi := hF.hi
  have hrm : rspOf m = X.F := h.rsp
  have e : (X.F - 8#64).toNat = X.F.toNat - 8 := KeccakGkr.toNat_sub_of_le (S := 8) (by omega)
  have := toNat_of_inRange (by omega) hq
  rw [KeccakGkr.scratch_iff (by rw [hrm]; omega), hrm]
  omega

theorem BHyp.frame_notRet (h : BHyp rt S σ X m) {q : BitVec 64} (hq : InRange X.F 168 q) :
    ¬ InRange (X.F - 8#64) 8 q := fun h' ↦ by
  have hF := h.frame
  have hlo := hF.lo
  have hhi := hF.hi
  have e : (X.F - 8#64).toNat = X.F.toNat - 8 := KeccakGkr.toNat_sub_of_le (S := 8) (by omega)
  have h1 := toNat_of_inRange (by omega) h'
  have h2 := toNat_of_inRange (by omega) hq
  omega

theorem BHyp.frame168 (h : BHyp rt S σ X m) {q : BitVec 64} (hq : InRange X.F 168 q) :
    InRange (X.F - 8#64) 176 q := by
  have hF := h.frame
  have hlo := hF.lo
  have hhi := hF.hi
  have e : (X.F - 8#64).toNat = X.F.toNat - 8 := KeccakGkr.toNat_sub_of_le (S := 8) (by omega)
  have := toNat_of_inRange (by omega) hq
  exact inRange_of_toNat (by omega) (by omega)

/-- The frame's, the TLS byte and the chunks' length words are neither the table's length's word
nor the return slot below the frame. -/
theorem BHyp.keep_out (h : BHyp rt S σ X m) {q : BitVec 64}
    (hq : InRange X.F 168 q ∨ q = X.tls ∨ ∃ c < X.C, InRange (X.lenW c) 8 q) :
    ¬ (InRange X.lenA 8 q ∨ InRange (X.F - 8#64) 8 q) := by
  have hcp : NoWrap X.cp (24 * X.C) := by have := h.cpNw; unfold NoWrap; omega
  have hr1 : NoWrap X.r1 24 := by have := X.r1_toNat h.hdrNw; have := h.hdrNw; unfold NoWrap; omega
  have htls : InRange X.tls 1 X.tls := inRange_of_toNat (Nat.le_refl _) (by have := h.tlsNw; omega)
  rintro (h1 | h1)
  · rcases hq with hq | rfl | ⟨c, hc, hq⟩
    · exact h.notW_frame (h.frame168 hq) (.inr (.inl h1))
    · exact ProverX64V3Clmul.Runtime.not_inRange_of_apart h.r1Tls hr1 h.tlsNw htls (h.lenA_r1 h1)
    · exact ProverX64V3Clmul.Runtime.not_inRange_of_apart (h.r1Cp (by omega)) hr1 hcp (lenW_in X hc h.cpNw hq)
        (h.lenA_r1 h1)
  · rcases hq with hq | rfl | ⟨c, hc, hq⟩
    · exact h.frame_notRet hq h1
    · exact ProverX64V3Clmul.Runtime.not_inRange_of_apart h.apTls h.frameNw h.tlsNw htls (h.ret_frame h1)
    · exact ProverX64V3Clmul.Runtime.not_inRange_of_apart (h.apCp (by omega)) h.frameNw hcp (lenW_in X hc h.cpNw hq)
        (h.ret_frame h1)

/-- **The step's memory after `.LBB507_317`'s walk**: from `BMid0` with every chunk set, memory
changed only at the table's length (now `end`) and the return slot. -/
theorem BMem.of_317 (h : BHyp rt S σ X m) {rS : Reg64} (hb : BMid0 rS X X.C m s)
    (hs : ∀ q, ¬ (InRange X.lenA 8 q ∨ InRange (X.F - 8#64) 8 q) → p.dmem.get? q = s.dmem.get? q)
    (hlen : WordAt p.dmem X.lenA 8 X.E) : BMem X m.dmem p.dmem :=
  ⟨fun q hq ↦ (hs q (h.keep_out (.inl hq))).trans (hb.same q (h.notW_frame (h.frame168 hq))),
    (hs _ (h.keep_out (.inr (.inl rfl)))).trans hb.tls, hlen,
    fun c h1 h2 ↦ (hb.done c h1 h2).of_agree fun i hi ↦
      hs _ (h.keep_out (.inr (.inr ⟨c, h2, inRange_off0 hi (by decide)⟩)))⟩

/-- **The step's memory after a push** of the return slot. -/
theorem BMem.of_push (h : BHyp rt S σ X m) (hb : BMem X m.dmem s.dmem)
    (hs : ∀ q, ¬ InRange (X.F - 8#64) 8 q → p.dmem.get? q = s.dmem.get? q) : BMem X m.dmem p.dmem :=
  ⟨fun q hq ↦ (hs q fun h' ↦ h.keep_out (.inl hq) (.inr h')).trans (hb.frame q hq),
    (hs _ fun h' ↦ h.keep_out (.inr (.inl rfl)) (.inr h')).trans hb.tls,
    hb.len.of_agree fun i hi ↦ hs _ fun h' ↦ h.notW_frame (h.ret_frame h') (h.len_W hi),
    fun c h1 h2 ↦ (hb.chunks c h1 h2).of_agree fun i hi ↦
      hs _ fun h' ↦ h.keep_out (.inr (.inr ⟨c, h2, inRange_off0 hi (by decide)⟩)) (.inr h')⟩

end

public section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {X : BCtx} {m : MachineData}

theorem BAt0.mono {G G' : BitVec 64 → Prop} {l : List (BitVec 64 × Nat)} {d : MachineData}
    (h : BAt0 rt S σ X m G l d) (hG : ∀ q, G q → G' q) (hG' : ∀ q, G' q → X.Freed q) :
    BAt0 rt S σ X m G' l d :=
  ⟨h.rsp, h.df, h.mem, let ⟨σ', hf, hl⟩ := h.rt; ⟨σ', hf.mono (fun _ h ↦ h) hG, hl⟩, hG'⟩

theorem BAt.mono {G G' : BitVec 64 → Prop} {l : List (BitVec 64 × Nat)} {d : MachineData}
    (h : BAt rt S σ X m G l d) (hG : ∀ q, G q → G' q) (hG' : ∀ q, G' q → X.Freed q) :
    BAt rt S σ X m G' l d :=
  ⟨h.toBAt0.mono hG hG', h.rbx, h.r14⟩

/-- The GOT slot of `free` at a state the frame describes, `m`'s. -/
theorem got_free {G : BitVec 64 → Prop} {σ' : RtState} {d : MachineData}
    (hf : KeccakGkr.Frame rt σ σ' (X.W1 S m) G m d) :
    WordAt d.dmem (gotAddr "free") 8 (Kraken.Labels.label! "free").toBitVec.toNat ∧ NoWrap (gotAddr "free") 8 :=
  let h := (hf.2.2.2.2.2.1 "free" (by simp [runtimeSyms])); ⟨h.1, h.2.1⟩

/-- The return slot, 8 bytes below the frame, is no GOT slot. -/
theorem BHyp.got_ret (h : BHyp rt S σ X m) : ∀ l ∈ runtimeSyms, ∀ i < 8,
    ¬ InRange (X.F - 8#64) 8 (gotAddr l + BitVec.ofNat 64 i) := fun l hl i hi h' ↦
  h.gotF l hl i hi (h.ret_frame h')

omit [Host] in
theorem slot_in168 {F : BitVec 64} {o i : Nat} (h : o + i < 168) : InRange F 168 (slot F o + BitVec.ofNat 64 i) := by
  unfold slot
  rw [add_ofNat_add_ofNat]
  exact inRange_off0 h (by decide)

/-- The stack below the frame is not the runtime's at a later state. -/
theorem BHyp.scratch_not_own (h : BHyp rt S σ X m) {q : BitVec 64} (hq : scratch m (S + 8) q)
    {W G : BitVec 64 → Prop} {σ' : RtState} {d : MachineData} (hf : KeccakGkr.Frame rt σ σ' W G m d)
    (hG : ∀ q, G q → X.Freed q) : ¬ σ'.own q := fun ho ↦ by
  have hq' := scratchRet_of_scratch hq
  rcases hf.2.2.2.2.1 q ho with h' | h' | h'
  · exact h.pre.2.2.2.1 q hq' h'
  · obtain ⟨-, -, hmap⟩ := h.pre.1
    unfold scratchRet InRange at hq'
    have := hmap _ hq'
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this
    exact KeccakGkr.not_isNone_of_isSome this h'
  · exact h.stackFree q hq' (hG q h')

/-- `.LBB507_317`'s walk's writes: the table's length and, before the call, the return slot. -/
theorem w317_R {env : Env} (henv : env.regions = [(X.F - 8#64, 176), (X.lenA, 8), (gotAddr "free", 8)])
    {rE : Reg64} {L : List Write} (hL : ∀ w ∈ L, w = ⟨0, 0, 8, .retAddr⟩ ∨ w = ⟨1, 0, 8, .reg rE⟩) :
    ∀ w ∈ L, w.off = 0 ∧ ∀ b sz, env.regions[w.r]? = some (b, sz) → ∀ a,
      b.toNat ≤ a.toNat → a.toNat < b.toNat + w.n → (InRange X.lenA 8 a ∨ InRange (X.F - 8#64) 8 a) := by
  intro w hw
  rcases hL w hw with rfl | rfl
  · refine ⟨rfl, fun b sz hb a h1 h2 ↦ .inr ?_⟩
    rw [henv] at hb
    cases hb
    exact inRange_of_toNat h1 h2
  · refine ⟨rfl, fun b sz hb a h1 h2 ↦ .inl ?_⟩
    rw [henv] at hb
    cases hb
    exact inRange_of_toNat h1 h2

/-- **`.LBB507_317`'s analogue**: the table's length stored, `dst` freed when its capacity is not
`0`; at `.LBB507_319`'s analogue. -/
theorem b317_spec (hfree : FreeSpec rt S) {T : BTab} (hT : T.Ok) {kb : Nat} (hp : Placed T.seg kb)
    (hH : X.H = T.H) (h : BHyp rt S σ X m) {st : MachineState} (hst : B317 kb T.a X m st) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (kb + (48 + T.a)) ∧
      BAt rt S σ X m X.Freed1 (X.live1 σ.live) st'.data) st := by
  obtain ⟨hpc, hb⟩ := hst
  have hE := h.hE
  have hF := h.frame
  have hhn := h.hdrNw
  have e2 := X.lenA_toNat hhn
  have hpre := h.pre
  -- `free`'s GOT slot, kept from `m`.
  have hgs : GotSlots σ st.data.dmem := GotSlots.of_sameOutside hpre.2.2.2.2.1 hb.same h.gotW
  have hgot := hgs.1 "free" (by simp [runtimeSyms])
  have hlenG : ∀ i < 8, ¬ InRange X.lenA 8 (gotAddr "free" + BitVec.ofNat 64 i) := fun i hi h' ↦
    h.gotW "free" (by simp [runtimeSyms]) i hi (.inr (.inl h'))
  let env : Env := { Env.ofMachine st.data [(X.F - 8#64, 176), (X.lenA, 8), (gotAddr "free", 8)] (fun _ ↦ 0)
    (Host.addrOf (kb + (48 + T.a))).toBitVec with roRegions := [2] }
  have hwf : env.WFRo := by
    refine Env.wf_of_ro ⟨⟨fun i hi ↦ hb.kept _ (h.frameMapped i hi), h.frameNw⟩,
      ⟨fun i hi ↦ hb.kept _ (h.wKeep _ (h.len_W hi)).2.2.2, show X.lenA.toNat + 8 ≤ 2 ^ 64 by omega⟩,
      ⟨hgot.1.1, hgot.2.1⟩, trivial⟩ ?_
    have a01 : Apart (X.F - 8#64) 176 X.lenA 8 :=
      apart_of_not (by decide) (fun q hq h' ↦ h.notW_frame hq (.inr (.inl h'))) (by decide) (by decide)
    have a02 : Apart (X.F - 8#64) 176 (gotAddr "free") 8 :=
      apart_of_not_inRange (by decide) (by decide) fun i hi ↦ h.gotF "free" (by simp [runtimeSyms]) i hi
    have a12 : Apart X.lenA 8 (gotAddr "free") 8 := apart_of_not_inRange (by decide) (by decide) hlenG
    intro r r' b b' n n' hr hne h1 h2
    have hr3 : r < 3 := (List.getElem?_eq_some_iff.mp h1).1
    have hr3' : r' < 3 := (List.getElem?_eq_some_iff.mp h2).1
    have hr01 : r = 0 ∨ r = 1 := by
      simp only [env, List.mem_cons, List.not_mem_nil, or_false] at hr
      omega
    rcases hr01 with rfl | rfl <;> cases h1
    · rcases (show r' = 1 ∨ r' = 2 by omega) with rfl | rfl <;> cases h2
      · exact a01
      · exact a02
    · rcases (show r' = 0 ∨ r' = 2 by omega) with rfl | rfl <;> cases h2
      · exact apart_symm a01
      · exact a12
  have hm0 : Match env (b317S T.H) st.data := by
    have hm1 := match_ofMachine_ro (m := st.data) (regions := [(X.F - 8#64, 176), (X.lenA, 8), (gotAddr "free", 8)])
      (vars := fun _ ↦ 0) (ret := (Host.addrOf (kb + (48 + T.a))).toBitVec) (ro := [2]) (sregions := [176, 8, 8])
      (known := [(.rsp, .ptr 0 8)]) (labels := []) (bounds := [])
      (aliases := [(.reg .rbx, 1, -((T.H + 24 : Nat) : Int)), (.label "free@GOTPCREL", 2, 0)])
      ⟨rfl, rfl, rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial ⟨?_, ?_, trivial⟩
    · exact hm1.withKnownBytes (r := 2) (off := 0) (n := 8) (v := .label "free") fun i hi ↦ by
        show st.data.dmem.get? (gotAddr "free" + BitVec.ofNat 64 (0 + i)) =
          some (byteOf (Kraken.label! "free").toBitVec i)
        rw [Nat.zero_add]
        exact got_bytes hgs i hi
    · show reg st.data .rsp = X.F - 8#64 + BitVec.ofInt 64 8
      rw [hb.rsp, fb_add8]
    · show reg st.data .rbx = X.lenA + BitVec.ofInt 64 (-((T.H + 24 : Nat) : Int))
      rw [hb.rs, ← hH]
      exact X.sf_lenA
    · show (Kraken.Labels.label! "free@GOTPCREL").toBitVec = gotAddr "free" + BitVec.ofInt 64 0
      rw [add_ofInt_zero]
      rfl
  have Ldcap : env.load 0 112 8 = BitVec.ofNat 64 X.dcap :=
    frame_load (o := 104) rfl rfl (hb.word h.wdcap (h.slot_notW (by omega)))
  have Ldptr : env.load 0 120 8 = X.dptr := by
    rw [frame_load (o := 112) rfl rfl (hb.word h.wdptr (h.slot_notW (by omega))), ofNat_toNat']
  have hdc : X.dcap < 2 ^ 64 := lt_of_wordAt h.wdcap
  have Ec : (SBool.cmp .eq .W64 (.load 0 112 8) (.lit 0)).eval env = decide (X.dcap = 0) := by
    simp only [SBool.eval, Sym.eval]
    rw [Ldcap, eq_apply hdc (by decide)]
  have hw := hT.w317
  unfold b317L at hw
  rw [wB317] at hw
  simp only [Option.getD_some, List.map_cons, List.map_nil] at hw
  -- After the walk: the table's length `end`, memory otherwise as before but the return slot.
  have after : ∀ {S' : SState} {d : MachineData}, Match env S' d → ∀ L, S'.mem = L →
      (∀ w ∈ L, w = ⟨0, 0, 8, .retAddr⟩ ∨ w = ⟨1, 0, 8, .reg .r10⟩) →
      wroteAt 1 0 8 (.reg .r10) L = true →
      SameOutside st.data.dmem d.dmem (fun a ↦ InRange X.lenA 8 a ∨ InRange (X.F - 8#64) 8 a) ∧
        BMem X m.dmem d.dmem ∧ KeccakGkr.Frame rt σ σ (X.W1 S m) (fun _ ↦ False) m d := by
    intro S' d hm' L hmem hL hl
    rw [← hmem] at hL hl
    have hs := get?_of_writes0 hm' hwf (w317_R rfl hL)
    have hlen : WordAt d.dmem X.lenA 8 X.E := wordAt_written hm' (r := 1) rfl (by decide) hl hb.r10 (by omega)
    have hk : Kept m.dmem d.dmem := fun q hq ↦ hm'.kept_ro hwf q (hb.kept q hq)
    refine ⟨hs, BMem.of_317 h hb.toBMid0 hs hlen, frame_of_same hpre hk (fun q hq ↦ ?_) (fun q hq ↦ ?_) ?_⟩
    · rw [hs q fun h' ↦ hq (h'.elim (fun h' ↦ .inl (.inr (.inl h'))) fun h' ↦ .inr (h.ret_scratch h'))]
      exact hb.same q fun h' ↦ hq (.inl h')
    · rcases hq with hq | hq
      · exact (h.wKeep q hq).1
      · exact hpre.2.2.2.1 q (scratchRet_of_scratch hq)
    · intro l hl' i hi hq
      rcases hq with hq | hq
      · exact h.gotW l hl' i hi hq
      · exact hpre.2.2.2.2.2 l hl' i hi (scratchRet_of_scratch hq)
  refine walk_then hp hw hwf ⟨trivial, rfl, trivial⟩ (by rw [hpc]) hm0 ⟨?_, ?_, trivial⟩
  · -- `dst`'s capacity `0`: no `free`.
    refine fun st' ⟨hm', hc', hpc'⟩ ↦ .done _ ⟨hpc', ?_⟩
    have e : X.dcap = 0 := by
      have := hc'.1
      dsimp only at this
      rw [Ec] at this
      simpa using this
    obtain ⟨-, hmem, hfr⟩ := after hm' [⟨1, 0, 8, .reg .r10⟩] rfl (by simp) (by decide)
    refine ⟨⟨(hm'.regs .rsp _ rfl).trans (fb_add8 _), hm'.df.trans hb.df, hmem,
      ⟨σ, hfr.mono (fun _ h ↦ h) (fun _ h ↦ h.elim), ?_⟩, fun q hq ↦ .inl hq⟩,
      (hm'.regs .rbx _ rfl).trans hb.rs, (hm'.regs .r14 _ rfl).trans hb.r14⟩
    simp [BCtx.live1, e]
  · -- `free(dst)`.
    refine fun st' ⟨hm', hc', hpc'⟩ ↦ ?_
    have e : X.dcap ≠ 0 := by
      have := hc'.1
      dsimp only at this
      rw [Ec] at this
      simpa using this
    obtain ⟨hs, hmem, hfr⟩ := after hm' [⟨0, 0, 8, .retAddr⟩, ⟨1, 0, 8, .reg .r10⟩] rfl (by simp) (by decide)
    have hrsp' : rspOf st'.data = X.F - 8#64 := (hm'.regs .rsp _ rfl).trans (add_ofInt_zero _)
    refine free_step hfree h hpc'.1 hrsp' (hm'.df.trans hb.df) ((hm'.regs .rbx _ rfl).trans hb.rs)
      ((hm'.regs .r14 _ rfl).trans hb.r14) hmem ⟨σ, hfr, rfl⟩ (fun _ h ↦ h.elim)
      ((hm'.regs .rdi _ rfl).trans Ldptr) (h.dLive e) (fun q hq ↦ .inl ⟨e, hq⟩) fun st3 hpc3 hat ↦ .done _ ⟨?_, ?_⟩
    · exact hpc3.trans hpc'.2
    · have hl : σ.live.erase (X.dptr, 8 * X.dcap) = X.live1 σ.live := by simp [BCtx.live1, e]
      rw [hl] at hat
      exact hat.mono (fun q hq ↦ hq.elim (fun h ↦ h.elim) fun h ↦ ⟨e, h⟩) fun q hq ↦ .inl hq

/-- **`.LBB507_319`'s analogue**: the tasks' block freed when its capacity is not `0`; at the next
table's first block. -/
theorem b319_spec (hfree : FreeSpec rt S) {T : BTab} (hT : T.Ok) {kb : Nat} (hp : Placed T.seg kb)
    (h : BHyp rt S σ X m) {st : MachineState} (hpc : st.pc = Host.addrOf (kb + (48 + T.a)))
    (hat : BAt rt S σ X m X.Freed1 (X.live1 σ.live) st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (kb + (54 + T.a)) ∧
      BAt rt S σ X m X.Freed (X.liveAfter σ.live) st'.data) st := by
  obtain ⟨σ1, hf, hl1⟩ := hat.rt
  have hF := h.frame
  have hgot := got_free hf
  let env : Env := { Env.ofMachine st.data [(X.F - 8#64, 176), (gotAddr "free", 8)] (fun _ ↦ 0)
    (Host.addrOf (kb + (54 + T.a))).toBitVec with roRegions := [1] }
  have hwf : env.WFRo := by
    refine Env.wf_of_ro ⟨⟨fun i hi ↦ hf.1 _ (h.frameMapped i hi), h.frameNw⟩, ⟨hgot.1.1, hgot.2⟩, trivial⟩ ?_
    have a01 : Apart (X.F - 8#64) 176 (gotAddr "free") 8 :=
      apart_of_not_inRange (by decide) (by decide) fun i hi ↦ h.gotF "free" (by simp [runtimeSyms]) i hi
    intro r r' b b' n n' hr hne h1 h2
    have hr2 : r' < 2 := (List.getElem?_eq_some_iff.mp h2).1
    have hr0 : r = 0 := by
      have := (List.getElem?_eq_some_iff.mp h1).1
      simp only [env, List.mem_cons, List.not_mem_nil, or_false] at hr
      simp only [env, Env.ofMachine, List.length_cons, List.length_nil] at this
      omega
    subst hr0
    cases h1
    rcases (show r' = 1 by omega) with rfl
    cases h2
    exact a01
  have hm0 : Match env b319S st.data := by
    have hm1 := match_ofMachine_ro (m := st.data) (regions := [(X.F - 8#64, 176), (gotAddr "free", 8)])
      (vars := fun _ ↦ 0) (ret := (Host.addrOf (kb + (54 + T.a))).toBitVec) (ro := [1]) (sregions := [176, 8])
      (known := [(.rsp, .ptr 0 8)]) (labels := []) (bounds := []) (aliases := [(.label "free@GOTPCREL", 1, 0)])
      ⟨rfl, rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial ⟨?_, trivial⟩
    · exact hm1.withKnownBytes (r := 1) (off := 0) (n := 8) (v := .label "free") fun i hi ↦ by
        show st.data.dmem.get? (gotAddr "free" + BitVec.ofNat 64 (0 + i)) =
          some (byteOf (Kraken.label! "free").toBitVec i)
        rw [Nat.zero_add]
        exact got_bytes hf.2.2.2.2.2 i hi
    · show reg st.data .rsp = X.F - 8#64 + BitVec.ofInt 64 8
      rw [hat.rsp, fb_add8]
    · show (Kraken.Labels.label! "free@GOTPCREL").toBitVec = gotAddr "free" + BitVec.ofInt 64 0
      rw [add_ofInt_zero]
      rfl
  have Ltcap : env.load 0 64 8 = BitVec.ofNat 64 X.tcap :=
    frame_load (o := 56) rfl rfl (h.wtcap.of_agree fun i hi ↦ hat.mem.frame _ (slot_in168 (by omega)))
  have Ltptr : env.load 0 72 8 = X.tptr := by
    rw [frame_load (o := 64) rfl rfl (h.wtptr.of_agree fun i hi ↦ hat.mem.frame _ (slot_in168 (by omega))),
      ofNat_toNat']
  have htc : X.tcap < 2 ^ 64 := lt_of_wordAt h.wtcap
  have Ec : (SBool.cmp .eq .W64 (.load 0 64 8) (.lit 0)).eval env = decide (X.tcap = 0) := by
    simp only [SBool.eval, Sym.eval]
    rw [Ltcap, eq_apply htc (by decide)]
  have hw := hT.w319
  unfold b319L at hw
  rw [wB319, Option.getD_some] at hw
  refine walk_then hp hw hwf ⟨trivial, rfl, trivial⟩ (by rw [hpc]) hm0 ⟨?_, ?_, trivial⟩
  · -- The tasks' capacity `0`: no `free`.
    refine fun st' ⟨hm', hc', hpc'⟩ ↦ .done _ ⟨hpc', ?_⟩
    have e : X.tcap = 0 := by
      have := hc'.1
      dsimp only at this
      rw [Ec] at this
      simpa using this
    have hd : st'.data.dmem = st.data.dmem := hm'.dmem_eq_ro hwf rfl
    refine ⟨⟨(hm'.regs .rsp _ rfl).trans (fb_add8 _), hm'.df.trans hat.df, ?_,
      ⟨σ1, (hf.congr hd).mono (fun _ h ↦ h) (fun _ h ↦ .inl h), ?_⟩, fun q hq ↦ hq⟩,
      (hm'.regs .rbx _ rfl).trans hat.rbx, (hm'.regs .r14 _ rfl).trans hat.r14⟩
    · rw [show BMem X m.dmem st'.data.dmem = BMem X m.dmem st.data.dmem by rw [hd]]
      exact hat.mem
    · simp [BCtx.liveAfter, e, hl1]
  · -- `free` of the tasks' block.
    refine fun st' ⟨hm', hc', hpc'⟩ ↦ ?_
    have e : X.tcap ≠ 0 := by
      have := hc'.1
      dsimp only at this
      rw [Ec] at this
      simpa using this
    have hs : ∀ q, ¬ InRange (X.F - 8#64) 8 q → st'.data.dmem.get? q = st.data.dmem.get? q := by
      refine get?_of_writes0 hm' hwf (fun w hw' ↦ ?_)
      change w ∈ [(⟨0, 0, 8, .retAddr⟩ : Write)] at hw'
      rw [List.mem_singleton] at hw'
      subst hw'
      refine ⟨rfl, fun b sz hb a h1 h2 ↦ ?_⟩
      cases hb
      exact inRange_of_toNat h1 h2
    have hpush : KeccakGkr.Frame rt σ1 σ1 (InRange (X.F - 8#64) 8) (fun _ ↦ False) st.data st'.data :=
      frame_of_same' hf (hm'.kept_ro hwf) hs (fun q hq ↦ h.scratch_not_own (h.ret_scratch hq) hf hat.freed)
        h.got_ret
    have hf' := (hf.trans hpush).mono (W' := X.W1 S m) (G' := X.Freed1)
      (fun q hq ↦ hq.elim id fun h' ↦ .inr (h.ret_scratch h')) (fun q hq ↦ hq.elim id fun h' ↦ h'.elim)
    have hrsp' : rspOf st'.data = X.F - 8#64 := (hm'.regs .rsp _ rfl).trans (add_ofInt_zero _)
    have hl : (X.tptr, 32 * X.tcap) ∈ X.live1 σ.live := by
      unfold BCtx.live1
      split
      · exact h.tLive e
      · exact List.mem_erase_of_ne (h.dt (by assumption) e) |>.mpr (h.tLive e)
    refine free_step hfree h hpc'.1 hrsp' (hm'.df.trans hat.df) ((hm'.regs .rbx _ rfl).trans hat.rbx)
      ((hm'.regs .r14 _ rfl).trans hat.r14) (BMem.of_push h hat.mem hs) ⟨σ1, hf', hl1⟩ hat.freed
      ((hm'.regs .rdi _ rfl).trans Ltptr) hl (fun q hq ↦ .inr ⟨e, hq⟩) fun st3 hpc3 hat3 ↦ .done _ ⟨?_, ?_⟩
    · exact hpc3.trans hpc'.2
    · have hl' : (X.live1 σ.live).erase (X.tptr, 32 * X.tcap) = X.liveAfter σ.live := by
        simp [BCtx.liveAfter, e]
      rw [hl'] at hat3
      exact hat3.mono (fun q hq ↦ hq.elim .inl fun h ↦ .inr ⟨e, h⟩) fun q hq ↦ hq

end

public section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {X : BCtx}

/-- **From a table's join to the next table's dispatch**: from `.LBB507_311`'s analogue with what
the step reads (`BHyp`), under `free`'s contract, the machine reaches the next table's first block,
RSP the frame, RBX the `RowSet`, R14 the parts; the frame's bytes as before, the TLS byte `0`, the
table's length `end` and chunks `len >> 14` to the last set (`BMem`); the runtime as the two `free`s
leave it, `dst`'s and the tasks' blocks given back (`BAt`). -/
theorem between_spec (hfree : FreeSpec rt S) {T : BTab} (hT : T.Ok) {K : Nat} (hp : Placed code K)
    (hH : X.H = T.H) {st : MachineState} (h : BHyp rt S σ X st.data)
    (hpc : st.pc = Host.addrOf (K + T.off)) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (K + T.nxt) ∧
      BAt rt S σ X st.data X.Freed (X.liveAfter σ.live) st'.data) st := by
  have hps : Placed T.seg (K + T.off) := Placed.infix hp hT.seg hT.segNe
  have hpl : Placed T.lseg (K + T.loff) := Placed.infix hp hT.lseg hT.lsegNe
  refine Eventually.bind (to317 hT hps hpl hH h (by rw [hpc, Nat.add_zero])) fun st1 h1 ↦
    Eventually.bind (b317_spec hfree hT hps hH h h1) fun st2 ⟨hpc2, h2⟩ ↦
      (b319_spec hfree hT hps h hpc2 h2).mono fun st3 ⟨hpc3, h3⟩ ↦ ⟨?_, h3⟩
  rw [hpc3, ← hT.nxt, Nat.add_assoc]

end

end
end ProverX64V3Clmul.Trace.Append
