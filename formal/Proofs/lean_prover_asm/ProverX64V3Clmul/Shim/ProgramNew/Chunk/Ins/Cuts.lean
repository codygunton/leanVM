module

public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Cuts

/-!
# A key's insert: the cuts

From `K` (`Chunk.Cuts`), the insert of the word `g 78` into block `cj`'s map (`BTreeMap::entry`,
then `Vec<u16>::push` of the word's index `g 77`). Region `11` is the node at hand (born); the
frame's words are the loop's (`loopW`), the word's index at `288(%rsp)` and R15's at `88(%rsp)`
(`insW`).

- `M0` (`.LBB188_150 + 4`): the empty map's `malloc(368)` returned, RAX (`81`);
  `MB` (`+ 6`): the new root, region `11`.
- `DL`, `DI` (`.LBB188_143`): the descent at a leaf (`368` bytes) or an internal node (`464`); RAX
  the height left (`83`). A walk from one knows the node's length (`Match.withKnownBytes`).
- `LI` (`.LBB188_152`): a leaf's insert at index `79`, the leaf's length `85`. A non-full leaf's
  insert calls `memmove`, which returns to `.LBB188_155 + 13`; a full one's `malloc(368)`, which
  returns to `.LBB188_163 + 4`.
- `LM1 i`, `LM2 i` (`.LBB188_155 + 13`, `+ 22`): the leaf's keys, then its values, moved up from `i`;
  R13 `i`, R12 the keys' bytes moved (`84`), R15 the length (`85`).
- `SA i` (`.LBB188_163 + 4`): a full leaf split for a key at `i`: `malloc(368)` returned (RAX `81`).
- `PG` (`.LBB188_224`): the key's entry, its `Vec<u16>` to push (region `11`); `grow_one`
  returns to `.LBB188_226`.
- `PA` (`.LBB188_226`): the `Vec` with room: region `11` the `Vec`'s 24 bytes (`85`), R14 its
  length (`86`). `PB`, the same directive: `PA` and region `12`, the slot (`87`, 2 bytes, born; the
  buffer's address plus `2` lengths, an alias).
- `ST` (`.LBB188_329`): `handle_alloc_error(8, 368)`.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Isa.ProgramNew

set_option Elab.async false

@[expose] public section

/-- The insert's frame words: the loop's, the word's index, R15's. -/
def insW : List Write := loopW ++ [slotW 288 (.var 77), slotW 88 (.var 73)]

/-- The registers the loop keeps. -/
def keepR : List (Reg64 × Sym) := [(.rbx, .var 69), (.r13, .var 67), (.rbp, .var 74)]

/-- `malloc(368)` returned, for the empty map. -/
def M0 : Cut2 :=
  mk (label_150Offset + 4) ((.rax, .var 81) :: (.r14, .var 78) :: keepR) insW

/-- The empty map's new root, region `11`. -/
def MB : Cut2 :=
  mk (label_150Offset + 6) ((.rax, .ptr 11 0) :: (.r14, .var 78) :: keepR) insW
    (extra := [(81, 368)]) (born := [11])

/-- **The descent** at a node of `sz` bytes (`.LBB188_143`): RDI the node (region `11`, born, at
`80`), RAX the height left (`83`). A walk from it knows the node's length (`withKnownBytes`). -/
def D (sz : Nat) : Cut2 :=
  mk label_143Offset ((.rdi, .ptr 11 0) :: (.rax, .var 83) :: (.r14, .var 78) :: keepR) insW
    (extra := [(80, sz)]) (born := [11])

/-- The descent at a leaf. -/
def DL : Cut2 := D 368
/-- The descent at an internal node. -/
def DI : Cut2 := D 464

/-- **A leaf's insert** (`.LBB188_152`): the leaf (region `11`), the key's index `79` (R10), the
leaf's length `85` (R15), its keys' address (R8). -/
def LI : Cut2 :=
  mk label_152Offset [(.rdi, .ptr 11 0), (.r10, .var 79), (.r15, .var 85), (.r8, .ptr 11 8),
    (.r14, .var 78), (.rbx, .var 69), (.r13, .var 67), (.rbp, .var 74)] insW
    (extra := [(80, 368)]) (born := [11])

/-- A leaf's insert at `i`: the node at `40(%rsp)`, R13's at `48(%rsp)`. -/
def lmW : List Write := insW ++ [slotW 40 (.ptr 11 0), slotW 48 (.var 67)]

/-- The leaf's keys moved up from `i`. -/
def LM1 (i : Nat) : Cut2 :=
  mk (label_155Offset + 13) [(.r13, .lit i), (.r12, .var 84), (.r15, .var 85), (.r14, .var 78),
    (.rbx, .var 69), (.rbp, .var 74)] lmW (extra := [(80, 368)]) (born := [11])
    (ret := label_155Offset + 22)

/-- The leaf's values moved up from `i`. -/
def LM2 (i : Nat) : Cut2 :=
  mk (label_155Offset + 22) [(.r13, .lit i), (.r12, .var 84), (.r15, .var 85), (.r14, .var 78),
    (.rbx, .var 69), (.rbp, .var 74)] lmW (extra := [(80, 368)]) (born := [11])

/-- A full leaf split for a key at `i`: the middle (R15), whether the key goes right
(`112(%rsp)`, 4 bytes), its index in its half (`72(%rsp)`), the keys' address (`56(%rsp)`). -/
def splitW (i : Nat) : List Write :=
  lmW ++ [slotW 72 (.lit (if i < 5 then i else if i = 5 then 5 else if i = 6 then 0 else i - 7)),
    slotW 56 (.ptr 11 8),
    ⟨0, slot 112, 4, .lit (if i ≤ 5 then 0 else 1)⟩]

/-- `malloc(368)` returned, for the full leaf's split at `i`. -/
def SA (i : Nat) : Cut2 :=
  mk (label_163Offset + 4) [(.rax, .var 81), (.r15, .lit (if i < 5 then 4 else if i ≤ 6 then 5 else 6)),
    (.r14, .var 78), (.rbx, .var 69), (.rbp, .var 74)] (splitW i) (extra := [(80, 368)]) (born := [11])

/-- The push's frame words. -/
def pW : List Write := loopW ++ [slotW 288 (.var 77)]

/-- The key's entry's address less `96`, as the code computes it from the node (RDI) and the index
(R10): `node + 8 (3 i)`. -/
def entS : Sym :=
  .bin .add .W64 (.var 80) (.bin .mul .W64 (.bin .add .W64 (.var 79) (.bin .mul .W64 (.var 79) (.lit 2)))
    (.lit 8))

/-- **The key's entry** (`.LBB188_224`): RDI the node (`80`), R10 the index (`79`), region `11` the
entry's `Vec<u16>` (24 bytes at `85`, born, `entS + 96`); `grow_one` returns to `.LBB188_226`. -/
def PG : Cut2 :=
  mk label_224Offset [(.rdi, .var 80), (.r10, .var 79), (.r15, .var 73), (.rbx, .var 69),
    (.r13, .var 67), (.rbp, .var 74)] pW (extra := [(85, 24)]) (born := [11])
    (aliases := [(entS, 11, -96)]) (ret := label_226Offset)

/-- The `Vec`'s slot: its buffer plus `2` lengths. -/
def slotS : Sym := .bin .add .W64 (.load 11 8 8) (.bin .mul .W64 (.var 86) (.lit 2))

/-- The registers at the push: R12 the entry (`entS + 96`), R14 its length (`86`), the loop's. -/
def pR : List (Reg64 × Sym) :=
  [(.r12, .bin .add .W64 entS (.lit 96)), (.r14, .var 86), (.r15, .var 73), (.rbx, .var 69),
    (.r13, .var 67), (.rbp, .var 74)]

/-- **The `Vec` with room** (`.LBB188_226`, as `grow_one` returns or the `Vec` had room): region
`11` the entry's `Vec`, R14 its length. -/
def PA : Cut2 :=
  mk label_226Offset pR pW (extra := [(85, 24)]) (born := [11]) (aliases := [(entS, 11, -96)])

/-- **The push** (`.LBB188_226`, `PA` with the slot): region `12` the slot (2 bytes at `87`,
born). -/
def PB : Cut2 :=
  mk label_226Offset pR pW (extra := [(85, 24), (87, 2)])
    (born := [11, 12]) (aliases := [(entS, 11, -96), (slotS, 12, 0)])

/-- `RawVec<u16>::grow_one`, the `verifier` crate's copy. -/
def pnGrowOneSym : Label :=
  "_RNvMs4_NtCsgFX3jaOk65H_5alloc7raw_vecINtB5_6RawVectE8grow_oneCs2L9M1WNSt1a_8verifier"

/-- `handle_alloc_error(8, 368)`. -/
def stopAt : Nat := label_329Offset

/-- The insert's cuts' directives. -/
def cuts : List Nat :=
  [label_138Offset, label_150Offset + 4, label_150Offset + 6, label_143Offset, label_152Offset,
    label_155Offset + 13,
    label_155Offset + 22, label_163Offset + 4, label_224Offset, label_226Offset,
    label_329Offset]

end

end ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins
