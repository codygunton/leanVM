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
- `DL`, `DLF`, `DI`, `DIF` (`.LBB188_143`): the descent at a leaf (`368` bytes), a full leaf, an
  internal node (`464`), a full internal node; RAX the height left (`83`). A walk from one knows the
  node's length (`Match.withKnownBytes`). A non-full leaf's insert calls `memmove`, which returns to
  `.LBB188_155 + 13`; a full one's `malloc(368)`, which returns to `.LBB188_163 + 4`.
- `LM1 i`, `LM2 i` (`.LBB188_155 + 13`, `+ 22`): the leaf's keys, then its values, moved up from `i`;
  R13 `i`, R12 the keys' bytes moved (`84`), R15 the length (`85`).
- `SA i` (`.LBB188_163 + 4`): a full leaf split for a key at `i`: `malloc(368)` returned (RAX `81`).
- `PG i sz` (`.LBB188_224`): the key's entry `i` of the node (`sz` bytes), its `Vec<u16>` to push;
  `grow_one` returns to `.LBB188_226`.
- `PB` (`.LBB188_226`): the push: region `11` the `Vec`'s 24 bytes (`85`), region `12` its slot
  (`87`, 2 bytes, born; the buffer's address plus `2` lengths, an alias), R14 its length (`86`).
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

/-- The descent at a node of `sz` bytes, its walks' calls returning to `ret`. -/
def D (sz ret : Nat) : Cut2 :=
  mk label_143Offset ((.rdi, .ptr 11 0) :: (.rax, .var 83) :: (.r14, .var 78) :: keepR) insW
    (extra := [(80, sz)]) (born := [11]) (ret := ret)

/-- The descent at a leaf. -/
def DL : Cut2 := D 368 (label_155Offset + 13)
/-- The descent at a full leaf. -/
def DLF : Cut2 := D 368 (label_163Offset + 4)
/-- The descent at an internal node. -/
def DI : Cut2 := D 464 (label_155Offset + 13)
/-- The descent at a full internal node. -/
def DIF : Cut2 := D 464 (label_163Offset + 4)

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

/-- The key's entry `i` of the node of `sz` bytes; `grow_one` returns to `.LBB188_226`. -/
def PG (i sz : Nat) : Cut2 :=
  mk label_224Offset [(.rdi, .ptr 11 0), (.r10, .lit i), (.r15, .var 73), (.rbx, .var 69),
    (.r13, .var 67), (.rbp, .var 74)] pW (extra := [(80, sz)]) (born := [11])
    (ret := label_226Offset)

/-- The push: the `Vec`'s 24 bytes, its slot. -/
def PB : Cut2 :=
  mk label_226Offset [(.r12, .ptr 11 0), (.r14, .var 86), (.r15, .var 73), (.rbx, .var 69),
    (.r13, .var 67), (.rbp, .var 74)] pW (extra := [(85, 24), (87, 2)]) (born := [11, 12])
    (aliases := [(.bin .add .W64 (.load 11 8 8) (.bin .mul .W64 (.var 86) (.lit 2)), 12, 0)])

/-- `handle_alloc_error(8, 368)`. -/
def stopAt : Nat := label_329Offset

/-- The insert's cuts' directives. -/
def cuts : List Nat :=
  [label_138Offset, label_150Offset + 4, label_150Offset + 6, label_143Offset, label_155Offset + 13,
    label_155Offset + 22, label_163Offset + 4, label_224Offset, label_226Offset,
    label_329Offset]

end

end ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins
