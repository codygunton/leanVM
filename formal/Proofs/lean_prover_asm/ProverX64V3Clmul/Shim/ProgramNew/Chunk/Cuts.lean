module

public import ProverX64V3Clmul.Shim.ProgramNew.Kit

/-!
# `Program::new`'s blocks loop: the cuts of a block's map

A block of the stacked words (`.LBB188_137`, `chunk`) becomes a `BTreeMap<u64, Vec<u16>>`: for each
word, a nonzero one is a key whose `Vec<u16>` gets the word's index. The loop's cuts:

- `H` (`.LBB188_138`): between two words. RBP the next word's address (ghost `74`), RBX the map's
  root (`69`), `24(%rsp)` its height (`70`), `32(%rsp)` its length (`71`), `144(%rsp)` the block's
  end (`72`), `64(%rsp)` the word counter (`75`, 4 bytes); R13 the words left after the block
  (`67`), R15 the root's copy (`73`).
- `W` (`.LBB188_139 + 3`): a word left; the word is region `11` (8 bytes at ghost `74`, born:
  the stacked buffer was allocated since the entry, read-only), RAX the end, RCX the counter (`76`).
- `K` (`.LBB188_139 + 9`): the word, nonzero, in R14 (`78`), RBP past it, RCX and RDX the counter
  after and before (`76`, `77`): the insert's start; the empty map's `malloc(368)` returns to
  `.LBB188_150 + 4`.

The exit is `coll` (`Iface.lean`).
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Chunk

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Isa.ProgramNew

set_option Elab.async false

@[expose] public section

/-- The blocks loop's branches and their targets (`jumpTable code` on the loop's directives), as a
literal (rule 19). -/
def jt : List (Nat × Nat) :=
  [(label_139Offset + 2, label_227Offset), (label_139Offset + 8, label_139Offset),
    (label_139Offset + 13, label_150Offset), (label_144Offset + 2, label_147Offset),
    (label_144Offset + 9, label_144Offset), (label_144Offset + 12, label_223Offset),
    (label_144Offset + 13, label_148Offset), (label_148Offset + 2, label_152Offset),
    (label_148Offset + 4, label_143Offset), (label_150Offset + 5, label_329Offset),
    (label_150Offset + 19, label_224Offset), (label_152Offset + 4, label_155Offset),
    (label_152Offset + 8, label_158Offset), (label_152Offset + 11, label_163Offset),
    (label_155Offset + 2, label_157Offset), (label_157Offset + 11, label_168Offset),
    (label_158Offset + 1, label_161Offset), (label_158Offset + 3, label_162Offset),
    (label_158Offset + 8, label_163Offset), (label_161Offset + 3, label_163Offset),
    (label_163Offset + 5, label_329Offset), (label_163Offset + 20, label_342Offset),
    (label_163Offset + 52, label_167Offset), (label_168Offset + 4, label_216Offset),
    (label_168Offset + 10, label_217Offset), (label_171Offset + 3, label_330Offset),
    (label_171Offset + 8, label_175Offset), (label_171Offset + 11, label_177Offset),
    (label_171Offset + 64, label_178Offset), (label_175Offset + 5, label_187Offset),
    (label_175Offset + 9, label_193Offset), (label_178Offset + 8, label_190Offset),
    (label_178Offset + 14, label_183Offset), (label_181Offset + 8, label_181Offset),
    (label_183Offset + 4, label_184Offset), (label_185Offset + 18, label_185Offset),
    (label_184Offset + 2, label_214Offset), (label_187Offset + 2, label_191Offset),
    (label_187Offset + 4, label_192Offset), (label_187Offset + 9, label_193Offset),
    (label_190Offset + 3, label_214Offset), (label_191Offset + 4, label_193Offset),
    (label_193Offset + 5, label_334Offset), (label_193Offset + 21, label_331Offset),
    (label_193Offset + 50, label_332Offset), (label_193Offset + 54, label_335Offset),
    (label_193Offset + 66, label_199Offset), (label_193Offset + 71, label_202Offset),
    (label_200Offset + 19, label_200Offset), (label_200Offset + 23, label_203Offset),
    (label_202Offset + 6, label_202Offset), (label_203Offset + 10, label_205Offset),
    (label_203Offset + 44, label_206Offset), (label_206Offset + 12, label_213Offset),
    (label_206Offset + 16, label_211Offset), (label_209Offset + 7, label_209Offset),
    (label_211Offset + 3, label_213Offset), (label_212Offset + 18, label_212Offset),
    (label_214Offset + 4, label_222Offset), (label_214Offset + 14, label_171Offset),
    (label_214Offset + 15, label_218Offset), (label_216Offset + 3, label_223Offset),
    (label_218Offset + 6, label_343Offset), (label_218Offset + 17, label_344Offset),
    (label_218Offset + 21, label_345Offset), (label_218Offset + 40, label_224Offset),
    (label_224Offset + 6, label_226Offset), (label_226Offset + 6, label_138Offset)]

/-- The loop's words: the blocks loop's, the map's height, length and the block's end, the word
counter (4 bytes). -/
def loopW : List Write :=
  chunkW ++ [slotW 32 (.var 71), slotW 144 (.var 72), ⟨0, slot 64, 4, .var 75⟩]

/-- **Between two words** (`.LBB188_138`). -/
def H : Cut2 :=
  mk label_138Offset [(.rbx, .var 69), (.r13, .var 67), (.rbp, .var 74), (.r15, .var 73)] loopW

/-- **A word left** (`.LBB188_139 + 3`): the word, region `11`. -/
def W : Cut2 :=
  mk (label_139Offset + 3) [(.rax, .var 72), (.rcx, .var 76), (.rbx, .var 69), (.r13, .var 67),
    (.rbp, .ptr 11 0), (.r15, .var 73)] loopW (extra := [(74, 8)]) (ro := [11]) (born := [11])

/-- **A key** (`.LBB188_139 + 9`): the nonzero word in R14. -/
def K : Cut2 :=
  mk (label_139Offset + 9) [(.rcx, .var 76), (.rdx, .var 77), (.r14, .var 78), (.rbx, .var 69),
    (.r13, .var 67), (.rbp, .var 74), (.r15, .var 73)] loopW (ret := label_150Offset + 4)

/-- The loop's cuts' directives. -/
def cuts : List Nat := [label_138Offset, label_139Offset + 3, label_139Offset + 9, label_227Offset]

end

end ProverX64V3Clmul.Shim.ProgramNew.Chunk
