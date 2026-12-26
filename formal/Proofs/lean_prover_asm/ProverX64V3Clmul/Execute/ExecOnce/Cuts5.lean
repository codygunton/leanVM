module

public import ProverX64V3Clmul.Execute.ExecOnce.Cuts4

/-!
# `execute_once` (x86-64): the cuts of a part's names and ids (492 to 852)

A part (`ExecOnce.Cuts4`, `lp79`) numbers its names' streams globally (`Plan::new`, `execute.rs`):
for each name `(s, count)`, FxHash of `s` (`write(s)`, then `write_u8(0xff)`), a lookup in
`stream_of` (a `hashbrown` table: 16 control bytes a group, a 24-byte bucket `(ptr, len, id)` below
the control bytes), on a miss the witness's entry named `s` (`bcmp`), a new `Stream` pushed onto
`streams` and a `0` onto `pops`, the insert; then `pops[id] += count` and the global id pushed. Then
the part's ids go into `hint_streams`, each through the global ids (`u32::MAX` kept), and the part's
buffers are freed.

The windows (region `12` on, run P1m to P1s, `explore-execonce-p1{m,n,o,p,q,r,s}.txt`) are each a cut's
own, its ghost the edge's (`σ` in `ExecOnce.Walks5`). The cuts:

- the ids (800 to 852): `c800` (`.LExecuteExecuteOnce_122`), `reserve`'s return `c879`, the loop
  `c823` (`.LExecuteExecuteOnce_127`, the id's slot), `c831` (the global id's slot), `c817`
  (`.LExecuteExecuteOnce_126`, `hint_streams`' slot), `c835`, `c841` and `c849` (the frees), `c852`
  (the next part, to `lp79` or the drop `c893`);
- the names (595 to 789): `nm82` (`.LExecuteExecuteOnce_82`, the name), the hash `h647`
  (`.LExecuteExecuteOnce_87`, two bytes a step), `h662` (the odd byte), `h670` (the finish); the
  lookup's probe `p525` (`.LExecuteExecuteOnce_92`, the group), its matches `b537`
  (`.LExecuteExecuteOnce_94`), the bucket `c543`, `bcmp`'s return `c551`; the hit `c586`
  (`.LExecuteExecuteOnce_115`: `pops[id]` and the global id's slot); the part done `c789`
  (`.LExecuteExecuteOnce_120`);
- the miss (612 to 786): `c612` (`.LExecuteExecuteOnce_100`), `reserve_rehash`'s return `c781`, the
  witness's entries `c625` (`.LExecuteExecuteOnce_104`) and `bcmp`'s return `c632`, no entries
  `c687`, `grow_one`'s returns `c695` (`streams`) and `c715` (`pops`), the new `Stream` `c697`, the
  new count and the insert's group `c718`, the insert's free slot `c730` (`.LExecuteExecuteOnce_113`)
  and its byte `c735`, the insert's probe `c767` (`.LExecuteExecuteOnce_117`), group `0` `c782`
  (`.LExecuteExecuteOnce_119`) and its byte `c786`, the insert's writes: the slot's control byte `c744`, its
  mirror and the bucket `c745` (two cuts, as from slot 16 on the mirror is the slot itself).

The windows of the function's blocks (the parts, the names, the ids, `streams`, `pops`, `stream_of`'s
table) are born: `malloc` may have handed out bytes the runtime owned at the entry. The witness's entries and
the names' bytes are the caller's, not born. `stream_of`'s group is a block's once it has an entry (`p525`
on), the static empty group before (`p525s`).

`reserve_rehash` moves the table, so the insert's cuts drop the caches of its control bytes, mask and
growth (frame `80`, `184`, `720`), and the saved `pops` length (`728`); the code reloads them first.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- Both orders of `a + b`. -/
def both (a b : Sym) (r : Nat) : List (Sym × Nat × Int) :=
  [(.bin .add .W64 a b, r, 0), (.bin .add .W64 b a, r, 0)]

/-- The part's words past 492 with the global ids' buffer (ghost 72) at 72. -/
def w800 : List Write := upd lpWs (partW ++ [⟨0, 72, 8, .var 72⟩])

def r800 : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.r14, addc (.var 55) 56), (.rbp, .var 61), (.rbx, fxK)]

/-- `.LExecuteExecuteOnce_122` (800): the part's ids into `hint_streams`; R13 the global ids' length
(ghost 74). -/
def c800 : Cut2 where
  i := 800
  ret := 879
  rs := rs2
  regs := r800 ++ [(.r13, .var 74)]
  words := w800
  bounds := frameAl
  labels := labels2
  ro := ro2
  dirty := lim0

/-- After `reserve` (879): `hint_streams`' capacity and buffer its results (69, 70). -/
def c879 : Cut2 := { c800 with i := 879, ret := 0 }

def r823 : List (Reg64 × Sym) :=
  r800 ++ [(.r13, .var 74), (.rax, .var 110), (.rdx, .var 111), (.r12, .var 112), (.r15, .var 70)]

/-- `.LExecuteExecuteOnce_127` (823): id `rax / 4` (region 12, the ids' slot, ghost 113). -/
def c823 : Cut2 where
  i := 823
  ret := 3376
  rs := rs2 ++ [(113, 4)]
  regs := r823
  words := w800
  bounds := frameAl
  aliases := both (.var 88) (.var 110) 12
  labels := labels2
  ro := ro2 ++ [12]
  dirty := lim0
  born := [12]

/-- 831: the global id `rdi` (ghost 114), its slot (region 12, ghost 118). -/
def c831 : Cut2 where
  i := 831
  rs := rs2 ++ [(118, 4)]
  regs := r823 ++ [(.rdi, .var 114)]
  words := w800
  bounds := frameAl
  aliases := both (.var 72) (.bin .mul .W64 (.var 114) (.lit 4)) 12
  labels := labels2
  ro := ro2 ++ [12]
  dirty := lim0
  born := [12]

/-- `.LExecuteExecuteOnce_126` (817): the id to push (ghost 115), `hint_streams`' slot (region 12,
ghost 119). -/
def c817 : Cut2 where
  i := 817
  rs := rs2 ++ [(119, 4)]
  regs := r823 ++ [(.rcx, .var 115)]
  words := w800
  bounds := frameAl
  aliases := both (.var 70) (.bin .mul .W64 (.var 112) (.lit 4)) 12
  labels := labels2
  ro := ro2
  dirty := lim0
  born := [12]

/-- `.LExecuteExecuteOnce_130` (835): the part's ids pushed, R12 `hint_streams`' length (112). -/
def c835 : Cut2 where
  i := 835
  ret := 841
  rs := rs2
  regs := r800 ++ [(.r12, .var 112), (.r15, .var 70)]
  words := w800
  bounds := frameAl
  labels := labels2
  ro := ro2
  dirty := lim0

def c841 : Cut2 := { c835 with i := 841, ret := 849 }

/-- `.LExecuteExecuteOnce_134` (849): the part done. -/
def c849 : Cut2 where
  i := 849
  rs := rs2
  regs := r800 ++ [(.r12, .var 66), (.r15, .var 70), (.r13, nS)]
  words := w800
  bounds := frameAl
  labels := labels2
  ro := ro2
  dirty := lim0

/-- 852: the next part (region 12, ghost 117). -/
def c852 : Cut2 where
  i := 852
  rs := rs2 ++ [(117, 56)]
  regs := [(.rsp, .ptr 0 8), (.r14, .var 117), (.rbp, .var 61), (.rbx, fxK), (.r12, .var 66),
    (.r15, .var 70), (.r13, nS)]
  words := w800
  bounds := frameAl
  aliases := [(.var 117, 12, 0)]
  labels := labels2
  ro := ro2 ++ [12]
  dirty := lim0
  born := [12]

/-- `.LExecuteExecuteOnce_82` (595): name `r9` (region 12, ghost 73, 24 bytes), the global ids so
far (74), the names' end (120). -/
def w595 : List Write :=
  (upd c514.words [⟨0, 72, 8, .var 72⟩, ⟨0, 584, 8, .var 120⟩]).filter fun w => !(w.r == 0 && w.off == 184)

def r595 : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.r9, .var 73), (.rbp, .var 61), (.r12, .var 74), (.r8, .var 63), (.rbx, fxK)]

def nm82 : Cut2 where
  i := 595
  rs := rs2 ++ [(73, 24)]
  regs := r595
  words := w595
  bounds := frameAl
  aliases := [(.var 73, 12, 0)]
  labels := labels2
  ro := ro2 ++ [12]
  dirty := lim0
  born := [12]

def w647 : List Write := upd w595 [⟨0, 40, 8, .var 96⟩, ⟨0, 728, 8, .var 61⟩]

/-- `.LExecuteExecuteOnce_87` (647): the hash's loop, two bytes at RCX (region 13, ghost 91), the
state RDX (92), RSI the pairs' bytes left (93), R15 the name's length (94). -/
def h647 : Cut2 where
  i := 647
  rs := rs2 ++ [(73, 24), (91, 2)]
  regs := r595 ++ [(.rcx, .var 91), (.rdx, .var 92), (.rsi, .var 93), (.r15, .var 94)]
  words := w647
  bounds := frameAl
  aliases := [(.var 73, 12, 0), (.var 91, 13, 0)]
  labels := labels2
  ro := ro2 ++ [12, 13]
  dirty := lim0
  born := [12]

/-- `.LExecuteExecuteOnce_89` (662): the last byte (region 13, ghost 95). -/
def h662 : Cut2 where
  i := 662
  rs := rs2 ++ [(73, 24), (95, 1)]
  regs := r595 ++ [(.rcx, .var 95), (.rdx, .var 92), (.r15, .var 94)]
  words := w647
  bounds := frameAl
  aliases := [(.var 73, 12, 0), (.var 95, 13, 0)]
  labels := labels2
  ro := ro2 ++ [12, 13]
  dirty := lim0
  born := [12]

/-- `.LExecuteExecuteOnce_91` (670): the hash's state (92) before the finish. -/
def h670 : Cut2 where
  i := 670
  rs := rs2 ++ [(73, 24)]
  regs := r595 ++ [(.rdx, .var 92), (.r15, .var 94)]
  words := w647
  bounds := frameAl
  aliases := [(.var 73, 12, 0)]
  labels := labels2
  ro := ro2 ++ [12]
  dirty := lim0
  born := [12]

/-- `h2`, the hash's top seven bits. -/
def h2S : Sym := .bin .shr .W64 (.var 99) (.lit 57)

/-- `h2`'s byte. -/
def h2B : Sym := .un .trunc .W8 (.un .trunc .W32 h2S)

/-- `x` and `x << k`. -/
def dupS (x : Sym) (k : Nat) : Sym := .bin .or .W64 x (.bin .shl .W64 x (.lit k))

/-- `h2` in every byte of XMM1 (`vmovd`, `vpbroadcastb`), as the executor forms it (run P1s). -/
def h2Lanes : List Sym := [dupS (dupS (dupS h2B 8) 16) 32, dupS (dupS (dupS h2B 8) 16) 32]

def w525 : List Write :=
  upd w647 [⟨0, 432, 8, h2S⟩, ⟨0, 32, 8, .var 121⟩, ⟨0, 64, 8, .var 123⟩]

def r525 : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.rcx, .var 62), (.r8, .var 63), (.rdx, .var 98), (.r13, .var 99),
    (.r15, .var 94), (.r12, .var 74)]

/-- `.LExecuteExecuteOnce_92` (525): the lookup's probe at position R14 (ghost 97), stride RDX (98),
the hash R13 (99); the group (region 12, ghost 124, 16 bytes at `ctrl + (pos & mask)`). -/
def p525 : Cut2 where
  i := 525
  rs := rs2 ++ [(124, 16)]
  regs := r525 ++ [(.r14, .var 97)]
  vregs := [(.mm1, h2Lanes)]
  words := w525
  bounds := frameAl
  aliases := both (.var 62) (.bin .and .W64 (.var 97) (.var 63)) 12
  labels := labels2
  ro := ro2 ++ [12]
  dirty := lim0
  born := [12]

/-- `p525` over the static empty group: `stream_of` empty, no block of its own, so the group is no born
region. Its first group has a free slot, so the probe ends there (`c612`). -/
def p525s : Cut2 := { p525 with born := [] }

def w537 : List Write :=
  upd w525 ([⟨0, 184, 8, .var 63⟩, ⟨0, 456, 8, .var 74⟩, ⟨0, 800, 8, .var 98⟩,
    ⟨0, 1464, 8, .var 133⟩, ⟨0, 1472, 8, .var 134⟩] ++
    (h2Lanes.zipIdx.map fun (v, j) => (⟨0, 1480 + 8 * j, 8, v⟩ : Write)))

/-- `.LExecuteExecuteOnce_94` (537): the group's matches left (RBP, ghost 125), R14 the masked
position (126). -/
def b537 : Cut2 where
  i := 537
  rs := rs2 ++ [(124, 16)]
  regs := r525 ++ [(.r14, .var 126), (.rbp, .var 125)]
  words := w537
  bounds := frameAl
  aliases := both (.var 62) (.var 126) 12
  labels := labels2
  ro := ro2 ++ [12]
  dirty := lim0
  born := [12]

def bktE : Sym := .bin .add .W64 (.var 62) (.bin .mul .W64 (.var 127) (.lit 8))

/-- 543: the match's bucket (region 13, ghost 128, 24 bytes ending at `ctrl + 8 rax`, ghost 127). -/
def c543 : Cut2 where
  i := 543
  ret := 551
  rs := rs2 ++ [(124, 16), (128, 24)]
  regs := r525 ++ [(.r14, .var 126), (.rbp, .var 125), (.rax, .var 127)]
  words := w537
  bounds := frameAl
  aliases := both (.var 62) (.var 126) 12 ++ [(bktE, 13, 24),
    (.bin .add .W64 (.bin .mul .W64 (.var 127) (.lit 8)) (.var 62), 13, 24)]
  labels := labels2
  ro := ro2 ++ [12, 13]
  dirty := lim0
  born := [12, 13]

/-- After `bcmp` (551): its result (ghost 129). -/
def c551 : Cut2 where
  i := 551
  ret := 3315
  rs := rs2 ++ [(124, 16), (128, 24)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 129), (.rbx, bktE), (.r12, .var 62), (.rbp, .var 125),
    (.r14, .var 126), (.r13, .var 99), (.r15, .var 94)]
  words := w537
  bounds := frameAl
  aliases := both (.var 62) (.var 126) 12 ++ [(bktE, 13, 24),
    (.bin .add .W64 (.bin .mul .W64 (.var 127) (.lit 8)) (.var 62), 13, 24)]
  labels := labels2
  ro := ro2 ++ [12, 13]
  dirty := lim0
  born := [12, 13]

/-- `.LExecuteExecuteOnce_115` (586): the name's stream RDI (ghost 130): its pops' count (region 12,
ghost 131) and the global id's slot (region 13, ghost 132). -/
def c586 : Cut2 where
  i := 586
  rs := rs2 ++ [(131, 8), (132, 4)]
  regs := [(.rsp, .ptr 0 8), (.rdi, .var 130), (.rax, .var 162), (.rbp, .var 61), (.r8, .var 63),
    (.r12, .var 74), (.r9, .var 121), (.rbx, fxK)]
  words := w525.filter fun w => !(w.r == 0 && w.off == 728)
  bounds := frameAl
  aliases := both (.var 60) (.bin .mul .W64 (.var 130) (.lit 8)) 12 ++
    both (.var 72) (.bin .mul .W64 (.var 74) (.lit 4)) 13
  labels := labels2
  ro := ro2
  dirty := lim0
  born := [12, 13]

/-- `.LExecuteExecuteOnce_120` (789): the part's names done. -/
def c789 : Cut2 where
  i := 789
  ret := 800
  rs := rs2
  regs := [(.rsp, .ptr 0 8), (.r12, .var 74), (.r8, .var 63), (.rbp, .var 61), (.rbx, fxK)]
  words := w525.filter fun w => !(w.r == 0 && w.off == 728)
  bounds := frameAl
  labels := labels2
  ro := ro2
  dirty := lim0

/-- The insert path's words: the caches of `ctrl` (80), the growth (720) and the mask (184) dropped
(`reserve_rehash` moves the table; the code reloads them before their use). -/
def wIns : List Write := w525.filter fun w => !(w.r == 0 && [80, 184, 720].contains w.off)

def rIns : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.r15, .var 94), (.r13, .var 99), (.r12, .var 74)]

/-- `.LExecuteExecuteOnce_100` (612): the name not in `stream_of`; the growth's cache (720) still holds. -/
def c612 : Cut2 where
  i := 612
  ret := 781
  rs := rs2
  regs := rIns
  words := ⟨0, 720, 8, .var 64⟩ :: wIns
  bounds := frameAl
  labels := labels2
  ro := ro2
  dirty := lim0

/-- After `reserve_rehash` (781): the table's four words its results (62 to 65). -/
def c781 : Cut2 := { c612 with i := 781, ret := 0, words := wIns }

/-- `.LExecuteExecuteOnce_104` (625): the witness's entry R14 (region 12, ghost 135, 48 bytes), RBP
the bytes left (136). -/
def c625 : Cut2 where
  i := 625
  ret := 632
  rs := rs2 ++ [(135, 48)]
  regs := rIns ++ [(.r14, .var 135), (.rbp, .var 136)]
  words := wIns
  bounds := frameAl
  aliases := [(.var 135, 12, 0)]
  labels := labels2
  ro := ro2 ++ [12]
  dirty := lim0

/-- After `bcmp` (632): its result (137). -/
def c632 : Cut2 where
  i := 632
  ret := 695
  rs := rs2 ++ [(135, 48)]
  regs := rIns ++ [(.r14, .var 135), (.rbp, .var 136), (.rax, .var 137)]
  words := wIns
  bounds := frameAl
  aliases := [(.var 135, 12, 0)]
  labels := labels2
  ro := ro2 ++ [12]
  dirty := lim0

/-- `.LExecuteExecuteOnce_107` (687): no entries. -/
def c687 : Cut2 where
  i := 687
  ret := 695
  rs := rs2
  regs := rIns
  words := wIns
  bounds := frameAl
  labels := labels2
  ro := ro2
  dirty := lim0

/-- After `grow_one` (695) and `.LExecuteExecuteOnce_110` (697): the entries' pointer RBP (139) and
length R14 (138). -/
def c695 : Cut2 where
  i := 695
  rs := rs2
  regs := rIns ++ [(.rbp, .var 139), (.r14, .var 138)]
  words := wIns.filter fun w => !(w.r == 0 && w.off == 712)
  bounds := frameAl
  labels := labels2
  ro := ro2
  dirty := lim0

def strA : Sym :=
  .bin .add .W64 (.var 57) (.bin .mul .W64 (.bin .add .W64 (.var 58) (.bin .mul .W64 (.var 58) (.lit 4))) (.lit 8))

/-- 697: the new `Stream`'s slot (region 12, ghost 140, 40 bytes). -/
def c697 : Cut2 where
  i := 697
  ret := 715
  rs := rs2 ++ [(140, 40)]
  regs := rIns ++ [(.rbp, .var 139), (.r14, .var 138)]
  words := wIns
  bounds := frameAl
  aliases := [(strA, 12, 0), (.bin .add .W64 (.bin .mul .W64 (.bin .add .W64 (.var 58) (.bin .mul .W64 (.var 58) (.lit 4))) (.lit 8)) (.var 57), 12, 0)]
  labels := labels2
  ro := ro2
  dirty := lim0
  born := [12]

/-- `.LExecuteExecuteOnce_112` (715): the pops' new slot (region 12, ghost 141) and the insert's
first group (region 13, ghost 142). -/
def c715 : Cut2 where
  i := 715
  rs := rs2
  regs := rIns ++ [(.rbp, .var 61)]
  words := wIns.filter fun w => !(w.r == 0 && w.off == 16)
  bounds := frameAl
  labels := labels2
  ro := ro2
  dirty := lim0

def c718 : Cut2 where
  i := 718
  rs := rs2 ++ [(141, 8), (142, 16)]
  regs := rIns ++ [(.rbp, .var 61), (.rax, .var 60)]
  words := wIns
  bounds := frameAl
  aliases := both (.var 60) (.bin .mul .W64 (.var 61) (.lit 8)) 12 ++
    both (.var 62) (.bin .and .W64 (.var 99) (.var 63)) 13
  labels := labels2
  ro := ro2 ++ [13]
  dirty := lim0
  born := [12, 13]

def rIns2 : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.r15, .var 94), (.r12, .var 74), (.rbp, .var 61),
  (.rbx, fxK), (.r8, .var 63)]

def wIns2 : List Write := upd (wIns.filter fun w => !(w.r == 0 && w.off == 728)) [⟨0, 80, 8, .var 62⟩]

/-- `.LExecuteExecuteOnce_113` (730): the group's free slots RAX (143), R13 the masked position (144). -/
def c730 : Cut2 where
  i := 730
  rs := rs2
  regs := rIns2 ++ [(.rax, .var 143), (.r13, .var 144)]
  words := wIns2
  bounds := frameAl
  labels := labels2
  ro := ro2
  dirty := lim0

/-- 735: slot RCX (145), its control byte (region 12, ghost 146). -/
def c735 : Cut2 where
  i := 735
  rs := rs2 ++ [(146, 1)]
  regs := rIns2 ++ [(.rcx, .var 145), (.rdi, .var 62), (.r13, .var 144)]
  words := wIns2
  bounds := frameAl
  aliases := both (.var 62) (.var 145) 12
  labels := labels2
  ro := ro2 ++ [12]
  dirty := lim0
  born := [12]

/-- `.LExecuteExecuteOnce_117` (767): the insert's probe, R13 the position (150), RCX the stride (151);
the group (region 12, ghost 157). -/
def c767 : Cut2 where
  i := 767
  rs := rs2 ++ [(157, 16)]
  regs := rIns2 ++ [(.r13, .var 150), (.rcx, .var 151)]
  words := wIns2
  bounds := frameAl
  aliases := both (.var 62) (.bin .and .W64 (.bin .add .W64 (.var 151) (.var 150)) (.var 63)) 12
  labels := labels2
  ro := ro2 ++ [12]
  dirty := lim0
  born := [12]

/-- `.LExecuteExecuteOnce_119` (782): group `0` (region 12, ghost 62, 16 bytes, aligned). -/
def c782 : Cut2 where
  i := 782
  rs := rs2 ++ [(62, 16)]
  regs := rIns2 ++ [(.rdi, .var 62), (.r13, .var 144)]
  words := wIns2
  bounds := frameAl ++ [alignFact 12 16]
  aliases := [(.var 62, 12, 0)]
  labels := labels2
  ro := ro2 ++ [12]
  dirty := lim0
  born := [12]

/-- 786: group `0`'s slot RCX (153), its control byte (region 12, ghost 146). -/
def c786 : Cut2 where
  i := 786
  rs := rs2 ++ [(146, 1)]
  regs := rIns2 ++ [(.rcx, .var 153), (.rdi, .var 62)]
  words := wIns2
  bounds := frameAl
  aliases := both (.var 62) (.var 153) 12
  labels := labels2
  ro := ro2 ++ [12]
  dirty := lim0
  born := [12]

def negR (x : Sym) : Sym :=
  .bin .add .W64 (.un .neg .W64 x) (.bin .mul .W64 (.un .neg .W64 x) (.lit 2))

/-- The stops of the insert's walks: `cuts4` and 745. -/
def cutsIns : List Nat := 745 :: cuts4

def rIns3 : List (Reg64 × Sym) := rIns2 ++
  [(.rcx, .var 148), (.rsi, .var 152), (.rdx, .var 154), (.rax, .var 155), (.rdi, .var 62), (.r9, h2S)]

/-- 744: slot RCX (148), the mirror's offset RSI (152), the old byte RDX (154), the stream RAX (155), R9 the hash's
`h2`: the slot's control byte (region 12, ghost 158). -/
def c744 : Cut2 where
  i := 744
  rs := rs2 ++ [(158, 1)]
  regs := rIns3
  words := wIns2
  bounds := frameAl
  aliases := both (.var 62) (.var 148) 12
  labels := labels2
  ro := ro2
  dirty := lim0
  born := [12]

/-- 745: the mirror's control byte (region 12, ghost 159) and the bucket (region 13, ghost 160, 24 bytes). -/
def c745 : Cut2 where
  i := 745
  rs := rs2 ++ [(159, 1), (160, 24)]
  regs := rIns3
  words := wIns2
  bounds := frameAl
  aliases := [(.bin .add .W64 (.var 62) (.var 152), 12, -16), (.bin .add .W64 (.var 152) (.var 62), 12, -16),
    (.bin .add .W64 (.var 62) (.bin .mul .W64 (negR (.var 148)) (.lit 8)), 13, 24)]
  labels := labels2
  ro := ro2
  dirty := lim0
  born := [12, 13]

end

end ProverX64V3Clmul.Execute.ExecOnce
