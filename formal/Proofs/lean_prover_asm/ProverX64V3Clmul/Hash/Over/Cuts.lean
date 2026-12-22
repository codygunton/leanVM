module

public import ProverX64V3Clmul.Hash.Cuts
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsOverClosure0
public import ProverX64V3Clmul.Execute.SegWalk.Callee.Over.Rehash

/-!
# The overlay's `reserve_rehash`, x86v3clmul: the cuts

`RawTable<(u32, Over)>::reserve_rehash` (`ProverX64V3Clmul.Execute.SegmentsOverClosure0`) by its
cuts, as the links' copy's (`ProverX64V3Clmul.Hash`): the same frame, regions and ghosts (21 to 60,
as `Hash/Cuts.lean` lists them), at the same places in the code. The copy differs from the links'
in three ways: its entries are 48 bytes (an entry's address `ctrl - 48 (i + 1)`, computed as
`lea (x,x,2)` and `shl 4`), R15 holds the old `bucket_mask` and R12 the old `items` (the links'
the other way round), and its constant pool is `.LCPI277_0`.
-/

namespace ProverX64V3Clmul.Hash.Over

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime.HashTable
open ProverX64V3Clmul.Hash (frameSize lw hdrL base5 v K ws0 ws1 poolV grp msk)
open ProverX64V3Clmul.Execute.SegWalk (overRehashPoolLabel)

@[expose] public section

/-- An entry's bytes. -/
abbrev esz : Nat := 48

/-- The label regions: the GOT slots of `free` and `memmove`, the constant pool. -/
def labs : List (Label × Nat) := gotLabs ["free", "memmove"] ++ [(overRehashPoolLabel, 16)]

/-- The entry: the frame, the header at RDI, the label regions (the pool 16-aligned); the label
regions' words and the header's (as loaded, so that a cut's header ghosts are the entry's loads). -/
def entry : Cut2 :=
  Cut2.entry frameSize [(Reg64.rdi.idx, 32)] labs (lw ++ hdrL) 33 [2, 3, 4] [alignFact 4 16]

/-- The label regions' indices. -/
def labsI : List (Label × Nat) := [(gotLabel "free", 2), (gotLabel "memmove", 3), (overRehashPoolLabel, 4)]

/-- `x · 48`. -/
def m48 (x : Sym) : Sym := .bin .mul .W64 x (.lit 48)

/-- The registers every cut knows: RSP, the header, the old `bucket_mask` (R15) and `items` (R12). -/
def keep : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0), (.r15, v 22), (.r12, v 23)]
/-- Resizing: the old and new `ctrl`, the new `bucket_mask`. -/
def cp : List (Reg64 × Sym) := keep ++ [(.rdi, v 21), (.rcx, v 24), (.rax, v 25)]
/-- The scan of the old table: R8 the group's first bucket, R9 `Fold`'s multiplier, R10 the group's
control bytes, R11 the entries left. -/
def scan : List (Reg64 × Sym) := cp ++ [(.r8, v 27), (.r9, K), (.r10, v 30), (.r11, v 29)]

/-- After `fallible_with_capacity` (33): its result in the frame. -/
def c33 : Cut2 where
  i := 33
  rs := base5
  regs := keep
  words := ws0 ++ [⟨0,32,8,v 24⟩, ⟨0,40,8,v 25⟩, ⟨0,48,8,v 26⟩]
  labels := labsI
  ro := [2,3,4]
  dirty := [(0,0,112)]
  ret := 154

/-- The scan's start (42): region 5 the old table's first group. -/
def c42 : Cut2 where
  i := 42
  rs := base5 ++ [(21, 16)]
  regs := cp
  words := ws1
  bounds := [alignFact 5 16]
  aliases := [(v 21, 5, 0)]
  labels := labsI
  ro := [2,3,4,5]
  born := [5]
  dirty := [(0,0,112)]

/-- `.LBB277_6` (54), the scan's next group: region 5 the group at R10 + 16. -/
def c54 : Cut2 where
  i := 54
  rs := base5 ++ [(31, 16)]
  regs := scan
  words := ws1
  bounds := [alignFact 5 16]
  aliases := [(v 30, 5, -16)]
  labels := labsI
  ro := [2,3,4,5]
  born := [5]
  dirty := [(0,0,112)]

/-- The end of the group's lowest full bucket left's entry: `ctrl - 48 (R8 + tzcnt EBP)`. -/
def keyAddr : Sym := .bin .sub .W64 (v 21) (m48 (.bin .add .W64 (v 27) (.un .ctz .W32 (v 28))))
/-- `.LBB277_7` (61), a full bucket left in the group: region 5 its key. -/
def c61 : Cut2 where
  i := 61
  rs := base5 ++ [(31, 4)]
  regs := scan ++ [(.rbp, v 28)]
  words := ws1
  aliases := [(keyAddr, 5, 48)]
  labels := labsI
  ro := [2,3,4,5]
  born := [5]
  dirty := [(0,0,112)]

/-- The probe for the entry: R14 its bucket, RDX its hash, R13 the group. -/
def prb : List (Reg64 × Sym) := scan ++ [(.rbp, v 28), (.r14, v 39), (.rdx, v 36), (.r13, v 34)]
/-- The probe's first group (73): region 5 the new table's group at R13. -/
def c73 : Cut2 where
  i := 73
  rs := base5 ++ [(31, 16)]
  regs := prb
  words := ws1
  aliases := [(.bin .add .W64 (v 24) (v 34), 5, 0)]
  labels := labsI
  ro := [2,3,4,5]
  born := [5]
  dirty := [(0,0,112)]

/-- `.LBB277_9` (107), the probe's next group: region 5 the group at `(R13 + stride) & mask`. -/
def c107 : Cut2 where
  i := 107
  rs := base5 ++ [(31, 16)]
  regs := prb
  words := ws1 ++ [⟨0,16,8,v 35⟩]
  aliases := [(.bin .add .W64 (v 24) (.bin .and .W64 (.bin .add .W64 (v 35) (v 34)) (v 25)), 5, 0)]
  labels := labsI
  ro := [2,3,4,5]
  born := [5]
  dirty := [(0,0,112)]

/-- The slot: the group's lowest special byte. -/
def slotAddr : Sym := .bin .add .W64 (v 24) (.bin .and .W64 (.bin .add .W64 (v 34) (.un .ctz .W32 (v 37))) (v 25))
/-- `.LBB277_10` (77), a group with a special byte (ESI): region 5 the slot's byte, 6 the first
group (the fix-up). -/
def c77 : Cut2 where
  i := 77
  rs := base5 ++ [(31, 1), (24, 16)]
  regs := prb ++ [(.rsi, v 37)]
  words := ws1
  bounds := [alignFact 6 16]
  aliases := [(slotAddr, 5, 0), (v 24, 6, 0)]
  labels := labsI
  ro := [2,3,4,5,6]
  born := [5,6]
  dirty := [(0,0,112)]

/-- `.LBB277_12` (83), the slot (RSI): region 5 its byte. -/
def c83 : Cut2 where
  i := 83
  rs := base5 ++ [(31, 1)]
  regs := prb ++ [(.rsi, v 38)]
  words := ws1
  aliases := [(.bin .add .W64 (v 24) (v 38), 5, 0)]
  labels := labsI
  ro := [2,3,4]
  born := [5]
  dirty := [(0,0,112)]

/-- The mirror's write (90): region 5 the mirror's byte, 6 the slot's entry, 7 the old entry. -/
def c90 : Cut2 where
  i := 90
  rs := base5 ++ [(31, 1), (32, esz), (33, esz)]
  regs := scan ++ [(.rbp, v 28), (.r14, v 39), (.rdx, v 41), (.r13, v 40), (.rsi, v 38)]
  words := ws1
  aliases := [(.bin .add .W64 (v 24) (v 40), 5, -16),
    (.bin .add .W64 (v 24) (m48 (.un .not .W64 (v 38))), 6, 0),
    (.bin .add .W64 (v 21) (m48 (.un .not .W64 (v 39))), 7, 0)]
  labels := labsI
  ro := [2,3,4,7]
  born := [5,6,7]
  dirty := [(0,0,112)]
  ret := 154

/-- `.LBB277_13` (135), the copy done: the header's words next, then `free` of the old block. -/
def c135 : Cut2 where
  i := 135
  rs := base5
  regs := cp
  words := ws1
  labels := labsI
  ro := [2,3,4]
  dirty := [(0,0,112)]
  ret := 154

/-- After `free` (154). -/
def c154 : Cut2 where
  i := 154
  rs := base5
  regs := keep
  words := ProverX64V3Clmul.Hash.frameW ++ lw
  labels := labsI
  ro := [2,3,4]
  dirty := [(0,0,112), (1,0,32)]

/-- Rehashing in place: R14 `ctrl`, R13 the capacity. -/
def ip : List (Reg64 × Sym) := keep ++ [(.r14, v 21), (.r13, v 42)]
/-- `.LBB277_34` (165), two groups prepared per step: region 5 the two groups at RDX. -/
def c165 : Cut2 where
  i := 165
  rs := base5 ++ [(31, 32)]
  regs := ip ++ [(.rax, v 43), (.rcx, v 44), (.rdx, v 45), (.rsi, v 46)]
  vregs := [(.mm0, [.lit 0, .lit 0]), (.mm1, poolV)]
  words := ws0
  bounds := [alignFact 5 16]
  aliases := [(.bin .add .W64 (v 21) (v 45), 5, 0)]
  labels := labsI
  ro := [2,3,4]
  born := [5]
  dirty := [(0,0,112)]
  ret := 192
/-- `.LBB277_21` (177), the last group: region 5 the group at RDX. -/
def c177 : Cut2 where
  i := 177
  rs := base5 ++ [(31, 16)]
  regs := ip ++ [(.rax, v 43), (.rdx, v 45)]
  words := ws0
  bounds := [alignFact 5 16]
  aliases := [(.bin .add .W64 (v 21) (v 45), 5, 0)]
  labels := labsI
  ro := [2,3,4]
  born := [5]
  dirty := [(0,0,112)]
  ret := 192
/-- `.LBB277_22` (182), the control bytes prepared: `memmove` of the trailing group next. -/
def c182 : Cut2 where
  i := 182
  rs := base5
  regs := ip ++ [(.rax, v 43)]
  words := ws0
  labels := labsI
  ro := [2,3,4]
  dirty := [(0,0,112)]
  ret := 192

/-- After `memmove` (192), the trailing group copied. -/
def c192 : Cut2 where
  i := 192
  rs := base5
  regs := ip
  words := ws0
  labels := labsI
  ro := [2,3,4]
  dirty := [(0,0,112)]
/-- The loop over the buckets: RAX the bucket. -/
def il : List (Reg64 × Sym) := ip ++ [(.rax, v 47), (.rcx, .lit 0), (.rsi, K)]
/-- `.LBB277_23` (277), the bucket's turn: region 5 its control byte. -/
def c277 : Cut2 where
  i := 277
  rs := base5 ++ [(31, 1)]
  regs := il
  words := ws0
  aliases := [(.bin .add .W64 (v 21) (v 47), 5, 0)]
  labels := labsI
  ro := [2,3,4,5]
  born := [5]
  dirty := [(0,0,112)]
/-- A `DELETED` bucket: RDI its entry, R8 `ctrl - 48 i`. -/
def ib : List (Reg64 × Sym) := il ++ [(.rdi, v 48), (.r8, v 49)]
/-- `.LBB277_25` (197), the bucket's entry placed: region 5 its key. -/
def c197 : Cut2 where
  i := 197
  rs := base5 ++ [(31, 4)]
  regs := ib
  words := ws0
  aliases := [(v 49, 5, 48)]
  labels := labsI
  ro := [2,3,4,5]
  born := [5]
  dirty := [(0,0,112)]
/-- Its hash (RDX) and the probe's first group (R9). -/
def ih : List (Reg64 × Sym) := ib ++ [(.rdx, v 50), (.r9, v 51)]
/-- The probe's first group (203): region 5 the group at R9. -/
def c203 : Cut2 where
  i := 203
  rs := base5 ++ [(31, 16)]
  regs := ih
  words := ws0
  aliases := [(.bin .add .W64 (v 21) (v 51), 5, 0)]
  labels := labsI
  ro := [2,3,4,5]
  born := [5]
  dirty := [(0,0,112)]
/-- `.LBB277_27` (252), the probe's next group: region 5 the group at `(R11 + stride) & mask`. -/
def c252 : Cut2 where
  i := 252
  rs := base5 ++ [(31, 16)]
  regs := ih ++ [(.rbp, v 52), (.r11, v 53)]
  words := ws0
  aliases := [(.bin .add .W64 (v 21) (.bin .and .W64 (.bin .add .W64 (v 52) (v 53)) (v 22)), 5, 0)]
  labels := labsI
  ro := [2,3,4,5]
  born := [5]
  dirty := [(0,0,112)]
/-- `.LBB277_28` (208), a group with a special byte (R10): region 5 the slot's byte, 6 the first group. -/
def c208 : Cut2 where
  i := 208
  rs := base5 ++ [(31, 1), (21, 16)]
  regs := ih ++ [(.r10, v 54), (.r11, v 53)]
  words := ws0
  bounds := [alignFact 6 16]
  aliases := [(.bin .add .W64 (v 21) (.bin .and .W64 (.bin .add .W64 (v 53) (.un .ctz .W32 (v 54))) (v 22)), 5, 0),
    (v 21, 6, 0)]
  labels := labsI
  ro := [2,3,4,5,6]
  born := [5,6]
  dirty := [(0,0,112)]
/-- `.LBB277_30` (214), the slot (R10): region 5 its byte. -/
def c214 : Cut2 where
  i := 214
  rs := base5 ++ [(31, 1)]
  regs := ih ++ [(.r10, v 55)]
  words := ws0
  aliases := [(.bin .add .W64 (v 21) (v 55), 5, 0)]
  labels := labsI
  ro := [2,3,4]
  born := [5]
  dirty := [(0,0,112)]
/-- `.LBB277_36` (267), the slot in the bucket's group: region 5 the bucket's byte. -/
def c267 : Cut2 where
  i := 267
  rs := base5 ++ [(31, 1)]
  regs := ih
  words := ws0
  aliases := [(.bin .add .W64 (v 21) (v 47), 5, 0)]
  labels := labsI
  ro := [2,3,4]
  born := [5]
  dirty := [(0,0,112)]
/-- Its mirror's write (272): region 5 the mirror's byte. -/
def c272 : Cut2 where
  i := 272
  rs := base5 ++ [(31, 1)]
  regs := il ++ [(.rdi, v 56), (.rdx, v 41)]
  words := ws0
  aliases := [(.bin .add .W64 (v 21) (v 56), 5, -16)]
  labels := labsI
  ro := [2,3,4]
  born := [5]
  dirty := [(0,0,112)]
/-- The slot's mirror's write (233): region 5 the mirror's byte, 6 the bucket's entry, 7 the slot's,
8 the bucket's byte. -/
def c233 : Cut2 where
  i := 233
  rs := base5 ++ [(31, 1), (48, esz), (58, esz), (60, 1)]
  regs := il ++ [(.rdi, v 48), (.r9, v 58), (.rbp, v 56), (.rdx, v 41), (.r11, v 57), (.r8, v 49)]
  words := ws0
  aliases := [(.bin .add .W64 (v 21) (v 56), 5, -16), (v 48, 6, 0), (v 58, 7, 0),
    (.bin .add .W64 (v 21) (v 47), 8, 0)]
  labels := labsI
  ro := [2,3,4]
  born := [5,6,7,8]
  dirty := [(0,0,112)]
/-- The bucket's mirror's write (295), an `EMPTY` slot: region 5 the mirror's byte, 6 the bucket's
entry, 7 the slot's. -/
def c295 : Cut2 where
  i := 295
  rs := base5 ++ [(31, 1), (48, esz), (58, esz)]
  regs := il ++ [(.rdi, v 48), (.r9, v 58), (.rdx, v 59)]
  words := ws0
  aliases := [(.bin .add .W64 (v 21) (v 59), 5, -16), (v 48, 6, 0), (v 58, 7, 0)]
  labels := labsI
  ro := [2,3,4,6]
  born := [5,6,7]
  dirty := [(0,0,112)]

/-- `.LBB277_38` (301), every bucket placed: `growth_left` next. -/
def c301 : Cut2 where
  i := 301
  rs := base5
  regs := ip
  words := ws0
  labels := labsI
  ro := [2,3,4]
  dirty := [(0,0,112)]

/-- A cut of the function: the base regions first, the label regions `labsI`, its dirty ranges the
frame, its windows born. -/
def cutOk (A : Cut2) : Bool :=
  A.rs.take 5 == base5 && A.labels == labsI && A.dirty.all (· == (0, 0, 112)) &&
    (List.range A.rs.length).all fun r => decide (r < 5) || A.born.contains r

/-- The cuts of the walks: the cuts above, and the panic's call (`.LBB277_42`, 319). -/
def cuts : List Nat := [33, 42, 54, 61, 73, 77, 83, 90, 107, 135, 154, 165, 177, 182, 192, 277, 197,
  203, 252, 208, 214, 267, 272, 233, 295, 301, 319]

/-- The code's jump table (`jumpTable code`), literal. -/
def jt : List (Nat × Nat) :=
  [(11, 319), (26, 121), (36, 309), (41, 135), (52, 61), (60, 54), (76, 104), (82, 116), (102, 50),
    (103, 135), (114, 77), (115, 107), (120, 83), (123, 155), (132, 158), (134, 177), (143, 309),
    (150, 309), (154, 307), (157, 304), (174, 165), (176, 182), (195, 277), (207, 249), (213, 261),
    (222, 267), (235, 291), (248, 197), (259, 208), (260, 252), (265, 214), (276, 301), (279, 273),
    (290, 197), (300, 273)]

end

end ProverX64V3Clmul.Hash.Over
