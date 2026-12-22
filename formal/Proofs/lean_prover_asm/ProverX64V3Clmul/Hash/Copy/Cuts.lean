module

public import ProverX64V3Clmul.Hash.Cuts

/-!
# hashbrown's `reserve_rehash` copies, x86v3clmul: the cuts, for any copy

The `reserve_rehash` copies of hashbrown's `RawTable<T>` that `Fold`-hashed `u32` keys index (the
links', `(u32, Vec<u32>)`; the overlay's, `(u32, Over)`; the seeds', `(u32, Cell)`) compile to one
code shape: the same frame of 112 bytes, the same control flow, the same registers but for two. A
copy differs from another in its entries' bytes `esz` (an entry's address `ctrl - esz (i + 1)`), in
which of R12 and R15 holds the old `bucket_mask` and which `items`, in its constant pool's label, and
in where its cuts are in its code (`Layout.ix`, from the links' copy's directive, the cuts'
names). The cuts here are the links' (`ProverX64V3Clmul.Hash`, same regions and ghosts 21 to 60) for
a copy's `Layout`; a copy's walks are its own (`Hash/Over/Walks.lean`, ...).
-/

namespace ProverX64V3Clmul.Hash.Copy

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime.HashTable
open ProverX64V3Clmul.Hash (frameSize lw hdrL base5 v K ws0 ws1 poolV)

@[expose] public section

/-- **A copy's layout**: its entries' bytes, the registers of the old `bucket_mask` and `items`, its
constant pool's label, and its cuts' directives by the links' copy's (`ix`). -/
structure Layout where
  esz : Nat
  rMask : Reg64
  rItems : Reg64
  pool : Label
  ixs : List (Nat × Nat)

namespace Layout

variable (L : Layout)

/-- The copy's directive of the links' copy's directive `n`. -/
def ix (n : Nat) : Nat := (L.ixs.lookup n).getD n

/-- The label regions: the GOT slots of `free` and `memmove`, the constant pool. -/
def labs : List (Label × Nat) := gotLabs ["free", "memmove"] ++ [(L.pool, 16)]

/-- The entry: the frame, the header at RDI, the label regions (the pool 16-aligned); the label
regions' words and the header's (as loaded, so that a cut's header ghosts are the entry's loads). -/
def entry : Cut2 :=
  Cut2.entry frameSize [(Reg64.rdi.idx, 32)] L.labs (lw ++ hdrL) 33 [2, 3, 4] [alignFact 4 16]

/-- The label regions' indices. -/
def labsI : List (Label × Nat) := [(gotLabel "free", 2), (gotLabel "memmove", 3), (L.pool, 4)]

/-- `x · esz`, `x` entries' bytes. -/
def me (x : Sym) : Sym := .bin .mul .W64 x (.lit L.esz)

/-- The registers every cut knows: RSP, the header, the old `bucket_mask` and `items`. -/
def keep : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0), (L.rMask, v 22), (L.rItems, v 23)]
/-- Resizing: the old and new `ctrl`, the new `bucket_mask`. -/
def cp : List (Reg64 × Sym) := L.keep ++ [(.rdi, v 21), (.rcx, v 24), (.rax, v 25)]
/-- The scan of the old table: R8 the group's first bucket, R9 `Fold`'s multiplier, R10 the group's
control bytes, R11 the entries left. -/
def scan : List (Reg64 × Sym) := L.cp ++ [(.r8, v 27), (.r9, K), (.r10, v 30), (.r11, v 29)]

/-- After `fallible_with_capacity` (links' 33): its result in the frame. -/
def c33 : Cut2 where
  i := L.ix 33
  rs := base5
  regs := L.keep
  words := ws0 ++ [⟨0,32,8,v 24⟩, ⟨0,40,8,v 25⟩, ⟨0,48,8,v 26⟩]
  labels := L.labsI
  ro := [2,3,4]
  dirty := [(0,0,112)]
  ret := L.ix 150

/-- The scan's start (links' 42): region 5 the old table's first group. -/
def c42 : Cut2 where
  i := L.ix 42
  rs := base5 ++ [(21, 16)]
  regs := L.cp
  words := ws1
  bounds := [alignFact 5 16]
  aliases := [(v 21, 5, 0)]
  labels := L.labsI
  ro := [2,3,4,5]
  born := [5]
  dirty := [(0,0,112)]

/-- `.LBB_6` (links' 54), the scan's next group: region 5 the group at R10 + 16. -/
def c54 : Cut2 where
  i := L.ix 54
  rs := base5 ++ [(31, 16)]
  regs := L.scan
  words := ws1
  bounds := [alignFact 5 16]
  aliases := [(v 30, 5, -16)]
  labels := L.labsI
  ro := [2,3,4,5]
  born := [5]
  dirty := [(0,0,112)]

/-- The end of the group's lowest full bucket left's entry: `ctrl - esz (R8 + tzcnt EBP)`. -/
def keyAddr : Sym :=
  .bin .sub .W64 (v 21) (L.me (.bin .add .W64 (v 27) (.un .ctz .W32 (v 28))))
/-- `.LBB_7` (links' 61), a full bucket left in the group: region 5 its key. -/
def c61 : Cut2 where
  i := L.ix 61
  rs := base5 ++ [(31, 4)]
  regs := L.scan ++ [(.rbp, v 28)]
  words := ws1
  aliases := [(L.keyAddr, 5, L.esz)]
  labels := L.labsI
  ro := [2,3,4,5]
  born := [5]
  dirty := [(0,0,112)]

/-- The probe for the entry: R14 its bucket, RDX its hash, R13 the group. -/
def prb : List (Reg64 × Sym) := L.scan ++ [(.rbp, v 28), (.r14, v 39), (.rdx, v 36), (.r13, v 34)]
/-- The probe's first group (links' 73): region 5 the new table's group at R13. -/
def c73 : Cut2 where
  i := L.ix 73
  rs := base5 ++ [(31, 16)]
  regs := L.prb
  words := ws1
  aliases := [(.bin .add .W64 (v 24) (v 34), 5, 0)]
  labels := L.labsI
  ro := [2,3,4,5]
  born := [5]
  dirty := [(0,0,112)]

/-- `.LBB_9` (links' 103), the probe's next group: region 5 the group at `(R13 + stride) & mask`. -/
def c103 : Cut2 where
  i := L.ix 103
  rs := base5 ++ [(31, 16)]
  regs := L.prb
  words := ws1 ++ [⟨0,16,8,v 35⟩]
  aliases := [(.bin .add .W64 (v 24) (.bin .and .W64 (.bin .add .W64 (v 35) (v 34)) (v 25)), 5, 0)]
  labels := L.labsI
  ro := [2,3,4,5]
  born := [5]
  dirty := [(0,0,112)]

/-- The slot: the group's lowest special byte. -/
def slotAddr : Sym :=
  .bin .add .W64 (v 24) (.bin .and .W64 (.bin .add .W64 (v 34) (.un .ctz .W32 (v 37))) (v 25))
/-- `.LBB_10` (links' 77), a group with a special byte (ESI): region 5 the slot's byte, 6 the first
group (the fix-up). -/
def c77 : Cut2 where
  i := L.ix 77
  rs := base5 ++ [(31, 1), (24, 16)]
  regs := L.prb ++ [(.rsi, v 37)]
  words := ws1
  bounds := [alignFact 6 16]
  aliases := [(L.slotAddr, 5, 0), (v 24, 6, 0)]
  labels := L.labsI
  ro := [2,3,4,5,6]
  born := [5,6]
  dirty := [(0,0,112)]

/-- `.LBB_12` (links' 83), the slot (RSI): region 5 its byte. -/
def c83 : Cut2 where
  i := L.ix 83
  rs := base5 ++ [(31, 1)]
  regs := L.prb ++ [(.rsi, v 38)]
  words := ws1
  aliases := [(.bin .add .W64 (v 24) (v 38), 5, 0)]
  labels := L.labsI
  ro := [2,3,4]
  born := [5]
  dirty := [(0,0,112)]

/-- The mirror's write (links' 90): region 5 the mirror's byte, 6 the slot's entry, 7 the old entry. -/
def c90 : Cut2 where
  i := L.ix 90
  rs := base5 ++ [(31, 1), (32, L.esz), (33, L.esz)]
  regs := L.scan ++ [(.rbp, v 28), (.r14, v 39), (.rdx, v 41), (.r13, v 40), (.rsi, v 38)]
  words := ws1
  aliases := [(.bin .add .W64 (v 24) (v 40), 5, -16),
    (.bin .add .W64 (v 24) (L.me (.un .not .W64 (v 38))), 6, 0),
    (.bin .add .W64 (v 21) (L.me (.un .not .W64 (v 39))), 7, 0)]
  labels := L.labsI
  ro := [2,3,4,7]
  born := [5,6,7]
  dirty := [(0,0,112)]
  ret := L.ix 150

/-- `.LBB_13` (links' 131), the copy done: the header's words next, then `free` of the old block. -/
def c131 : Cut2 where
  i := L.ix 131
  rs := base5
  regs := L.cp
  words := ws1
  labels := L.labsI
  ro := [2,3,4]
  dirty := [(0,0,112)]
  ret := L.ix 150

/-- After `free` (154). -/
def c150 : Cut2 where
  i := L.ix 150
  rs := base5
  regs := L.keep
  words := ProverX64V3Clmul.Hash.frameW ++ lw
  labels := L.labsI
  ro := [2,3,4]
  dirty := [(0,0,112), (1,0,32)]

/-- Rehashing in place: R14 `ctrl`, R13 the capacity. -/
def ip : List (Reg64 × Sym) := L.keep ++ [(.r14, v 21), (.r13, v 42)]
/-- `.LBB_34` (links' 161), two groups prepared per step: region 5 the two groups at RDX. -/
def c161 : Cut2 where
  i := L.ix 161
  rs := base5 ++ [(31, 32)]
  regs := L.ip ++ [(.rax, v 43), (.rcx, v 44), (.rdx, v 45), (.rsi, v 46)]
  vregs := [(.mm0, [.lit 0, .lit 0]), (.mm1, poolV)]
  words := ws0
  bounds := [alignFact 5 16]
  aliases := [(.bin .add .W64 (v 21) (v 45), 5, 0)]
  labels := L.labsI
  ro := [2,3,4]
  born := [5]
  dirty := [(0,0,112)]
  ret := L.ix 188
/-- `.LBB_21` (links' 173), the last group: region 5 the group at RDX. -/
def c173 : Cut2 where
  i := L.ix 173
  rs := base5 ++ [(31, 16)]
  regs := L.ip ++ [(.rax, v 43), (.rdx, v 45)]
  words := ws0
  bounds := [alignFact 5 16]
  aliases := [(.bin .add .W64 (v 21) (v 45), 5, 0)]
  labels := L.labsI
  ro := [2,3,4]
  born := [5]
  dirty := [(0,0,112)]
  ret := L.ix 188
/-- `.LBB_22` (links' 178), the control bytes prepared: `memmove` of the trailing group next. -/
def c178 : Cut2 where
  i := L.ix 178
  rs := base5
  regs := L.ip ++ [(.rax, v 43)]
  words := ws0
  labels := L.labsI
  ro := [2,3,4]
  dirty := [(0,0,112)]
  ret := L.ix 188

/-- After `memmove` (links' 188), the trailing group copied. -/
def c188 : Cut2 where
  i := L.ix 188
  rs := base5
  regs := L.ip
  words := ws0
  labels := L.labsI
  ro := [2,3,4]
  dirty := [(0,0,112)]
/-- The loop over the buckets: RAX the bucket. -/
def il : List (Reg64 × Sym) := L.ip ++ [(.rax, v 47), (.rcx, .lit 0), (.rsi, K)]
/-- `.LBB_23` (links' 264), the bucket's turn: region 5 its control byte. -/
def c264 : Cut2 where
  i := L.ix 264
  rs := base5 ++ [(31, 1)]
  regs := L.il
  words := ws0
  aliases := [(.bin .add .W64 (v 21) (v 47), 5, 0)]
  labels := L.labsI
  ro := [2,3,4,5]
  born := [5]
  dirty := [(0,0,112)]
/-- A `DELETED` bucket: RDI its entry, R8 `ctrl - esz i`. -/
def ib : List (Reg64 × Sym) := L.il ++ [(.rdi, v 48), (.r8, v 49)]
/-- `.LBB_25` (links' 193), the bucket's entry placed: region 5 its key. -/
def c193 : Cut2 where
  i := L.ix 193
  rs := base5 ++ [(31, 4)]
  regs := L.ib
  words := ws0
  aliases := [(v 49, 5, L.esz)]
  labels := L.labsI
  ro := [2,3,4,5]
  born := [5]
  dirty := [(0,0,112)]
/-- Its hash (RDX) and the probe's first group (R9). -/
def ih : List (Reg64 × Sym) := L.ib ++ [(.rdx, v 50), (.r9, v 51)]
/-- The probe's first group (links' 199): region 5 the group at R9. -/
def c199 : Cut2 where
  i := L.ix 199
  rs := base5 ++ [(31, 16)]
  regs := L.ih
  words := ws0
  aliases := [(.bin .add .W64 (v 21) (v 51), 5, 0)]
  labels := L.labsI
  ro := [2,3,4,5]
  born := [5]
  dirty := [(0,0,112)]
/-- `.LBB_27` (links' 239), the probe's next group: region 5 the group at `(R11 + stride) & mask`. -/
def c239 : Cut2 where
  i := L.ix 239
  rs := base5 ++ [(31, 16)]
  regs := L.ih ++ [(.rbp, v 52), (.r11, v 53)]
  words := ws0
  aliases := [(.bin .add .W64 (v 21) (.bin .and .W64 (.bin .add .W64 (v 52) (v 53)) (v 22)), 5, 0)]
  labels := L.labsI
  ro := [2,3,4,5]
  born := [5]
  dirty := [(0,0,112)]
/-- `.LBB_28` (links' 204), a group with a special byte (R10): region 5 the slot's byte, 6 the first group. -/
def c204 : Cut2 where
  i := L.ix 204
  rs := base5 ++ [(31, 1), (21, 16)]
  regs := L.ih ++ [(.r10, v 54), (.r11, v 53)]
  words := ws0
  bounds := [alignFact 6 16]
  aliases := [(.bin .add .W64 (v 21) (.bin .and .W64 (.bin .add .W64 (v 53) (.un .ctz .W32 (v 54))) (v 22)), 5, 0),
    (v 21, 6, 0)]
  labels := L.labsI
  ro := [2,3,4,5,6]
  born := [5,6]
  dirty := [(0,0,112)]
/-- `.LBB_30` (links' 210), the slot (R10): region 5 its byte. -/
def c210 : Cut2 where
  i := L.ix 210
  rs := base5 ++ [(31, 1)]
  regs := L.ih ++ [(.r10, v 55)]
  words := ws0
  aliases := [(.bin .add .W64 (v 21) (v 55), 5, 0)]
  labels := L.labsI
  ro := [2,3,4]
  born := [5]
  dirty := [(0,0,112)]
/-- `.LBB_36` (links' 254), the slot in the bucket's group: region 5 the bucket's byte. -/
def c254 : Cut2 where
  i := L.ix 254
  rs := base5 ++ [(31, 1)]
  regs := L.ih
  words := ws0
  aliases := [(.bin .add .W64 (v 21) (v 47), 5, 0)]
  labels := L.labsI
  ro := [2,3,4]
  born := [5]
  dirty := [(0,0,112)]
/-- Its mirror's write (links' 259): region 5 the mirror's byte. -/
def c259 : Cut2 where
  i := L.ix 259
  rs := base5 ++ [(31, 1)]
  regs := L.il ++ [(.rdi, v 56), (.rdx, v 41)]
  words := ws0
  aliases := [(.bin .add .W64 (v 21) (v 56), 5, -16)]
  labels := L.labsI
  ro := [2,3,4]
  born := [5]
  dirty := [(0,0,112)]
/-- The slot's mirror's write (links' 228): region 5 the mirror's byte, 6 the bucket's entry, 7 the slot's,
8 the bucket's byte. -/
def c228 : Cut2 where
  i := L.ix 228
  rs := base5 ++ [(31, 1), (48, L.esz), (58, L.esz), (60, 1)]
  regs := L.il ++ [(.rdi, v 48), (.r9, v 58), (.rbp, v 56), (.rdx, v 41), (.r11, v 57), (.r8, v 49)]
  words := ws0
  aliases := [(.bin .add .W64 (v 21) (v 56), 5, -16), (v 48, 6, 0), (v 58, 7, 0),
    (.bin .add .W64 (v 21) (v 47), 8, 0)]
  labels := L.labsI
  ro := [2,3,4]
  born := [5,6,7,8]
  dirty := [(0,0,112)]
/-- The bucket's mirror's write (links' 280), an `EMPTY` slot: region 5 the mirror's byte, 6 the bucket's
entry, 7 the slot's. -/
def c280 : Cut2 where
  i := L.ix 280
  rs := base5 ++ [(31, 1), (48, L.esz), (58, L.esz)]
  regs := L.il ++ [(.rdi, v 48), (.r9, v 58), (.rdx, v 59)]
  words := ws0
  aliases := [(.bin .add .W64 (v 21) (v 59), 5, -16), (v 48, 6, 0), (v 58, 7, 0)]
  labels := L.labsI
  ro := [2,3,4,6]
  born := [5,6,7]
  dirty := [(0,0,112)]

/-- `.LBB_38` (links' 284), every bucket placed: `growth_left` next. -/
def c284 : Cut2 where
  i := L.ix 284
  rs := base5
  regs := L.ip
  words := ws0
  labels := L.labsI
  ro := [2,3,4]
  dirty := [(0,0,112)]

/-- A cut of the function: the base regions first, the label regions `labsI`, its dirty ranges the
frame, its windows born. -/
def cutOk (A : Cut2) : Bool :=
  A.rs.take 5 == base5 && A.labels == L.labsI && A.dirty.all (· == (0, 0, 112)) &&
    (List.range A.rs.length).all fun r => decide (r < 5) || A.born.contains r


/-- A cut of the function: the base regions first, the label regions `labsI`, its dirty ranges the
frame, its windows born. -/
def cutOk (A : Cut2) : Bool :=
  A.rs.take 5 == base5 && A.labels == L.labsI && A.dirty.all (· == (0, 0, 112)) &&
    (List.range A.rs.length).all fun r => decide (r < 5) || A.born.contains r

/-- The cuts of the walks: the cuts above, and the panic's call (links' 302). -/
def cuts : List Nat := [33, 42, 54, 61, 73, 77, 83, 90, 103, 131, 150, 161, 173, 178, 188, 264, 193,
  199, 239, 204, 210, 254, 259, 228, 280, 284, 302].map L.ix

end Layout

/-- **The overlay's copy** (`SegmentsOverClosure0`, `(u32, Over)`): 48-byte entries, R15 the old
`bucket_mask`, R12 `items`, the pool `.LCPI277_0`. -/
def over : Layout where
  esz := 48
  rMask := .r15
  rItems := .r12
  pool := ".LCPI277_0"
  ixs := [(103, 107), (131, 135), (150, 154), (161, 165), (173, 177), (178, 182), (188, 192),
    (264, 277), (193, 197), (199, 203), (239, 252), (204, 208), (210, 214), (254, 267), (259, 272),
    (228, 233), (280, 295), (284, 301), (302, 319)]

/-- **The seeds' copy** (`ExecuteCellClosure0`, `(u32, Cell)`): 40-byte entries, R12 the old
`bucket_mask`, R15 `items`, the pool `.LCPI276_0`. -/
def seeds : Layout where
  esz := 40
  rMask := .r12
  rItems := .r15
  pool := ".LCPI276_0"
  ixs := [(33, 32), (42, 41), (54, 53), (61, 60), (73, 71), (77, 75), (83, 81), (90, 88),
    (150, 149), (161, 160), (173, 172), (178, 177), (188, 187), (264, 279), (193, 192), (199, 198),
    (239, 254), (204, 203), (210, 209), (254, 269), (259, 274), (228, 227), (280, 295), (284, 301),
    (302, 319)]

/-- The overlay's copy's jump table (`jumpTable code`), literal. -/
def overJt : List (Nat × Nat) :=
  [(11, 319), (26, 121), (36, 309), (41, 135), (52, 61), (60, 54), (76, 104), (82, 116), (102, 50),
    (103, 135), (114, 77), (115, 107), (120, 83), (123, 155), (132, 158), (134, 177), (143, 309),
    (150, 309), (154, 307), (157, 304), (174, 165), (176, 182), (195, 277), (207, 249), (213, 261),
    (222, 267), (235, 291), (248, 197), (259, 208), (260, 252), (265, 214), (276, 301), (279, 273),
    (290, 197), (300, 273)]

/-- The seeds' copy's jump table (`jumpTable code`), literal. -/
def seedsJt : List (Nat × Nat) :=
  [(10, 319), (25, 117), (35, 309), (40, 131), (51, 60), (59, 53), (74, 100), (80, 112), (98, 49),
    (99, 131), (110, 75), (111, 103), (116, 81), (119, 150), (128, 153), (130, 172), (139, 309),
    (145, 309), (149, 307), (152, 304), (169, 160), (171, 177), (190, 279), (202, 251), (208, 263),
    (217, 269), (229, 291), (250, 192), (261, 203), (262, 254), (267, 209), (278, 301), (281, 275),
    (290, 192), (300, 275)]

end

end ProverX64V3Clmul.Hash.Copy
