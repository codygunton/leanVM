module

public import Elf.X64.Sym.Cfg.Got
public import Elf.X64.Sym.Cfg.Call2
public import ProverAsm.Runtime.HashTable

/-!
# hashbrown's `reserve_rehash` copies, x86v3clmul: the cuts, for any copy

The `reserve_rehash` copies of the `RawTable<T>`s that `Fold`-hashed keys index (the links',
`(u32, Vec<u32>)`; the overlay's, `(u32, Over)`; the cache's, `(u64, u32)`) compile to one code shape:
the same frame of 112 bytes, the same control flow, the same registers but for two, the cache's up to a
renaming (`rS`, `rI`, `rE`). A copy (`Copy`) differs from another in
its entries (their type, encoding, hash and bytes `esz`; bucket `i`'s entry is at
`ctrl - esz (i + 1)`), in how its code multiplies by `esz` (`mulS`, `keyA`), in which of R12 and R15
holds the old `bucket_mask` and which `items`, in its constant pool's label, and in where its cuts
are in its code (`ix`, from the links' copy's directive, which is the cuts' names).

The proof is once for every copy (`Hash/Spec.lean`); a copy's walks and their checks are its own
(`Hash/Links.lean`, `Hash/Over.lean`, `Hash/Cache.lean`).

Region 0 is the frame: the 112 bytes below the entry's RSP and the return address (RSP is `ptr 0 8`
in the body, a callee's return address at offset 0). Its words: the stride of a probe at 16, the new
table's `growth_left` at 24, `fallible_with_capacity`'s result at 32 to 64, the six pushed registers
at 64 to 112. Region 1 is the table's header (RDI), regions 2, 3 the GOT slots of `free` and
`memmove`, region 4 the constant pool (sixteen `DELETED` bytes). From region 5 on, a cut's regions
are windows into the tables (`born`: the old table's block is the function's outer memory, the new
one's handed out): a group of control bytes, a control byte, a key, an entry. A window's base is a
ghost, the address the code computes its alias.

The ghosts: 21, 22, 23 the old table's `ctrl`, `bucket_mask`, `items`.

- Resizing into a new table: 24, 25, 26 the new table's `ctrl`, `bucket_mask`, `growth_left`; the
  scan of the old table's full buckets: 27 the group's first bucket (R8), 28 the group's full buckets
  left (EBP), 29 the entries left (R11), 30 the group's control bytes (R10); the entry's bucket 39
  (R14), hash 36 (RDX); the probe in the new table: 34 the group (R13), 35 the stride, 37 the group's
  special bytes (ESI), 38 the slot (RSI), 40 its mirror less 16, 41 `h2`.
- Rehashing in place: 42 the capacity (R13), 43 the buckets (RAX); the preparation's groups 44 (RCX),
  offset 45 (RDX), pairs left 46 (RSI); the loop's bucket 47 (RAX), its entry 48 (RDI) and
  `ctrl - esz i` 49 (R8); the entry's hash 50, the probe's group 51 (R9), stride 52 (RBP) and group
  53 (R11), special bytes 54 (R10), slot 55; a mirror less 16 56 or 59, the slot's old byte 57, the
  slot's entry 58.
-/

namespace ProverX64V3Clmul.Hash

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime.HashTable

@[expose] public section

/-- The frame below the entry's RSP. -/
abbrev frameSize : Nat := 112

/-- The pool's words: sixteen `DELETED` bytes. -/
def poolWord : Nat := 0x8080808080808080

/-- The label regions' words: the GOT slots, the pool. -/
def lw : List Write :=
  gotWords 1 ["free", "memmove"] ++ [⟨4, 0, 8, .lit poolWord⟩, ⟨4, 8, 8, .lit poolWord⟩]

/-- The header's words at the entry, as loaded: the old table's `ctrl`, `bucket_mask`, `items`. -/
def hdrL : List Write := [⟨1, 0, 8, .load 1 0 8⟩, ⟨1, 8, 8, .load 1 8 8⟩, ⟨1, 24, 8, .load 1 24 8⟩]

/-- The regions every cut has: the frame, the header, the label regions. -/
def base5 : List (Nat × Nat) := [(17, 120), (5, 32), (18, 8), (19, 8), (20, 16)]

/-- Ghost `i`. -/
abbrev v (i : Nat) : Sym := .var i
/-- `Fold`'s multiplier, `0x9e3779b97f4a7c15`. -/
def foldK : Sym := .lit 11400714819323198485
/-- The frame's words: the return address and the six pushed registers. -/
def frameW : List Write := [⟨0,112,8,v 16⟩, ⟨0,104,8,v 7⟩, ⟨0,96,8,v 15⟩, ⟨0,88,8,v 14⟩,
  ⟨0,80,8,v 13⟩, ⟨0,72,8,v 12⟩, ⟨0,64,8,v 1⟩]
/-- The header's words: the old table's `ctrl`, `bucket_mask`, `items`. -/
def hdrW : List Write := [⟨1,0,8,v 21⟩, ⟨1,8,8,v 22⟩, ⟨1,24,8,v 23⟩]
/-- The words every cut knows. -/
def ws0 : List Write := frameW ++ lw ++ hdrW
/-- With the new table's `growth_left`. -/
def ws1 : List Write := ws0 ++ [⟨0,24,8,v 26⟩]
/-- XMM1: the pool's lanes. -/
def poolV : List Sym := [.lit 0x8080808080808080, .lit 0x8080808080808080]
/-- The slot: the group's lowest special byte. -/
def slotAddr : Sym :=
  .bin .add .W64 (v 24) (.bin .and .W64 (.bin .add .W64 (v 34) (.un .ctz .W32 (v 37))) (v 25))

/-- `Fold`'s hash of the `u32` key at region 5. -/
abbrev hash4 : Sym := .bin .xor .W64 (.bin .mulhi .W64 foldK (.load 5 0 4)) (.bin .mul .W64 foldK (.load 5 0 4))

/-- **A copy of `reserve_rehash`**: its entries (`K`, `V`, `enc`, `hash`, `esz` bytes), how its code
multiplies by `esz` (`mulS`) and addresses the scan's bucket (`keyA`, the end of the entry of bucket
`x + tzcnt y`), the control bytes' offset in the
old table's block (`offS`) and bucket `x`'s end (`endS`), the registers of the old `bucket_mask` and `items`, its constant pool's label, and
its cuts' directives by the links' copy's (`ixs`). Its key's bytes `ksz` and hash `hashS`; the registers
that hold what the links' copy keeps in a register while it resizes (`rS`) and in the in-place loop (`rI`,
and `rE` for the mirror of a bucket left `EMPTY`). -/
structure Copy where
  K : Type
  V : Type
  dec : DecidableEq K
  k0 : K
  v0 : V
  enc : K → V → List UInt8
  hash : K → Nat
  esz : Nat
  mulS : Sym → Sym
  keyA : Sym → Sym → Sym
  offS : Sym
  endS : Sym → Sym
  rMask : Reg64
  rItems : Reg64
  pool : Label
  ixs : List (Nat × Nat)
  ksz : Nat := 4
  hashS : Sym := hash4
  rS : Reg64 → Reg64 := id
  rI : Reg64 → Reg64 := id
  rE : Reg64 := .rdx

attribute [instance] Copy.dec

namespace Copy

variable (L : Copy)

/-- The copy's directive of the links' copy's directive `n`. -/
def ix (n : Nat) : Nat := (L.ixs.lookup n).getD n

/-- The label regions: the GOT slots of `free` and `memmove`, the constant pool. -/
def labs : List (Label × Nat) := gotLabs ["free", "memmove"] ++ [(L.pool, 16)]

/-- The entry: the frame, the header at RDI, the label regions (the pool 16-aligned); the label
regions' words and the header's (as loaded, so that a cut's header ghosts are the entry's loads). -/
def entry : Cut2 :=
  { Cut2.entry frameSize [(Reg64.rdi.idx, 32)] L.labs (lw ++ hdrL) (L.ix 33) [2, 3, 4] [alignFact 4 16] with
    dirty := [(0, 0, 112)] }

/-- The label regions' indices. -/
def labsI : List (Label × Nat) := [(gotLabel "free", 2), (gotLabel "memmove", 3), (L.pool, 4)]

/-- The registers every cut knows: RSP, the header, the old `bucket_mask` and `items`. -/
def keep : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0), (L.rMask, v 22), (L.rItems, v 23)]
/-- Resizing: the old and new `ctrl`, the new `bucket_mask`. -/
def cp : List (Reg64 × Sym) := L.keep ++ [(.rdi, v 21), (.rcx, v 24), (.rax, v 25)]
/-- The scan of the old table: R8 the group's first bucket, R9 `Fold`'s multiplier, R10 the group's
control bytes, R11 the entries left. -/
def scan : List (Reg64 × Sym) := 
  L.cp ++ [(.r8, v 27), (L.rS .r9, foldK), (L.rS .r10, v 30), (L.rS .r11, v 29)]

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

/-- `.LBB_7` (links' 61), a full bucket left in the group: region 5 its key. -/
def c61 : Cut2 where
  i := L.ix 61
  rs := base5 ++ [(31, L.ksz)]
  regs := L.scan ++ [(L.rS .rbp, v 28)]
  words := ws1
  aliases := [(L.keyA (v 27) (v 28), 5, L.esz)]
  labels := L.labsI
  ro := [2,3,4,5]
  born := [5]
  dirty := [(0,0,112)]

/-- The probe for the entry: R14 its bucket, RDX its hash, R13 the group. -/
def prb : List (Reg64 × Sym) := 
  L.scan ++ [(L.rS .rbp, v 28), (.r14, v 39), (L.rS .rdx, v 36), (L.rS .r13, v 34)]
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

/-- `.LBB_10` (links' 77), a group with a special byte (ESI): region 5 the slot's byte, 6 the first
group (the fix-up). -/
def c77 : Cut2 where
  i := L.ix 77
  rs := base5 ++ [(31, 1), (24, 16)]
  regs := L.prb ++ [(.rsi, v 37)]
  words := ws1
  bounds := [alignFact 6 16]
  aliases := [(slotAddr, 5, 0), (v 24, 6, 0)]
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
  regs := L.scan ++ [(L.rS .rbp, v 28), (.r14, v 39), (L.rS .rdx, v 41), (L.rS .r13, v 40), (.rsi, v 38)]
  words := ws1
  aliases := [(.bin .add .W64 (v 24) (v 40), 5, -16),
    (.bin .add .W64 (v 24) (L.mulS (.un .not .W64 (v 38))), 6, 0),
    (.bin .add .W64 (v 21) (L.mulS (.un .not .W64 (v 39))), 7, 0)]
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

/-- After `free` (links' 150): the register of the old `bucket_mask` holds the block's size. -/
def c150 : Cut2 where
  i := L.ix 150
  rs := base5
  regs := [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0), (L.rItems, v 23)]
  words := frameW ++ lw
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
def il : List (Reg64 × Sym) := L.ip ++ [(.rax, v 47), (.rcx, .lit 0), (L.rI .rsi, foldK)]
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
def ib : List (Reg64 × Sym) := L.il ++ [(L.rI .rdi, v 48), (L.rI .r8, v 49)]
/-- `.LBB_25` (links' 193), the bucket's entry placed: region 5 its key. -/
def c193 : Cut2 where
  i := L.ix 193
  rs := base5 ++ [(31, L.ksz)]
  regs := L.ib
  words := ws0
  aliases := [(v 49, 5, L.esz)]
  labels := L.labsI
  ro := [2,3,4,5]
  born := [5]
  dirty := [(0,0,112)]
/-- Its hash (RDX) and the probe's first group (R9). -/
def ih : List (Reg64 × Sym) := L.ib ++ [(L.rI .rdx, v 50), (.r9, v 51)]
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
  regs := L.il ++ [(L.rI .rdi, v 56), (L.rI .rdx, v 41)]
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
  regs := L.il ++ [(L.rI .rdi, v 48), (.r9, v 58), (.rbp, v 56), (L.rI .rdx, v 41), (.r11, v 57), (L.rI .r8, v 49)]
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
  regs := L.il ++ [(L.rI .rdi, v 48), (.r9, v 58), (L.rE, v 59)]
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

/-- The cuts of the walks: the cuts above, and the panic's call (links' 302). -/
def cuts : List Nat := [33, 42, 54, 61, 73, 77, 83, 90, 103, 131, 150, 161, 173, 178, 188, 264, 193,
  199, 239, 204, 210, 254, 259, 228, 280, 284, 302].map L.ix

/-- A cut of the function: the base regions first, the label regions `labsI`, its dirty ranges the
frame, its windows born. -/
def cutOk (A : Cut2) : Bool :=
  A.rs.take 5 == base5 && A.labels == L.labsI && A.dirty.all (· == (0, 0, 112)) &&
    (List.range A.rs.length).all fun r => decide (r < 5) || A.born.contains r

/-- The constant pools the copy reads. -/
def pools : List (Label × List UInt8) := [(L.pool, List.replicate 16 ctrlDeleted)]

end Copy

/-- A group's lanes: region `r`'s first 16 bytes. -/
def grp (r : Nat) : List Sym := [.load r 0 8, .load r 8 8]

/-- A group's mask of top bits. -/
def msk (r : Nat) : Sym := movmskB 16 (grp r)

/-- A leaf's write range: in the frame below the return address, or inside a window. -/
def limOk' (A : Cut2) (q : Nat × Nat × Nat) : Bool :=
  (q.1 == 0 && decide (q.2.2 ≤ 112)) || (decide (5 ≤ q.1) && decide (q.2.2 ≤ sizeAt A.toCut q.1))

/-- A leaf's writes, by its ranges: in the frame below the return address, or inside a window. -/
def limOk (A : Cut2) (lim : List (Nat × Nat × Nat)) : Bool := lim.all (limOk' A)

end

end ProverX64V3Clmul.Hash
