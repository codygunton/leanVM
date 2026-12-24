module

public import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteFoldClosure0

/-!
# The names' `reserve_rehash`, x86v3clmul: the cuts of the resize

`RawTable<(&str, u32)>::reserve_rehash` (`ProverX64V3Clmul.Execute.ExecuteFoldClosure0`) by its
cuts (`Elf.X64.Sym.Cfg.Cut2`), on the resize `StrRehashSpec`'s precondition leaves live (a full
table without `DELETED` bytes: the in-place rehash at `.LBB273_25`, directive 163, is a cut no walk
leaves). Region 0 is the frame: the 128 bytes below the entry's RSP (six pushes, 72 bytes of
locals, a callee's return address) and the entry's return address; RSP is `ptr 0 8` in the body.
Its words: the old items at 16 (`8(%rsp)`), the old `bucket_mask` at 24, the new `growth_left` at
32, the header's address at 40, `fallible_with_capacity`'s result at 48 to 80. Region 1 is the
table's header (RDI, 32 bytes), region 2 `free`'s GOT slot. From region 3 on, a cut's regions are
windows (`born`): a group of control bytes, a control byte, an entry, a key's bytes.

The ghosts: 21, 22, 23 the old table's `ctrl`, `bucket_mask`, `items`; 24 to 27 the new table's
`ctrl`, `bucket_mask`, `growth_left`, `items`; the scan of the old table's full buckets: 28 the
group's first bucket (R9), 29 the group's full buckets left (EBP), 30 the group's address (R11), 31
the entries left (R14), 32 `-3` times the bucket (RCX), 39 the bucket (R13); the key: 33 its
cursor (R8), 42 its length (RBX), 43 the bytes left in pairs (R15), 44 the hash so far (RDX), 45
the hash (RCX); the probe in the new table: 34 the group (RDX), 46 the stride (RBX), 47 the group's
special bytes (R8D), 35 the slot (R8), 37 the slot less 16 masked (RDX), 38 `h2` (RCX); the copy:
40 and 41 `-3` times the old bucket less one and the slot less one (RCX, RDX). Windows' bases are
ghosts 60 and up.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.StrRehash

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The frame below the entry's RSP. -/
abbrev frameSize : Nat := 128

/-- The label regions: `free`'s GOT slot. -/
def labs : List (Label × Nat) := gotLabs ["free"]

/-- The label regions' words. -/
def lw : List Write := gotWords 1 ["free"]

/-- The header's words at the entry, as loaded: the old table's `ctrl`, `bucket_mask`, `items`. -/
def hdrL : List Write := [⟨1, 0, 8, .load 1 0 8⟩, ⟨1, 8, 8, .load 1 8 8⟩, ⟨1, 24, 8, .load 1 24 8⟩]

/-- The entry: the frame, the header at RDI, `free`'s slot; `fallible_with_capacity` returns to 34. -/
def entry : Cut2 := Cut2.entry frameSize [(Reg64.rdi.idx, 32)] labs (lw ++ hdrL) 34 [2]

/-- The regions every cut has: the frame, the header, the slot. -/
def base3 : List (Nat × Nat) := [(17, frameSize + 8), (Reg64.rdi.idx, 32), (18, 8)]

/-- The label regions' indices. -/
def labsI : List (Label × Nat) := [(gotLabel "free", 2)]

/-- Ghost `i`. -/
abbrev v (i : Nat) : Sym := .var i

/-- `Fold`'s multiplier, `0x9e3779b97f4a7c15`, as `movabsq` loads it. -/
def K : Sym := .lit 11400714819323198485

/-- The frame's words: the return address and the six pushed registers. -/
def frameW : List Write :=
  [⟨0, 128, 8, v 16⟩, ⟨0, 120, 8, v Reg64.rbp.idx⟩, ⟨0, 112, 8, v Reg64.r15.idx⟩,
    ⟨0, 104, 8, v Reg64.r14.idx⟩, ⟨0, 96, 8, v Reg64.r13.idx⟩, ⟨0, 88, 8, v Reg64.r12.idx⟩,
    ⟨0, 80, 8, v Reg64.rbx.idx⟩]

/-- The header's words: the old table's `ctrl`, `bucket_mask`, `items`. -/
def hdrW : List Write := [⟨1, 0, 8, v 21⟩, ⟨1, 8, 8, v 22⟩, ⟨1, 24, 8, v 23⟩]

/-- The words every cut before the header's writes knows: the frame's, the slot's, the header's,
the old `bucket_mask` at `16(%rsp)`, `fallible_with_capacity`'s result. -/
def ws0 : List Write :=
  frameW ++ lw ++ hdrW ++
    [⟨0, 24, 8, v 22⟩, ⟨0, 48, 8, v 24⟩, ⟨0, 56, 8, v 25⟩, ⟨0, 64, 8, v 26⟩, ⟨0, 72, 8, v 27⟩]

/-- With the copy's spills: the old items at `8(%rsp)`, the new `growth_left` at `24(%rsp)`, the
header's address at `32(%rsp)`. -/
def ws1 : List Write := ws0 ++ [⟨0, 16, 8, v 23⟩, ⟨0, 32, 8, v 26⟩, ⟨0, 40, 8, .ptr 1 0⟩]

/-- A cut of the resize at `i`: the base regions and the windows `win`, the registers `regs`, the
words `ws`, the windows' aliases `al` and alignment facts `bd`, the read-only windows `roW`, its
calls returning to `ret`. -/
def mk (i : Nat) (win : List (Nat × Nat)) (regs : List (Reg64 × Sym)) (ws : List Write)
    (al : List (Sym × Nat × Int) := []) (bd : List (Sym × Nat) := []) (roW : List Nat := [])
    (ret : Nat := 0) : Cut2 where
  i := i
  rs := base3 ++ win
  regs := (.rsp, .ptr 0 8) :: regs
  words := ws
  aliases := al
  bounds := bd
  labels := labsI
  ro := 2 :: roW
  born := (List.range win.length).map (3 + ·)
  dirty := [(0, 0, frameSize)]
  ret := ret

/-- After `fallible_with_capacity` (34): R12 the header, RBP the old items, R15 the old mask. -/
def c34 : Cut2 :=
  mk 34 [] [(.r12, .ptr 1 0), (.rbp, v 23), (.r15, v 22)] ws0 (ret := 195)

/-- The copy's registers: the old and new `ctrl`, the new `bucket_mask`, the old one in R15. -/
def cp : List (Reg64 × Sym) := [(.rdi, v 21), (.rsi, v 24), (.rax, v 25), (.r15, v 22)]

/-- The scan's start (45): region 3 the old table's first group. -/
def c45 : Cut2 :=
  mk 45 [(60, 16)] (cp ++ [(.rbp, v 23)]) ws1 [(v 21, 3, 0)] [alignFact 3 16] [3] 195

/-- The scan's registers: R9 the group's first bucket, EBP its full buckets left, R10 `Fold`'s
multiplier, R11 the group's address, R14 the entries left. -/
def scan : List (Reg64 × Sym) :=
  cp ++ [(.r9, v 28), (.rbp, v 29), (.r10, K), (.r11, v 30), (.r14, v 31)]

/-- `.LBB273_5` (53), the group's next full bucket, if any. -/
def c53 : Cut2 := mk 53 [] scan ws1 (ret := 195)

/-- `.LBB273_6` (57), the scan's next group: region 3 the group at R11 + 16. -/
def c57 : Cut2 :=
  mk 57 [(61, 16)] scan ws1 [(v 30, 3, -16)] [alignFact 3 16] [3] 195

/-- The bucket's entry (70): R13 the bucket, RCX `-3` times it; region 3 its 24 bytes. -/
def c70 : Cut2 :=
  mk 70 [(62, 24)] (scan ++ [(.r13, v 39), (.rcx, v 32)]) ws1
    [(.bin .add .W64 (v 21) (.bin .mul .W64 (v 32) (.lit 8)), 3, 24)] [] [3] 195

/-- The key's registers: R13 the bucket, RBX its length, R8 its cursor, RDX the hash so far. -/
def key : List (Reg64 × Sym) := scan ++ [(.r13, v 39), (.rbx, v 42), (.r8, v 33), (.rdx, v 44)]

/-- `.LBB273_15` (88), a pair of the key's bytes: region 3 the two bytes at R8, R15 the bytes left
in pairs. -/
def c88 : Cut2 :=
  mk 88 [(63, 2)] ((scan.filter (·.1 != .r15)) ++ [(.r13, v 39), (.rbx, v 42), (.r8, v 33),
    (.rdx, v 44), (.r15, v 43)]) ws1 [(v 33, 3, 0)] [] [3] 195

/-- `.LBB273_17` (104), the key's last byte: region 3 the byte at R8. -/
def c104 : Cut2 := mk 104 [(64, 1)] key ws1 [(v 33, 3, 0)] [] [3] 195

/-- The probe's registers: R13 the bucket, RCX the hash. -/
def prb : List (Reg64 × Sym) := scan ++ [(.r13, v 39), (.rcx, v 45)]

/-- The probe's first group (117): region 3 the new table's 16 bytes at RSI + RDX. -/
def c117 : Cut2 :=
  mk 117 [(65, 16)] (prb ++ [(.rdx, v 34)]) ws1 [(.bin .add .W64 (v 24) (v 34), 3, 0)] [] [3] 195

/-- `.LBB273_21`'s load (152), the probe's next group: RBX the stride. -/
def c152 : Cut2 :=
  mk 152 [(65, 16)] (prb ++ [(.rdx, v 34), (.rbx, v 46)]) ws1
    [(.bin .add .W64 (v 24) (v 34), 3, 0)] [] [3] 195

/-- The slot's byte (125): R8 the slot; region 3 its byte. -/
def c125 : Cut2 :=
  mk 125 [(66, 1)] (prb ++ [(.rdx, v 34), (.r8, v 35)]) ws1
    [(.bin .add .W64 (v 24) (v 35), 3, 0)] [] [3] 195

/-- `.LBB273_23` (159), a full slot (a small table's mirror): region 3 the new table's first
group. -/
def c159 : Cut2 :=
  mk 159 [(67, 16)] prb ws1 [(v 24, 3, 0)] [alignFact 3 16] [3] 195

/-- The slot's control byte and its mirror (133): R8 the slot, RDX its mirror less 16, RCX `h2`;
region 3 the slot's byte, 4 the mirror's. -/
def c133 : Cut2 :=
  mk 133 [(66, 1), (68, 1)]
    ((scan.filter (·.1 != .rbp)) ++ [(.rbp, v 29), (.r13, v 39), (.r8, v 35), (.rdx, v 37),
      (.rcx, v 38)]) ws1
    [(.bin .add .W64 (v 24) (v 35), 3, 0), (.bin .add .W64 (v 24) (v 37), 4, -16)] [] [] 195

/-- The entry's copy (140): RCX `-3` times the old bucket less one, RDX the slot's; region 3 the old
entry, 4 the new. -/
def c140 : Cut2 :=
  mk 140 [(62, 24), (69, 24)] (scan ++ [(.rcx, v 40), (.rdx, v 41)]) ws1
    [(.bin .add .W64 (v 21) (.bin .mul .W64 (v 40) (.lit 8)), 3, 0),
      (.bin .add .W64 (v 24) (.bin .mul .W64 (v 41) (.lit 8)), 4, 0)] [] [3] 195

/-- `.LBB273_25` (163), the in-place rehash: dead under `StrRehashSpec`'s precondition. -/
def c163 : Cut2 := mk 163 [] [(.r12, .ptr 1 0), (.rbp, v 23), (.r15, v 22)] ws0

/-- After `free` (195): the header written, RDI the old block. -/
def c195 : Cut2 where
  i := 195
  rs := base3
  regs := [(.rsp, .ptr 0 8)]
  words := frameW ++ lw
  labels := labsI
  ro := [2]
  dirty := [(0, 0, frameSize), (1, 0, 32)]

/-- The cuts of the walks: the cuts above and the overflow's panic (`.LBB273_60`, 398). -/
def cuts : List Nat := [34, 45, 53, 57, 70, 88, 104, 117, 125, 133, 140, 152, 159, 163, 195, 398]

end

end ProverX64V3Clmul.Execute.ExecOnce.StrRehash
