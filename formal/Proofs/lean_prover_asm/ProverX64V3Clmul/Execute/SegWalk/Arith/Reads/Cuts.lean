module

public import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import ProverX64V3Clmul.Field.Powers.Exec

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `reads`: the cuts

`read a`, `read b` (`Machine::read` for `Segment`, `segments.rs:643`, inlined), then the sum or
the product. Directives of `ProverX64V3Clmul.Execute.SegmentsSegment.code`, per read (`a`, then
`b`):

| `a` | `b` | cut | what |
|---|---|---|---|
| 8895 | 9000 | `E`, `J` | `ensure`, the own test; `J` first bumps `nbump` for `a` |
| 8924 | 9030 | `V1`, `V2` | not own: `over` |
| 8919 | 9025 | `P1`, `P2` | own, its page in range: the page table's slot (region 3) |
| 8935 | 9040 | `C1o`, `C2o` | own: the cell in its page (region 4), copied; then its count |
| 8929 | 9034 | `O1`, `O3` | after `over` (not own) |
| 8935 | 9040 | `C1v`, `C2v` | not own: the overlay cell (region 3), copied |
| 8978 | 9137 | `Q1`, `Q2` | `over` again |
| 8982 | 9141 | `O2`, `O4` | after the second `over`: the count; the pending count's push |
| 8991 | 9150 | `F1`, `F2` | the pending counts full: `grow_one<(u8, u32)>` |
| 8993 | 9152 | `G1`, `G2` | the push: `nbump` in R13, the length in R14 (R12) |
| 8996 | 9155 | `H1`, `H2` | the push's slot (region 3) |

then `M` (9086, `MUL`'s product), `A` (9117, the unreduced product), `B` (9126, `d0`, `d1`
reduced) and `X` (9167, `put`'s entry), where `XOR`'s sum (9163) also arrives. Every bounds check
fails to `.LBB520_898` (9665, `Arith/Stop.lean`).

Region 0 is the frame from `R - 8` (ghost 17), region 1 the segment (20), region 2 the product's
lookup `.LCPI520_1` (62, read-only, in every cut: a label region carries over only from the
entry). The ghosts: `aa`, `ab`,
`ac`, the tag (56 to 59, the frame's `32`, `24`, `48`, `112`); the page table's slot (60), the
cell (63), the push's slot (61), the own range's ends (40, 41), the pending counts' pointer (49); `a`'s lanes (25, 26,
27: `64(%rsp)`, `72`, RBX), `b`'s (22, 23, 24: `32(%rsp)`, `40`, R14), as `Field.Powers`' `p` and
`x`; `used` (44, 45); `over`'s result (46); `nbump`, the pending count's length (47, 48); the
product's coefficients (31 to 36) and reduced limbs (37, 38); the value's lanes at `X` (50 to 52); `a`'s and `b`'s counts
before the reads (64, 65).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Reads

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Field.Powers (tableLanes gSpillLo gSpillHi maskB cl xr)

@[expose] public section

/-- The product's lookup, `.LCPI520_1` (`G_SPILL`'s nibbles, `Field.Powers.gSpillLo`, `gSpillHi`). -/
def spill1Label : Label := ".LCPI520_1"

/-- The frame (ghost 17, `R - 8`, 2808 bytes), the segment (20), the product's lookup (62). -/
def rsFS : List (Nat × Nat) := [(17, 2808), (20, 272), (62, 16)]

/-- Where the piece writes: a callee's return slot, `24(%rsp)` to `48`, `64` to `80`, `144` to
`176`, the segment. -/
def dirtyRs : List (Nat × Nat × Nat) :=
  [(0, 0, 8), (0, 32, 56), (0, 72, 88), (0, 152, 184), (1, 0, 272)]

/-- The lookup's words. -/
def lkW : List Write := [⟨2, 0, 8, .lit gSpillLo⟩, ⟨2, 8, 8, .lit gSpillHi⟩]

/-- The frame's words at the entry: the segment (`0`), `aa`, `ab`, `ac`, the tag, the pending
counts' `RawVec` (`176`, the segment's `48`). -/
def eW : List Write :=
  [⟨0, 8, 8, .ptr 1 0⟩, ⟨0, 40, 8, .var 56⟩, ⟨0, 32, 8, .var 57⟩, ⟨0, 56, 8, .var 58⟩,
    ⟨0, 120, 1, .var 59⟩, ⟨0, 184, 8, .ptr 1 48⟩]

/-- `a`'s count, spilled to `144(%rsp)` (ghost 64), `b`'s to `24` (65): the row's. -/
def kaW : List Write := [⟨0, 152, 8, .var 64⟩]
def kbW : List Write := [⟨0, 32, 8, .var 65⟩]

/-- After `read a`: `32(%rsp)` no longer `aa`, `144` its count. -/
def eW2 : List Write :=
  kaW ++ [⟨0, 8, 8, .ptr 1 0⟩, ⟨0, 32, 8, .var 57⟩, ⟨0, 56, 8, .var 58⟩, ⟨0, 120, 1, .var 59⟩,
    ⟨0, 184, 8, .ptr 1 48⟩]

/-- After `read b`'s copy: `24(%rsp)` no longer `ab`. -/
def eW3 : List Write :=
  kaW ++ [⟨0, 8, 8, .ptr 1 0⟩, ⟨0, 56, 8, .var 58⟩, ⟨0, 120, 1, .var 59⟩, ⟨0, 184, 8, .ptr 1 48⟩]

/-- After `read b`'s count: `24(%rsp)` holds it. -/
def eW4 : List Write := kbW ++ eW3

/-- `a`'s lanes `0`, `1` at `64(%rsp)`. -/
def vaW : List Write := [⟨0, 72, 8, .var 25⟩, ⟨0, 80, 8, .var 26⟩]

/-- `b`'s lanes `0`, `1` at `32(%rsp)`. -/
def vbW : List Write := [⟨0, 40, 8, .var 22⟩, ⟨0, 48, 8, .var 23⟩]

/-- A born region's dirty range: all of it. -/
def bornDirty (rs : List (Nat × Nat)) (r : Nat) : Nat × Nat × Nat :=
  (r, 0, ((rs[r]?).map (·.2)).getD 0)

/-- A cut of the piece at `i`, over the frame, the segment and the lookup, then `more`: RSP the
frame's `8`, the copies' 16-byte stores and the lookup aligned, the lookup read-only. -/
def mk (i : Nat) (more : List (Nat × Nat)) (regs : List (Reg64 × Sym)) (ws : List Write)
    (al : List (Sym × Nat × Int) := []) (ro born : List Nat := []) (ret : Nat := 0) : Cut2 where
  i := i
  rs := rsFS ++ more
  regs := (.rsp, .ptr 0 8) :: regs ++ [(.r15, .var 15)]
  words := ws ++ lkW
  aliases := al
  bounds := [alignFactAt 0 72 16, alignFactAt 0 40 16, alignFact 2 16]
  labels := [(spill1Label, 2)]
  ro := 2 :: ro
  born := born
  dirty := dirtyRs ++ born.map (bornDirty (rsFS ++ more))
  ret := ret

/-- A cell's page, `c / 2^16`, of the cell (a `u32`) the ghost `v` holds. -/
def hiS (v : Nat) : Sym := .bin .shr .W32 (.var v) (.lit 16)

/-- The page table's slot of that page, as the code forms its address. -/
def slotA (v : Nat) : Sym :=
  mkAdd64 (mkAdd64 (.load 1 72 8) (mkBin .mul .W64 (hiS v) (.lit 8))) (.lit 0)

/-- The cell's offset in its page, `32 (c % 2^16)`. -/
def offS (v : Nat) : Sym :=
  .bin .shl .W32 (.un (.zext .W16) .W32 (.un (.bytes 0 2) .W64 (.var v))) (.lit 5)

/-- The cell (region 4) from the page's pointer in the slot (region 3). -/
def cellAl (v : Nat) : List (Sym × Nat × Int) :=
  [(mkAdd64 (.load 3 0 8) (offS v), 4, 0),
    (mkAdd64 (.load 3 0 8) (mkBin .mul .W64 (offS v) (.lit 1)), 4, 0)]

/-- `c + 1`. -/
def a1 (v : Nat) : Sym := .bin .add .W64 (.var v) (.lit 1)

/-- The own range's ends the code keeps in EDX, ESI (ghosts 40, 41, the segment's `224`, `228`). -/
def own4 : List (Reg64 × Sym) := [(.rdx, .var 40), (.rsi, .var 41)]

/-- The pending counts' slot `len` (ghost `v`), as the code forms its address. -/
def pendB (v : Nat) : Sym := mkAdd64 (.var 49) (mkBin .mul .W64 (.var v) (.lit 8))

/-- The push's slot (region 3). -/
def pendAl (v : Nat) : List (Sym × Nat × Int) := [(pendB v, 3, 0), (mkAdd64 (pendB v) (.lit 0), 3, 0)]

/-! ## `read a` -/

/-- `.LBB520_1451`, `reads`' entry: R10 the segment, R12D `aa`, EBP `ab`. -/
def E : Cut2 := mk 8895 [] [(.r10, .ptr 1 0), (.r12, .var 12), (.rbp, .var 7)] eW

/-- `.LBB520_1456`, `aa` not own: `over(aa)` returns to `8929`. -/
def V1 : Cut2 :=
  mk 8924 [] [(.r10, .ptr 1 0), (.r12, .var 12), (.rbp, .var 7), (.rbx, a1 56)] eW (ret := 8929)

/-- `aa` own, its page in range: RDI the page, RBX `aa + 1`, RCX `used`; the slot (region 3). -/
def P1 : Cut2 :=
  mk 8919 [(60, 8)] ([(.r10, .ptr 1 0), (.r12, .var 12), (.rbp, .var 7), (.rdi, hiS 56),
    (.rbx, a1 56), (.rcx, .var 44)] ++ own4) eW [(slotA 56, 3, 0)] [3]

/-- `aa` own: RAX its cell (region 4). -/
def C1o : Cut2 :=
  mk 8935 [(60, 8), (63, 32)] ([(.r10, .ptr 1 0), (.r12, .var 12), (.rbp, .var 7),
    (.rax, .ptr 4 0), (.rcx, .var 44)] ++ own4) eW ((slotA 56, 3, 0) :: cellAl 56) [3] [4]

/-- After `over(aa)`: RAX its result, RBX `aa + 1`. -/
def O1 : Cut2 := mk 8929 [] [(.r12, .var 12), (.rbp, .var 7), (.rax, .var 46), (.rbx, a1 56)] eW

/-- `aa` not own: RAX its overlay cell (region 3). -/
def C1v : Cut2 :=
  mk 8935 [(63, 32)] ([(.r10, .ptr 1 0), (.r12, .var 12), (.rbp, .var 7), (.rax, .ptr 3 0),
    (.rcx, .var 44)] ++ own4) eW [] [] [3]

/-- `.LBB520_1465`, `a` copied: `over(aa)` again, returning to `8982`. -/
def Q1 : Cut2 :=
  mk 8978 [] [(.rdi, .ptr 1 0), (.r12, .var 12), (.rbp, .var 7), (.rbx, .var 27)] (eW ++ vaW)
    (ret := 8982)

/-- After the second `over(aa)`: RAX the overlay cell, RBX `a`'s lane 2. -/
def O2 : Cut2 :=
  mk 8982 [(63, 32)] [(.r12, .var 12), (.rbp, .var 7), (.rax, .ptr 3 0), (.rbx, .var 27)]
    (eW ++ vaW) [] [] [3]

/-- The pending counts full: `grow_one`, returning to `8993`. -/
def F1 : Cut2 :=
  mk 8991 [] [(.r12, .var 12), (.rbp, .var 7), (.rbx, .var 27), (.r13, .var 47), (.r14, .var 48)]
    (eW ++ kaW ++ vaW) (ret := 8993)

/-- `.LBB520_1468`, the push of `(nbump, aa)`: R13 `nbump`, R14 the length. -/
def G1 : Cut2 :=
  mk 8993 [] [(.r12, .var 12), (.rbp, .var 7), (.rbx, .var 27), (.r13, .var 47), (.r14, .var 48)]
    (eW ++ kaW ++ vaW)

/-- The push's slot (region 3), RAX the pending counts' pointer (ghost 49). -/
def H1 : Cut2 :=
  mk 8996 [(61, 8)] [(.rdi, .ptr 1 0), (.rax, .var 49), (.r12, .var 12), (.rbp, .var 7),
    (.rbx, .var 27), (.r13, .var 47), (.r14, .var 48)] (eW ++ kaW ++ vaW) (pendAl 48) [] [3]

/-! ## `read b` -/

/-- `.LBB520_1469`, `read a` done but its `nbump`. -/
def J : Cut2 := mk 9000 [] [(.rbp, .var 7), (.rbx, .var 27), (.rdi, .ptr 1 0)] (eW2 ++ vaW)

def V2 : Cut2 :=
  mk 9030 [] [(.rdi, .ptr 1 0), (.rbp, .var 7), (.rbx, .var 27), (.r14, a1 57)] (eW2 ++ vaW)
    (ret := 9034)

def P2 : Cut2 :=
  mk 9025 [(60, 8)] ([(.rdi, .ptr 1 0), (.rbp, .var 7), (.rbx, .var 27), (.r9, hiS 57),
    (.r14, a1 57), (.rcx, .var 45)] ++ own4) (eW2 ++ vaW) [(slotA 57, 3, 0)] [3]

def C2o : Cut2 :=
  mk 9040 [(60, 8), (63, 32)] ([(.rdi, .ptr 1 0), (.rbp, .var 7), (.rbx, .var 27),
    (.rax, .ptr 4 0), (.rcx, .var 45)] ++ own4) (eW2 ++ vaW) ((slotA 57, 3, 0) :: cellAl 57) [3] [4]

def O3 : Cut2 :=
  mk 9034 [] [(.rbp, .var 7), (.rbx, .var 27), (.rax, .var 46), (.r14, a1 57)] (eW2 ++ vaW)

def C2v : Cut2 :=
  mk 9040 [(63, 32)] ([(.rdi, .ptr 1 0), (.rbp, .var 7), (.rbx, .var 27), (.rax, .ptr 3 0),
    (.rcx, .var 45)] ++ own4) (eW2 ++ vaW) [] [] [3]

def Q2 : Cut2 :=
  mk 9137 [] [(.rdi, .ptr 1 0), (.rbp, .var 7), (.rbx, .var 27), (.r14, .var 24)]
    (eW2 ++ vaW ++ vbW) (ret := 9141)

def O4 : Cut2 :=
  mk 9141 [(63, 32)] [(.rbp, .var 7), (.rax, .ptr 3 0), (.rbx, .var 27), (.r14, .var 24)]
    (eW3 ++ vaW ++ vbW) [] [] [3]

def F2 : Cut2 :=
  mk 9150 [] [(.rbp, .var 7), (.rbx, .var 27), (.r14, .var 24), (.r13, .var 47), (.r12, .var 48)]
    (eW4 ++ vaW ++ vbW) (ret := 9152)

def G2 : Cut2 :=
  mk 9152 [] [(.rbp, .var 7), (.rbx, .var 27), (.r14, .var 24), (.r13, .var 47), (.r12, .var 48)]
    (eW4 ++ vaW ++ vbW)

def H2 : Cut2 :=
  mk 9155 [(61, 8)] [(.rdi, .ptr 1 0), (.rax, .var 49), (.rbp, .var 7), (.rbx, .var 27),
    (.r14, .var 24), (.r13, .var 47), (.r12, .var 48)] (eW4 ++ vaW ++ vbW) (pendAl 48) [] [3]

/-! ## The value -/

/-- A cut of the product: RSI `ac`. -/
def mkM (i : Nat) (regs : List (Reg64 × Sym)) (vr : List (RegMm × List Sym)) (ws : List Write) :
    Cut2 :=
  { mk i [] ((.rsi, .var 58) :: regs) ws with vregs := vr }

/-- `.LBB520_1483`, `MUL`: RBX, R14 the lanes `2`. -/
def M : Cut2 := mkM 9086 [(.rbx, .var 27), (.r14, .var 24)] [] (eW4 ++ vaW ++ vbW)

/-- The unreduced product: `d0`, `d1`'s low qwords (XMM3), high (XMM0) and their top nibbles
(XMM1), `d2` (XMM2), the lookup (XMM4). -/
def A : Cut2 :=
  mkM 9117 [] [(.mm1, [.bin .shr .W64 (.var 33) (.lit 60), .bin .shr .W64 (.var 34) (.lit 60)]),
    (.mm3, [.var 31, .var 32]), (.mm0, [.var 33, .var 34]), (.mm2, [.var 35, .var 36]),
    (.mm4, tableLanes)] eW4

/-- `d0`, `d1` reduced (XMM1); `d2`'s top nibble (XMM0). -/
def B : Cut2 :=
  mkM 9126 [] [(.mm1, [.var 37, .var 38]), (.mm0, [maskB, maskB]), (.mm2, [.var 35, .var 36]),
    (.mm4, tableLanes)] eW4

/-- `.LBB520_1489`, `put`'s entry: the value in XMM1 (lanes `0`, `1`) and R14 (lane `2`), RSI
`ac`. -/
def X : Cut2 :=
  { mk 9167 [] [(.r14, .var 52), (.rsi, .var 58)] eW4 with vregs := [(.mm1, [.var 50, .var 51])] }

/-! ## The ghosts the edges give -/

/-- `used = max(used, c + 1)` (`cmova`), `c` the ghost `v`. -/
def usedS (v : Nat) : Sym :=
  .ite (.and (.not (.cmp .ult .W64 (a1 v) (.load 1 248 8))) (.not (.cmp .eq .W64 (a1 v) (.load 1 248 8))))
    (a1 v) (.load 1 248 8)

/-- An own cell's address: the page's pointer plus `32 (c % 2^16)`. -/
def cellS (v : Nat) : Sym := .bin .add .W64 (.load 3 0 8) (offS v)

/-- `nbump`, zero-extended (`movzbl 265(%rax)`). -/
def nbumpS : Sym := .un (.zext .W8) .W32 (.load 1 265 1)

/-- The push's slot. -/
def pendS : Sym := mkAdd64 (.load 1 56 8) (mkBin .mul .W64 (.var 48) (.lit 8))

/-- The unreduced product's `d0`, `d1` qwords as the code forms them (`op` the low or high qword
of the carry-less products), `a`'s lanes `25`, `26`, `27` and `b`'s `22`, `23`, `24`. -/
def d0R (op : BinOp) : Sym :=
  xr (cl op (.var 27) (.var 24)) (xr (cl op (.var 26) (.var 23))
    (xr (cl op (xr (.var 27) (.var 26)) (xr (.var 24) (.var 23))) (cl op (.var 25) (.var 22))))
def d1R (op : BinOp) : Sym :=
  xr (cl op (xr (.var 26) (.var 25)) (xr (.var 23) (.var 22)))
    (xr (cl op (xr (.var 27) (.var 26)) (xr (.var 24) (.var 23))) (cl op (.var 25) (.var 22)))

/-- The directives the jumps of the piece's paths go to (`jumpTable code`'s entries). -/
def jt : List (Nat × Nat) :=
  [(8909, 8914), (8911, 8924), (8913, 8924), (8918, 9665), (8923, 8935), (8944, 8954),
    (8946, 8954), (8951, 8964), (8952, 9665), (8957, 8978), (8959, 8978), (8963, 9665),
    (8977, 9000), (8990, 8993), (9015, 9020), (9017, 9030), (9019, 9030), (9024, 9665),
    (9029, 9040), (9049, 9059), (9051, 9059), (9056, 9069), (9057, 9665), (9062, 9137),
    (9064, 9137), (9068, 9665), (9085, 9163), (9136, 9167), (9149, 9152), (9162, 9086)]

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Reads
