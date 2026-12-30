module

public import Elf.X64.Sym.Walk
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentOver

/-!
# `Segment::over` (x86-64): the cuts

`Segment::over(self, c)` (`segments.rs:545`, `ProverX64V3Clmul.Execute.SegmentOver.code`) is run by
walks of the symbolic executor from cut to cut. The cuts (directive indices of `code`):

- `0`: the entry: six pushes, 120 bytes of locals, the `foreign` test and `abandoned |= foreign`,
  `c`'s hash;
- `37` (`.LBB522_1`): a group of the overlay's probe for `c`; `44` (`.LBB522_2`) a matching byte;
  `51` its bucket's key compared with `c`;
- `70` (`.LBB522_6`): `c` not in the overlay: `growth_left` zero to `117`, the seeds empty to `133`,
  else the seeds' probe;
- `117` (`.LBB522_7`): `reserve_rehash` of the overlay, back at `127`;
- `81` (`.LBB522_10`): a group of the seeds' probe; `88` (`.LBB522_11`) a matching byte; `94` its
  bucket's key compared with `c`; `109` (`.LBB522_15`) the seed found, copied to the frame;
- `133` (`.LBB522_16`): no seed: `UNWRITTEN` for `next` or `foreign`, else `141`; `141` the page
  test; `146` the page's pointer; `150` the static `UNWRITTEN`; `152` (`.LBB522_20`) the page's cell,
  copied to the frame;
- `158` (`.LBB522_22`): the insert slot's search, its first group; `213` (`.LBB522_24`) a further
  group; `174` the slot's control byte; `222` (`.LBB522_26`) the fix-up's group at `0`, `226` its
  byte;
- `177` (`.LBB522_27`): the slot's control byte written, `181` the mirror's, then the bucket and the
  header;
- `201` (`.LBB522_29`): the cell's address, the pops, `ret`.

Region 0 is the frame: the 184 bytes from 176 below the entry's RSP (a callee's return address at
0, the 120 bytes of locals at 8, the six pushes at 128, the return address at 176), so that frame
offset `o` of the code is region offset `o + 8`. Region 1 is the segment (RDI, 272 bytes).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Callee.Over

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- The frame's bytes. -/
abbrev frameBytes : Nat := 184

/-- The walks' cuts. -/
def cuts : List Nat :=
  [37, 44, 51, 70, 117, 127, 81, 88, 94, 109, 133, 141, 146, 150, 152, 158, 213, 174, 222, 226,
    177, 181, 201]

/-- The growth and items lookup. -/
def poolLabel : Label := ".LCPI522_0"

/-- `Cell::UNWRITTEN`. -/
def unwrittenLabel : Label := ".Lanon.fa7bb112913a791c48da4d7d7df50f96.178"

/-- XMM0 to XMM3 as their atoms. -/
def xL (r : RegMm) : List Sym := mkLanes 8 (Sym.vreg r)

/-- `S` with XMM0 to XMM3 their atoms. -/
def withX (S : SState) : SState :=
  (((S.setVReg .mm0 (xL .mm0)).setVReg .mm1 (xL .mm1)).setVReg .mm2 (xL .mm2)).setVReg .mm3
    (xL .mm3)

/-- RSP at frame offset `0`, RDI the segment. -/
def body : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.rdi, .ptr 1 0)]

/-- The frame's 16-aligned locals the code moves by `vmovdqa`/`vmovaps`: `16(%rsp)` and
`96(%rsp)` (the entry's RSP is `8` modulo `16`). -/
def frameAl : List (Sym × Nat) := [alignFactAt 0 24 16, alignFactAt 0 104 16]

/-- The entry: the frame (RSP at its offset 176), the segment. -/
def entryS : SState := init [frameBytes, 272] [(.rsp, .ptr 0 176), (.rdi, .ptr 1 0)]

/-- The frame and the segment. -/
def segS : SState := withX (init [frameBytes, 272] body [] frameAl)

/-- A group of a probe at `RAX + (R8 & RCX)`, region 2. -/
def grpS : SState :=
  withX (initRo [2] [frameBytes, 272, 16] body [] frameAl
    [(mkAdd64 (.reg .rax) (mkBin .and .W64 (.reg .r8) (.reg .rcx)), 2, 0)])

/-- The overlay's key compared, 48 below `RAX + R10`, region 2. -/
def cmpS : SState :=
  withX (initRo [2] [frameBytes, 272, 4] body [] frameAl [(mkAdd64 (.reg .rax) (.reg .r10), 2, 48)])

/-- `RAX + 8 R10`, a seed's bucket's end. -/
def seedEnd : Sym := mkAdd64 (.reg .rax) (mkBin .mul .W64 (.reg .r10) (.lit 8))

/-- A seed's key compared, 40 below `RAX + 8 R10`, region 2. -/
def seedCmpS : SState :=
  withX (initRo [2] [frameBytes, 272, 4] body [] frameAl [(seedEnd, 2, 40)])

/-- The seed found: its cell, 32 below `RAX + 8 R10`, region 2. -/
def seedS : SState :=
  withX (initRo [2] [frameBytes, 272, 32] body [] frameAl [(seedEnd, 2, 32)])

/-- The page's pointer, at `R11 + 8 RCX`, region 2. -/
def pagePtrS : SState :=
  withX (initRo [2] [frameBytes, 272, 8] body [] frameAl
    [(mkAdd64 (.reg .r11) (mkBin .mul .W64 (.reg .rcx) (.lit 8)), 2, 0)])

/-- The static `UNWRITTEN`, region 2. -/
def staticS : SState :=
  withX (initRo [2] [frameBytes, 272, 32] body [(unwrittenLabel, 2)] frameAl)

/-- A cell at RAX, region 2. -/
def cellS : SState :=
  withX (initRo [2] [frameBytes, 272, 32] body [] frameAl [(.reg .rax, 2, 0)])

/-- The insert's first group, at `ctrl + (R15 & mask)`, region 2. -/
def slot0S : SState :=
  withX (initRo [2] [frameBytes, 272, 16] body [] frameAl
    [(mkAdd64 (.load 1 120 8) (mkBin .and .W64 (.reg .r15) (.load 1 128 8)), 2, 0)])

/-- A further group of the insert, at `RCX + ((R15 + R8) & RAX)`, region 2. -/
def slotGS : SState :=
  withX (initRo [2] [frameBytes, 272, 16] body [] frameAl
    [(mkAdd64 (.reg .rcx) (mkBin .and .W64 (mkAdd64 (.reg .r8) (.reg .r15)) (.reg .rax)), 2, 0)])

/-- A control byte at `RCX + RDX`, region 2. -/
def byteS : SState :=
  withX (initRo [2] [frameBytes, 272, 1] body [] frameAl [(mkAdd64 (.reg .rcx) (.reg .rdx), 2, 0)])

/-- The group at RCX (16-aligned), region 2. -/
def fixS : SState :=
  withX (initRo [2] [frameBytes, 272, 16] body [] (alignFact 2 16 :: frameAl) [(.reg .rcx, 2, 0)])

/-- The slot's control byte written: region 2. -/
def slotS : SState :=
  withX (init [frameBytes, 272, 1] body [] frameAl [(mkAdd64 (.reg .rcx) (.reg .rdx), 2, 0)])

/-- `-48` times the slot, as `neg; lea (%rdx, %rdx, 2); shl $4` leave it in RDX. -/
def slotOff : Sym :=
  .bin .shl .W64 (.bin .add .W64 (.un .neg .W64 (.reg .rdx))
    (.bin .mul .W64 (.un .neg .W64 (.reg .rdx)) (.lit 2))) (.lit 4)

/-- The mirror's byte written, region 2 at `RCX + R9 + 16`; the slot's bucket, region 3, 48 below
`RCX + slotOff`; the lookup, region 4, read-only. -/
def mirrorS : SState :=
  withX (initRo [4] [frameBytes, 272, 1, 48, 16] body [(poolLabel, 4)] (alignFact 4 16 :: frameAl)
    [(mkAdd64 (.reg .rcx) (.reg .r9), 2, -16), (mkAdd64 (.reg .rcx) slotOff, 3, 48)])

/-- After `reserve_rehash`: the frame, the segment, its address at frame offset `56`. -/
def backS : SState :=
  { withX (init [frameBytes, 272] [(.rsp, .ptr 0 8)] [] frameAl) with
    known := [⟨0, 64, 8, .ptr 1 0⟩] }

/-- The exit: the frame. -/
def exitS : SState := withX (init [frameBytes] [(.rsp, .ptr 0 8)])

end

end ProverX64V3Clmul.Execute.SegWalk.Callee.Over
