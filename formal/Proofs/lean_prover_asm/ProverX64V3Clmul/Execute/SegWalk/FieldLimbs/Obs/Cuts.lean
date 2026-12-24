module

public import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import ProverX64V3Clmul.Execute.SegWalk.ObsKit.Cuts

/-!
# `walk::<Segment>`'s `FieldLimbs` handler (x86-64), to the puts: the cuts

From the handler's entry `.LBB520_138` (directive 843): `len - 1 < 3` (else `core::panicking`, a
stop entry, from `.LBB520_1683`, 10582); the value's cell `t = fp + value` (`OutOfMemory` past
`MAX_CELLS` through `ExecError::new`, to the error exit 9593); its word read by an inlined
`Segment::observe`, the first lane into R14, the others to `48(%rsp)` and `24(%rsp)`; the observe
done at `.LBB520_534` (3072). As `BitDecomposeExp.Obs.Cuts`, at this handler's directives:

- `843` (`entry`): RDI the hint, R10 the segment;
- `859` (`afterErr`), `9593` (`exitErr`): after `ExecError::new` (the value's cell past
  `MAX_CELLS`), the error exit;
- `863` (`.LBB520_142`, `own1`): RBX `t`, the first own range's test;
- `875` (`pgO`), `878` (`cellO`): an own cell of the first range, its page's slot, the cell;
- `1862` (`pg2`): an own cell of the second range, its page's slot; `1863` (`.LBB520_331`,
  `cell`): the slot's cell (from `pg2`, or from `Segment::over`'s return `1518`, `overR`), BPL the
  not-own flag;
- `3055` (`.LBB520_531`, `ev`): the event `Unwritten(t)`; `grow_one<Event>` returns to `3063`
  (`.LBB520_533`, `evR`); `3068` (`evS`): the new event's slot;
- `3072` (`.LBB520_534`, `obs`): the observe done, the word's lanes in R14, `48(%rsp)`,
  `24(%rsp)`; `3074` (`hintL`): the hint read again, `base` and `len`;
- `3087` (`afterErrR`): after `ExecError::new` (the run past `MAX_CELLS`), to the error exit 9593;
- `3093` (`.LBB520_538`, `baseC`): the run's first cell in RBX, `len` in RBP.

`ObsKit`'s convention (`BitDecomposeExp.Obs.Cuts`); the hint's fields `value` (`4`, ghost 60),
`base` (`8`, 61), `len` (`12`, 62).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.FieldLimbs.Obs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The frame (ghost 17) and the segment (ghost 20): `PutKit.rs`. -/
def rs : List (Nat × Nat) := [(17, 2808), (20, 272)]

/-- With the hint's 16 bytes (ghost 50) as region 2. -/
def rsH : List (Nat × Nat) := ObsKit.rsH 16

/-- The loop's locals (`ObsKit.frameWords`). -/
abbrev frameWords : List Write := ObsKit.frameWords

/-- The hint's fields: `value` (`4`, ghost 60), `base` (`8`, 61), `len` (`12`, 62). -/
def hintWords : List Write := ObsKit.hintWords [(4, 4, 0), (8, 4, 0), (12, 4, 0)]

/-- Where the handler writes (`Contract.fwRs`, offsets from `R - 8`); the segment. The bounds
panics' spills of `panic_bounds_check`'s arguments (`184`, `480`, `776`) lead only to a stop
entry, so no cut states them. -/
def dirtyRs : List (Nat × Nat × Nat) :=
  [(0, 0, 8), (0, 32, 40), (0, 56, 64), (0, 200, 304), (0, 536, 624), (0, 856, 920),
    (1, 0, 272)]

/-- A born region 2 of 32 bytes (the slot's cell, the new event), dirty whole. -/
def cellDirty : List (Nat × Nat × Nat) := [(2, 0, 32)]

/-- A cut at `i`. -/
def mkCut (i : Nat) (r : List (Nat × Nat)) (regs : List (Reg64 × Sym)) (ws : List Write)
    (al : List (Sym × Nat × Int) := []) (born ro : List Nat := []) (ret : Nat := 0)
    (dirty : List (Nat × Nat × Nat) := dirtyRs) : Cut2 where
  i := i
  rs := r
  regs := regs ++ [(.r15, .var 15)]
  words := ws
  aliases := al
  bounds := []
  dirty := dirty
  born := born
  ro := ro
  ret := ret

/-- The words of the observe's cuts: the frame's, the segment's. -/
def words : List Write := frameWords ++ ObsKit.segWords

/-- `.LBB520_138`, the handler's entry: RDI the hint, R10 the segment. -/
def entry : Cut2 :=
  mkCut 843 rsH [(.rsp, .ptr 0 8), (.rdi, .ptr 2 0), (.r10, .ptr 1 0)]
    (words ++ hintWords) (ro := [2]) (ret := 859)

/-- After `ExecError::new` (the value's cell past `MAX_CELLS`): the error's word (ghost 40) and
its `u32` at `200(%rsp)` (ghost 42). -/
def afterErr : Cut2 :=
  mkCut 859 rs [(.rsp, .ptr 0 8)] (frameWords ++ [⟨0, 200, 8, .var 40⟩, ⟨0, 208, 8, .var 42⟩])

/-- `.LBB520_1550`, the error exit: RAX the error's word, RBX its `u32`. -/
def exitErr : Cut2 :=
  mkCut 9593 rs [(.rsp, .ptr 0 8), (.rax, .var 40), (.rbx, .un (.bytes 0 4) .W64 (.var 42))]
    (frameWords ++ [⟨0, 200, 8, .var 40⟩, ⟨0, 208, 8, .var 42⟩])

/-- `.LBB520_142`: RBX the cell `t`; `Segment::over` returns to 1518. -/
def own1 : Cut2 := mkCut 863 rs [(.rsp, .ptr 0 8), (.rbx, .var 33)] words (ret := 1518)

/-- The page table's slot's address, `pgt + 8 (t >> 16)` (`PutKit.pg_leaf`'s). -/
def slotSym : Sym := mkAdd64 (.var 45) (mkBin .mul .W64 (.var 37) (.lit 8))

/-- Directive 875, the first range's own cell: its page's slot (region 2, ghost 21); RAX the
page's index, RCX `t`'s `u32`, RDX the page table. -/
def pgO : Cut2 :=
  mkCut 875 (rs ++ [(21, 8)])
    [(.rsp, .ptr 0 8), (.rbx, .var 33), (.rax, .var 37), (.rcx, .un .trunc .W32 (.var 33)),
      (.rdx, .var 45), (.rdi, .ptr 1 0)] words [(slotSym, 2, 0)] (ro := [2])

/-- The first range's own cell's address, the page's pointer (ghost 48) and its offset. -/
def cellOSym : Sym := mkAdd64 (mkAdd64 (.var 48) (mkBin .mul .W64 (.var 36) (.lit 1))) (.lit 0)

/-- Directive 878, the first range's own cell (region 2, ghost 22, born): RAX the page's
pointer, RCX the cell's offset in its page. -/
def cellO : Cut2 :=
  mkCut 878 (rs ++ [(22, 32)])
    [(.rsp, .ptr 0 8), (.rbx, .var 33), (.rax, .var 48), (.rcx, .var 36), (.rdi, .ptr 1 0)]
    words [(cellOSym, 2, 0)] (born := [2]) (dirty := dirtyRs ++ cellDirty)

/-- Directive 1862, the second range's own cell: its page's slot (region 2, ghost 21); RAX the
cell's offset in its page, RCX the page's index, RDX the page table, BPL the not-own flag. -/
def pg2 : Cut2 :=
  mkCut 1862 (rs ++ [(21, 8)])
    [(.rsp, .ptr 0 8), (.rbx, .var 33), (.rbp, .var 34), (.rax, .var 36), (.rcx, .var 37),
      (.rdx, .var 45), (.rdi, .ptr 1 0)] words [(slotSym, 2, 0)] (ro := [2])

/-- Directive 1518, back from `Segment::over`: as `cell`. -/
def overR : Cut2 :=
  mkCut 1518 (rs ++ [(22, 32)])
    [(.rsp, .ptr 0 8), (.rbx, .var 33), (.rbp, .var 34), (.rax, .ptr 2 0)]
    frameWords (born := [2]) (dirty := dirtyRs ++ cellDirty)

/-- `.LBB520_331`, the slot's cell (region 2, ghost 22, at RAX, born); BPL the not-own flag. -/
def cell : Cut2 :=
  mkCut 1863 (rs ++ [(22, 32)])
    [(.rsp, .ptr 0 8), (.rbx, .var 33), (.rbp, .var 34), (.rax, .ptr 2 0)]
    frameWords (born := [2]) (dirty := dirtyRs ++ cellDirty)

/-- The word's lanes: the first in R14 (ghost `24`), the others at `48(%rsp)` and `24(%rsp)`
(ghosts `25`, `26`). -/
def laneWords : List Write := [⟨0, 56, 8, .var 25⟩, ⟨0, 32, 8, .var 26⟩]

/-- `.LBB520_531`, the event `Unwritten(t)`; `grow_one<Event>` returns to 3063. -/
def ev : Cut2 :=
  mkCut 3055 rs [(.rsp, .ptr 0 8), (.rbx, .var 33), (.r14, .var 24)] (frameWords ++ laneWords)
    (ret := 3063)

/-- `.LBB520_533`, the events' `Vec` with room: R12 the length (ghost 38). -/
def evR : Cut2 :=
  mkCut 3063 rs [(.rsp, .ptr 0 8), (.rbx, .var 33), (.r12, .var 38), (.r14, .var 24)]
    (frameWords ++ laneWords)

/-- The new event's address, the events' pointer (ghost 39) and `32 len`
(`PutKit.evSlot_leaf`'s). -/
def evSym : Sym := mkAdd64 (.var 39) (.bin .shl .W64 (.var 38) (.lit 5))

/-- Directive 3068, the new event's 32 bytes (region 2, ghost 23, born): RAX the events' pointer,
RCX `32 len`, RDX the segment. -/
def evS : Cut2 :=
  mkCut 3068 (rs ++ [(23, 32)])
    [(.rsp, .ptr 0 8), (.rbx, .var 33), (.r12, .var 38), (.r14, .var 24), (.rax, .var 39),
      (.rcx, .bin .shl .W64 (.var 38) (.lit 5)), (.rdx, .ptr 1 0)] (frameWords ++ laneWords)
    [(evSym, 2, 0)] (born := [2])

/-- `.LBB520_534`, the observe done: the word's lanes in R14, `48(%rsp)`, `24(%rsp)`. -/
def obs : Cut2 := mkCut 3072 rs [(.rsp, .ptr 0 8), (.r14, .var 24)] (frameWords ++ laneWords)

/-- Directive 3074, the hint (region 2, its address at `32(%rsp)`) read again: RAX its address, R14
the word's first lane; `ExecError::new` returns to 3087. -/
def hintL : Cut2 :=
  mkCut 3074 rsH [(.rsp, .ptr 0 8), (.rax, .var 50), (.r14, .var 24)] (frameWords ++ laneWords)
    [(.var 50, 2, 0)] (ro := [2]) (ret := 3087)

/-- After `ExecError::new` (the run past `MAX_CELLS`): the error's word (ghost 40) and its `u32` at
`200(%rsp)` (ghost 42). -/
def afterErrR : Cut2 :=
  mkCut 3087 rs [(.rsp, .ptr 0 8)] (frameWords ++ [⟨0, 200, 8, .var 40⟩, ⟨0, 208, 8, .var 42⟩])

/-- `.LBB520_538` (directive 3093), the run below `MAX_CELLS`: RBX its first cell `fp + base`
(ghost 35), RBP `len` (ghost 49), R14 the word's first lane. -/
def baseC : Cut2 :=
  mkCut 3093 rs [(.rsp, .ptr 0 8), (.rbx, .var 35), (.rbp, .var 49), (.r14, .var 24)]
    (frameWords ++ laneWords)

/-- The jumps of the handler's paths (`jumpTable code`'s entries). -/
def jt : List (Nat × Nat) :=
  [(847, 10582), (851, 863), (862, 9593), (866, 1507), (868, 1507), (872, 9665), (884, 1882),
    (885, 3072), (1514, 1853), (1518, 1863), (1857, 9665), (1871, 3052), (1873, 3072),
    (1875, 1882), (1878, 3055), (1881, 3055), (1885, 3072), (3054, 3072), (3059, 3063),
    (3079, 3093), (3090, 9593), (3095, 250), (10586, 10596), (10591, 10596)]

end

end ProverX64V3Clmul.Execute.SegWalk.FieldLimbs.Obs
