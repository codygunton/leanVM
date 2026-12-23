module

public import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment

/-!
# An opcode handler's row piece (x86-64): the cuts

The cuts of a piece over `RowKit.Frame`'s frame: region 0 the frame below the loop's RSP `R`
(ghost 17, `R - 8`: a frame offset `o` is the region's `o + 8`), region 1 the segment (ghost 20,
272 bytes), region 2 `malloc`'s GOT slot (ghost 27, read-only, its word `.label "malloc"`), the
regions from 3 on what the code reaches through a pointer it loaded, born unless read-only.
Apart from `Frame.lean`'s proofs, so that a piece's walks import only these.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.RowKit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- `RawVec<Fixup>::grow_one` (12 bytes aligned to 4). -/
def fixupGrowOneSym : Label :=
  "_RNvMs4_NtCsgFX3jaOk65H_5alloc7raw_vecINtB5_6RawVecNtNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu8segments5FixupE8grow_oneBS_"

/-! ## The cuts -/

/-- The walk's frame below the loop's RSP: the return slot, 2744 bytes of locals, six pushes. -/
abbrev frameBytes : Nat := 2800

/-- The frame (ghost 17), the segment (ghost 20), `malloc`'s GOT slot (ghost 27). -/
def rs0 : List (Nat × Nat) := [(17, frameBytes + 8), (20, 272), (27, 8)]

/-- The words every cut keeps: the segment (`0(%rsp)`), the pending counts' and the fixups'
`RawVec`s (`176`, `488`); `malloc`'s GOT slot; the pc (`u32` at `12`, ghost 33). -/
def baseWords : List Write :=
  [⟨0, 8, 8, .ptr 1 0⟩, ⟨0, 184, 8, .ptr 1 48⟩, ⟨0, 496, 8, .ptr 1 24⟩,
    ⟨2, 0, 8, .label "malloc"⟩, ⟨0, 20, 4, .var 33⟩]

/-- Where every piece may write: a callee's return slot, the drain's scratch at `48`, `96` and
`192`; the segment. A piece adds its own ranges (its table's header and count, its bump's
scratch). -/
def kitDirty : List (Nat × Nat × Nat) :=
  [(0, 0, 8), (0, 56, 64), (0, 104, 112), (0, 200, 304), (1, 0, 272)]

/-- A cut at `i`: the base regions and `more`, born unless read-only; the dirty ranges `kitDirty`,
the piece's `D` and the born regions. -/
def mkCut (D : List (Nat × Nat × Nat)) (i : Nat) (more : List (Nat × Nat))
    (regs : List (Reg64 × Sym)) (ws : List Write) (al : List (Sym × Nat × Int) := [])
    (ret : Nat := 0) (ro : List Nat := []) : Cut2 where
  i := i
  rs := rs0 ++ more
  regs := (.rsp, .ptr 0 8) :: regs ++ [(.r15, .var 15)]
  words := baseWords ++ ws
  aliases := al
  dirty := kitDirty ++ D ++ ((List.range more.length).filter (fun j ↦ !ro.contains (3 + j))).map
    fun j ↦ (3 + j, 0, (more[j]?.map (·.2)).getD 0)
  born := ((List.range more.length).map (3 + ·)).filter (fun j ↦ !ro.contains j)
  ret := ret
  labels := [(gotLabel "malloc", 2)]
  ro := 2 :: ro

end

end ProverX64V3Clmul.Execute.SegWalk.RowKit
