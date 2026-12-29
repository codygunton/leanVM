module

public import ProverX64V3Clmul.Execute.SegWalk.Deref.Write.PutCuts

/-!
# `walk::<Segment>`'s `Deref` handler (x86-64), the write: `link`'s tail, the cuts

`Cell`'s tail for two cells neither written (`Write/Tails.lean`, `LinkTailSpec`): from
`.LBB520_1182` (7194) `link(a2, a3)` (ESI `a2`'s 8 bytes at `32(%rsp)`, EDX `a3` at `48(%rsp)`,
RDI the segment), back at 7199, then `jmp .LBB520_1394` (8315), R14 `a2 + 1`, to the bumps' entry
`.LBB520_1395` (8317). The cuts are `PutKit` cuts (`Write.PutCuts`' `mkPut`) over `a2`'s 8 bytes
(ghost 63, R12 their low 32 bits) and `a3` (ghost 56). Directives of
`ProverX64V3Clmul.Execute.SegmentsSegment.code`:

| cut | directive | what |
|---|---|---|
| `lkEnt` | 7194 | the tail's entry: RDI the segment, R12 `a2`; `link` returns at 7199 |
| `lkRet` | 7199 | after `link`: R12 `a2` |
| `lkExit` | 8317 | the bumps' entry, the put copies' exit cut: R12 `a2`, R14 `a2 + 1` |
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Deref.Write

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- `.LBB520_1182` (7194), `link`'s tail: RDI the segment, R12 `a2`; `link` returns at 7199. -/
def lkEnt : Cut2 := mkPut 7194 PutKit.rs [(.rdi, .ptr 1 0), (.r12, r12S)] putWords (ret := 7199)

/-- Directive 7199, after `link`: R12 `a2`. -/
def lkRet : Cut2 := mkPut 7199 PutKit.rs [(.r12, r12S)] putWords

/-- The bumps' entry (8317): the put copies' exit cut. -/
def lkExit : Cut2 := mkPut 8317 PutKit.rs keptR putWords

end

end ProverX64V3Clmul.Execute.SegWalk.Deref.Write
