module

public import ProverX64V3Clmul.Execute.SegWalk.RowKit.TblCuts
public meta import ProverX64V3Clmul.Execute.SegWalk.RowKit.TblCuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `Jump` handler (x86-64), `row(4)`: table `4`'s cuts and walks

`Machine::row(4)` and the row's push (directives 4868 to 5153) as an instance of `RowKit`'s
table (`jumpT`), the assembly's `.LBB520_*` in parentheses:

| field | directive |
|---|---|
| `tag` | 4868, after the third read |
| `body` | 4889 (`_874`), a fixup's store |
| `loop` | 4905 (`_875`), the drain's head |
| `grown` | 4913, after `grow_one<Fixup>` |
| `drained` | 4914 (`_877`) |
| `mret` | 5108, after `malloc(393216)` (5104, `_921`) |
| `pushed` | 5116 (`_924`) |
| `hdrS` | 5120, the new chunk's header's store |
| `hdr` | 5130, after `_925` (5125) forms the last chunk's header |
| `row` | 5134 (`_927`) |
| `fin` | 5153, EBP the pc |

The registers: the cursor RBP, the fixups' length R14, its `12 len + 9` R12, the count's place
R13 and cell EBX; the block RBP, the chunks' count R13, their pointer RBX, `3 n` R12, the last
chunk's header R13, its length R14. A row is 24 bytes (`Drow`), table `4`'s at `1280(%rsp)`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Jump.Row

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsSegment
open ProverX64V3Clmul.Execute.SegWalk.RowKit

set_option Elab.async false

@[expose] public section

/-- `RawVec<Vec<Drow>>::grow_one`, the chunks'. -/
def chunksSym : Label :=
  "_RNvMs4_NtCsgFX3jaOk65H_5alloc7raw_vecINtB5_6RawVecINtNtB7_3vec3VecNtNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu5trace4DrowEE8grow_oneB18_"

/-- **Table `4`'s instance.** -/
def jumpT : DT where
  t := 4
  rb := 24
  off := 1280
  tag := 4868
  loop := 4905
  body := 4889
  grown := 4913
  drained := 4914
  mret := 5108
  pushed := 5116
  hdrS := 5120
  hdr := 5130
  row := 5134
  fin := 5153
  tagRegs := []
  lenS := .load 1 64 8
  cur := .rbp
  fl := .r14
  n12 := .r12
  pl := .r13
  ce := .rbx
  blk := .rbp
  n := .r13
  outer := .rbx
  n3 := .r12
  last := .r13
  len := .r14
  rowOff x := mkBin .mul .W64 (n3Of x) (.lit 8)
  endRegs := [(.rbp, .un (.bytes 0 4) .W64 (.var 33))]
  chunksSym := chunksSym
  rowGrowSym := drowGrowOneSym
  dirty := [(0, 1288, 1320)]

/-- The directives the jumps of the piece's paths go to. -/
def jt : List (Nat × Nat) :=
  [(4882, 4914), (4887, 4905), (4904, 4914), (4910, 4889), (4913, 4889), (4917, 5104),
    (4920, 5125), (5109, 10657), (5113, 5116), (5132, 5134)]

end

sym_walk wTag := run code jt [jumpT.loop, jumpT.drained] jumpT.tag (tagCut jumpT).S
sym_walk wLoop := run code jt [jumpT.body, jumpT.grown] jumpT.loop (loopCut jumpT).S
sym_walk wGrown := run code jt [jumpT.body] jumpT.grown (grownCut jumpT).S
sym_walk wBody := run code jt [jumpT.loop, jumpT.drained] jumpT.body (bodyCut jumpT).S
sym_walk wDrained := run code jt [jumpT.mret, jumpT.hdr] jumpT.drained (drainedCut jumpT).S
sym_walk wMret := run code jt [jumpT.pushed, 10657] jumpT.mret (mretCut jumpT).S
sym_walk wPushed := run code jt [jumpT.hdrS] jumpT.pushed (pushedCut jumpT).S
sym_walk wHdrS := run code jt [jumpT.hdr] jumpT.hdrS (hdrStore jumpT).S
sym_walk wHdr := run code jt [jumpT.row] jumpT.hdr (hdrCut jumpT).S
sym_walk wRow := run code jt [jumpT.fin] jumpT.row (rowCut jumpT).S

public section

theorem ok_drain : drainOk jumpT wTag.S0 wTag.S1 wLoop.S0 wLoop.S1 wGrown.S0 wBody.S0
    wDrained.S0 wDrained.S1 wMret.S1 wMret.S2 wPushed.S0 wHdrS.S0 wHdr.S0 wRow.S0 = true := by
  decide +kernel

theorem ok_born : (bornList jumpT).all id = true := by decide +kernel

theorem mem_tag : wTag.S0.mem = tagMem jumpT ∧ wTag.S1.mem = tagMem jumpT := by decide +kernel
theorem mem_body : wBody.S0.mem = bodyMem jumpT := by decide +kernel
theorem mem_drained : wDrained.S0.mem = ⟨0, 0, 8, .retAddr⟩ :: drainedMem ∧
    wDrained.S1.mem = drainedMem := by decide +kernel
theorem mem_hdrS : wHdrS.S0.mem = hdrSMem jumpT := by decide +kernel
theorem mem_row : rowMemOk jumpT wRow.S0 := by unfold rowMemOk; decide +kernel
theorem rsp_push : pushRsp wMret.S0 wDrained.S1 wMret.S1 wPushed.S0 wHdrS.S0 wHdr.S0 wRow.S0 := by
  unfold pushRsp; decide +kernel

end

end ProverX64V3Clmul.Execute.SegWalk.Jump.Row
