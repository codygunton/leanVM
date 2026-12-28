module

public import ProverX64V3Clmul.Execute.SegWalk.Loop.Ends.RowsDrop
public import ProverX64V3Clmul.Execute.WalkMem.ErrCopy
public meta import ProverX64V3Clmul.Execute.WalkMem.ErrCopy
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public meta import ProverX64V3Clmul.Execute.SegWalk.Loop.Ends.RowsDrop
public meta import ProverX64V3Clmul.Execute.Ends.Basic
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `walk::<Segment>`'s write-back: its walks (x86-64)

From `ExitSt` (`.LBB520_1592`, directive 9971; EAX the pc, ECX `fp`, BL `b`):

- `wEx1` (9971): the pc, `fp`, `next_free` (`524`) and the step count (`1384`) into the `Run`
  (`1824(%rsp)`); the taken streams (`1344`, `824`, `480`), bytecode counts (`1336`, `1112`, `1360`)
  and profile (`1120`, `1104`, `1352`) back into it (its placeholders own no block: the
  capacities `0`, the profile `None`, so no `free`); the frame's `RowSet` (the five tables from
  `1152`, `KECCAK`'s at `1424`) copied to `192(%rsp)`; then `drop_glue::<RowSet>` on the `Run`'s
  placeholder (`1816(%rsp)`, `ra + 48`), returning to 10032;
- `wEx2` (10032): the `RowSet` copied from `192(%rsp)` into the `Run`, `Ok(b)` into the result
  (`16(%rsp)`, R14), the frame popped (`.LBB520_1664`, 10421), `ret`.

Region 0 is the frame below the loop's RSP `R` (the return slot, then 2800 bytes; a slot `o` at
`o + 8`), region 1 the result (104 bytes), region 2 the `Run` (288 bytes).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Loop

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.WalkMem (copiesAt)
open ProverX64V3Clmul.Execute.Ends (writesWords)

@[expose] public section

/-- The exits' frame region: the return slot, 2744 bytes of locals, six pushes, the return
address. -/
abbrev exFrameBytes : Nat := 2808

/-- The regions' sizes: the frame, the result, the `Run`. -/
def exSizes : List Nat := [exFrameBytes, SegRun.walkResBytes, SegRun.runBytes]

/-- The branches of the write-back's and the error exit's paths and their targets. -/
def exJt : List (Nat × Nat) :=
  [(9981, 9985), (9993, 9997), (10005, 10009), (10046, 10421),
    (10255, 10270), (10257, 10263), (10262, 10270), (10265, 10259), (10269, 10259),
    (10272, 10276), (10280, 10295), (10282, 10288), (10287, 10295), (10290, 10284),
    (10294, 10284), (10297, 10301), (10305, 10320), (10307, 10313), (10312, 10320),
    (10315, 10309), (10319, 10309), (10322, 10326), (10330, 10345), (10332, 10338),
    (10337, 10345), (10340, 10334), (10344, 10334), (10347, 10351), (10355, 10370),
    (10357, 10363), (10362, 10370), (10365, 10359), (10369, 10359), (10372, 10376),
    (10380, 10395), (10382, 10388), (10387, 10395), (10390, 10384), (10394, 10384),
    (10397, 10401), (10405, 10409), (10411, 10415), (10417, 10421)]

/-- The frame's words the write-back reads as pointers: the result (`16`), the `Run`'s `RowSet`
(`1816`), the `Run` (`1824`). -/
def exFrameW : List Write :=
  [⟨0, 24, 8, .ptr 1 0⟩, ⟨0, 1824, 8, .ptr 2 48⟩, ⟨0, 1832, 8, .ptr 2 0⟩]

/-- The `Run`'s placeholder words the write-back tests: the streams' and the counts' capacities
`0`, the profile `None`. -/
def exRunW : List Write := [⟨2, 0, 8, .lit 0⟩, ⟨2, 24, 8, .lit 0⟩, ⟨2, 240, 8, .lit (2 ^ 64 - 1)⟩]

/-- The state at 9971. -/
def ex1S : SState :=
  { initRo [] exSizes [(.rsp, .ptr 0 8)] with known := exFrameW ++ exRunW }

/-- The state at 10032, past the drop: RSP `R`, R15 the `Run`'s `RowSet`, R14 the result. -/
def ex2S : SState :=
  initRo [] exSizes [(.rsp, .ptr 0 8), (.r15, .ptr 2 48), (.r14, .ptr 1 0)]

/-- The `Run`'s words the write-back writes before the drop. -/
def ex1Words : List (Nat × Nat × Nat × Sym) :=
  [(2, 0, 8, .load 0 1352 8), (2, 8, 8, .load 0 832 8), (2, 16, 8, .load 0 488 8),
    (2, 24, 8, .load 0 1344 8), (2, 32, 8, .load 0 1120 8), (2, 40, 8, .load 0 1368 8),
    (2, 240, 8, .load 0 1128 8), (2, 248, 8, .load 0 1112 8), (2, 256, 8, .load 0 1360 8),
    (2, 264, 8, .load 0 1392 8), (2, 280, 4, .load 0 532 4),
    (2, 272, 4, .un .trunc .W32 (.reg .rax)), (2, 276, 4, .un .trunc .W32 (.reg .rcx))]

/-- The result's words. -/
def ex2Words : List (Nat × Nat × Nat × Sym) :=
  [(1, 0, 8, .lit (2 ^ 64 - 1)), (1, 8, 1, .un .trunc .W8 (.reg .rbx))]

end

set_option Elab.async false

sym_walk wEx1 := run SegmentsSegment.code exJt [] 9971 ex1S
sym_walk wEx2 := run SegmentsSegment.code exJt [] 10032 ex2S

public section

theorem ex1_leaves : run SegmentsSegment.code exJt [] 9971 ex1S =
    some [⟨[], wEx1.S0, .call rowsDropLabel 10032⟩] := by
  rw [wEx1]

/-- **The write-back before the drop**: the return address pushed, the frame's `RowSet` copied to
`192(%rsp)`, the `Run`'s words; RDI and R15 the `Run`'s placeholder `RowSet`, R14 the result, RBX
kept. -/
theorem ex1_S0 : writesWithin wEx1.S0 [(0, 0, 8), (0, 200, 392), (2, 0, 48), (2, 240, 288)] = true ∧
    findWrite 0 0 wEx1.S0.mem = some (.retAddr, 0) ∧
    (∀ w ∈ wEx1.S0.mem, w.r = 0 → w.off < 8 → w = ⟨0, 0, 8, .retAddr⟩) ∧
    copiesAt wEx1.S0.mem 0 200 160 1160 = true ∧ copiesAt wEx1.S0.mem 0 360 32 1432 = true ∧
    writesWords wEx1.S0.mem ex1Words = true ∧
    wEx1.S0.reg .rdi = some (.ptr 2 48) ∧ wEx1.S0.reg .r15 = some (.ptr 2 48) ∧
    wEx1.S0.reg .r14 = some (.ptr 1 0) ∧ wEx1.S0.reg .rbx = some (.reg .rbx) ∧
    wEx1.S0.reg .rsp = some (.ptr 0 0) := by
  decide +kernel

theorem ex2_leaves : run SegmentsSegment.code exJt [] 10032 ex2S =
    some [⟨[], wEx2.S0, .ret (.load 0 2800 8)⟩] := by
  rw [wEx2]

/-- **The write-back after the drop**: the `RowSet` copied into the `Run`, `Ok(b)` into the
result; the saved registers popped, RSP past the return address. -/
theorem ex2_S0 : writesWithin wEx2.S0 [(1, 0, 9), (2, 48, 240)] = true ∧
    copiesAt wEx2.S0.mem 2 48 192 200 = true ∧ writesWords wEx2.S0.mem ex2Words = true ∧
    wEx2.S0.reg .rbx = some (.load 0 2752 8) ∧ wEx2.S0.reg .r12 = some (.load 0 2760 8) ∧
    wEx2.S0.reg .r13 = some (.load 0 2768 8) ∧ wEx2.S0.reg .r14 = some (.load 0 2776 8) ∧
    wEx2.S0.reg .r15 = some (.load 0 2784 8) ∧ wEx2.S0.reg .rbp = some (.load 0 2792 8) ∧
    wEx2.S0.reg .rsp = some (.ptr 0 2808) := by
  decide +kernel

end

end ProverX64V3Clmul.Execute.SegWalk.Loop
