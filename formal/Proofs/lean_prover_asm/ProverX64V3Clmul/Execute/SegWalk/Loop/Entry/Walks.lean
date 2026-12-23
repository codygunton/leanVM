module

public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import ProverX64V3Clmul.Execute.Ends.Basic
public meta import ProverX64V3Clmul.Execute.Ends.Basic
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s prologue: its walk (x86-64)

`wEntry`, from the entry (directive 0) to the loop's head: six pushes and 2744 bytes of frame; the
run's parts taken into the frame (the streams, the bytecode counts, the profile, the `RowSet`
copied to the frame's tables `rowsOff`), their placeholders left in the `Run`; the stop's fields,
the plan's slices, the objects' addresses and `free`'s into the frame's slots and registers; then
`.LBB520_1` (123) where `pc ≥ ending_pc`, `.LBB520_4` (131) where `pc < ending_pc`.

The walk's regions are the loop's (`Ctx.fixedRegs`, the segment; as the pieces' environment), then
`5` the plan's words `8` to `80`, `6` the stop, `7` the program's word `16` (the ops' length), `8`
`free`'s GOT slot; these four read-only. A frame slot `o` is region `0`'s byte `o + 8`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Loop

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.Ends (writesWords)

@[expose] public section

/-- The loop's regions' sizes: the frame (from the return slot of a call from `R`), the result, the
`Run`, the `Vec<Lanes>`, the segment. -/
def entrySizes : List Nat := [2808, 104, 288, 24, 272, 72, 24, 8, 8]

/-- The read-only regions. -/
def entryRo : List Nat := [5, 6, 7, 8]

/-- **The walk's state at the entry**: RSP the frame's `2800` (the return address); RDI, RCX, R8,
RDX the result, the `Run`, the `Vec<Lanes>`, the segment; RSI the plan (region `5` from its word
`8`), R9 the stop; the program's word `16` region `7`; `free`'s GOT slot region `8`. -/
def entryS : SState :=
  initRo entryRo entrySizes
    [(.rsp, .ptr 0 2800), (.rdi, .ptr 1 0), (.rcx, .ptr 2 0), (.r8, .ptr 3 0), (.rdx, .ptr 4 0),
      (.rsi, .ptr 5 (-8)), (.r9, .ptr 6 0)] [(gotLabel "free", 8)] [] [(.load 5 64 8, 7, -16)]

/-- The branch: `jb .LBB520_4`. -/
def entryJt : List (Nat × Nat) := [(122, 131)]

/-- `ending_pc`: the ops' length less one, a `u32`. -/
abbrev endS : Sym := .bin .sub .W32 (.load 7 0 4) (.lit 1)

/-- The pc, a `u32` of the `Run`. -/
abbrev pcS : Sym := .load 2 272 4

/-- The test: `pc < ending_pc`. -/
abbrev entryC : SBool := .cmp .ult .W32 pcS endS

/-- The stop's stream's address in the taken streams, `streams + 40 stream`. -/
abbrev stopStreamS : Sym :=
  .bin .add .W64 (.load 2 8 8)
    (.bin .mul .W64 (.bin .add .W64 (.load 6 8 4) (.bin .mul .W64 (.load 6 8 4) (.lit 4))) (.lit 8))

/-- **The frame's words the prologue writes** (region `0`, a slot `o` at `o + 8`): the fixed
locals (`slotWords`), `fp`, `next_free` and the step count, the stop's fields, the saved
registers. -/
def entryWords : List (Nat × Nat × Nat × Sym) :=
  [(0, 1336, 8, .ptr 3 0), (0, 24, 8, .ptr 1 0), (0, 96, 8, .load 5 64 8), (0, 528, 4, endS),
    (0, 1352, 8, .load 2 0 8), (0, 832, 8, .load 2 8 8), (0, 488, 8, .load 2 16 8),
    (0, 1344, 8, .load 2 24 8), (0, 1120, 8, .load 2 32 8), (0, 1368, 8, .load 2 40 8),
    (0, 1128, 8, .load 2 240 8), (0, 1496, 8, .load 5 0 8), (0, 1488, 8, .load 5 8 8),
    (0, 1480, 8, .load 5 24 8), (0, 1104, 8, .load 5 32 8), (0, 1856, 8, .load 5 48 8),
    (0, 1472, 8, .load 5 56 8), (0, 1816, 8, .lit (2 ^ 60 - 1)), (0, 1832, 8, .ptr 2 0),
    (0, 1824, 8, .ptr 2 48), (0, 504, 8, .ptr 4 192), (0, 184, 8, .ptr 4 48),
    (0, 496, 8, .ptr 4 24), (0, 8, 8, .ptr 4 0),
    (0, 132, 4, .load 2 276 4), (0, 532, 4, .load 2 280 4), (0, 1392, 8, .load 2 264 8),
    (0, 1400, 4, .load 6 0 4), (0, 1096, 4, .load 6 4 4), (0, 1848, 8, .load 6 16 8),
    (0, 1464, 8, .load 6 8 4), (0, 1840, 8, stopStreamS),
    (0, 2752, 8, .reg .rbx), (0, 2760, 8, .reg .r12), (0, 2768, 8, .reg .r13),
    (0, 2776, 8, .reg .r14), (0, 2784, 8, .reg .r15), (0, 2792, 8, .reg .rbp)]

/-- **The `RowSet` copied** from the `Run` (`48` to `240`) to the frame's tables: the first five
to the slot `1152` (`rowsOff 0` to `4`), `KECCAK`'s to `1424` (`rowsOff 5`). -/
def entryRows : List (Nat × Nat × Nat × Sym) :=
  (List.range 20).map (fun j ↦ (0, 1160 + 8 * j, 8, .load 2 (48 + 8 * j) 8)) ++
    (List.range 4).map (fun j ↦ (0, 1432 + 8 * j, 8, .load 2 (208 + 8 * j) 8))

/-- **The `Run`'s placeholders**: the streams' and the counts' `Vec`s empty, six empty tables of
rows, the profile `None`. -/
def entryPlaces : List (Nat × Nat × Nat × Sym) :=
  [(2, 0, 8, .lit 0), (2, 8, 8, .lit 8), (2, 16, 8, .lit 0), (2, 24, 8, .lit 0), (2, 32, 8, .lit 4),
    (2, 40, 8, .lit 0), (2, 240, 8, .lit (2 ^ 64 - 1))] ++
    (List.range 6).flatMap (fun t ↦ [(2, 48 + 32 * t, 8, .lit 0), (2, 56 + 32 * t, 8, .lit 8),
      (2, 64 + 32 * t, 8, .lit 0), (2, 72 + 32 * t, 8, .lit 0)])

end

set_option Elab.async false

sym_walk wEntry := run SegmentsSegment.code entryJt [123, 131] 0 entryS

public section

/-- **The leaves**: `.LBB520_4` (131) where `pc < ending_pc`, else `.LBB520_1` (123). -/
theorem entry_leaves : run SegmentsSegment.code entryJt [123, 131] 0 entryS =
    some [⟨[(entryC, true)], wEntry.S0, .at 131⟩, ⟨[(entryC, false)], wEntry.S0, .at 123⟩] := by
  rw [wEntry]

/-- **The leaf's registers**: RSP the frame's `8` (`R`), EBP the pc, EAX `fp`, R10 the segment,
R15 `free`'s address; the writes in the frame's `8` to `2800` and the `Run`'s first `248` bytes. -/
theorem entry_regs : wEntry.S0.reg .rsp = some (.ptr 0 8) ∧ wEntry.S0.reg .rbp = some pcS ∧
    wEntry.S0.reg .rax = some (.load 2 276 4) ∧ wEntry.S0.reg .r10 = some (.ptr 4 0) ∧
    wEntry.S0.reg .r15 = some (.load 8 0 8) ∧
    writesWithin wEntry.S0 [(0, 8, 2800), (2, 0, 248)] = true := by heavy_decide

/-- **The words written**: the frame's, the `RowSet` copied, the `Run`'s placeholders. -/
theorem entry_words : writesWords wEntry.S0.mem entryWords = true ∧
    writesWords wEntry.S0.mem entryRows = true ∧ writesWords wEntry.S0.mem entryPlaces = true := by
  heavy_decide

end

end ProverX64V3Clmul.Execute.SegWalk.Loop
