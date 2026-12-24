module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.DeltaCuts

/-!
# `merge`'s links in `segments::run` (x86-64): the cuts

From `2767` (`.LSegmentsRun_410`, `Merge.Mid`) the merge moves the segment's links into memory's
(`for (k, v) in std::mem::take(&mut seg.links) { if seg.own(k) { m.links.entry(k).or_default()
.extend(v) } }`, `segments.rs:403-407`): it takes output `j`'s `RawTable<(u32, Vec<u32>)>` (output
offset `440`, 32-byte buckets) leaving hashbrown's empty table (`RawTable::NEW`,
`Args.emptyTableLabel`), and iterates it (`RawIntoIter`, its words at `R + 1024`, the items left at
`88`). For each `(k, v)`: if `k` is the segment's own (`own`, output offsets `512` to `524`, copied
to `520`, `912`, `688`, `680`) it finds `k` in memory's links (`Mem + 696`, `Fold`'s hash),
inserting `(k, Vec::new())` if missing (`reserve_rehash` when no room is left), extends its
`Vec<u32>` by `v` (`do_reserve_and_handle`, `memcpy`); then frees `v`'s buffer. At the end it frees
the table's block (`3021`), then the events (`3022`). An item whose `Vec`'s capacity is `usize::MAX`
(`3011`, the rest's drop loop) does not occur.

The templates are `Serial.Base`'s `sc`, output `j` region `13` (`Merge.HeadCuts`), windows from
region `14` (ghosts `46` on), the cuts' own ghosts from `70`:

- `2822` (`.LSegmentsRun_415`, the iterator: the group's mask R12W, ghost 70, its buckets' end RBX,
  ghost 71, the next group R15, ghost 72), `2829` (`.LSegmentsRun_417`, the next group), `2848` (the
  bucket, 32 bytes ending at RAX, ghost 73);
- `2882` (the links' group at the masked position RSI, ghost 74; the stride RDX, ghost 75; the
  hash's low part RBP, ghost 76; `h2` in XMM0, ghost 81), `2894` (the candidate bucket, its end R13,
  ghost 77);
- `2914`, `2916`, `2990`, `3006`, `2924`/`3009`, `2928` (the insert's slot: the group at RBP, ghost
  78; the slot RDX, ghost 79);
- `2949` (`.LSegmentsRun_434`, the entry's bucket, R13), `2983`, `2957` (`memcpy` next, its GOT slot
  region 15), `2965`, `2968` (`.LSegmentsRun_438`, `v` freed next), `2974`, `3001`, `3022`
  (`.LSegmentsRun_451`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegRun.Top.Serial (sc)

@[expose] public section

/-- `RawTable::NEW`'s constant. -/
def newTableLabel : Label := ".Lanon.607ba1a7bd7acfc380732952602b524f.15"

/-- Output `j`'s links' control bytes. -/
def linkCtrl : Sym := .load 13 440 8

/-- `2767`: the links taken next; `RawTable::NEW` (region 14, 32 bytes, a label, read-only), the
links' first group (region 15, 16 bytes, read-only, 16-aligned). -/
def cTake : Cut2 :=
  sc 2767 [] (rs := [outR, (46, 32), (47, 16)]) (al := [outAl, (linkCtrl, 15, 0)]) (ro := [14, 15])
    (labs := [(newTableLabel, 14)]) (bnds := [alignFact 15 16])

/-- The iterator's registers. -/
def iterRegs : List (Reg64 × Sym) := [(.r12, .var 70), (.rbx, .var 71), (.r15, .var 72)]

/-- The iterator's cut at `i`: `2822` (the next item, `88`), `2968` (`v` freed next), `2974` (after
`free(v)`). -/
def iterT (i : Nat) : Cut2 := sc i iterRegs (rs := [outR]) (al := [outAl])

/-- `2829`: the next group (region 14, read-only, 16-aligned). -/
def cIterGroup : Cut2 :=
  sc 2829 iterRegs (rs := [outR, (46, 16)]) (al := [outAl, (.var 72, 14, 0)]) (ro := [14])
    (bnds := [alignFact 14 16])

/-- `2848`: the item's bucket (region 14, 32 bytes, read-only) ending at RAX (ghost 73). -/
def cItem : Cut2 :=
  sc 2848 ((.rax, .var 73) :: iterRegs) (rs := [outR, (46, 32)]) (al := [outAl, (.var 73, 14, 32)])
    (ro := [14])

/-- The item's key (R14D, ghost 80); its `Vec`'s pointer and length at `296`, `168`, its capacity
at `288`. -/
def itemRegs : List (Reg64 × Sym) := (.r14, .var 80) :: iterRegs

/-- Memory's links' control bytes and mask. -/
def mlCtrl : Sym := .load 3 696 8
def mlMask : Sym := .load 3 704 8

/-- The probe's registers. -/
def mlRegs : List (Reg64 × Sym) :=
  [(.rax, mlCtrl), (.rcx, mlMask), (.rsi, .var 74), (.rdx, .var 75), (.rbp, .var 76)] ++ itemRegs

/-- `2882`: memory's links' group at the masked position (region 14, read-only). -/
def cMlProbe : Cut2 :=
  sc 2882 mlRegs (rs := [outR, (46, 16)]) (al := [outAl, (.bin .add .W64 mlCtrl (.var 74), 14, 0)])
    (ro := [14]) (vregs := [(.mm0, h2Lanes 81)])

/-- `2894`: a candidate bucket (region 14, 32 bytes) ending at R13 (ghost 77); the matches left in
EDI (ghost 82); the group in XMM1 (ghosts 86, 87). -/
def cMlCand : Cut2 :=
  sc 2894 ((.r13, .var 77) :: (.rdi, .var 82) :: mlRegs) (rs := [outR, (46, 32)])
    (al := [outAl, (.var 77, 14, 32)]) (vregs := [(.mm0, h2Lanes 81), (.mm1, [.var 86, .var 87])])

/-- The insert's registers: the table, the slot's probe position (RBP). -/
def insRegs : List (Reg64 × Sym) := [(.rax, mlCtrl), (.rcx, mlMask), (.rbp, .var 78)] ++ itemRegs

/-- `2914` (`.LSegmentsRun_431`): the insert's probe from the hash's low part (RBP, ghost 76). -/
def cInsProbe0 : Cut2 :=
  sc 2914 ([(.rax, mlCtrl), (.rcx, mlMask), (.rbp, .var 76)] ++ itemRegs) (rs := [outR])
    (al := [outAl])

/-- The insert's group at the masked position (region 14, read-only). -/
def probeWin : List (Sym × Nat × Int) := [outAl, (.bin .add .W64 mlCtrl (.var 78), 14, 0)]

/-- `2916`: the insert's group. -/
def cInsProbe : Cut2 := sc 2916 insRegs (rs := [outR, (46, 16)]) (al := probeWin) (ro := [14])

/-- `2990`: a later group of the insert's probe, the stride in RSI (ghost 85). -/
def cInsProbeN : Cut2 :=
  sc 2990 ((.rsi, .var 85) :: insRegs) (rs := [outR, (46, 16)]) (al := probeWin) (ro := [14])

/-- `3006` (`.LSegmentsRun_446`): the table's first group (region 14, read-only, 16-aligned), its
first empty slot taken (a small table's trailing group mirrors it). -/
def cInsFirst : Cut2 :=
  sc 3006 insRegs (rs := [outR, (46, 16)]) (al := [outAl, (mlCtrl, 14, 0)]) (ro := [14])
    (bnds := [alignFact 14 16])

/-- The slot's cut at `i` (`2924`, `3009`): its control byte (region 14, 1 byte, read-only) at RDX
(ghost 79). -/
def insSlotT (i : Nat) : Cut2 :=
  sc i ((.rdx, .var 79) :: insRegs) (rs := [outR, (46, 1)])
    (al := [outAl, (.bin .add .W64 mlCtrl (.var 79), 14, 0)]) (ro := [14])

/-- The slot's mirror control byte's offset. -/
def mirror : Sym := .bin .and .W64 (.bin .add .W64 (.var 79) (.lit 18446744073709551600)) mlMask

/-- The slot's bucket's end, `ctrl - 32 · slot`. -/
def slotEnd : Sym := .bin .sub .W64 mlCtrl (.bin .shl .W64 (.var 79) (.lit 5))

/-- `.LCPI485_2`: the qwords `0` and `-1` (`vpsubq`'s operand for `growth_left -= x`, `items += 1`). -/
def stepLabel : Label := ".LCPI485_2"

/-- `2928`: the slot (ghost 79, RDX), its control byte (region 14) and mirror (region 15), its
bucket (region 16, 32 bytes, ending at `slotEnd`), `.LCPI485_2` (region 17, a label); ESI the old
control byte (ghost 83). -/
def cInsWrite : Cut2 :=
  sc 2928 ((.rdx, .var 79) :: (.rsi, .var 83) :: insRegs)
    (rs := [outR, (46, 1), (47, 1), (48, 32), (49, 16)])
    (al := [outAl, (.bin .add .W64 mlCtrl (.var 79), 14, 0), (.bin .add .W64 mlCtrl mirror, 15, -16),
      (slotEnd, 16, 32),
      (.bin .add .W64 mlCtrl (.un .neg .W64 (.bin .shl .W64 (.var 79) (.lit 5))), 16, 32)])
    (ro := [17]) (labs := [(stepLabel, 17)]) (bnds := [alignFact 17 16])

/-- The entry's cut at `i` (`2949`, `2983` after `do_reserve_and_handle`): its bucket (region 14,
32 bytes) ending at R13 (ghost 77). -/
def entryT (i : Nat) : Cut2 :=
  sc i ((.r13, .var 77) :: itemRegs) (rs := [outR, (46, 32)]) (al := [outAl, (.var 77, 14, 32)])

/-- The copy's registers: the entry's bucket's end, its length (ghost 84). -/
def copyRegs : List (Reg64 × Sym) := (.r13, .var 77) :: (.r14, .var 84) :: iterRegs

/-- `2957` (`.LSegmentsRun_436`): `memcpy` next, its GOT slot region 15 (a label, read-only). -/
def cCopy : Cut2 :=
  sc 2957 copyRegs [⟨15, 0, 8, .label "memcpy"⟩] (rs := [outR, (46, 32), (47, 8)])
    (al := [outAl, (.var 77, 14, 32)]) (ro := [15]) (labs := [(gotLabel "memcpy", 15)])

/-- `2965` (`.LSegmentsRun_437`): the entry's length to set. -/
def cCopied : Cut2 :=
  sc 2965 copyRegs (rs := [outR, (46, 32)]) (al := [outAl, (.var 77, 14, 32)])

/-- `3001`, after the links' `reserve_rehash`: the insert's probe next. -/
def cRehashed : Cut2 := sc 3001 ((.rbp, .var 76) :: itemRegs) (rs := [outR]) (al := [outAl])

/-- `3022` (`.LSegmentsRun_451`): the events next. -/
def cEvents0 : Cut2 := sc 3022 [] (rs := [outR]) (al := [outAl])

/-- The cuts of the links' move: its own, `3011` (dead: an item's capacity `usize::MAX`), the
events, the failure `4339`. -/
def linkCuts : List Nat :=
  [2822, 2829, 2848, 2882, 2894, 2914, 2916, 2924, 2928, 2949, 2957, 2965, 2968, 2974, 2983, 2990,
    3001, 3006, 3009, 3011, 3022, 4339]

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
