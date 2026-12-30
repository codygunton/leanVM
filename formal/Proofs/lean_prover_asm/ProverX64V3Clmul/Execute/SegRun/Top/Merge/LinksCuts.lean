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

The templates (`lk`) are `Serial.Base`'s `sc` with the merge's words (`mw`), output `j` region
`13` (`Merge.HeadCuts`), `memcpy`'s GOT slot and `.LCPI485_2` (regions `14`, `15`, labels kept by
every cut of the loop), windows from region `16` (ghosts `46` on), the cuts' own ghosts from `70`:

- `2822` (`.LSegmentsRun_415`, the iterator: the group's mask R12W, ghost 70, its buckets' end RBX,
  ghost 71, the next group R15, ghost 72), `2829` (`.LSegmentsRun_417`, the next group), `2848` (the
  bucket, 32 bytes ending at RAX, ghost 73);
- `2882` (the links' group at the masked position RSI, ghost 74; the stride RDX, ghost 75; the
  hash's low part RBP, ghost 76; `h2` in XMM0, ghost 81), `2894` (the candidate bucket, its end R13,
  ghost 77);
- `2914`, `2916`, `2990`, `3006`, `2924`/`3009`, `2928` (the insert's slot: the group at RBP, ghost
  78; the slot RDX, ghost 79);
- `2949` (`.LSegmentsRun_434`, the entry's bucket, R13), `2983`, `2957` (`memcpy` next), `2965`,
  `2968` (`.LSegmentsRun_438`, `v` freed next), `2974`, `3001`, `3022` (`.LSegmentsRun_451`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegRun.Top.Serial (sc)

@[expose] public section

/-- `RawTable::NEW`'s constant. -/
def newTableLabel : Label := ".Lanon.607ba1a7bd7acfc380732952602b524f.15"

/-- `.LCPI485_2`: the qwords `0` and `-1` (`vpsubq`'s operand for `growth_left -= x`, `items += 1`). -/
def stepLabel : Label := ".LCPI485_2"

/-- Memory's links' control bytes and mask (the `Mem`'s words `696`, `704`, ghosts `90`, `91`). -/
def mlCtrl : Sym := .var 90
def mlMask : Sym := .var 91

/-- The links' words: the merge's (`mw`), memory's links' control bytes and mask, `memcpy`'s GOT
slot (region `14`). -/
def lkW : List Write := mw ++ [⟨3, 696, 8, mlCtrl⟩, ⟨3, 704, 8, mlMask⟩, ⟨14, 0, 8, .label "memcpy"⟩]

/-- A cut of the links' move at `i`: output `j` (region `13`), `memcpy`'s GOT slot (region `14`,
ghost `95`) and `.LCPI485_2` (region `15`, ghost `96`, 16-aligned), both labels and read-only, then
the windows `rs` from region `16` (aliases `al`, read-only `ro`, aligned `bnds`, dirty `dirty`); a call of its
walk returns to `ret`. -/
def lk (i : Nat) (regs : List (Reg64 × Sym)) (rs : List (Nat × Nat) := [])
    (al : List (Sym × Nat × Int) := []) (ro : List Nat := []) (bnds : List (Sym × Nat) := [])
    (vregs : List (RegMm × List Sym) := []) (labs : List (Label × Nat) := [])
    (dirty : List (Nat × Nat × Nat) := []) (ret : Nat := 0) : Cut2 :=
  sc i regs (words := lkW) (rs := [outR, (95, 8), (96, 16)] ++ rs) (al := outAl :: al)
    (ro := [14, 15] ++ ro) (vregs := vregs)
    (labs := [(gotLabel "memcpy", 14), (stepLabel, 15)] ++ labs)
    (bnds := alignFact 15 16 :: bnds) (dty := dirty) (ret := ret)

/-- Output `j`'s links' control bytes. -/
def linkCtrl : Sym := .load 13 440 8

/-- `2767`: the links taken next; `RawTable::NEW` (region 16, 32 bytes, a label, read-only), the
links' first group (region 17, 16 bytes, read-only, 16-aligned). -/
def cTake : Cut2 :=
  lk 2767 [] (rs := [(46, 32), (47, 16)]) (al := [(linkCtrl, 17, 0)]) (ro := [16, 17])
    (labs := [(newTableLabel, 16)]) (bnds := [alignFact 17 16]) (ret := 3022)

/-- The iterator's registers. -/
def iterRegs : List (Reg64 × Sym) := [(.r12, .var 70), (.rbx, .var 71), (.r15, .var 72)]

/-- The iterator's cut at `i`: `2822` (the next item, `88`; the table's `free` returns to `3022`), `2968` (`v`
freed next, back at `2974`), `2974` (after `free(v)`). -/
def iterT (i : Nat) : Cut2 := lk i iterRegs (ret := if i = 2968 then 2974 else 3022)

/-- `2829`: the next group (region 16, read-only, 16-aligned). -/
def cIterGroup : Cut2 :=
  lk 2829 iterRegs (rs := [(46, 16)]) (al := [(.var 72, 16, 0)]) (ro := [16])
    (bnds := [alignFact 16 16])

/-- `2848`: the item's bucket (region 16, 32 bytes, read-only) ending at RAX (ghost 73). -/
def cItem : Cut2 :=
  lk 2848 ((.rax, .var 73) :: iterRegs) (rs := [(46, 32)]) (al := [(.var 73, 16, 32)]) (ro := [16])

/-- The item's key (R14D, ghost 80); its `Vec`'s pointer and length at `296`, `168`, its capacity
at `288`. -/
def itemRegs : List (Reg64 × Sym) := (.r14, .var 80) :: iterRegs

/-- The probe's registers. -/
def mlRegs : List (Reg64 × Sym) :=
  [(.rax, mlCtrl), (.rcx, mlMask), (.rsi, .var 74), (.rdx, .var 75), (.rbp, .var 76)] ++ itemRegs

/-- `2882`: memory's links' group at the masked position (region 16, read-only). -/
def cMlProbe : Cut2 :=
  lk 2882 mlRegs (rs := [(46, 16)]) (al := [(.bin .add .W64 mlCtrl (.var 74), 16, 0)]) (ro := [16])
    (vregs := [(.mm0, h2Lanes 81)]) (ret := 3001)

/-- `2894`: a candidate bucket (region 16, 32 bytes) ending at R13 (ghost 77); the matches left in
EDI (ghost 82); the group in XMM1 (ghosts 86, 87). -/
def cMlCand : Cut2 :=
  lk 2894 ((.r13, .var 77) :: (.rdi, .var 82) :: mlRegs) (rs := [(46, 32)])
    (al := [(.var 77, 16, 32)]) (vregs := [(.mm0, h2Lanes 81), (.mm1, [.var 86, .var 87])]) (ret := 3001)

/-- The insert's registers: the table, the slot's probe position (RBP). -/
def insRegs : List (Reg64 × Sym) := [(.rax, mlCtrl), (.rcx, mlMask), (.rbp, .var 78)] ++ itemRegs

/-- `2914` (`.LSegmentsRun_431`): the insert's probe from the hash's low part (RBP, ghost 76). -/
def cInsProbe0 : Cut2 := lk 2914 ([(.rax, mlCtrl), (.rcx, mlMask), (.rbp, .var 76)] ++ itemRegs)

/-- The insert's group at the masked position (region 16). -/
def probeWin : Sym × Nat × Int := (.bin .add .W64 mlCtrl (.var 78), 16, 0)

/-- `2916`: the insert's group (read-only). -/
def cInsProbe : Cut2 := lk 2916 insRegs (rs := [(46, 16)]) (al := [probeWin]) (ro := [16])

/-- `2990`: a later group of the insert's probe, the stride in RSI (ghost 85). -/
def cInsProbeN : Cut2 :=
  lk 2990 ((.rsi, .var 85) :: insRegs) (rs := [(46, 16)]) (al := [probeWin]) (ro := [16])

/-- `3006` (`.LSegmentsRun_446`): the table's first group (region 16, read-only, 16-aligned), its
first empty slot taken (a small table's trailing group mirrors it). -/
def cInsFirst : Cut2 :=
  lk 3006 insRegs (rs := [(46, 16)]) (al := [(mlCtrl, 16, 0)]) (ro := [16])
    (bnds := [alignFact 16 16])

/-- The slot's cut at `i` (`2924`, `3009`): its control byte (region 16, 1 byte, read-only) at RDX
(ghost 79). -/
def insSlotT (i : Nat) : Cut2 :=
  lk i ((.rdx, .var 79) :: insRegs) (rs := [(46, 1)])
    (al := [(.bin .add .W64 mlCtrl (.var 79), 16, 0)]) (ro := [16])

/-- The slot's mirror control byte's offset. -/
def mirror : Sym := .bin .and .W64 (.bin .add .W64 (.var 79) (.lit 18446744073709551600)) mlMask

/-- The slot's bucket's end, `ctrl - 32 · slot`. -/
def slotEnd : Sym := .bin .sub .W64 mlCtrl (.bin .shl .W64 (.var 79) (.lit 5))

/-- `2928`: the slot (ghost 79, RDX), its control byte (region 16) and mirror (region 17), its
bucket (region 18, 32 bytes, ending at `slotEnd`); ESI the old control byte (ghost 83). -/
def cInsWrite : Cut2 :=
  lk 2928 ((.rdx, .var 79) :: (.rsi, .var 83) :: insRegs) (rs := [(46, 1), (47, 1), (48, 32)])
    (al := [(.bin .add .W64 mlCtrl (.var 79), 16, 0), (.bin .add .W64 mlCtrl mirror, 17, -16),
      (slotEnd, 18, 32),
      (.bin .add .W64 mlCtrl (.un .neg .W64 (.bin .shl .W64 (.var 79) (.lit 5))), 18, 32)])

/-- The entry's cut at `i` (`2949`; `2983`, after `do_reserve_and_handle`, its window dirty): its
bucket (region 16, 32 bytes) ending at R13 (ghost 77). -/
def entryT (i : Nat) (dirty : List (Nat × Nat × Nat) := []) : Cut2 :=
  lk i ((.r13, .var 77) :: itemRegs) (rs := [(46, 32)]) (al := [(.var 77, 16, 32)]) (dirty := dirty)
    (ret := 2983)

/-- The copy's registers: the entry's bucket's end, its length (ghost 84). -/
def copyRegs : List (Reg64 × Sym) := (.r13, .var 77) :: (.r14, .var 84) :: iterRegs

/-- The copy's cut at `i`: `2957` (`.LSegmentsRun_436`, `memcpy` next), `2965`
(`.LSegmentsRun_437`, after it: the entry's length to set, its window dirty). -/
def copyT (i : Nat) (dirty : List (Nat × Nat × Nat) := []) : Cut2 :=
  lk i copyRegs (rs := [(46, 32)]) (al := [(.var 77, 16, 32)]) (dirty := dirty) (ret := 2965)

/-- The entry's bucket, dirty after a call. -/
def bucketDirty : List (Nat × Nat × Nat) := [(16, 0, 32)]

def cReserved : Cut2 := entryT 2983 bucketDirty
def cCopy : Cut2 := copyT 2957
def cCopied : Cut2 := copyT 2965 bucketDirty

/-- `3001`, after the links' `reserve_rehash`: the insert's probe next. -/
def cRehashed : Cut2 := lk 3001 ((.rbp, .var 76) :: itemRegs)

/-- `3022` (`.LSegmentsRun_451`): the events next. -/
def cEvents0 : Cut2 := sc 3022 [] (words := mw) (rs := [outR]) (al := [outAl])

/-- The cuts of the links' move: its own, `3011` (dead: an item's capacity `usize::MAX`), the
events, the failure `4339`. -/
def linkCuts : List Nat :=
  [2822, 2829, 2848, 2882, 2894, 2914, 2916, 2924, 2928, 2949, 2957, 2965, 2968, 2974, 2983, 2990,
    3001, 3006, 3009, 3011, 3022, 4339]

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
