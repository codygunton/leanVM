module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.DeltaCuts

/-!
# `merge`'s links in `segments::run` (x86-64): the templates

From `2767` (`.LSegmentsRun_410`) the merge moves the segment's links into memory's
(`for (k, v) in std::mem::take(&mut seg.links) { if seg.own(k) { m.links.entry(k).or_default()
.extend(v) } }`, `segments.rs:403-407`): it takes the output's `RawTable<(u32, Vec<u32>)>` (output
offset `440`, 32-byte buckets) leaving hashbrown's empty table (`RawTable::NEW`, the constant
`.Lanon.607ba1a7bd7acfc380732952602b524f.15`), and iterates it (`RawIntoIter`, its words at
`R + 1024`, the items left at `88`). For each `(k, v)`: if `k` is the segment's own (`own`, output
offsets `512` to `524`, copied to `520`, `912`, `688`, `680`) it finds `k` in memory's links
(`Mem + 696`, `Fold`'s hash), inserting `(k, Vec::new())` if missing (`reserve_rehash` when no
room is left), extends its `Vec<u32>` by `v` (`do_reserve_and_handle`, `memcpy`); then frees
`v`'s buffer. At the end it frees the table's block (`3021`), then the events (`3022`).

Cuts: `2822` (`.LSegmentsRun_415`, the iterator's state: the group's mask R12W, ghost 70, its
buckets' end RBX, ghost 71, the next group R15, ghost 72), `2829` (`.LSegmentsRun_417`, the next
group, region 4), `2848` (the bucket, region 4 its 32 bytes ending at RAX, ghost 73), `2882` (the
links' group at the masked position RSI, ghost 74; the stride RDX, ghost 75; the hash's low part
RBP, ghost 76; `h2` in XMM0), `2894` (the candidate bucket, its end R13, ghost 77), `2916`,
`2924`, `2928` (the insert's slot: the group at RBP, ghost 78; the slot RDX, ghost 79), `2949`
(`.LSegmentsRun_434`, the entry's bucket, R13), `2957`, `2965`, `2968` (`.LSegmentsRun_438`, `v`
freed next), `3022` (`.LSegmentsRun_451`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- `RawTable::NEW`'s constant. -/
def newTableLabel : Label := ".Lanon.607ba1a7bd7acfc380732952602b524f.15"

/-- The links' slots: `free`'s, `memcpy`'s. -/
def linkGot (S : SState) (r : Nat) : SState := gotAt S r ["free", "memcpy"]

/-- `2767`: the links taken next; `RawTable::NEW` (region 4, 32 bytes, read-only), the links'
first group (region 5, 16 bytes, read-only, 16-aligned). -/
def sTake : SState :=
  linkGot (initRo [4, 5] (seedRegions ++ [32, 16]) [(.rsp, .ptr 0 8)] [(newTableLabel, 4)]
    [alignFact 5 16] (seedAliases ++ [(.load 2 440 8, 5, 0)])) 6

/-- The iterator's registers. -/
def iterRegs : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.r12, .var 70), (.rbx, .var 71), (.r15, .var 72)]

/-- `2822`: the next item (`88`). -/
def sIter : SState := linkGot (initRo [] seedRegions iterRegs [] [] seedAliases) 4

/-- `2829`: the next group (region 4, read-only, 16-aligned). -/
def sIterGroup : SState :=
  linkGot (initRo [4] (seedRegions ++ [16]) iterRegs [] [alignFact 4 16]
    (seedAliases ++ [(.var 72, 4, 0)])) 5

/-- `2848`: the item's bucket (region 4, 32 bytes, read-only) ending at RAX (ghost 73). -/
def sItem : SState :=
  linkGot (initRo [4] (seedRegions ++ [32]) ((.rax, .var 73) :: iterRegs) [] []
    (seedAliases ++ [(.var 73, 4, 32)])) 5

/-- The item's key (R14D, ghost 80), its `Vec`'s pointer and length at `296`, `168`, its capacity
at `288`. -/
def itemRegs : List (Reg64 × Sym) := (.r14, .var 80) :: iterRegs

/-- Memory's links' control bytes and mask. -/
def mlCtrl : Sym := .load 3 696 8
def mlMask : Sym := .load 3 704 8

/-- The probe's registers. -/
def mlRegs : List (Reg64 × Sym) :=
  [(.rax, mlCtrl), (.rcx, mlMask), (.rsi, .var 74), (.rdx, .var 75), (.rbp, .var 76)] ++ itemRegs

/-- `2882`: memory's links' group at the masked position (region 4, read-only). -/
def sMlProbe : SState :=
  { linkGot (initRo [4] (seedRegions ++ [16]) mlRegs [] []
      (seedAliases ++ [(.bin .add .W64 mlCtrl (.var 74), 4, 0)])) 5 with
    vregs := [(.mm0, h2Lanes 81)] }

/-- `2894`: a candidate bucket (region 4, 32 bytes) ending at R13 (ghost 77); the matches left in
EDI (ghost 82); the group in XMM1. -/
def sMlCand : SState :=
  { linkGot (initRo [] (seedRegions ++ [32]) ((.r13, .var 77) :: (.rdi, .var 82) :: mlRegs) [] []
      (seedAliases ++ [(.var 77, 4, 32)])) 5 with
    vregs := [(.mm0, h2Lanes 81), (.mm1, [.var 56, .var 57])] }

/-- The insert's registers: the table, the slot's probe position (RBP). -/
def insRegs : List (Reg64 × Sym) :=
  [(.rax, mlCtrl), (.rcx, mlMask), (.rbp, .var 78)] ++ itemRegs

/-- `2914` (`.LSegmentsRun_431`): the insert's probe from the hash's low part (RBP, ghost 76). -/
def sInsProbe0 : SState :=
  linkGot (initRo [] seedRegions ([(.rax, mlCtrl), (.rcx, mlMask), (.rbp, .var 76)] ++ itemRegs)
    [] [] seedAliases) 4

/-- `2916`: the insert's group at the masked position (region 4, read-only). -/
def sInsProbe : SState :=
  linkGot (initRo [4] (seedRegions ++ [16]) insRegs [] []
    (seedAliases ++ [(.bin .add .W64 mlCtrl (.var 78), 4, 0)])) 5

/-- `2990`: a later group of the insert's probe, the stride in RSI (ghost 85). -/
def sInsProbeN : SState :=
  linkGot (initRo [4] (seedRegions ++ [16]) ((.rsi, .var 85) :: insRegs) [] []
    (seedAliases ++ [(.bin .add .W64 mlCtrl (.var 78), 4, 0)])) 5

/-- `3006` (`.LSegmentsRun_446`): the table's first group (region 4, read-only, 16-aligned), its
first empty slot taken (a small table's trailing group mirrors it). -/
def sInsFirst : SState :=
  linkGot (initRo [4] (seedRegions ++ [16]) insRegs [] [alignFact 4 16]
    (seedAliases ++ [(mlCtrl, 4, 0)])) 5

/-- `2924`: the slot's control byte (region 4, 1 byte, read-only) at RDX (ghost 79). -/
def sInsSlot : SState :=
  linkGot (initRo [4] (seedRegions ++ [1]) ((.rdx, .var 79) :: insRegs) [] []
    (seedAliases ++ [(.bin .add .W64 mlCtrl (.var 79), 4, 0)])) 5

/-- The slot's mirror control byte's offset. -/
def mirror : Sym := .bin .and .W64 (.bin .add .W64 (.var 79) (.lit 18446744073709551600)) mlMask

/-- The slot's bucket's end, `ctrl - 32 · slot`. -/
def slotEnd : Sym := .bin .sub .W64 mlCtrl (.bin .shl .W64 (.var 79) (.lit 5))

/-- `.LCPI485_2`: the qwords `0` and `-1` (`vpsubq`'s operand for `growth_left -= x`, `items += 1`). -/
def stepLabel : Label := ".LCPI485_2"

/-- `2928`: the slot (ghost 79, RDX), its control byte (region 4) and mirror (region 5), its
bucket (region 6, 32 bytes, ending at `slotEnd`), `.LCPI485_2` (region 7); ESI the old control byte
(ghost 83). -/
def sInsWrite : SState :=
  linkGot (initRo [7] (seedRegions ++ [1, 1, 32, 16]) ((.rdx, .var 79) :: (.rsi, .var 83) :: insRegs)
    [(stepLabel, 7)] [alignFact 7 16] (seedAliases ++ [(.bin .add .W64 mlCtrl (.var 79), 4, 0),
      (.bin .add .W64 mlCtrl mirror, 5, -16), (slotEnd, 6, 32),
      (.bin .add .W64 mlCtrl (.un .neg .W64 (.bin .shl .W64 (.var 79) (.lit 5))), 6, 32)])) 8

/-- `2949`: the entry's bucket (region 4, 32 bytes) ending at R13 (ghost 77). -/
def sEntry : SState :=
  linkGot (initRo [] (seedRegions ++ [32]) ((.r13, .var 77) :: itemRegs) [] []
    (seedAliases ++ [(.var 77, 4, 32)])) 5

/-- `2983`, after `do_reserve_and_handle`: the entry's length reloaded. -/
def sReserved : SState := sEntry

/-- `2957` (`.LSegmentsRun_436`): `memcpy` next, R14 the entry's length (ghost 84). -/
def sCopy : SState :=
  linkGot (initRo [] (seedRegions ++ [32]) ((.r13, .var 77) :: (.r14, .var 84) :: iterRegs) [] []
    (seedAliases ++ [(.var 77, 4, 32)])) 5

/-- `2965` (`.LSegmentsRun_437`): the entry's length to set. -/
def sCopied : SState := sCopy

/-- `2968` (`.LSegmentsRun_438`): `v`'s buffer freed next. -/
def sFreeV : SState := sIter

/-- `3001`, after the links' `reserve_rehash`: the insert's probe next. -/
def sRehashed : SState :=
  linkGot (initRo [] seedRegions ((.rbp, .var 76) :: itemRegs) [] [] seedAliases) 4

/-- `2974`, after `free(v)`: the next item. -/
def sFreedV : SState := sIter

/-- `3022` (`.LSegmentsRun_451`): the events next. -/
def sEvents0 : SState := initRo [] seedRegions [(.rsp, .ptr 0 8)] [] [] seedAliases

/-- The cuts of the links' move. -/
def linkCuts : List Nat :=
  [2822, 2829, 2848, 2880, 2882, 2894, 2914, 2916, 2924, 2928, 2949, 2957, 2965, 2968, 2974, 2983,
    2990, 3001, 3006, 3009, 3011, 3022, 4339]

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
