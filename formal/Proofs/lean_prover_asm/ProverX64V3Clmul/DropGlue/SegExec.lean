module

public import ProverX64V3Clmul.DropGlue.Obj
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegmentSegment

/-!
# `drop_glue::<Segment>`'s blocks, run by the symbolic executor (x86-64)

`core::ptr::drop_glue::<cpu::segments::Segment>`, ingested as `Execute.SegmentsSegmentSegment` (131
directives). Its frame `sF`: seven pushes, the last, RAX's, the local where it keeps the links' mask;
the segment in RBX. It drops in turn:

- the seeds' table (`88`, 40 bytes an entry): `0`, the pushes and the mask's test; `12`, the size's
  test; `18`, the call of `free`; the overlay's (`120`, 48 bytes) the same way, `22`, `26`, `32`;
- the links' table (`152`, 32 bytes): `36`, the mask's test; `40`, the mask saved, the items' test;
  `44`, the first group's full buckets; `56`, a full bucket left in the group (`66`), else the next
  groups (`59`, a loop); `66`, the bucket's `Vec`'s capacity's test; `73`, the call of `free` on its
  buffer, `75` the jump on; `52`, the bucket's bit cleared, the next (`56`) or the end (`76`); `76`,
  `83`, the table's block;
- the `Vec`s at `0` (`87`, `90`), `24` (`92`, `95`) and `48` (`97`, `100`);
- the cache's table (`192`, 16 bytes): `102`, `106`, then a tail call of `free` (`111`) or the return
  (`122`).

`tables`, `scan`, `vecs` and `labels` check what each block's run does, by the kernel.
-/

namespace ProverX64V3Clmul.DropGlue.Seg

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Shim.Drop ProverX64V3Clmul.DropGlue.Obj
open ProverX64V3Clmul.DropGlue.RowSet (Runs Same cz tz)
open ProverX64V3Clmul.Execute.SegmentsSegmentSegment (entryLabel label_3 label_6 label_9 label_10 label_11
  label_13 label_14 label_16 label_18 label_20 label_22 label_24)

@[expose] public section

/-- The drop's frame: six pushed registers above the 8 bytes of the links' mask. -/
abbrev sF : Fr := ⟨56, 8, [(.rbx, 16), (.r12, 24), (.r13, 32), (.r14, 40), (.r15, 48), (.rbp, 56)]⟩

/-- The function's code. -/
abbrev sCode : List Directive := ProverX64V3Clmul.Execute.SegmentsSegmentSegment.code

/-- The seeds' buckets' bytes less 48, `40 mask` rounded down to 16, as the code computes it. -/
abbrev seedZ : Sym :=
  .bin .and .W64 (.bin .add .W64 (.bin .mul .W64 (.reg .rcx) (.lit 8))
    (.bin .mul .W64 (.bin .mul .W64 (.reg .rcx) (.lit 8)) (.lit 4))) (.lit 18446744073709551600)

/-- The overlay's buckets' bytes less 48, `48 mask`. -/
abbrev overZ : Sym :=
  .bin .add .W64 (.bin .shl .W64 (.reg .rax) (.lit 4)) (.bin .mul .W64 (.bin .shl .W64 (.reg .rax) (.lit 4)) (.lit 2))

/-- The links' buckets' bytes less 32, `32 mask`, the mask in the frame. -/
abbrev linkZ : Sym := .bin .shl .W64 (.load 0 8 8) (.lit 5)

/-- The cache's buckets' bytes less 16, `16 mask`. -/
abbrev cacheZ : Sym := .bin .shl .W64 (.reg .rcx) (.lit 4)

/-- A table's size's test: the buckets' bytes and the mask, against the value of an overflow. -/
abbrev sizeT (Z M : Sym) (v : Nat) : SBool := .cmp .eq .W64 (.bin .add .W64 Z M) (.lit v)

/-- A table's block, the control bytes' pointer at `o`, the buckets' bytes in `r`. -/
abbrev blkS (L o : Nat) (r : Reg64) : Sym := .bin .add .W64 (.lit L) (.bin .sub .W64 (.load 1 o 8) (.reg r))

/-- A group's mask of top bits, its control bytes region `r`. -/
abbrev grpMsk (r : Nat) : Sym := movmskB 16 [.load r 0 8, .load r 8 8]

/-- The first group: region 2 `free`'s GOT slot, only read, region 3 the 16 control bytes at the segment's word `152`. -/
def g0S : SState :=
  SState.withKnownBytes { init [72, 208, 8, 16] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)] [] [alignFact 3 16]
    [(.label "free@GOTPCREL", 2, 0), (.load 1 152 8, 3, 0)] with roRegions := [2] } 2 0 8 (.label "free")

/-- The next group: region 1 its 16 control bytes, at R13. -/
def gS : SState := init [72, 16] [(.rsp, .ptr 0 8), (.r13, .ptr 1 0)] [] [alignFact 1 16]

/-- The bucket's end, `R12 - 32 tzcnt(R14)`. -/
abbrev bucketKey : Sym := .bin .sub .W64 (.reg .r12) (.bin .shl .W32 (.un .ctz .W32 (.reg .r14)) (.lit 5))

/-- A bucket's test: region 1 its `Vec`'s capacity and buffer, 24 bytes below the bucket's end. -/
def bkS : SState := init [72, 16] [(.rsp, .ptr 0 8)] [] [] [(bucketKey, 1, 24)]

/-- A bucket's call: region 1 its `Vec`'s capacity and buffer, 24 bytes below RAX, RBP `free`. -/
def bcS : SState := init [72, 16] [(.rsp, .ptr 0 8), (.rbp, .label "free")] [] [] [(.reg .rax, 1, 24)]

/-- The registers the scan keeps. -/
abbrev scRegs : List Reg64 := [.rsp, .rbx, .r12, .r13, .r14, .r15, .rbp]

/-- The labels. -/
abbrev Labels' : Prop :=
  sCode.length = 131 ∧ sCode[0]? = some (.label entryLabel) ∧ sCode[22]? = some (.label label_3) ∧
  sCode[36]? = some (.label label_6) ∧ sCode[52]? = some (.label label_13) ∧
  sCode[56]? = some (.label label_9) ∧ sCode[59]? = some (.label label_10) ∧
  sCode[66]? = some (.label label_11) ∧ sCode[76]? = some (.label label_14) ∧
  sCode[87]? = some (.label label_16) ∧ sCode[92]? = some (.label label_18) ∧
  sCode[97]? = some (.label label_20) ∧ sCode[102]? = some (.label label_22) ∧
  sCode[122]? = some (.label label_24)

/-- **The tables' blocks.** -/
abbrev Tables : Prop :=
  Enter sCode sF 208 12 (tz 96) label_3 [(.rcx, .load 1 96 8)] ∧
  Test sCode sF 208 12 6 (sizeT seedZ (.reg .rcx) 18446744073709551551) label_3 [(.rax, seedZ)] ∧
  Call sCode sF 208 18 4 "free" (blkS 18446744073709551568 88 .rax) ∧
  Test sCode sF 208 22 4 (tz 128) label_6 [(.rax, .load 1 128 8)] ∧
  Test sCode sF 208 26 6 (sizeT overZ (.reg .rax) 18446744073709551551) label_6 [(.rcx, overZ)] ∧
  Call sCode sF 208 32 4 "free" (blkS 18446744073709551568 120 .rcx) ∧
  Test sCode sF 208 36 4 (tz 160) label_16 [(.rax, .load 1 160 8)] ∧
  Test sCode sF 208 76 7 (sizeT linkZ (.load 0 8 8) 18446744073709551567) label_16 [(.rax, linkZ)] ∧
  Call sCode sF 208 83 4 "free" (blkS 18446744073709551584 152 .rax) ∧
  Test sCode sF 208 102 4 (tz 200) label_24 [(.rcx, .load 1 200 8)] ∧
  Test sCode sF 208 106 5 (sizeT cacheZ (.reg .rcx) 18446744073709551583) label_24 [(.rax, cacheZ)] ∧
  FreeTail sCode sF 208 111 11 (blkS 18446744073709551600 192 .rax) ∧ Ret sCode sF 208 122 9

/-- **The links' scan's blocks.** -/
abbrev ScanC : Prop :=
  Runs (sl sCode 40 4) (tS sF 208) (fun S' x ↦ x = .cond (tz 176) label_14 ∧ S'.mem = [⟨0, 8, 8, .reg .rax⟩] ∧
    S'.reg .rsp = some (.ptr 0 8) ∧ S'.reg .rbx = some (.ptr 1 0) ∧ S'.reg .r15 = some (.load 1 176 8)) ∧
  Runs (sl sCode 44 7) g0S (fun S' x ↦ x = .jump label_9 ∧ S'.mem = [] ∧ S'.reg .rsp = some (.ptr 0 8) ∧
    S'.reg .rbx = some (.ptr 1 0) ∧ S'.reg .r12 = some (.load 1 152 8) ∧
    S'.reg .r13 = some (.bin .add .W64 (.load 1 152 8) (.lit 16)) ∧
    S'.reg .r14 = some (.un .not .W32 (grpMsk 3)) ∧ S'.reg .r15 = some (.reg .r15) ∧
    S'.reg .rbp = some (.label "free")) ∧
  Runs (sl sCode 52 4) (frS 72) (fun S' x ↦
    x = .cond (.cmp .eq .W64 (.bin .sub .W64 (.reg .r15) (.lit 1)) (.lit 0)) label_14 ∧ S'.mem = [] ∧
    S'.reg .r14 = some (.bin .and .W32 (.reg .r14) (.bin .sub .W32 (.reg .r14) (.lit 1))) ∧
    S'.reg .r15 = some (.bin .sub .W64 (.reg .r15) (.lit 1)) ∧ Same [.rsp, .rbx, .r12, .r13, .rbp] (frS 72) S') ∧
  Runs (sl sCode 56 3) (frS 72) (fun S' x ↦
    x = .cond (.not (.cmp .eq .W16 (.bin .and .W16 (.reg .r14) (.reg .r14)) (.lit 0))) label_11 ∧ S'.mem = [] ∧
    Same scRegs (frS 72) S') ∧
  Runs (sl sCode 59 7) gS (fun S' x ↦
    x = .cond (.cmp .eq .W16 (.bin .xor .W16 (grpMsk 1) (.lit 18446744073709551615)) (.lit 0)) label_10 ∧
    S'.mem = [] ∧ S'.reg .r12 = some (.bin .add .W64 (.lit 18446744073709551104) (.reg .r12)) ∧
    S'.reg .r13 = some (.ptr 1 16) ∧
    S'.reg .r14 = some (.bin .merge .W16 (grpMsk 1) (.bin .xor .W16 (grpMsk 1) (.lit 18446744073709551615))) ∧
    Same [.rsp, .rbx, .r15, .rbp] gS S') ∧
  Runs (sl sCode 66 7) bkS (fun S' x ↦ x = .cond (cz 0) label_13 ∧ S'.mem = [] ∧ S'.reg .rax = some bucketKey ∧
    Same scRegs bkS S') ∧
  Runs (sl sCode 73 2) bcS (fun S' x ↦ x = .call "free" ∧ S'.mem = [⟨0, 0, 8, .retAddr⟩] ∧
    S'.reg .rsp = some (.ptr 0 0) ∧ keeps bcS S' = true ∧ S'.reg .rdi = some (.load 1 8 8)) ∧
  Runs (sl sCode 75 1) (frS 72) (fun S' x ↦ x = .jump label_13 ∧ S'.mem = [] ∧ Same scRegs (frS 72) S')

/-- **The `Vec`s' blocks.** -/
abbrev Vecs : Prop :=
  Test sCode sF 208 87 3 (cz 0) label_18 ∧ Call sCode sF 208 90 2 "free" (.load 1 8 8) ∧
  Test sCode sF 208 92 3 (cz 24) label_20 ∧ Call sCode sF 208 95 2 "free" (.load 1 32 8) ∧
  Test sCode sF 208 97 3 (cz 48) label_22 ∧ Call sCode sF 208 100 2 "free" (.load 1 56 8)

end

public section

theorem labels : Labels' := by and_intros <;> decide +kernel
theorem tables : Tables := by and_intros <;> decide +kernel
theorem scan : ScanC := by and_intros <;> decide +kernel
theorem vecs : Vecs := by and_intros <;> decide +kernel

theorem sF_ok : sF.Ok := ⟨by decide, by decide⟩

end

end ProverX64V3Clmul.DropGlue.Seg
