module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.EventCutsDef

/-!
# Part of `TailCuts` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.SegRun.Top.Merge.TailCuts`:
`tailCuts`, `cCurs1`, `cCurs4`, `cCounts0`, `cCountCell`, `cCountPg`, `cCountBucket`, `cCountGroup`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegRun.Top.Serial (sc)

@[expose] public section

/-- `3480`: the overlay's first group (region 14, 16-aligned, read-only). -/
def cCounts0 : Cut2 :=
  sc 3480 [] (words := mw) (rs := [outR, (46, 16)]) (al := [outAl, (ovC, 14, 0)]) (ro := [14])
    (bnds := [alignFact 14 16])

/-- `3500` (`.LSegmentsRun_548`): the next group at R12 (region 14, 16-aligned, read-only). -/
def cCountGroup : Cut2 :=
  sc 3500 [] (words := mw) (rs := [outR, (46, 16)]) (al := [outAl, (.reg .r12, 14, 0)]) (ro := [14])
    (bnds := [alignFact 14 16])

/-- `3511`: the bucket, 48 bytes ending at `R15 + RAX` (read-only); a call from it (`Mem::grow`) returns to `3550`. -/
def cCountBucket : Cut2 :=
  sc 3511 [] (words := mw) (rs := [outR, (46, 48)]) (al := [outAl, (.bin .add .W64 (.reg .r15) (.reg .rax), 14, 48)])
    (ro := [14]) (ret := 3550) (bnds := evAligned)

/-- `3536`: the page slot at `RCX + 8 · RDI`. -/
def cCountPg : Cut2 := evPg 3536 .rcx

/-- `3539`: the cell at `RCX + RAX` (region 14); RDX the `Mem`. -/
def cCountCell : Cut2 :=
  sc 3539 [] (words := mw) (rs := [outR, (46, 32)])
    (al := [outAl, (.bin .add .W64 (.reg .rcx) (.reg .rax), 14, 0),
      (.bin .add .W64 (.reg .rax) (.reg .rcx), 14, 0), (.reg .rdx, 3, 0)]) (bnds := evAligned)

/-- `3584` (`.LSegmentsRun_560`): four cursors at a time: the streams' window (128 bytes from RDI)
and `A`'s (32 bytes at `A + 8 · RSI`, read-only). -/
def cCurs4 : Cut2 :=
  evT 3584 [15] [(128, [(.reg .rdi, 0)]), (32, [(.bin .add .W64 (fl 128 8) (x8 (.reg .rsi)), 0)])]

/-- `3607` (`.LSegmentsRun_563`): one cursor: the stream's `next` (8 bytes at RCX) and `A`'s entry
(at `RDX + 8 · RSI`, read-only). -/
def cCurs1 : Cut2 :=
  evT 3607 [15] [(8, [(.reg .rcx, 0)]), (8, [(.bin .add .W64 (.reg .rdx) (x8 (.reg .rsi)), 0)])]

/-- The cuts of the tail. -/
def tailCuts : List Nat :=
  [2241, 3496, 3500, 3511, 3526, 3536, 3539, 3550, 3551, 3584, 3607, 3614, 3620, 3625, 5091]

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
