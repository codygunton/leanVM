module

public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next.Cuts
public meta import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.ExecutePlanNext
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.Call2

/-!
# `next` (x86-64): the walks from the cuts (`Next.Cuts`)

Each walk's leaves, the substitutions of the edges to the next cuts (`σ…`) and the terms they give
the ghosts, built by the executor's own functions (`movmskB`, `cmpeqBLanes`, `rep8`):

- the name's hash: `Fold`'s step on two bytes (`step2T`), on one (`step1T`), the last product
  (`hashT`);
- the probe's masks: the group's bytes equal to `h2` (`hitT`), its `EMPTY` bytes (`emptyT`), its
  special bytes (`specT`); the next match (`nextHitT`).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.ExecutePlanNext (code)

set_option Elab.async false

@[expose] public section

/-- The ranges a leaf writes: the frame and the caller's objects. -/
def lim0 : List (Nat × Nat × Nat) := dirtyRs

/-- And a window's first `n` bytes. -/
def limW (n : Nat) : List (Nat × Nat × Nat) := dirtyRs ++ [(7, 0, n)]

/-! ### The iterator -/

/-- The captures and the iterator's cursors, from the entry. -/
def σEntry : List (Nat × Sym) :=
  [(22, .load 1 0 8), (23, .load 1 8 8), (24, .load 1 16 8), (27, .load 1 24 8), (28, .load 1 32 8),
    (72, .load 1 40 8)]

/-- And the current list's hints. -/
def σEntryFront : List (Nat × Sym) := σEntry ++ [(25, .load 1 40 8), (26, .load 1 48 8)]

/-- The hints' cursor past the hint (`front` set to null at the end). -/
def frontNextT : Sym :=
  .ite (.cmp .eq .W64 (.var 25) (.var 26)) (.lit 0) (.bin .add .W64 (.var 25) (.lit 40))

/-- Into the hint. -/
def σHint : List (Nat × Sym) := [(29, .var 25), (30, frontNextT)]

/-- The list's hints: their cursor, their end, the lists' cursor past it. -/
def σList : List (Nat × Sym) :=
  [(25, .load 7 0 8),
    (26, .bin .add .W64 (.load 7 0 8) (.bin .mul .W64 (.bin .add .W64 (.load 7 8 8)
      (.bin .mul .W64 (.load 7 8 8) (.lit 4))) (.lit 8))),
    (27, .ptr 7 32)]

/-! ### The name's hash -/

/-- The name's pointer and length. -/
def σName : List (Nat × Sym) := [(31, .load 7 24 8), (32, .load 7 32 8)]

/-- An empty name: the hash's last input `0xff`. -/
def σHashEmpty : List (Nat × Sym) := σName ++ [(33, .lit 255)]

/-- Into the loop over two bytes. -/
def σHashLoop : List (Nat × Sym) :=
  σName ++ [(33, .lit 0), (34, .load 7 24 8), (35, .bin .and .W64 (.load 7 32 8) (.lit 18446744073709551614))]

/-- A one-byte name. -/
def σHashOne : List (Nat × Sym) := σName ++ [(33, .lit 0), (34, .load 7 24 8)]

/-- `Fold`'s step `h ↦ (h ^ x) * K`, its 128-bit product's halves xored, on the byte `b`. -/
def stepT (h b : Sym) : Sym :=
  let x := Sym.bin .xor .W64 (.un (.zext .W8) .W32 b) h
  .bin .xor .W64 (.bin .mulhi .W64 foldK x) (.bin .mul .W64 foldK x)

/-- Two bytes of `Fold`: `(h ^ b0) * K` folded, then the second byte xored into its halves. -/
def step2T (h b0 b1 : Sym) : Sym :=
  let x0 := Sym.bin .xor .W64 (.un (.zext .W8) .W32 b0) h
  let x1 := Sym.bin .xor .W64 (.bin .xor .W64 (.un (.zext .W8) .W32 b1) (.bin .mul .W64 foldK x0))
    (.bin .mulhi .W64 foldK x0)
  .bin .xor .W64 (.bin .mulhi .W64 foldK x1) (.bin .mul .W64 foldK x1)

/-- The loop's step. -/
def σLoopStep : List (Nat × Sym) :=
  [(33, step2T (.var 33) (.load 7 0 1) (.load 7 1 1)), (34, .ptr 7 2),
    (35, .bin .add .W64 (.lit 18446744073709551614) (.var 35))]

/-- The loop done, the name's length even. -/
def σLoopDone : List (Nat × Sym) :=
  [(33, .bin .xor .W64 (step2T (.var 33) (.load 7 0 1) (.load 7 1 1)) (.lit 255))]

/-- The loop done, one byte left. -/
def σLoopOdd : List (Nat × Sym) := [(33, step2T (.var 33) (.load 7 0 1) (.load 7 1 1)), (34, .ptr 7 2)]

/-- The last byte. -/
def σOddDone : List (Nat × Sym) := [(33, .bin .xor .W64 (stepT (.var 33) (.load 7 0 1)) (.lit 255))]

/-! ### The probe -/

/-- The hash: the last product's halves xored. -/
def hashT : Sym := .bin .xor .W64 (.bin .mulhi .W64 foldK (.var 33)) (.bin .mul .W64 foldK (.var 33))

/-- A byte in each byte of a word. -/
def bcastT (x : Sym) : Sym := rep8 (.un .trunc .W8 (.un .trunc .W32 x))

/-- The group at `pos` (masked) of the table whose control bytes are `ctrl`, mask `mask`. -/
def groupAt (ctrl pos mask : Sym) : Sym := .bin .add .W64 ctrl (.bin .and .W64 pos mask)

/-- Into the probe: the hash, the header, the first group. -/
def σProbe : List (Nat × Sym) :=
  [(36, hashT), (38, .load 4 0 8), (39, .load 4 8 8), (40, hashT), (41, .lit 0),
    (47, bcastT (.bin .shr .W64 hashT (.lit 57))), (60, groupAt (.load 4 0 8) hashT (.load 4 8 8))]

/-- The group's bytes equal to `h2`. -/
def hitT (g0 g1 : Sym) : Sym := movmskB 16 (cmpeqBLanes 2 [g0, g1] [.var 47, .var 47])

/-- The group's `EMPTY` bytes. -/
def emptyT (g0 g1 : Sym) : Sym :=
  movmskB 16 (cmpeqBLanes 2 [g0, g1] [.lit 18446744073709551615, .lit 18446744073709551615])

/-- The group's special (`EMPTY` or `DELETED`) bytes. -/
def specT (g0 g1 : Sym) : Sym := movmskB 16 [g0, g1]

/-- The next group. -/
def σNextGroup (pos : Sym) : List (Nat × Sym) :=
  let p' := Sym.bin .add .W64 (.lit 16) (.bin .add .W64 (.var 41) pos)
  [(40, p'), (41, .bin .add .W64 (.lit 16) (.var 41)), (60, groupAt (.var 38) p' (.var 39))]

/-- The bucket of the lowest match: `(pos + tzcnt matches) & mask`. -/
def matchOf (pos ms : Sym) : Sym := .bin .and .W64 (.bin .add .W64 pos (.un .ctz .W32 ms)) (.var 39)

/-- A bucket's end: `ctrl - 24 i`. -/
def bucketEndOf (i : Sym) : Sym :=
  .bin .add .W64 (.var 38) (.bin .mul .W64 (.bin .add .W64 (.un .neg .W64 i)
    (.bin .mul .W64 (.un .neg .W64 i) (.lit 2))) (.lit 8))

/-- Its 24 bytes' start. -/
def bucketOf (i : Sym) : Sym := .bin .add .W64 (bucketEndOf i) (.lit 18446744073709551592)

/-- Into the group's matches. -/
def σHits : List (Nat × Sym) :=
  let ms := hitT (.load 7 0 8) (.load 7 8 8)
  let pos := Sym.bin .and .W64 (.var 40) (.var 39)
  [(42, .load 7 0 8), (43, .load 7 8 8), (44, ms), (46, pos), (61, bucketOf (matchOf pos ms))]

/-- The matches left: the lowest cleared (`blsr`, on 16 bits). -/
def nextHitT : Sym :=
  let d := Sym.un .trunc .W32 (.bin .add .W64 (.var 44) (.lit 18446744073709551615))
  .bin .merge .W16 d (.bin .and .W16 d (.var 44))

/-- The next match. -/
def σNextHit : List (Nat × Sym) :=
  [(44, nextHitT), (61, bucketOf (matchOf (.var 46) nextHitT))]

/-- A name's entry in the names' `Vec`: its pointer plus `24 i`. -/
def nameAt (i : Sym) : Sym :=
  .bin .add .W64 (.load 5 8 8) (.bin .mul .W64 (.bin .add .W64 i (.bin .mul .W64 i (.lit 2))) (.lit 8))

/-- The name found: its index (the bucket's value). -/
def σFound : List (Nat × Sym) := [(48, .load 7 16 4), (62, nameAt (.load 7 16 4))]

/-! ### The insert -/

/-- The new name's entry: at the names' length. -/
def σPush (len : Sym) : List (Nat × Sym) := [(49, len), (63, nameAt len)]

/-- The insert's first group. -/
def σSlot0 : List (Nat × Sym) := [(64, groupAt (.load 4 0 8) (.var 36) (.load 4 8 8))]

/-- The insert's next group, from the masked position `pos`. -/
def σSlotNext (pos : Sym) : List (Nat × Sym) :=
  [(50, pos), (51, .bin .add .W64 (.lit 16) (.var 51)),
    (65, groupAt (.var 38) (.bin .add .W64 (.bin .add .W64 (.lit 16) (.var 51)) pos) (.var 39))]

/-- The insert's second group, from the first. -/
def σSlotFirstNext : List (Nat × Sym) :=
  let pos := Sym.bin .and .W64 (.var 36) (.load 4 8 8)
  [(38, .load 4 0 8), (39, .load 4 8 8), (50, pos), (51, .lit 16),
    (65, groupAt (.load 4 0 8) (.bin .add .W64 (.lit 16) pos) (.load 4 8 8))]

/-- A group with special bytes, at the masked position `pos`. -/
def σSlotHit (pos : Sym) : List (Nat × Sym) :=
  let ms := specT (.load 7 0 8) (.load 7 8 8)
  [(50, pos), (52, ms), (66, .bin .add .W64 (.var 38) (matchOf pos ms))]

/-- The insert's first group with special bytes. -/
def σSlotFirstHit : List (Nat × Sym) :=
  let ms := specT (.load 7 0 8) (.load 7 8 8)
  let pos := Sym.bin .and .W64 (.var 36) (.load 4 8 8)
  [(38, .load 4 0 8), (39, .load 4 8 8), (50, pos), (52, ms),
    (66, .bin .add .W64 (.load 4 0 8) (.bin .and .W64 (.bin .add .W64 pos (.un .ctz .W32 ms)) (.load 4 8 8)))]

/-- The slot's control byte. -/
def byteT : Sym := .un (.zext .W8) .W32 (.load 7 0 1)

/-- The slot found, its byte special. -/
def σStore : List (Nat × Sym) :=
  let s := matchOf (.var 50) (.var 52)
  [(53, s), (54, byteT), (68, .bin .add .W64 (.var 38) s)]

/-- The fix-up's group. -/
def σFixup : List (Nat × Sym) := [(67, .var 38)]

/-- The fix-up's slot: the first group's lowest special byte. -/
def σFixByte : List (Nat × Sym) :=
  let s := Sym.un .ctz .W32 (specT (.load 7 0 8) (.load 7 8 8))
  [(55, s), (59, .bin .add .W64 (.var 38) s)]

/-- The fix-up's slot to the store. -/
def σFixStore : List (Nat × Sym) := [(53, .var 55), (54, byteT), (68, .bin .add .W64 (.var 38) (.var 55))]

/-- The mirror's byte and the bucket. -/
def σMirror : List (Nat × Sym) :=
  [(69, .bin .add .W64 (.bin .add .W64 (.var 38) mirrorS) (.lit 16)), (61, bucketOf (.var 53))]

/-- The new name's count. -/
def σNewFound : List (Nat × Sym) := [(48, r14S), (62, nameAt r14S)]

end

sym_walk wEnt := run code ExecutePlanNext.jumpTargets cuts entry.i entry.S
sym_walk wFront := run code ExecutePlanNext.jumpTargets cuts front.i front.S
sym_walk wOuter := run code ExecutePlanNext.jumpTargets cuts outer.i outer.S
sym_walk wList := run code ExecutePlanNext.jumpTargets cuts list.i list.S
sym_walk wHint := run code ExecutePlanNext.jumpTargets cuts hint.i hint.S
sym_walk wHashLoop := run code ExecutePlanNext.jumpTargets cuts hashLoop.i hashLoop.S
sym_walk wHashOdd := run code ExecutePlanNext.jumpTargets cuts hashOdd.i hashOdd.S
sym_walk wHashed := run code ExecutePlanNext.jumpTargets cuts hashed.i hashed.S
sym_walk wGroup := run code ExecutePlanNext.jumpTargets cuts group.i group.S
sym_walk wGroup0 := run code ExecutePlanNext.jumpTargets cuts group0.i group0.S
sym_walk wHits := run code ExecutePlanNext.jumpTargets cuts hits.i hits.S
sym_walk wCompared := run code ExecutePlanNext.jumpTargets cuts compared.i compared.S
sym_walk wFound := run code ExecutePlanNext.jumpTargets cuts found.i found.S
sym_walk wAbsent := run code ExecutePlanNext.jumpTargets cuts absent.i absent.S
sym_walk wRehashed := run code ExecutePlanNext.jumpTargets cuts rehashed.i rehashed.S
sym_walk wGrowCall := run code ExecutePlanNext.jumpTargets cuts growCall.i growCall.S
sym_walk wGrown := run code ExecutePlanNext.jumpTargets cuts grown.i grown.S
sym_walk wPush := run code ExecutePlanNext.jumpTargets cuts push.i push.S
sym_walk wSlot0 := run code ExecutePlanNext.jumpTargets cuts slot0.i slot0.S
sym_walk wSlotNext := run code ExecutePlanNext.jumpTargets cuts slotNext.i slotNext.S
sym_walk wSlotHit := run code ExecutePlanNext.jumpTargets cuts slotHit.i slotHit.S
sym_walk wFixup := run code ExecutePlanNext.jumpTargets cuts fixup.i fixup.S
sym_walk wFixByte := run code ExecutePlanNext.jumpTargets cuts fixByte.i fixByte.S
sym_walk wStore := run code ExecutePlanNext.jumpTargets cuts store.i store.S
sym_walk wMirror := run code ExecutePlanNext.jumpTargets cuts mirror.i mirror.S

/-! ## The walks' leaves at the next cut

The leaf states are definitions of this module (`sym_walk`), so the checks on them are here. -/

public section

theorem ok_entry :
    edgeOk2 σEntry entry outer 4 wEnt.S0 [(0, 0, frameSize)] = true ∧
    (entry.dirty ++ [(0, 0, frameSize)]).all (covered σEntry [] entry outer) = true ∧
    edgeOk2 σEntryFront entry front 4 wEnt.S0 [(0, 0, frameSize)] = true ∧
    (entry.dirty ++ [(0, 0, frameSize)]).all (covered σEntryFront [] entry front) = true := by
  decide +kernel

theorem ok_front :
    edgeOk2 σHint front hint 7 wFront.S0 lim0 = true ∧
    (front.dirty ++ lim0).all (covered σHint [] front hint) = true ∧
    edgeOk2 [(72, frontNextT)] front outer 7 wFront.S0 lim0 = true ∧
    (front.dirty ++ lim0).all (covered [(72, frontNextT)] [] front outer) = true := by
  decide +kernel

theorem ok_outer :
    edgeOk2 [] outer list 7 wOuter.S1 lim0 = true ∧
    (outer.dirty ++ lim0).all (covered [] [] outer list) = true := by
  decide +kernel

theorem ok_list :
    edgeOk2 σList list front 7 wList.S0 lim0 = true ∧
    (list.dirty ++ lim0).all (covered σList [] list front) = true := by
  decide +kernel

theorem ok_hint :
    edgeOk2 σHashEmpty hint hashed 7 wHint.S1 lim0 = true ∧
    (hint.dirty ++ lim0).all (covered σHashEmpty [] hint hashed) = true ∧
    edgeOk2 σHashLoop hint hashLoop 7 wHint.S2 lim0 = true ∧
    (hint.dirty ++ lim0).all (covered σHashLoop [] hint hashLoop) = true ∧
    edgeOk2 σHashOne hint hashOdd 7 wHint.S3 lim0 = true ∧
    (hint.dirty ++ lim0).all (covered σHashOne [] hint hashOdd) = true := by
  decide +kernel

theorem ok_hashLoop :
    edgeOk2 σLoopStep hashLoop hashLoop 7 wHashLoop.S0 lim0 = true ∧
    (hashLoop.dirty ++ lim0).all (covered σLoopStep [] hashLoop hashLoop) = true ∧
    edgeOk2 σLoopDone hashLoop hashed 7 wHashLoop.S1 lim0 = true ∧
    (hashLoop.dirty ++ lim0).all (covered σLoopDone [] hashLoop hashed) = true ∧
    edgeOk2 σLoopOdd hashLoop hashOdd 7 wHashLoop.S2 lim0 = true ∧
    (hashLoop.dirty ++ lim0).all (covered σLoopOdd [] hashLoop hashOdd) = true := by
  decide +kernel

theorem ok_hashOdd :
    edgeOk2 σOddDone hashOdd hashed 7 wHashOdd.S0 lim0 = true ∧
    (hashOdd.dirty ++ lim0).all (covered σOddDone [] hashOdd hashed) = true := by
  decide +kernel

theorem ok_hashed :
    edgeOk2 σProbe hashed group 7 wHashed.S0 lim0 = true ∧
    (hashed.dirty ++ lim0).all (covered σProbe [] hashed group) = true ∧
    edgeOk2 σProbe hashed group0 7 wHashed.S0 lim0 = true ∧
    (hashed.dirty ++ lim0).all (covered σProbe [] hashed group0) = true := by
  decide +kernel

theorem ok_group :
    edgeOk2 [] group absent 7 wGroup.S0 lim0 = true ∧
    (group.dirty ++ lim0).all (covered [] [] group absent) = true ∧
    edgeOk2 (σNextGroup (.bin .and .W64 (.var 40) (.var 39))) group group 7 wGroup.S1 lim0 = true ∧
    (group.dirty ++ lim0).all (covered (σNextGroup (.bin .and .W64 (.var 40) (.var 39))) [] group group) = true ∧
    edgeOk2 σHits group hits 7 wGroup.S2 lim0 = true ∧
    (group.dirty ++ lim0).all (covered σHits [] group hits) = true := by
  decide +kernel

theorem ok_group0 :
    edgeOk2 [] group0 absent 7 wGroup0.S0 lim0 = true ∧
    (group0.dirty ++ lim0).all (covered [] [] group0 absent) = true := by
  decide +kernel

theorem ok_hits :
    edgeOk2 σNextHit hits hits 7 wHits.S0 lim0 = true ∧
    (hits.dirty ++ lim0).all (covered σNextHit [] hits hits) = true ∧
    edgeOk2 [] hits absent 7 wHits.S1 lim0 = true ∧
    (hits.dirty ++ lim0).all (covered [] [] hits absent) = true ∧
    edgeOk2 (σNextGroup (.var 46)) hits group 7 wHits.S2 lim0 = true ∧
    (hits.dirty ++ lim0).all (covered (σNextGroup (.var 46)) [] hits group) = true ∧
    callOk2 [] [] [] hits compared 8 wHits.S3 lim0 [] [] = true ∧
    (hits.dirty ++ lim0 ++ []).all (covered [] (exOf [] []) hits compared) = true := by
  decide +kernel

theorem ok_compared :
    edgeOk2 σFound compared found 7 wCompared.S1 lim0 = true ∧
    (compared.dirty ++ lim0).all (covered σFound [] compared found) = true ∧
    edgeOk2 σNextHit compared hits 7 wCompared.S2 lim0 = true ∧
    (compared.dirty ++ lim0).all (covered σNextHit [] compared hits) = true ∧
    edgeOk2 [] compared absent 7 wCompared.S3 lim0 = true ∧
    (compared.dirty ++ lim0).all (covered [] [] compared absent) = true ∧
    edgeOk2 (σNextGroup (.var 46)) compared group 7 wCompared.S4 lim0 = true ∧
    (compared.dirty ++ lim0).all (covered (σNextGroup (.var 46)) [] compared group) = true := by
  decide +kernel

theorem ok_absent :
    callOk2 [] [] [] absent rehashed 7 wAbsent.S0 lim0 [(4, 0, 32)] [] = true ∧
    (absent.dirty ++ lim0 ++ [(4, 0, 32)]).all (covered [] (exOf [] []) absent rehashed) = true ∧
    edgeOk2 [(49, .load 5 16 8)] absent growCall 7 wAbsent.S1 lim0 = true ∧
    (absent.dirty ++ lim0).all (covered [(49, .load 5 16 8)] [] absent growCall) = true ∧
    edgeOk2 (σPush (.load 5 16 8)) absent push 7 wAbsent.S1 lim0 = true ∧
    (absent.dirty ++ lim0).all (covered (σPush (.load 5 16 8)) [] absent push) = true := by
  decide +kernel

theorem ok_rehashed :
    edgeOk2 (σPush (.load 5 16 8)) rehashed push 7 wRehashed.S0 lim0 = true ∧
    (rehashed.dirty ++ lim0).all (covered (σPush (.load 5 16 8)) [] rehashed push) = true ∧
    edgeOk2 [(49, .load 5 16 8)] rehashed growCall 7 wRehashed.S0 lim0 = true ∧
    (rehashed.dirty ++ lim0).all (covered [(49, .load 5 16 8)] [] rehashed growCall) = true := by
  decide +kernel

theorem ok_growCall :
    callOk2 [] [] [] growCall grown 7 wGrowCall.S0 lim0 [(5, 0, 16)] [] = true ∧
    (growCall.dirty ++ lim0 ++ [(5, 0, 16)]).all (covered [] (exOf [] []) growCall grown) = true := by
  decide +kernel

theorem ok_grown :
    edgeOk2 [(63, nameAt (.var 49))] grown push 7 wGrown.S0 lim0 = true ∧
    (grown.dirty ++ lim0).all (covered [(63, nameAt (.var 49))] [] grown push) = true := by
  decide +kernel

theorem ok_push :
    edgeOk2 σSlot0 push slot0 7 wPush.S0 (limW 24) = true ∧
    (push.dirty ++ lim0).all (covered σSlot0 [] push slot0) = true := by
  decide +kernel

theorem ok_slot0 :
    edgeOk2 σSlotFirstNext slot0 slotNext 7 wSlot0.S0 lim0 = true ∧
    (slot0.dirty ++ lim0).all (covered σSlotFirstNext [] slot0 slotNext) = true ∧
    edgeOk2 σSlotFirstHit slot0 slotHit 7 wSlot0.S1 lim0 = true ∧
    (slot0.dirty ++ lim0).all (covered σSlotFirstHit [] slot0 slotHit) = true := by
  decide +kernel

theorem ok_slotNext :
    edgeOk2 (σSlotHit (.bin .and .W64 (.bin .add .W64 (.var 51) (.var 50)) (.var 39))) slotNext slotHit 7 wSlotNext.S0 lim0 = true ∧
    (slotNext.dirty ++ lim0).all (covered (σSlotHit (.bin .and .W64 (.bin .add .W64 (.var 51) (.var 50)) (.var 39))) [] slotNext slotHit) = true ∧
    edgeOk2 (σSlotNext (.bin .and .W64 (.bin .add .W64 (.var 51) (.var 50)) (.var 39))) slotNext slotNext 7 wSlotNext.S0 lim0 = true ∧
    (slotNext.dirty ++ lim0).all (covered (σSlotNext (.bin .and .W64 (.bin .add .W64 (.var 51) (.var 50)) (.var 39))) [] slotNext slotNext) = true := by
  decide +kernel

theorem ok_slotHit :
    edgeOk2 σFixup slotHit fixup 7 wSlotHit.S0 lim0 = true ∧
    (slotHit.dirty ++ lim0).all (covered σFixup [] slotHit fixup) = true ∧
    edgeOk2 σStore slotHit store 7 wSlotHit.S0 lim0 = true ∧
    (slotHit.dirty ++ lim0).all (covered σStore [] slotHit store) = true := by
  decide +kernel

theorem ok_fixup :
    edgeOk2 σFixByte fixup fixByte 7 wFixup.S0 lim0 = true ∧
    (fixup.dirty ++ lim0).all (covered σFixByte [] fixup fixByte) = true := by
  decide +kernel

theorem ok_fixByte :
    edgeOk2 σFixStore fixByte store 7 wFixByte.S0 lim0 = true ∧
    (fixByte.dirty ++ lim0).all (covered σFixStore [] fixByte store) = true := by
  decide +kernel

theorem ok_store :
    edgeOk2 σMirror store mirror 7 wStore.S0 (limW 1) = true ∧
    (store.dirty ++ lim0).all (covered σMirror [] store mirror) = true := by
  decide +kernel

theorem ok_mirror :
    edgeOk2 σNewFound mirror found 7 wMirror.S0 (dirtyRs ++ [(7, 0, 1), (8, 0, 20)]) = true ∧
    (mirror.dirty ++ lim0).all (covered σNewFound [] mirror found) = true := by
  decide +kernel

end

end ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next
