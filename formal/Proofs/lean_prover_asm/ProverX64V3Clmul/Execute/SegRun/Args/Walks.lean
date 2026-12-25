module

public import ProverX64V3Clmul.Execute.SegRun.Args.Cuts
public meta import ProverX64V3Clmul.Execute.SegRun.Args.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.PredictionArgs
public import ProverX64V3Clmul.Field.Inv.Ops
public meta import ProverX64V3Clmul.Field.Inv.Ops
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.Call2

/-!
# `Prediction::args` (x86-64): the walks from the cuts (`Args.Cuts`)

Each walk's leaves, the substitutions of the edges to the next cuts (`σ…`) and the checks
(`ok_…`). The terms the edges give the ghosts are the executor's, built here by its own functions
(`movmskB`, `cmpeqBLanes`, `shufLaneSym`):

- the scaled cell's lanes (`laneT`, `thirdT`): `x86_64::reduce` of the carry-less products of the
  cell's lanes and the power, `vpshufb`'s lookup of the top nibbles in `.LCPI502_1` (`spT`, `tqT`);
- the group's masks: its bytes equal to `h2` (`hitT`), its `EMPTY` or `DELETED` bytes (`specT`),
  its `EMPTY` bytes (`emptyT`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Args

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.PredictionArgs
open ProverX64V3Clmul.Field.Inv (sqT mulT)

set_option Elab.async false

@[expose] public section

/-- The state of a stop call's walk: RSP 8 into the 8 bytes below it. -/
def stopS : SState := init [8] [(.rsp, .ptr 0 8)]

/-- The frame's range a leaf writes. -/
def lim0 : List (Nat × Nat × Nat) := [(0, 0, frameSize)]

/-- The frame and the result. -/
def limF : List (Nat × Nat × Nat) := [(0, 0, frameSize), (1, 0, 32)]

/-- The frame and the slot's control byte. -/
def limI : List (Nat × Nat × Nat) := [(0, 0, frameSize), (7, 0, 1)]

/-- The frame, the mirror's byte and the bucket. -/
def limM : List (Nat × Nat × Nat) := [(0, 0, frameSize), (7, 0, 1), (8, 0, 40)]

/-! ### The entry -/

/-- The prediction's words past the entry: the arguments' pointer and count, `start(k).fp`. -/
def σPred : List (Nat × Sym) := [(22, .load 2 64 8), (23, .load 2 72 8), (24, fpS)]

/-- The empty table's header. -/
def σEmpty : List (Nat × Sym) :=
  σPred ++ [(34, .label emptyGroupLabel), (35, .lit 0), (36, .lit 0), (37, .lit 0)]

/-- `reserve_rehash`'s results: the header's words. -/
def hdrRes : List (Nat × Nat × Nat) := [(0, 40, 34), (0, 48, 35), (0, 56, 36), (0, 64, 37)]

/-- The callee's range: the header. -/
def hdrLim : List (Nat × Nat × Nat) := [(0, 40, 72)]

/-! ### The loop's head and `F64::pow` -/

/-- Into the loop at `i = 0`. -/
def σStart : List (Nat × Sym) := [(25, .lit 0), (26, argsPtrS)]

/-- Into `F64::pow`'s loop: the result `1`, the base the ratio, the exponent `k - 2`. -/
def σPow : List (Nat × Sym) := [(30, .lit 1), (31, .load 7 40 8), (32, k2S), (33, .lit 0)]

/-- Past `F64::pow` at `k = 2`: the power `1`. -/
def σPow1 : List (Nat × Sym) := [(30, .lit 1)]

/-- The product at a set low bit. -/
def σMul : List (Nat × Sym) := [(30, mulT (.var 30) (.var 31))]

/-- The exponent's low bit clear. -/
def σHalf : List (Nat × Sym) := [(31, sqT (.var 31)), (32, .tern .shrd .W64 (.var 32) (.var 33) (.lit 1)),
  (33, .bin .shr .W64 (.var 33) (.lit 1))]

/-! ### The cell -/

/-- `Fold`'s multiplier, `0x9e3779b97f4a7c15`. -/
def foldK : Sym := .lit 11400714819323198485

/-- The key: `start(k).fp` plus the argument's offset, as a `u32`. -/
def keyS : Sym := .bin .add .W32 (.var 24) (.load 7 32 4)

/-- The cell's state byte. -/
def stateS : Sym := .un .trunc .W8 (.un (.zext .W8) .W32 (.load 7 28 1))

/-- The cell's lanes and products, the key and its hash's halves. -/
def σCell : List (Nat × Sym) :=
  [(40, keyS), (45, .load 7 24 4), (46, stateS), (70, .load 7 0 8), (71, .load 7 8 8),
    (72, .bin .clmul .W64 (.var 30) (.load 7 16 8)), (73, .bin .clmulhi .W64 (.var 30) (.load 7 16 8)),
    (74, .bin .mul .W64 foldK keyS), (75, .bin .mulhi .W64 foldK keyS)]

/-! ### The scaled lanes -/

/-- `.LCPI502_1`'s lanes. -/
def lanesT : List Sym := [.lit lanesLookupLo, .lit lanesLookupHi]

/-- The carry-less product of lane `j` (ghost `70 + j`) and the power (ghost 30): the low qword
(`.clmul`) or the high one (`.clmulhi`). -/
def clT (op : BinOp) (j : Nat) : Sym := .bin op .W64 (.var (70 + j)) (.var 30)

/-- `z = h ^ h << 1`. -/
def zS (h : Sym) : Sym := .bin .xor .W64 (.bin .add .W64 h h) h

/-- Lane `j` of `vpshufb`'s lookup of the high qwords' top nibbles. -/
def spT (j : Nat) : Sym :=
  shufLaneSym lanesT [.bin .shr .W64 (clT .clmulhi 0) (.lit 60), .bin .shr .W64 (clT .clmulhi 1) (.lit 60)] j

/-- Scaled lane `j < 2`: the reduction of the product of lane `j` and the power. -/
def laneT (j : Nat) : Sym :=
  .bin .xor .W64 (.bin .xor .W64 (.bin .xor .W64 (clT .clmul j) (spT j))
    (.bin .shl .W64 (zS (clT .clmulhi j)) (.lit 3))) (zS (clT .clmulhi j))

/-- The third lane's high qword's top nibble, as `vpshufd` leaves it. -/
def nibT : Sym := .bin .or .W64 (.un .trunc .W32 (.bin .shr .W64 (.var 73) (.lit 60)))
  (.bin .shl .W64 (.bin .shr .W64 (.bin .shr .W64 (.var 73) (.lit 60)) (.lit 32)) (.lit 32))

/-- Its lookup. -/
def tqT : Sym := shufLaneSym lanesT [nibT, nibT] 0

/-- The scaled third lane: the reduction of the product (ghosts 72, 73). -/
def thirdT : Sym :=
  .bin .xor .W64 (.bin .xor .W64 (.bin .xor .W64 (.var 72) tqT) (.bin .mul .W64 (zS (.var 73)) (.lit 8)))
    (zS (.var 73))

/-- The key's hash. -/
def hashT : Sym := .bin .xor .W64 (.var 75) (.var 74)

/-- `h2` in each byte. -/
def bcastT (x : Sym) : Sym := rep8 (.un .trunc .W8 (.un .trunc .W32 x))

/-- The group's address at the position `p` before the mask, a group's window's base. -/
def groupAt (p : Sym) : Sym := .bin .add .W64 (.var 34) (.bin .and .W64 p (.var 35))

/-- Into the probe: the hash, the scaled lanes, the first group at the hash, no slot found. -/
def σProbe : List (Nat × Sym) :=
  [(41, hashT), (42, laneT 0), (43, laneT 1), (44, thirdT), (47, hashT), (48, .lit 0), (49, .lit 0),
    (50, .var 72), (62, bcastT (.bin .shr .W64 hashT (.lit 57))), (60, groupAt hashT)]

/-! ### The probe -/

/-- The group's bytes and position. -/
def σLoad : List (Nat × Sym) := [(52, .load 7 0 8), (53, .load 7 8 8), (54, posS)]

/-- The bucket of the lowest bit of the mask `b`, for the group at `p`. -/
def bucketT (p b : Sym) : Sym := .bin .and .W64 (.bin .add .W64 p (.un .ctz .W32 b)) (.var 35)

/-- The address of its bucket's key. -/
def keyAt (p b : Sym) : Sym :=
  .bin .sub .W64 (.bin .add .W64 (.var 34) (.bin .mul .W64 (.bin .add .W64 (.un .neg .W64 (bucketT p b))
    (.bin .mul .W64 (.un .neg .W64 (bucketT p b)) (.lit 4))) (.lit 8))) (.lit 40)

/-- A slot's control byte's address. -/
def ctrlAt (s : Sym) : Sym := .bin .add .W64 (.var 34) s

/-- The group's bytes equal to `h2`: `vpcmpeqb`, `vpmovmskb`. -/
def hitT : Sym := movmskB 16 (cmpeqBLanes 2 [.var 52, .var 53] [.var 62, .var 62])

/-- The group's `EMPTY` or `DELETED` bytes: their top bits. -/
def specT : Sym := movmskB 16 [.var 52, .var 53]

/-- The group's `EMPTY` bytes. -/
def emptyT : Sym :=
  movmskB 16 (cmpeqBLanes 2 [.var 52, .var 53] [.lit 18446744073709551615, .lit 18446744073709551615])

/-- Into the group's matches. -/
def σHits : List (Nat × Sym) := [(51, hitT), (54, posS), (61, keyAt posS hitT)]

/-- Past the group's matches. -/
def σNoHit : List (Nat × Sym) := [(54, posS)]

/-- The matches left: the lowest cleared (`blsr`, on 16 bits). -/
def nextHitT : Sym :=
  let d := Sym.un .trunc .W32 (.bin .add .W64 (.var 51) (.lit 18446744073709551615))
  .un .trunc .W32 (.bin .merge .W16 d (.bin .and .W16 d (.var 51)))

/-- The next match. -/
def σNextHit : List (Nat × Sym) := [(51, nextHitT), (61, keyAt (.var 54) nextHitT)]

/-- The group's lowest special byte's bucket: the insert slot. -/
def slotT : Sym := bucketT (.var 54) specT

/-- The next group's position and stride. -/
def nextPosT : Sym := .bin .add .W64 (.lit 16) (.bin .add .W64 (.var 48) (.var 54))
def nextStrideT : Sym := .bin .add .W64 (.lit 16) (.var 48)

/-- The next group, a slot found before. -/
def σNextFound : List (Nat × Sym) := [(47, nextPosT), (48, nextStrideT), (49, .lit 1), (60, groupAt nextPosT)]

/-- The next group, the slot found in this one. -/
def σNextNew : List (Nat × Sym) := [(47, nextPosT), (48, nextStrideT), (49, .lit 1), (50, slotT),
  (60, groupAt nextPosT)]

/-- The next group, no slot found yet. -/
def σNextNone : List (Nat × Sym) := [(47, nextPosT), (48, nextStrideT), (49, .lit 0), (60, groupAt nextPosT)]

/-- The insert at the slot found before. -/
def σSlotFound : List (Nat × Sym) := [(55, .var 50), (63, ctrlAt (.var 50))]

/-- The insert at the slot found in this group. -/
def σSlotNew : List (Nat × Sym) := [(55, slotT), (63, ctrlAt slotT)]

/-! ### The insert -/

/-- The first group's lowest special byte. -/
def fixT : Sym := .un .ctz .W32 (movmskB 16 [.load 8 0 8, .load 8 8 8])

/-- The fix-up. -/
def σFix : List (Nat × Sym) := [(56, fixT), (64, ctrlAt fixT)]

/-- A slot's control byte. -/
def byteT : Sym := .un (.zext .W8) .W32 (.load 7 0 1)

/-- The slot as found, its byte not full. -/
def σInsert : List (Nat × Sym) := [(57, .var 55), (58, byteT), (65, ctrlAt (.var 55))]

/-- The fix-up's slot. -/
def σInsertFix : List (Nat × Sym) := [(57, .var 56), (58, byteT), (65, ctrlAt (.var 56))]

/-- The old byte's low bit. -/
def lowBitT : Sym := .un (.zext .W8) .W32 (.bin .merge .W8 (.var 58) (.bin .and .W8 (.var 58) (.lit 1)))

/-- To the mirror's store: the mirror's byte and the bucket. -/
def σMirror : List (Nat × Sym) := [(59, lowBitT),
  (66, .bin .add .W64 (.bin .add .W64 (.var 34) mirrorS) (.lit 16)), (67, .bin .sub .W64 bucketEndS (.lit 40))]

/-- `growth_left` less one for an `EMPTY` slot, `items` plus one. -/
def growthT : Sym := .bin .sub .W64 (.var 36) (.var 59)
def itemsT : Sym := .bin .sub .W64 (.var 37) (.lit 18446744073709551615)

/-- The last argument done. -/
def σDone : List (Nat × Sym) := [(36, growthT), (37, itemsT)]

/-- The next argument. -/
def σNext : List (Nat × Sym) := [(25, .bin .add .W64 (.var 25) (.lit 1)),
  (26, .bin .add .W64 argsPtrS (.bin .shl .W64 (.bin .add .W64 (.bin .add .W64 (.var 25) (.lit 1))
    (.bin .mul .W64 (.bin .add .W64 (.var 25) (.lit 1)) (.lit 2))) (.lit 4))),
  (36, growthT), (37, itemsT)]

end

sym_walk wEnt := run code (jumpTable code) cuts entry.i entry.S
sym_walk wRehashed := run code (jumpTable code) cuts rehashed.i rehashed.S
sym_walk wHead := run code (jumpTable code) cuts head.i head.S
sym_walk wPowMul := run code (jumpTable code) cuts powMul.i powMul.S
sym_walk wPowSq := run code (jumpTable code) cuts powSq.i powSq.S
sym_walk wCell := run code (jumpTable code) cuts cell.i cell.S
sym_walk wScaled := run code (jumpTable code) cuts scaled.i scaled.S
sym_walk wGroup := run code (jumpTable code) cuts group.i group.S
sym_walk wLoaded := run code (jumpTable code) cuts loaded.i loaded.S
sym_walk wHits := run code (jumpTable code) cuts hits.i hits.S
sym_walk wSpecial := run code (jumpTable code) cuts special.i special.S
sym_walk wSlot := run code (jumpTable code) cuts slot.i slot.S
sym_walk wFixup := run code (jumpTable code) cuts fixup.i fixup.S
sym_walk wInsert := run code (jumpTable code) cuts insert.i insert.S
sym_walk wMirror := run code (jumpTable code) cuts mirror.i mirror.S
sym_walk wFinish := run code (jumpTable code) cuts finish.i finish.S
sym_walk wStop14 := run code (jumpTable code) [] 14 stopS

public section

/-! ## The conditions of the group's leaves, by the masks' names -/

/-- `testl s, s`: `s` is `0`. -/
@[expose] def z32 (s : Sym) : SBool := .cmp .eq .W32 (.bin .and .W32 s s) (.lit 0)

/-- An insert slot was found before. -/
@[expose] def foundC : SBool := .cmp .eq .W64 (.var 49) (.lit 1)

theorem c_loaded : run code (jumpTable code) cuts loaded.i loaded.S =
    some [⟨[(z32 hitT, true)], wLoaded.S0, .at 77⟩, ⟨[(z32 hitT, false)], wLoaded.S0, .at 60⟩] := wLoaded

theorem c_special : run code (jumpTable code) cuts special.i special.S =
    some [⟨[(.not (z32 emptyT), true), (foundC, true)], wSpecial.S0, .at 226⟩,
      ⟨[(.not (z32 emptyT), false), (foundC, true)], wSpecial.S1, .at 52⟩,
      ⟨[(z32 specT, true), (foundC, false)], wSpecial.S2, .at 52⟩,
      ⟨[(.not (z32 emptyT), true), (z32 specT, false), (foundC, false)], wSpecial.S3, .at 226⟩,
      ⟨[(.not (z32 emptyT), false), (z32 specT, false), (foundC, false)], wSpecial.S4, .at 52⟩] := wSpecial

end

/-! ## The walks' leaves at the next cut

The leaf states are definitions of this module (`sym_walk`), so the checks on them are here. -/

public section

theorem ok_ent :
    callOk2 σPred [] hdrRes entry rehashed 7 wEnt.S0 lim0 hdrLim [] = true ∧
    (entry.dirty ++ lim0 ++ hdrLim).all (covered σPred (exOf [] hdrRes) entry rehashed) = true ∧
    wEnt.S0.reg .rsp = some (.ptr 0 0) ∧ wEnt.S0.reg .rdi = some (.ptr 0 40) ∧
    wEnt.S0.reg .rsi = some (.load 2 72 8) ∧ wEnt.S0.reg .rdx = some (.ptr 0 72) ∧
    edgeOk2 σEmpty entry finish 7 wEnt.S1 lim0 = true ∧
    (entry.dirty ++ lim0).all (covered σEmpty [] entry finish) = true ∧
    wEnt.S2.reg .rsp = some (.ptr 0 8) := by
  decide +kernel

theorem ok_rehashed :
    edgeOk2 σStart rehashed head 7 wRehashed.S0 lim0 = true ∧
    (rehashed.dirty ++ lim0).all (covered σStart [] rehashed head) = true := by
  decide +kernel

theorem ok_head :
    edgeOk2 σPow1 head cell 8 wHead.S0 lim0 = true ∧
    (head.dirty ++ lim0).all (covered σPow1 [] head cell) = true ∧
    edgeOk2 σPow head powMul 8 wHead.S1 lim0 = true ∧
    (head.dirty ++ lim0).all (covered σPow [] head powMul) = true := by
  decide +kernel

theorem ok_powMul :
    edgeOk2 [] powMul powSq 8 wPowMul.S0 lim0 = true ∧
    (powMul.dirty ++ lim0).all (covered [] [] powMul powSq) = true ∧
    edgeOk2 σMul powMul powSq 8 wPowMul.S1 lim0 = true ∧
    (powMul.dirty ++ lim0).all (covered σMul [] powMul powSq) = true := by
  decide +kernel

theorem ok_powSq :
    edgeOk2 σHalf powSq cell 8 wPowSq.S0 lim0 = true ∧
    (powSq.dirty ++ lim0).all (covered σHalf [] powSq cell) = true ∧
    edgeOk2 σHalf powSq powMul 8 wPowSq.S0 lim0 = true ∧
    (powSq.dirty ++ lim0).all (covered σHalf [] powSq powMul) = true := by
  decide +kernel

theorem ok_cell :
    edgeOk2 σCell cell scaled 7 wCell.S1 lim0 = true ∧
    (cell.dirty ++ lim0).all (covered σCell [] cell scaled) = true := by
  decide +kernel

theorem ok_scaled :
    edgeOk2 σProbe scaled group 7 wScaled.S0 lim0 = true ∧
    (scaled.dirty ++ lim0).all (covered σProbe [] scaled group) = true := by
  decide +kernel

theorem ok_group :
    edgeOk2 σLoad group loaded 7 wGroup.S0 lim0 = true ∧
    (group.dirty ++ lim0).all (covered σLoad [] group loaded) = true := by
  decide +kernel

theorem ok_loaded :
    edgeOk2 σNoHit loaded special 7 wLoaded.S0 lim0 = true ∧
    (loaded.dirty ++ lim0).all (covered σNoHit [] loaded special) = true ∧
    edgeOk2 σHits loaded hits 7 wLoaded.S0 lim0 = true ∧
    (loaded.dirty ++ lim0).all (covered σHits [] loaded hits) = true := by
  decide +kernel

theorem ok_hits :
    edgeOk2 σNextHit hits hits 7 wHits.S1 lim0 = true ∧
    (hits.dirty ++ lim0).all (covered σNextHit [] hits hits) = true ∧
    edgeOk2 [] hits special 7 wHits.S1 lim0 = true ∧
    (hits.dirty ++ lim0).all (covered [] [] hits special) = true := by
  decide +kernel

theorem ok_special :
    edgeOk2 σSlotFound special slot 7 wSpecial.S0 lim0 = true ∧
    (special.dirty ++ lim0).all (covered σSlotFound [] special slot) = true ∧
    edgeOk2 σNextFound special group 7 wSpecial.S1 lim0 = true ∧
    (special.dirty ++ lim0).all (covered σNextFound [] special group) = true ∧
    edgeOk2 σNextNone special group 7 wSpecial.S2 lim0 = true ∧
    (special.dirty ++ lim0).all (covered σNextNone [] special group) = true ∧
    edgeOk2 σSlotNew special slot 7 wSpecial.S3 lim0 = true ∧
    (special.dirty ++ lim0).all (covered σSlotNew [] special slot) = true ∧
    edgeOk2 σNextNew special group 7 wSpecial.S4 lim0 = true ∧
    (special.dirty ++ lim0).all (covered σNextNew [] special group) = true := by
  decide +kernel

theorem ok_slot :
    edgeOk2 σFix slot fixup 7 wSlot.S0 lim0 = true ∧
    (slot.dirty ++ lim0).all (covered σFix [] slot fixup) = true ∧
    edgeOk2 σInsert slot insert 7 wSlot.S1 lim0 = true ∧
    (slot.dirty ++ lim0).all (covered σInsert [] slot insert) = true := by
  decide +kernel

theorem ok_fixup :
    edgeOk2 σInsertFix fixup insert 7 wFixup.S0 lim0 = true ∧
    (fixup.dirty ++ lim0).all (covered σInsertFix [] fixup insert) = true := by
  decide +kernel

/-- The empty table's words in the frame at `reserve_rehash`'s call. -/
theorem ent_mem : ∀ q < 4, ∀ i < 8, findWrite 0 (40 + 8 * q + i) wEnt.S0.mem =
    some (if q = 0 then .label emptyGroupLabel else .lit 0, i) := by
  decide +kernel

/-- The key's `h2`, as the inserts store it. -/
@[expose] def h2B : Sym := .un .trunc .W8 h2S

theorem insert_lim : writesWithin wInsert.S0 [(7, 0, 1)] = true ∧ findWrite 7 0 wInsert.S0.mem = some (h2B, 0) := by
  decide +kernel

/-- The mirror's byte, and the bucket: the key, the cell's lanes, its count and its state. -/
theorem mirror_mem : findWrite 7 0 wMirror.S0.mem = some (h2B, 0) ∧
    (∀ i < 4, findWrite 8 (0 + i) wMirror.S0.mem = some (.un .trunc .W32 (.var 40), i)) ∧
    (∀ i < 8, findWrite 8 (8 + i) wMirror.S0.mem = some (.var 42, i)) ∧
    (∀ i < 8, findWrite 8 (16 + i) wMirror.S0.mem = some (.var 43, i)) ∧
    (∀ i < 8, findWrite 8 (24 + i) wMirror.S0.mem = some (.var 44, i)) ∧
    (∀ i < 4, findWrite 8 (32 + i) wMirror.S0.mem = some (.un (.bytes 0 4) .W64 (.var 45), i)) ∧
    (∀ i < 1, findWrite 8 (36 + i) wMirror.S0.mem =
      some (.un .trunc .W8 (.un (.zext .W8) .W32 (.un (.bytes 0 1) .W64 (.var 46))), i)) := by
  decide +kernel

theorem ok_insert :
    edgeOk2 σMirror insert mirror 7 wInsert.S0 limI = true ∧
    ([(0, 0, frameSize)]).all (covered σMirror [] insert mirror) = true := by
  decide +kernel

theorem ok_mirror :
    edgeOk2 σDone mirror finish 7 wMirror.S0 limM = true ∧
    ([(0, 0, frameSize)]).all (covered σDone [] mirror finish) = true ∧
    edgeOk2 σNext mirror head 7 wMirror.S0 limM = true ∧
    ([(0, 0, frameSize)]).all (covered σNext [] mirror head) = true := by
  decide +kernel

theorem ok_finish :
    exitOk frameSize finish.toCut wFinish.S0 (.var 16) limF = true ∧
    (∀ i < 32, findWrite 1 i wFinish.S0.mem =
      some ([Sym.var 34, .var 35, .var 36, .var 37].getD (i / 8) (.lit 0), i % 8)) := by
  decide +kernel

end

end ProverX64V3Clmul.Execute.SegRun.Args
