module

public import ProverAsm.Runtime.X64.Decoder.Gen.X64
public import Bridge.Elf.X64.Basic
import ProverAsm.Heavy

/-!
# The decoder for given first bytes

A `Leaf`: what the decoder does when the first `m` bytes are the number `key`. `F` names the section of the decoder (`RdDec`) for this opcode, so the questions for
all other opcodes fall away. `leaf1`, `leafR`, `leaf0`, `leafR0`, `leafV5`, `leafV4` make one from its bytes: an opcode; REX and opcode; `0F` and opcode; REX, `0F` and opcode; a VEX
prefix of two or three bytes and opcode. Their premises are `rfl` for literals; the last says that the chain of questions ends in the section (`kernel_rfl`).
-/

namespace ProverAsm.Runtime.X64

open NativeRustc.Binary.Elf64 NativeRustc.Binary.X64 NativeRustcX64
open ParseFast (Rd)
open RdDec (oneChain twoChain ud2Ok opcode afterRex afterPrefix avxOp)

@[expose] public section

abbrev Dec := Rd → Nat → Nat → Except String (Instr × Nat)

/-- The `m` bytes at `off` are the number `key`. -/
def Keyed (r : Rd) (off m key : Nat) : Prop := ∀ i, Nat.blt i m = true → r.u8 (off + i) = some (UInt8.ofNat (key / 256 ^ i % 256))

structure Leaf where
  F : Dec
  m : Nat
  key : Nat
  ok : ∀ r off pc, Keyed r off m key → RdDec.decodeX64Instr r off pc = F r off pc

/-- The decoder itself. -/
def Leaf.any : Leaf := ⟨RdDec.decodeX64Instr, 0, 0, fun _ _ _ _ ↦ rfl⟩

variable {r : Rd} {off pc : Nat}

/-- No prefix, and no NOP: the byte is not `90`, `66`, `0F`, `F3`, `F0`. -/
def plainB (b : UInt8) : Bool := b != 0x90 && b != 0x66 && b != 0x0F && b != 0xF3 && b != 0xF0

/-- What the decoder refuses as a first byte. -/
def badB (fb : Nat) : Bool := fb == 0x67 || fb == 0x66 || fb == 0xF0 || fb == 0xF2 || fb == 0xF3 ||
     fb == 0x26 || fb == 0x2E || fb == 0x36 || fb == 0x3E || fb == 0x64 || fb == 0x65

def vexB (fb : Nat) : Bool := fb == 0xC4 || fb == 0xC5

theorem nop_plain {b : UInt8} (h0 : r.u8 off = some b) (hb : plainB b = true) : RdDec.tryDecodeNop r off = none := by
  unfold RdDec.tryDecodeNop
  rw [h0]
  simp only [plainB, Bool.and_eq_true, bne_iff_ne] at hb
  split <;> simp_all

theorem nop_0F {b : UInt8} (h0 : r.u8 off = some 0x0F) (h1 : r.u8 (off + 1) = some b) (hb : (b != 0x1F) = true) : RdDec.tryDecodeNop r off = none := by
  unfold RdDec.tryDecodeNop
  rw [h0, h1]
  simp only [bne_iff_ne] at hb
  split <;> simp_all

theorem core_plain {b : UInt8} (h0 : r.u8 off = some b) (hn : RdDec.tryDecodeNop r off = none) (hb : (b != 0x66 && b != 0xF3 && b != 0xF0) = true) :
    RdDec.decodeX64InstrCore r off pc = afterPrefix false false false r off pc off := by
  unfold RdDec.decodeX64InstrCore
  rw [h0, hn]
  simp only [Bool.and_eq_true, bne_iff_ne] at hb
  split
  · simp_all
  · split; simp_all

/-- The REX byte `b`. -/
def rexOf (b : UInt8) : Rex :=
  { present := true, w := (b.toNat &&& 8) != 0, r := (b.toNat &&& 4) != 0, x := (b.toNat &&& 2) != 0, b := (b.toNat &&& 1) != 0 }

def isRex (b : UInt8) : Bool := 0x40 ≤ b.toNat && b.toNat ≤ 0x4F

theorem rex_yes {b : UInt8} (h0 : r.u8 off = some b) (hb : isRex b = true) : RdDec.parseRex r off = (rexOf b, off + 1) := by
  unfold RdDec.parseRex
  rw [h0]
  exact ite_eq_left hb

theorem rex_no {b : UInt8} (h0 : r.u8 off = some b) (hb : isRex b = false) : RdDec.parseRex r off = ({}, off) := by
  unfold RdDec.parseRex
  rw [h0]
  exact ite_eq_right (by rw [show (decide (0x40 ≤ b.toNat) && decide (b.toNat ≤ 0x4F)) = false from hb]; decide)

theorem after_plain {b : UInt8} (h0 : r.u8 off = some b) (h1 : badB b.toNat = false) (h2 : vexB b.toNat = false) (h3 : (b.toNat == 0x62) = false)
    {rex : Rex} {p : Nat} (hr : RdDec.parseRex r off = (rex, p)) :
    afterPrefix false false false r off pc off = afterRex false false false rex (if rex.w then .W64 else .W32) r off pc p := by
  unfold afterPrefix
  rw [h0]
  unfold badB at h1
  unfold vexB at h2
  dsimp only
  rw [h1, h2, h3, hr]
  rfl

theorem opcode_at {b : UInt8} {rex : Rex} {w : Width} {p : Nat} (h : r.u8 p = some b) :
    afterRex false false false rex w r off pc p = opcode false rex w b.toNat r off pc p (p + 1) := by
  unfold afterRex
  rw [h]
  rfl

theorem opcode_one {op : Nat} {rex : Rex} {w : Width} {p q : Nat} (h : (op == 0x0F) = false) :
    opcode false rex w op r off pc p q = oneChain false rex w op r off pc q := by
  unfold opcode
  rw [h]
  rfl

theorem opcode_two {b : UInt8} {rex : Rex} {w : Width} {p q : Nat} (h : r.u8 q = some b) :
    opcode false rex w 0x0F r off pc p q = twoChain false rex w b.toNat r off pc p q (q + 1) := by
  unfold opcode
  rw [h]
  rfl

/-- A first byte that is no prefix and no NOP. -/
def okB (b : UInt8) : Bool := plainB b && !badB b.toNat && !vexB b.toNat && !(b.toNat == 0x62)

theorem okB_core {b : UInt8} (h0 : r.u8 off = some b) (hb : okB b = true) {rex : Rex} {p : Nat} (hr : RdDec.parseRex r off = (rex, p)) :
    RdDec.decodeX64InstrCore r off pc = afterRex false false false rex (if rex.w then .W64 else .W32) r off pc p := by
  simp only [okB, Bool.and_eq_true, Bool.not_eq_true'] at hb
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hb
  rw [core_plain h0 (nop_plain h0 h1), after_plain h0 h2 h3 h4 hr]
  simp only [plainB, Bool.and_eq_true] at h1 ⊢
  exact ⟨⟨h1.1.1.1.2, h1.1.2⟩, h1.2⟩

/-- A section of the one-byte opcodes, and of the two-byte ones. -/
abbrev Sec1 := Bool → Rex → Width → Nat → Rd → Nat → Nat → Nat → Except String (Instr × Nat)
abbrev Sec2 := Bool → Rex → Width → Nat → Rd → Nat → Nat → Nat → Nat → Nat → Except String (Instr × Nat)

/-- An opcode without a REX byte. -/
def leaf1 (key op : Nat) (b : UInt8) (S : Sec1) (hk : UInt8.ofNat (key / 256 ^ 0 % 256) = b) (hb : (okB b && !isRex b && !(op == 0x0F)) = true) (ho : b.toNat = op)
    (e : (fun r off pc p ↦ oneChain false {} .W32 op r off pc p) = fun r off pc p ↦ S false {} .W32 op r off pc p) : Leaf where
  F r off pc := ud2Ok off pc (S false {} .W32 op r off pc (off + 1))
  m := 1
  key := key
  ok r off pc h := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hb
    have h0 : r.u8 off = some b := hk ▸ h 0 rfl
    show ud2Ok off pc _ = _
    rw [okB_core h0 hb.1.1 (rex_no h0 hb.1.2), opcode_at h0, ho, opcode_one hb.2]
    exact congrArg _ (congrFun (congrFun (congrFun (congrFun e r) off) pc) (off + 1))

/-- A REX byte and an opcode. -/
def leafR (key op : Nat) (b0 b1 : UInt8) (rex : Rex) (w : Width) (S : Sec1) (hk : UInt8.ofNat (key / 256 ^ 0 % 256) = b0) (hk1 : UInt8.ofNat (key / 256 ^ 1 % 256) = b1)
    (hb : (okB b0 && isRex b0 && !(op == 0x0F)) = true) (ho : b1.toNat = op) (hr : rexOf b0 = rex) (hw : (if rex.w then Width.W64 else .W32) = w)
    (e : (fun r off pc p ↦ oneChain false rex w op r off pc p) = fun r off pc p ↦ S false rex w op r off pc p) : Leaf where
  F r off pc := ud2Ok off pc (S false rex w op r off pc (off + 2))
  m := 2
  key := key
  ok r off pc h := by
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hb
    have h0 : r.u8 off = some b0 := hk ▸ h 0 rfl
    have h1 : r.u8 (off + 1) = some b1 := hk1 ▸ h 1 rfl
    show ud2Ok off pc _ = _
    rw [okB_core h0 hb.1.1 (rex_yes h0 hb.1.2), hr, hw, opcode_at h1, ho, opcode_one hb.2]
    exact congrArg _ (congrFun (congrFun (congrFun (congrFun e r) off) pc) (off + 2))

/-- `0F` and an opcode. -/
def leaf0 (key op : Nat) (b : UInt8) (S : Sec2) (hk : UInt8.ofNat (key / 256 ^ 0 % 256) = 0x0F) (hk1 : UInt8.ofNat (key / 256 ^ 1 % 256) = b) (hb : (b != 0x1F) = true)
    (ho : b.toNat = op) (e : (fun r off pc p q s ↦ twoChain false {} .W32 op r off pc p q s) = fun r off pc p q s ↦ S false {} .W32 op r off pc p q s) : Leaf where
  F r off pc := ud2Ok off pc (S false {} .W32 op r off pc off (off + 1) (off + 2))
  m := 2
  key := key
  ok r off pc h := by
    have h0 : r.u8 off = some 0x0F := hk ▸ h 0 rfl
    have h1 : r.u8 (off + 1) = some b := hk1 ▸ h 1 rfl
    show ud2Ok off pc _ = _
    rw [core_plain h0 (nop_0F h0 h1 hb) rfl, after_plain h0 rfl rfl rfl (rex_no h0 rfl), opcode_at h0]
    change ud2Ok off pc (opcode false {} .W32 0x0F r off pc off (off + 1)) = _
    rw [opcode_two h1, ho]
    exact congrArg _ (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun e r) off) pc) off) (off + 1)) (off + 2))

/-- REX, `0F` and an opcode. -/
def leafR0 (key op : Nat) (b0 b2 : UInt8) (rex : Rex) (w : Width) (S : Sec2) (hk : UInt8.ofNat (key / 256 ^ 0 % 256) = b0) (hk1 : UInt8.ofNat (key / 256 ^ 1 % 256) = 0x0F)
    (hk2 : UInt8.ofNat (key / 256 ^ 2 % 256) = b2) (hb : (okB b0 && isRex b0) = true) (ho : b2.toNat = op) (hr : rexOf b0 = rex)
    (hw : (if rex.w then Width.W64 else .W32) = w)
    (e : (fun r off pc p q s ↦ twoChain false rex w op r off pc p q s) = fun r off pc p q s ↦ S false rex w op r off pc p q s) : Leaf where
  F r off pc := ud2Ok off pc (S false rex w op r off pc (off + 1) (off + 2) (off + 3))
  m := 3
  key := key
  ok r off pc h := by
    simp only [Bool.and_eq_true] at hb
    have h0 : r.u8 off = some b0 := hk ▸ h 0 rfl
    have h1 : r.u8 (off + 1) = some 0x0F := hk1 ▸ h 1 rfl
    have h2 : r.u8 (off + 2) = some b2 := hk2 ▸ h 2 rfl
    show ud2Ok off pc _ = _
    rw [okB_core h0 hb.1 (rex_yes h0 hb.2), hr, hw, opcode_at h1]
    change ud2Ok off pc (opcode false rex w 0x0F r off pc (off + 1) (off + 2)) = _
    rw [opcode_two h2, ho]
    exact congrArg _ (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun e r) off) pc) (off + 1)) (off + 2)) (off + 3))

/-! ## VEX -/

/-- An error of the vector decoder, with the place. -/
def vexErr (off pc : Nat) (x : Except String (Instr × Nat)) : Except String (Instr × Nat) := match x with
  | .ok r => .ok r
  | .error msg => throw s!"x86-64 decode error at {hexNat pc} (off {off}): {msg}"

/-- The opcode is one of `decodeVexBmi`. -/
def isBmi (v : Vex) (op : Nat) : Bool :=
  (v.map == 2 && ((v.pp == 0 && (op == 0xF2 || op == 0xF3 || op == 0xF5)) ||
      (op == 0xF7 && (v.pp == 1 || v.pp == 3)) || (v.pp == 3 && (op == 0xF6 || op == 0xF5)))) ||
    (v.map == 3 && v.pp == 3 && op == 0xF0)

theorem bmi_no {v : Vex} {b : UInt8} {p : Nat} (h : r.u8 p = some b) (hb : isBmi v b.toNat = false) : RdDec.decodeVexBmi v r off p = .ok none := by
  unfold RdDec.decodeVexBmi
  rw [h]
  unfold isBmi at hb
  dsimp only
  rw [hb]
  rfl

theorem after_vex {b c : UInt8} {v : Vex} {p : Nat} (h0 : r.u8 off = some b) (hb : (vexB b.toNat && !badB b.toNat) = true) (hp : RdDec.parseVex r off = some (v, p))
    (h1 : r.u8 p = some c) (hc : isBmi v c.toNat = false) : afterPrefix false false false r off pc off = vexErr off pc (avxOp v c.toNat r off p) := by
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hb
  have h2 : RdDec.decodeVexAvx v r off p = avxOp v c.toNat r off p := by
    unfold RdDec.decodeVexAvx
    rw [h1]
  unfold afterPrefix
  rw [h0]
  unfold badB vexB at hb
  dsimp only
  rw [hb.1, hb.2, hp, beq_self_eq_true]
  dsimp only
  rw [bmi_no h1 hc, h2]
  cases avxOp v c.toNat r off p <;> rfl

def vex5 (b : UInt8) : Vex :=
  { r := (b.toNat &&& 0x80) == 0, x := false, b := false, map := 1, w := false, vvvv := 15 - ((b.toNat >>> 3) &&& 15), l := (b.toNat &&& 4) != 0, pp := b.toNat &&& 3 }

def vex4 (b1 b2 : UInt8) : Vex :=
  { r := (b1.toNat &&& 0x80) == 0, x := (b1.toNat &&& 0x40) == 0, b := (b1.toNat &&& 0x20) == 0, map := b1.toNat &&& 0x1F, w := (b2.toNat &&& 0x80) != 0,
    vvvv := 15 - ((b2.toNat >>> 3) &&& 15), l := (b2.toNat &&& 4) != 0, pp := b2.toNat &&& 3 }

/-- The decoder of a vector opcode. -/
abbrev SecO := Vex → Nat → Rd → Nat → Nat → Except String (Instr × Nat)

/-- An arm of the vector table, after the ModRM byte. -/
abbrev SecV := Vex → Nat → Rd → Nat → VexModRM → Except String (Instr × Nat)

def armV (S : SecV) (v : Vex) (op : Nat) (r : Rd) (off p : Nat) : Except String (Instr × Nat) := do
  let m ← RdDec.decodeVexModRM v r (p + 1)
  S v op r off m

/-- A VEX prefix of two bytes and an opcode. -/
def leafV5 (key op : Nat) (b1 b2 : UInt8) (v : Vex) (S : SecO) (hk : UInt8.ofNat (key / 256 ^ 0 % 256) = 0xC5) (hk1 : UInt8.ofNat (key / 256 ^ 1 % 256) = b1)
    (hk2 : UInt8.ofNat (key / 256 ^ 2 % 256) = b2) (ho : b2.toNat = op) (hv : vex5 b1 = v) (hc : isBmi v op = false)
    (e : (fun r off p ↦ avxOp v op r off p) = fun r off p ↦ S v op r off p) : Leaf where
  F r off pc := ud2Ok off pc (vexErr off pc (S v op r off (off + 2)))
  m := 3
  key := key
  ok r off pc h := by
    subst ho
    have h0 : r.u8 off = some 0xC5 := hk ▸ h 0 rfl
    have h1 : r.u8 (off + 1) = some b1 := hk1 ▸ h 1 rfl
    have h2 : r.u8 (off + 2) = some b2 := hk2 ▸ h 2 rfl
    have hp : RdDec.parseVex r off = some (v, off + 2) := by
      unfold RdDec.parseVex
      rw [h0, h1, ← hv]
      rfl
    show ud2Ok off pc _ = _
    rw [core_plain h0 (nop_plain h0 rfl) rfl, after_vex h0 rfl hp h2 hc]
    exact congrArg (fun x ↦ ud2Ok off pc (vexErr off pc x)) (congrFun (congrFun (congrFun e r) off) (off + 2))

/-- A VEX prefix of three bytes and an opcode. -/
def leafV4 (key op : Nat) (b1 b2 b3 : UInt8) (v : Vex) (S : SecO) (hk : UInt8.ofNat (key / 256 ^ 0 % 256) = 0xC4) (hk1 : UInt8.ofNat (key / 256 ^ 1 % 256) = b1)
    (hk2 : UInt8.ofNat (key / 256 ^ 2 % 256) = b2) (hk3 : UInt8.ofNat (key / 256 ^ 3 % 256) = b3) (ho : b3.toNat = op) (hv : vex4 b1 b2 = v) (hc : isBmi v op = false)
    (e : (fun r off p ↦ avxOp v op r off p) = fun r off p ↦ S v op r off p) : Leaf where
  F r off pc := ud2Ok off pc (vexErr off pc (S v op r off (off + 3)))
  m := 4
  key := key
  ok r off pc h := by
    subst ho
    have h0 : r.u8 off = some 0xC4 := hk ▸ h 0 rfl
    have h1 : r.u8 (off + 1) = some b1 := hk1 ▸ h 1 rfl
    have h2 : r.u8 (off + 2) = some b2 := hk2 ▸ h 2 rfl
    have h3 : r.u8 (off + 3) = some b3 := hk3 ▸ h 3 rfl
    have hp : RdDec.parseVex r off = some (v, off + 3) := by
      unfold RdDec.parseVex
      rw [h0, h1, h2, ← hv]
      rfl
    show ud2Ok off pc _ = _
    rw [core_plain h0 (nop_plain h0 rfl) rfl, after_vex h0 rfl hp h3 hc]
    exact congrArg (fun x ↦ ud2Ok off pc (vexErr off pc x)) (congrFun (congrFun (congrFun e r) off) (off + 3))

/-! ## `decodeVexBmi` -/

/-- What `afterPrefix` makes of the integer VEX decoder and the vector one. -/
def vexAll (off pc p : Nat) (v : Vex) (r : Rd) : Except String (Instr × Nat) := match RdDec.decodeVexBmi v r off p with
  | .ok (some x) => .ok x
  | .ok none => vexErr off pc (RdDec.decodeVexAvx v r off p)
  | .error msg => vexErr off pc (.error msg)

theorem after_all {b : UInt8} {v : Vex} {p : Nat} (h0 : r.u8 off = some b) (hb : (vexB b.toNat && !badB b.toNat) = true) (hp : RdDec.parseVex r off = some (v, p)) :
    afterPrefix false false false r off pc off = vexAll off pc p v r := by
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hb
  unfold afterPrefix
  rw [h0]
  unfold badB vexB at hb
  dsimp only
  rw [hb.1, hb.2, hp, beq_self_eq_true]
  unfold vexAll
  dsimp only
  cases RdDec.decodeVexBmi v r off p with
  | error => rfl
  | ok x => cases x with
    | some => rfl
    | none => cases RdDec.decodeVexAvx v r off p <;> rfl

/-- A VEX prefix of three bytes, for any opcode: only the questions on the prefix fall away. -/
def leafB4 (key : Nat) (b1 b2 : UInt8) (v : Vex) (hk : UInt8.ofNat (key / 256 ^ 0 % 256) = 0xC4) (hk1 : UInt8.ofNat (key / 256 ^ 1 % 256) = b1)
    (hk2 : UInt8.ofNat (key / 256 ^ 2 % 256) = b2) (hv : vex4 b1 b2 = v) : Leaf where
  F r off pc := ud2Ok off pc (vexAll off pc (off + 3) v r)
  m := 3
  key := key
  ok r off pc h := by
    have h0 : r.u8 off = some 0xC4 := hk ▸ h 0 rfl
    have h1 : r.u8 (off + 1) = some b1 := hk1 ▸ h 1 rfl
    have h2 : r.u8 (off + 2) = some b2 := hk2 ▸ h 2 rfl
    have hp : RdDec.parseVex r off = some (v, off + 3) := by
      unfold RdDec.parseVex
      rw [h0, h1, h2, ← hv]
      rfl
    show ud2Ok off pc _ = _
    rw [core_plain h0 (nop_plain h0 rfl) rfl, after_all h0 rfl hp]

/-! ## Conditional jumps -/

/-- The displacement of a jump: 32 bits or 8. -/
def relOf (wide : Bool) (r : Rd) (p : Nat) : Except String (Int64 × Nat) := bif wide then RdDec.readS32 r p else RdDec.readS8 r p

/-- **A conditional jump** whose first `m` bytes are `key`; its displacement comes after them. -/
structure JLeaf where
  cc : CondCode
  m : Nat
  key : Nat
  wide : Bool
  ok : ∀ r off pc v p, Keyed r off m key → relOf wide r (off + m) = .ok (v, p) →
    RdDec.decodeX64Instr r off pc = .ok (.regular .W64 .W64 (.jcc cc (hexNat (Int64.ofNat (pc + (p - off)) + v).toBitVec.toNat)), p - off)

def leafJ1 (cc : CondCode) (l : Leaf) (op : Nat) (hc : decodeCond (op - 0x70) = some cc) (hm : l.m = 1)
    (hF : l.F = fun r off pc ↦ ud2Ok off pc (RdDec.one7 false {} .W32 op r off pc (off + 1))) : JLeaf where
  cc := cc
  m := 1
  key := l.key
  wide := false
  ok r off pc v p h hr := by
    rw [l.ok r off pc (by rw [hm]; exact h), hF]
    have hr : RdDec.readS8 r (off + 1) = .ok (v, p) := hr
    dsimp only
    unfold RdDec.one7
    rw [hc, hr]
    rfl

def leafJ0 (cc : CondCode) (l : Leaf) (op : Nat) (hc : decodeCond (op - 0x80) = some cc) (hm : l.m = 2)
    (hF : l.F = fun r off pc ↦ ud2Ok off pc (RdDec.two5 false {} .W32 op r off pc off (off + 1) (off + 2))) : JLeaf where
  cc := cc
  m := 2
  key := l.key
  wide := true
  ok r off pc v p h hr := by
    rw [l.ok r off pc (by rw [hm]; exact h), hF]
    have hr : RdDec.readS32 r (off + 2) = .ok (v, p) := hr
    dsimp only
    unfold RdDec.two5
    rw [hc, hr]
    rfl

end

#guard_axioms leafB4
#guard_axioms leafJ1
#guard_axioms leafJ0
#guard_axioms leafR0
#guard_axioms leafV4

end ProverAsm.Runtime.X64
