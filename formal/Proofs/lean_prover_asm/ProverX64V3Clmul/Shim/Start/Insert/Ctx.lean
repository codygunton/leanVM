module

public import ProverX64V3Clmul.Shim.StartK.Insert
public import ProverX64V3Clmul.Shim.Start.Insert.Cuts
public import ProverAsm.Model.HashTable.Insert
public import ProverAsm.Model.SipHash
public import ProverAsm.Runtime.X64.FinishGrow

/-!
# The hint map's `insert`: the call, its regions and its cuts' facts

`Ctx`: a call of `insert` (the runtime, the stack, the keys, the table and its map, the value, the
entry state); `Pre c`, `StartK.InsertPre` at `sipU32`. Its outer memory `Out` is the stack below the frame;
its heap part `Hp` the table's block, where the writes of the slot's control bytes land.

The table's block is `[ctrl - 32 (M + 1), ctrl + M + 17)` (`blkB`, `blkN`), apart from the frame,
`out`, the header, the value and the pool (`Facts`, from `Pre`). A window of the cuts (a group, a
key, a control byte, a bucket) is a range of the block (`InBlk`), so mapped, not wrapping, apart
from the base regions and not outer memory (`Facts.win`).

The facts each cut carries: `GB` (the direction flag, memory as at the entry outside the frame, the
ghosts of the table and of the hash), and the probe's state at group `n` (`Pos`): the stride, the
groups before without `EMPTY`, the slot found so far (`SlotSt`).
-/

namespace ProverX64V3Clmul.Shim.Start.Insert

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Runtime.HashTable ProverAsm.Runtime.HashTable.RawTable
open ProverAsm.Statement.TranscriptTier (InRegions Disjoint stackRegion BlocksLive NotOwned)
open ProverAsm.Model.SipHash (sipU32 sipU32_lt)

@[expose] public section

/-- A call of `insert`. -/
structure Ctx where
  rt : Runtime
  S : Nat
  σ : RtState
  k0 : BitVec 64
  k1 : BitVec 64
  ctrl : BitVec 64
  t : RawTable UInt32 VecWords
  mp : UInt32 → Option VecWords
  v : VecWords
  m0 : MachineData

namespace Ctx

/-- The map's header (RSI). -/
abbrev hdr (c : Ctx) : BitVec 64 := reg c.m0 .rsi
/-- `out` (RDI). -/
abbrev out (c : Ctx) : BitVec 64 := reg c.m0 .rdi
/-- The value's header (RCX). -/
abbrev val (c : Ctx) : BitVec 64 := reg c.m0 .rcx
/-- The key, EDX. -/
abbrev key (c : Ctx) : UInt32 := UInt32.ofNat ((reg c.m0 .rdx).toNat % 2 ^ 32)
/-- The key's hash. -/
abbrev hs (c : Ctx) : Nat := sipU32 c.k0 c.k1 c.key
/-- The bucket mask. -/
abbrev M (c : Ctx) : Nat := c.t.mask
/-- The frame's base. -/
abbrev fr (c : Ctx) : BitVec 64 := rspOf c.m0 - BitVec.ofNat 64 frameSize
/-- The table's block: its address and size. -/
abbrev blkB (c : Ctx) : BitVec 64 := c.ctrl - BitVec.ofNat 64 (32 * (c.M + 1))
abbrev blkN (c : Ctx) : Nat := 32 * (c.M + 1) + c.M + 17

end Ctx

/-- `insert`'s precondition at `sipU32`. -/
abbrev Pre [Kraken.Labels] (c : Ctx) : Prop :=
  StartK.InsertPre sipU32 c.rt c.S c.σ c.k0 c.k1 c.ctrl c.t c.mp c.v c.m0

/-- The outer memory: the stack below the frame. -/
def Out (c : Ctx) (a : BitVec 64) : Prop :=
  InRange (rspOf c.m0 - BitVec.ofNat 64 c.S) (c.S - frameSize) a

/-- The heap part: the table's block. -/
def Hp (c : Ctx) : (Nat → BitVec 64) → BitVec 64 → Prop := fun _ a ↦ InRange c.blkB c.blkN a

/-- The pool's address. -/
abbrev poolA [Kraken.Labels] : BitVec 64 := (Kraken.label! poolLabel).toBitVec

/-- The regions every cut has: the frame, `out`, the header, the value, the pool. -/
def baseRegs [Kraken.Labels] (c : Ctx) : List (BitVec 64 × Nat) :=
  [(c.fr, 96), (c.out, 24), (c.hdr, 48), (c.val, 24), (poolA, 16)]

/-- A range of the table's block. -/
def InBlk (c : Ctx) (b : BitVec 64) (n : Nat) : Prop :=
  c.blkB.toNat ≤ b.toNat ∧ b.toNat + n ≤ c.blkB.toNat + c.blkN

/-- A window: data memory in `d`, not wrapping, apart from the base regions, not outer memory. -/
structure Win [Kraken.Labels] (c : Ctx) (d : DataMem) (b : BitVec 64) (n : Nat) : Prop where
  mapped : Mapped d b n
  noWrap : NoWrap b n
  apart : ∀ q ∈ baseRegs c, Apart b n q.1 q.2
  out : ∀ i < n, ¬ Out c (b + BitVec.ofNat 64 i)

/-- Byte `q` of a word. -/
def wbyte (x : BitVec 64) (q : Nat) : Nat := x.toNat / 2 ^ (8 * q) % 256

/-! ## The facts of the cuts -/

/-- **What every cut after the entry knows**: DF clear; memory outside the bytes `W` the entry's;
ghost 20 `ctrl`, 21 the mask, 26 the hash's top 7 bits, 31 `h2` in each byte. -/
def GB [Kraken.Labels] (c : Ctx) (W : BitVec 64 → Prop) (g : Nat → BitVec 64) (d : MachineData) :
    Prop :=
  d.df = false ∧ SameOutside c.m0.dmem d.dmem W ∧ g 20 = c.ctrl ∧ g 21 = BitVec.ofNat 64 c.M ∧
    g 26 = BitVec.ofNat 64 (c.hs / 2 ^ 57) ∧ ∀ q < 8, wbyte (g 31) q = (h2 c.hs).toNat

/-- The frame's 88 bytes. -/
def FrW (c : Ctx) (a : BitVec 64) : Prop := InRange c.fr frameSize a

/-- **The slot found so far** before group `n`: none (R10 `0`), no group before with a special
byte; or (R10 `1`) the search's slot in RDI. -/
def SlotSt (c : Ctx) (n : Nat) (g : Nat → BitVec 64) : Prop :=
  ((g 24).toNat = 0 ∧ ∀ n' < n, c.t.firstSpecial (c.t.probeAt c.hs n') = none) ∨
    ((g 24).toNat = 1 ∧ c.t.slotFrom (c.M + 1) (c.t.probeAt c.hs 0) 0 = some (g 25).toNat)

/-- **The probe at group `n`**: the stride `16 n`, `n` within the table, no `EMPTY` byte in the
groups before, the slot found so far. -/
def Pos (c : Ctx) (n : Nat) (g : Nat → BitVec 64) : Prop :=
  (g 23).toNat = 16 * n ∧ n ≤ c.M ∧
    (∀ n' < n, ∀ j < 16, c.t.ctrl (c.t.probeAt c.hs n' + j) ≠ ctrlEmpty) ∧ SlotSt c n g

/-- The group's bytes in ghosts 27, 28. -/
def Grp (c : Ctx) (pos : Nat) (g : Nat → BitVec 64) : Prop :=
  ∀ q < 16, wbyte (g (27 + q / 8)) (q % 8) = (c.t.ctrl (pos + q)).toNat

/-- `.LBB22_3`: a group, R8 its position before the mask. -/
def P95 [Kraken.Labels] (c : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  GB c (FrW c) g d ∧ ∃ n, Pos c n g ∧ (g 22).toNat &&& c.M = c.t.probeAt c.hs n

/-- `.LBB22_6`: the group's bytes read. -/
def P116 [Kraken.Labels] (c : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  GB c (FrW c) g d ∧ ∃ n, Pos c n g ∧ (g 22).toNat = c.t.probeAt c.hs n ∧
    Grp c (c.t.probeAt c.hs n) g

/-- `.LBB22_4`: matching bytes left, each the hash's `h2`. -/
def P102 [Kraken.Labels] (c : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  GB c (FrW c) g d ∧ ∃ n, Pos c n g ∧ (g 22).toNat = c.t.probeAt c.hs n ∧
    Grp c (c.t.probeAt c.hs n) g ∧ (g 29).toNat < 2 ^ 16 ∧ (g 29).toNat ≠ 0 ∧
    ∀ q, (g 29).toNat.testBit q = true → q < 16 ∧ c.t.ctrl (c.t.probeAt c.hs n + q) = h2 c.hs

/-- `.LBB22_13`: the search's slot. -/
def P149 [Kraken.Labels] (c : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  GB c (FrW c) g d ∧ c.t.slotFrom (c.M + 1) (c.t.probeAt c.hs 0) 0 = some (g 25).toNat

/-- `.LBB22_14`: the search's slot is full (a small table). -/
def P198 [Kraken.Labels] (c : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  GB c (FrW c) g d ∧ ∃ i0, c.t.slotFrom (c.M + 1) (c.t.probeAt c.hs 0) 0 = some i0 ∧ c.t.Full i0

/-- 202: the insert slot. -/
def P202 [Kraken.Labels] (c : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  GB c (FrW c) g d ∧ c.t.findInsertSlot c.hs = some (g 25).toNat

/-- `.LBB22_15`: the insert slot and its control byte. -/
def P153 [Kraken.Labels] (c : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  GB c (FrW c) g d ∧ c.t.findInsertSlot c.hs = some (g 25).toNat ∧
    g 35 = BitVec.ofNat 64 (c.t.ctrl (g 25).toNat).toNat

/-- The value's 24 bytes. -/
def valB (c : Ctx) (i : Nat) : Option UInt8 := c.m0.dmem.get? (c.val + BitVec.ofNat 64 i)

/-- 163: the slot's control byte written, whether it was `EMPTY` (R8), the mirror's position less
16 (R9); the value's bytes at frame offset 16. -/
def P163 [Kraken.Labels] (c : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  GB c (fun a ↦ FrW c a ∨ a = c.ctrl + g 25) g d ∧ c.t.findInsertSlot c.hs = some (g 25).toNat ∧
    (g 36).toNat = (if c.t.ctrl (g 25).toNat = ctrlEmpty then 1 else 0) ∧
    g 39 = (g 25 + 18446744073709551600#64) &&& g 21 ∧
    d.dmem.get? (c.ctrl + g 25) = some (h2 c.hs) ∧
    ∀ i < 24, d.dmem.get? (c.fr + BitVec.ofNat 64 (16 + i)) = valB c i

end

end ProverX64V3Clmul.Shim.Start.Insert
