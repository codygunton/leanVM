module

public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverX64V3Clmul.Execute.SegRun.Args.GlueDef
public import ProverX64V3Clmul.Execute.SegRun.Args.Model
public import ProverX64V3Clmul.Execute.SegRun.Args.ValuesPart

/-!
# `Prediction::args` (x86-64): what each cut carries

The function as a table of cuts (`Cfg.spec2`): `node j` the cut, `fact c j` its facts, `μ c j` the
measure each edge lowers. The heap part of every cut is `Heapish c`: the table's block is bytes the
runtime owned or that were not data memory, so its writes need no dirty range.

Past the entry every cut has `Base`: the direction flag clear, ghosts 22, 23, 24 the arguments'
pointer and count and `start(k).fp` as a `u32`. Past `reserve_rehash` the table is `Tbl c g d i t
σ'`: its header's ghosts 34 to 37 (`ctrl`, `bucket_mask`, `growth_left`, `items`), its body in
memory (`TblAt`), holding the first `i` seeds (`seedsUpTo`) with room for the others, its block
live (`RtNow`).

- `Pr` after `reserve_rehash`; `Ph` at argument `i` (`Iter`), its 48 bytes at ghost 26;
- `Pp`, `Pp2` in `F64::pow`'s loop: `r · b ^ e`, then `r · (b ^ 2) ^ (e / 2)` past the product, is
  the ratio to the power `k - 2` (`PowInv`, `PowInv2`); `Pc` the power done;
- `Ps` the cell's lanes and products, the key and its hash's halves (`CellG`);
- `Pg`, `Pl`, `Pm`, `Pq` the probe for the key at group `n` (`ProbeG`): its position and stride,
  the groups before it without `EMPTY` bytes, the insert slot found so far; the group's bytes, the
  matches left;
- `Pt` the insert slot before the fix-up, `Pf` the fix-up, `Pi` the slot, `Pz` its byte stored;
- `Pe` at the result: the table holding every seed.

`Goal c j g st`: from cut `j` the run returns as `ArgsPost` says, stops, or reaches a cut of lower
measure.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Args

open ProverX64V3Clmul.Runtime (AllocAbort)
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.FieldE
open ProverAsm.Model.Execute (Cell)
open ProverAsm.Model.Segments (Prediction Arg predArgs foldHash)
open ProverAsm.Runtime.HashTable (RawTable RawTableAtBy ctrlLen bucketAt ctrlEmpty)

@[expose] public section

/-- **The table's body in memory**: its control bytes at `ctrl`, 16-aligned, and each full bucket's
entry (`RawTableAtBy` but for the header). -/
structure TblAt (d : DataMem) (ctrl : BitVec 64) (t : RawTable Nat Cell) : Prop where
  align : ctrl.toNat % 16 = 0
  ctrlBytes : ∀ j < ctrlLen t.mask, d.get? (ctrl + BitVec.ofNat 64 j) = some (t.ctrl j)
  elems : ∀ i ≤ t.mask, t.Full i → seedEntryAt d (bucketAt ctrl 40 i) (t.key i) (t.val i)

/-- The iteration's model: the `i`th seed (`predArgs`). -/
abbrev seed (c : Call) (i : Nat) : Nat × Cell := (predArgs c.p c.kk).getD i (0, Cell.unwritten)

/-- The `i`th argument's ratio. -/
abbrev ratio (c : Call) (i : Nat) : LeanVM.Parameters.K := (c.p.args.getD i (0, Cell.unwritten, 0)).2.2

/-- The `i`th argument's cell. -/
abbrev argCell (c : Call) (i : Nat) : Cell := (c.p.args.getD i (0, Cell.unwritten, 0)).2.1

/-- The `i`th argument's 48 bytes. -/
abbrev argAddr (c : Call) (i : Nat) : BitVec 64 := c.ha.ptr + BitVec.ofNat 64 (argBytes * i)

variable [Kraken.Labels]

/-- At the entry: the entry's state. -/
def Pe0 (c : Call) (_ : Nat → BitVec 64) (d : MachineData) : Prop := d = c.m0

/-- The facts of every cut past the entry. -/
structure Base (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  df : d.df = false
  g22 : g 22 = c.ha.ptr
  g23 : g 23 = BitVec.ofNat 64 c.nArgs
  g24 : g 24 = BitVec.ofNat 64 (fp32 c.p c.kk)

/-- **The table at `i`**: ghosts 34 to 37 its header, its body in memory holding the first `i`
seeds, room for the others, its block live. -/
structure Tbl (c : Call) (g : Nat → BitVec 64) (d : MachineData) (i : Nat) (t : RawTable Nat Cell)
    (σ' : RtState) : Prop where
  mask : g 35 = BitVec.ofNat 64 t.mask
  growth : g 36 = BitVec.ofNat 64 t.growth
  items : g 37 = BitVec.ofNat 64 t.items
  body : TblAt d.dmem (g 34) t
  rep : t.Rep foldHash (seedsUpTo c.p c.kk i)
  le : i ≤ c.nArgs
  room : c.nArgs - i ≤ t.growth
  mask3 : 3 ≤ t.mask
  rt : RtNow c σ' [cellTableBlock (g 34) t.mask] d

/-- After `reserve_rehash`. -/
structure Pr (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  base : Base c g d
  pos : 0 < c.nArgs
  tbl : ∃ t σ', Tbl c g d 0 t σ'

/-- **Argument `i`** (ghost 25), its 48 bytes at ghost 26 (when `arg`), the table at `i`. -/
structure Iter (c : Call) (g : Nat → BitVec 64) (d : MachineData) (i : Nat) (t : RawTable Nat Cell)
    (σ' : RtState) : Prop where
  base : Base c g d
  g25 : g 25 = BitVec.ofNat 64 i
  lt : i < c.nArgs
  tbl : Tbl c g d i t σ'

/-- At the loop's head. -/
def Ph (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ i t σ', Iter c g d i t σ' ∧ g 26 = argAddr c i

/-- `F64::pow`'s invariant: `r · b ^ e` (ghosts 30, 31, 32, the high word 33 zero) is the ratio to
the power `k - 2`, `e` at least `1`. -/
structure PowInv (c : Call) (g : Nat → BitVec 64) (i : Nat) : Prop where
  e1 : 1 ≤ (g 32).toNat
  hi : g 33 = 0#64
  inv : kOf (g 30) * kOf (g 31) ^ (g 32).toNat = ratio c i ^ (c.kk - 2)

/-- In `F64::pow`'s loop, at the low bit's test. -/
def Pp (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ i t σ', Iter c g d i t σ' ∧ g 26 = argAddr c i ∧ PowInv c g i

/-- `F64::pow`'s invariant past the product: `r · (b ^ 2) ^ (e / 2)` is the ratio to the power
`k - 2`, `e` at least `1`. -/
structure PowInv2 (c : Call) (g : Nat → BitVec 64) (i : Nat) : Prop where
  e1 : 1 ≤ (g 32).toNat
  hi : g 33 = 0#64
  inv : kOf (g 30) * (kOf (g 31) ^ 2) ^ ((g 32).toNat / 2) = ratio c i ^ (c.kk - 2)

/-- In `F64::pow`'s loop, at the square. -/
def Pp2 (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ i t σ', Iter c g d i t σ' ∧ g 26 = argAddr c i ∧ PowInv2 c g i

/-- The power done. -/
def Pc (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ i t σ', Iter c g d i t σ' ∧ g 26 = argAddr c i ∧ kOf (g 30) = ratio c i ^ (c.kk - 2)

/-- The key of seed `i` as the code computes it. -/
abbrev keyN (c : Call) (i : Nat) : Nat := (seed c i).1

/-- **The cell's ghosts**: the key (40), its count (45) and state byte (46), the cell's first two
lanes (70, 71), the power (30), the carry-less product of the third lane and the power (72, 73),
the key's hash's halves (74, 75). -/
structure CellG (c : Call) (g : Nat → BitVec 64) (i : Nat) : Prop where
  key : g 40 = BitVec.ofNat 64 (keyN c i)
  count : g 45 = BitVec.ofNat 64 (argCell c i).count
  state : g 46 = BitVec.ofNat 64 (stateCode (argCell c i).state)
  l0 : g 70 = (argCell c i).word.c0.lane.toBitVec
  l1 : g 71 = (argCell c i).word.c1.lane.toBitVec
  pow : kOf (g 30) = ratio c i ^ (c.kk - 2)
  p2lo : g 72 = (BitVec.clmul (argCell c i).word.c2.lane.toBitVec (g 30)).setWidth 64
  p2hi : g 73 = ((BitVec.clmul (argCell c i).word.c2.lane.toBitVec (g 30)) >>> 64).setWidth 64
  h74 : g 74 = BitVec.ofNat 64 (ProverX64V3Clmul.Pool.Fixups.foldC.toNat * keyN c i % 2 ^ 64)
  h75 : g 75 = BitVec.ofNat 64 (ProverX64V3Clmul.Pool.Fixups.foldC.toNat * keyN c i / 2 ^ 64)

/-- The cell's lanes and products. -/
def Ps (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ i t σ', Iter c g d i t σ' ∧ CellG c g i

/-- The key's hash. -/
abbrev hashN (c : Call) (i : Nat) : Nat := foldHash (keyN c i)

/-- **The key's ghosts in the probe**: the key (40), its hash (41), the seed's cell's lanes (42 to
44), count (45) and state byte (46), its `h2` in each byte (62). -/
structure KeyG (c : Call) (g : Nat → BitVec 64) (i : Nat) : Prop where
  key : g 40 = BitVec.ofNat 64 (keyN c i)
  hash : g 41 = BitVec.ofNat 64 (hashN c i)
  c0 : g 42 = (seed c i).2.word.c0.lane.toBitVec
  c1 : g 43 = (seed c i).2.word.c1.lane.toBitVec
  c2 : g 44 = (seed c i).2.word.c2.lane.toBitVec
  count : g 45 = BitVec.ofNat 64 (seed c i).2.count
  state : g 46 = BitVec.ofNat 64 (stateCode (seed c i).2.state)
  h2 : g 62 = rep8bv (BitVec.ofNat 8 (HashTable.h2 (hashN c i)).toNat)

/-- **The probe at group `n`**: ghost 47 the group's position before the mask, 48 the stride
`16 n`; the groups before without an `EMPTY` byte; the insert slot found (ghost 49 `1`, the slot at
50: the first group with a special byte) or not yet (49 `0`, no special byte before). -/
structure ProbeG (c : Call) (g : Nat → BitVec 64) (i : Nat) (t : RawTable Nat Cell) (n : Nat) :
    Prop where
  pos : (g 47).toNat &&& t.mask = t.probeAt (hashN c i) n
  stride : g 48 = BitVec.ofNat 64 (16 * n)
  nlt : n < t.mask + 1
  noEmpty : ∀ n' < n, ∀ j < 16, t.ctrl (t.probeAt (hashN c i) n' + j) ≠ ctrlEmpty
  slot : (g 49 = 0#64 ∧ ∀ n' < n, t.firstSpecial (t.probeAt (hashN c i) n') = none) ∨
    (g 49 = 1#64 ∧ ∃ n1 < n, ∃ j1, t.firstSpecial (t.probeAt (hashN c i) n1) = some j1 ∧
      g 50 = BitVec.ofNat 64 ((t.probeAt (hashN c i) n1 + j1) &&& t.mask) ∧
      ∀ n' < n1, t.firstSpecial (t.probeAt (hashN c i) n') = none)

/-- The group's bytes (ghosts 52, 53) and its masked position (ghost 54). -/
structure GroupG (c : Call) (g : Nat → BitVec 64) (i : Nat) (t : RawTable Nat Cell) (n : Nat) :
    Prop where
  pos : g 54 = BitVec.ofNat 64 (t.probeAt (hashN c i) n)
  bytes : ∀ j < 16, (g (52 + j / 8)).toNat / 2 ^ (8 * (j % 8)) % 256 =
    (t.ctrl (t.probeAt (hashN c i) n + j)).toNat

/-- At a group of the probe. -/
def Pg (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ i t σ' n, Iter c g d i t σ' ∧ KeyG c g i ∧ ProbeG c g i t n

/-- The group loaded. -/
def Pl (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ i t σ' n, Iter c g d i t σ' ∧ KeyG c g i ∧ ProbeG c g i t n ∧ GroupG c g i t n

/-- The group's matches left (ghost 51), at least one: bytes of the group equal to `h2`. -/
def Pm (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ i t σ' n, Iter c g d i t σ' ∧ KeyG c g i ∧ ProbeG c g i t n ∧ GroupG c g i t n ∧
    (g 51).toNat ≠ 0 ∧ (g 51).toNat < 2 ^ 16 ∧ ∀ b, (g 51).toNat.testBit b →
      b < 16 ∧ t.ctrl (t.probeAt (hashN c i) n + b) = HashTable.h2 (hashN c i)

/-- The group's matches done. -/
def Pq (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ i t σ' n, Iter c g d i t σ' ∧ KeyG c g i ∧ ProbeG c g i t n ∧ GroupG c g i t n

/-- At the insert slot `find_insert_slot` finds before its fix-up (ghost 55). -/
def Pt (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ i t σ' s, Iter c g d i t σ' ∧ KeyG c g i ∧
    t.slotFrom (t.mask + 1) (hashN c i &&& t.mask) 0 = some s ∧ g 55 = BitVec.ofNat 64 s

/-- At the fix-up (ghost 56). -/
def Pf (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ i t σ' s, Iter c g d i t σ' ∧ KeyG c g i ∧
    t.findInsertSlot (hashN c i) = some s ∧ g 56 = BitVec.ofNat 64 s

/-- At the insert slot (ghost 57), its old byte (ghost 58). -/
def Pi (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ i t σ' s, Iter c g d i t σ' ∧ KeyG c g i ∧
    t.findInsertSlot (hashN c i) = some s ∧ g 57 = BitVec.ofNat 64 s ∧
      g 58 = BitVec.ofNat 64 (t.ctrl s).toNat

/-- The slot's byte stored: memory is the table's but for it; ghost 59 the old byte's low bit. -/
def Pz (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ i t σ' s d0, Iter c g { d with dmem := d0 } i t σ' ∧ KeyG c g i ∧
    t.findInsertSlot (hashN c i) = some s ∧ g 57 = BitVec.ofNat 64 s ∧
    g 59 = BitVec.ofNat 64 (if t.ctrl s = ctrlEmpty then 1 else 0) ∧
    RtNow c σ' [cellTableBlock (g 34) t.mask] d ∧
    d.dmem.get? (g 34 + BitVec.ofNat 64 s) = some (HashTable.h2 (hashN c i)) ∧
    (∀ a, a ≠ g 34 + BitVec.ofNat 64 s → d.dmem.get? a = d0.get? a) ∧ d.df = false ∧
    Kept d0 d.dmem

/-- The empty table, hashbrown's `RawTable::NEW`. -/
def emptyTbl : RawTable Nat Cell := ⟨0, 0, 0, fun _ ↦ ctrlEmpty, fun _ ↦ 0, fun _ ↦ Cell.unwritten⟩

/-- At the result: the table holding every seed, hashbrown's empty one or one whose block is
live. -/
structure Pe (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  base : Base c g d
  tbl : ∃ t σ', g 35 = BitVec.ofNat 64 t.mask ∧ g 36 = BitVec.ofNat 64 t.growth ∧
    g 37 = BitVec.ofNat 64 t.items ∧ TblAt d.dmem (g 34) t ∧
    t.Rep foldHash (seedsUpTo c.p c.kk c.nArgs) ∧
    ((c.nArgs = 0 ∧ t = emptyTbl ∧ g 34 = addrOf emptyGroupLabel ∧ RtNow c σ' [] d) ∨
      (3 ≤ t.mask ∧ RtNow c σ' [cellTableBlock (g 34) t.mask] d))

/-! ## The table of cuts -/

/-- The cuts, by number. -/
def node : Nat → Cut2
  | 0 => entry
  | 1 => rehashed
  | 2 => head
  | 3 => powMul
  | 4 => powSq
  | 5 => cell
  | 6 => scaled
  | 7 => group
  | 8 => loaded
  | 9 => hits
  | 10 => special
  | 11 => slot
  | 12 => fixup
  | 13 => insert
  | 14 => mirror
  | _ => finish

/-- Each cut's facts. -/
def fact (c : Call) : Nat → (Nat → BitVec 64) → MachineData → Prop
  | 0 => Pe0 c
  | 1 => Pr c
  | 2 => Ph c
  | 3 => Pp c
  | 4 => Pp2 c
  | 5 => Pc c
  | 6 => Ps c
  | 7 => Pg c
  | 8 => Pl c
  | 9 => Pm c
  | 10 => Pq c
  | 11 => Pt c
  | 12 => Pf c
  | 13 => Pi c
  | 14 => Pz c
  | _ => Pe c

/-- Every cut's heap part: the bytes an allocator may hand out. -/
def heap (c : Call) (_ : Nat) (_ : Nat → BitVec 64) (a : BitVec 64) : Prop := Heapish c a

/-- An iteration's weight. -/
abbrev itW : Nat := 2 ^ 210

/-- A phase's weight in an iteration. -/
abbrev phW : Nat := 2 ^ 200

/-- The probe's group `n`'s weight (position ghost 48, the stride `16 n`). -/
def grpW (g : Nat → BitVec 64) : Nat := (2 ^ 64 - (g 48).toNat / 16) * 2 ^ 20

/-- The measure: the arguments left, then the phases of an iteration, the loops' counters. -/
def μ (c : Call) : Nat → (Nat → BitVec 64) → MachineData → Nat
  | 0, _, _ => (c.nArgs + 2) * itW
  | 1, _, _ => (c.nArgs + 1) * itW
  | 2, g, _ => (c.nArgs - (g 25).toNat) * itW + 6 * phW
  | 3, g, _ => (c.nArgs - (g 25).toNat) * itW + 5 * phW + 2 * (g 32).toNat + 2
  | 4, g, _ => (c.nArgs - (g 25).toNat) * itW + 5 * phW + 2 * (g 32).toNat + 1
  | 5, g, _ => (c.nArgs - (g 25).toNat) * itW + 4 * phW
  | 6, g, _ => (c.nArgs - (g 25).toNat) * itW + 3 * phW
  | 7, g, _ => (c.nArgs - (g 25).toNat) * itW + 2 * phW + grpW g + 2 ^ 19 + 2
  | 8, g, _ => (c.nArgs - (g 25).toNat) * itW + 2 * phW + grpW g + 2 ^ 19 + 1
  | 9, g, _ => (c.nArgs - (g 25).toNat) * itW + 2 * phW + grpW g + 2 + (g 51).toNat % 2 ^ 17
  | 10, g, _ => (c.nArgs - (g 25).toNat) * itW + 2 * phW + grpW g + 1
  | 11, g, _ => (c.nArgs - (g 25).toNat) * itW + 4
  | 12, g, _ => (c.nArgs - (g 25).toNat) * itW + 3
  | 13, g, _ => (c.nArgs - (g 25).toNat) * itW + 2
  | 14, g, _ => (c.nArgs - (g 25).toNat) * itW + 1
  | _, _, _ => 0

/-- The return that the contract asks for, or a stop of the run. -/
def Q (c : Call) (st : MachineState) : Prop :=
  (st.pc = retOf c.m0 ∧ rspOf st.data = rspOf c.m0 + 8#64 ∧
    ArgsPost c.rt c.S c.σ c.p c.m0 st.data) ∨ c.ρ.Stp st

end

@[expose] public section

variable [Host]

/-- From cut `j` at `st`: the return, a stop, or a cut of lower measure. -/
def Goal (k : Nat) (c : Call) (j : Nat) (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  Eventually c.ρ.tr (fun st' ↦ Q c st' ∨ ∃ j' g',
    AtC k c (heap c j') (node j') (fact c j') g' st' ∧
      μ c j' g' st'.data < μ c j g st.data) st

end

end ProverX64V3Clmul.Execute.SegRun.Args
