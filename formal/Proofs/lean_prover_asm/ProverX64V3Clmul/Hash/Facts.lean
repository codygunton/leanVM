module

public import ProverX64V3Clmul.Hash.Rt
public import ProverX64V3Clmul.Hash.Model

/-!
# The links' `reserve_rehash`, x86v3clmul: what each cut carries

The function as a table of cuts (`Cfg.spec2`): `node j` the cut, `fact c j` its facts, `heap c j` the
table block its walks write, `μ c j` the measure each edge lowers.

Memory: `CtrlAt d ctrl f n`, the control bytes `f j` for `j < n` at `ctrl`; `ElemsAt d ctrl t`, each
full bucket of `t` its entry; `LiveAt d ctrl t`, each full or `DELETED` bucket its entry (the
in-place rehash moves the `DELETED` buckets' entries); `TabAt`, the control bytes and the full
buckets' entries.

Every cut has `Base`: the old table's ghosts (21, 22, 23: `ctrl`, `bucket_mask`, `items`) and the
direction flag clear.

The resize (`NewT`: the new table's ghosts 24, 25, 26, its block live, the old table's bytes kept):
`Cp c g d nx`, the new table is `cur c.t mask' nx`; `Scan c g lo`, the scan of the old table's group
at R8 (ghost 27) with its full buckets from `lo` on left in EBP (ghost 28), R11 (ghost 29) the
entries left; the probe for the bucket `nx` (ghost 39), its hash (ghost 36) from the group at R13
(ghost 34) with the stride at frame offset 24 (ghost 35).

The in-place rehash (`Ip`: the runtime as at the entry, the table at `ctrl` the model table `T`):
the preparation (`prepF`), then `Inv` of the model at bucket `i` (ghost 47), the probe for its
entry's hash (ghost 50) like the resize's.
-/

namespace ProverX64V3Clmul.Hash

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Runtime.HashTable ProverAsm.Runtime.HashTable.RawTable
open ProverAsm.Statement.TranscriptTier

@[expose] public section

/-! ## Memory -/

/-- The control bytes `f j`, `j < n`, at `ctrl`. -/
def CtrlAt (d : DataMem) (ctrl : BitVec 64) (f : Nat → UInt8) (n : Nat) : Prop :=
  ∀ j < n, d.get? (ctrl + BitVec.ofNat 64 j) = some (f j)

/-- Each full bucket of `t` holds its entry. -/
def ElemsAt (d : DataMem) (ctrl : BitVec 64) (t : Tab) : Prop :=
  ∀ i ≤ t.mask, t.Full i → BytesAt d (bucketAt ctrl 32 i) (enc32 (t.key i) (t.val i))

/-- Each full or `DELETED` bucket of `t` holds its entry. -/
def LiveAt (d : DataMem) (ctrl : BitVec 64) (t : Tab) : Prop :=
  ∀ i ≤ t.mask, t.Live i → BytesAt d (bucketAt ctrl 32 i) (enc32 (t.key i) (t.val i))

/-- The table `t` at `ctrl`: its control bytes and full buckets' entries. -/
def TabAt (d : DataMem) (ctrl : BitVec 64) (t : Tab) : Prop :=
  CtrlAt d ctrl t.ctrl (t.mask + 16) ∧ ElemsAt d ctrl t

/-- A table's block: its buckets, then its control bytes. -/
def blkOf (ctrl : BitVec 64) (mask : Nat) : Region :=
  (ctrl - BitVec.ofNat 64 (32 * (mask + 1)), 32 * (mask + 1) + mask + 1 + 16)

/-- `t` with control byte `j` set to `b` (and not its mirror). -/
def set1 (t : Tab) (j : Nat) (b : UInt8) : Tab :=
  { t with ctrl := fun x ↦ if x = j then b else t.ctrl x }

/-! ## Ghosts -/

/-- A ghost's number. -/
abbrev gn (g : Nat → BitVec 64) (j : Nat) : Nat := (g j).toNat

variable [Kraken.Labels]

/-- **Every cut's facts**: the old table's ghosts, the direction flag clear. -/
structure Base (c : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  g21 : g 21 = c.ctrl
  g22 : gn g 22 = c.t.mask
  g23 : gn g 23 = c.t.items
  df : d.df = false

/-! ## The resize -/

/-- The new table's mask. -/
abbrev mk (g : Nat → BitVec 64) : Nat := gn g 25

/-- The new table's block. -/
abbrev nblk (g : Nat → BitVec 64) : Region := blkOf (g 24) (mk g)

/-- **The new table**: ghosts 24, 25, 26 its `ctrl`, `bucket_mask`, capacity; a power of two of at
least 4 buckets with room for the items and one more; its block live, handed out from the entry; the
old table's bytes as at the entry. -/
structure NewT (c : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  pow2 : ∃ b, mk g + 1 = 2 ^ b
  m3 : 3 ≤ mk g
  cap : c.t.items + 1 ≤ capOf (mk g)
  g26 : gn g 26 = capOf (mk g)
  al : gn g 24 % 16 = 0
  nz : g 24 ≠ 0
  rt : ∃ σ', RtNow c σ' c.σ.live [nblk g] d
  old : c.t.mask ≠ 0 → TabAt d.dmem c.ctrl c.t

/-- **The resize after the full buckets below `nx`**: the new table `cur c.t mask' nx`. -/
structure Cp (c : Ctx) (g : Nat → BitVec 64) (d : MachineData) (nx : Nat) : Prop where
  base : Base c g d
  newt : NewT c g d
  tab : TabAt d.dmem (g 24) (cur c.t (mk g) nx)

/-- **The scan of the old table's group at R8** (ghost 27, at R10, ghost 30): its full buckets from
byte `lo` on left in EBP's low 16 bits (ghost 28), R11 (ghost 29) the entries left after the full
buckets below `R8 + lo`. -/
structure Scan (c : Ctx) (g : Nat → BitVec 64) (lo : Nat) : Prop where
  r8al : gn g 27 % 16 = 0
  r8le : gn g 27 ≤ c.t.mask
  lo16 : lo ≤ 16
  g30 : g 30 = c.ctrl + g 27
  bits : ∀ q < 16, (gn g 28).testBit q = (decide (lo ≤ q) && decide (c.t.Full (gn g 27 + q)))
  r11 : gn g 29 + (done c.t (gn g 27 + lo)).length = c.t.items

/-- The bucket the scan is at: R8 plus EBP's lowest bit. -/
abbrev nxOf (g : Nat → BitVec 64) : Nat := gn g 27 + ((g 28).setWidth 32).ctz.toNat

/-- **The probe for the bucket `nx`'s entry** in the new table `cur c.t mask' nx`: its hash (ghost
36), the slot search's target from the hash's group. -/
structure Pr (c : Ctx) (g : Nat → BitVec 64) : Prop where
  nx : gn g 39 = nxOf g
  full : c.t.Full (gn g 39)
  nxle : gn g 39 ≤ c.t.mask
  hash : gn g 36 = foldHash32 (c.t.key (gn g 39))

/-- The new table the probe searches. -/
abbrev curT (c : Ctx) (g : Nat → BitVec 64) : Tab := cur c.t (mk g) (gn g 39)

/-- The slot search's target: from the hash's group, stride 0. -/
abbrev target (c : Ctx) (g : Nat → BitVec 64) : Option Nat :=
  (curT c g).slotFrom (mk g + 1) (gn g 36 &&& mk g) 0

/-- The slot `setSlot` writes: the target fixed up. -/
abbrev slotOf (c : Ctx) (g : Nat → BitVec 64) : Nat :=
  ((curT c g).findInsertSlot (gn g 36)).getD 0

/-- At the old table's group (`.LBB275_6`, 54): the group at R8 done, entries left. -/
structure P54 (c : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  cp : Cp c g d (gn g 27 + 16)
  scan : Scan c g 16
  left : 0 < gn g 29

/-- At a full bucket left in the group (`.LBB275_7`, 61). -/
structure P61 (c : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  cp : Cp c g d (nxOf g)
  scan : ∃ lo, Scan c g lo
  nz : gn g 28 % 2 ^ 16 ≠ 0
  left : 0 < gn g 29

/-- At the probe's first group (73). -/
structure P73 (c : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  cp : Cp c g d (gn g 39)
  scan : ∃ lo, Scan c g lo
  nz : gn g 28 % 2 ^ 16 ≠ 0
  left : 0 < gn g 29
  pr : Pr c g
  pos : gn g 34 = gn g 36 &&& mk g

/-- At the probe's next group (`.LBB275_9`, 103): R13 (ghost 34) the last group, the stride
(ghost 35) at frame offset 24. -/
structure P103 (c : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  cp : Cp c g d (gn g 39)
  scan : ∃ lo, Scan c g lo
  nz : gn g 28 % 2 ^ 16 ≠ 0
  left : 0 < gn g 29
  pr : Pr c g
  pos : gn g 34 ≤ mk g
  s16 : gn g 35 % 16 = 0
  s1 : 16 ≤ gn g 35
  fuel : ∃ F, F + (gn g 35 - 16) / 16 = mk g + 1 ∧
    (curT c g).slotFrom F ((gn g 34 + gn g 35) &&& mk g) (gn g 35 - 16) = target c g

/-- At a group with a special byte (`.LBB275_10`, 77): R13 (ghost 34) the group, ESI (ghost 37) its
special bytes. -/
structure P77 (c : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  cp : Cp c g d (gn g 39)
  scan : ∃ lo, Scan c g lo
  nz : gn g 28 % 2 ^ 16 ≠ 0
  left : 0 < gn g 29
  pr : Pr c g
  pos : gn g 34 ≤ mk g
  msk : gn g 37 < 2 ^ 16
  hit : target c g = some ((gn g 34 + ((g 37).setWidth 32).ctz.toNat) &&& mk g)
  bits : ∀ q < 16, (gn g 37).testBit q = decide (0x80 ≤ ((curT c g).ctrl (gn g 34 + q)).toNat)

/-- At the slot (`.LBB275_12`, 83): RSI (ghost 38) the slot. -/
structure P83 (c : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  cp : Cp c g d (gn g 39)
  scan : ∃ lo, Scan c g lo
  nz : gn g 28 % 2 ^ 16 ≠ 0
  left : 0 < gn g 29
  pr : Pr c g
  slot : gn g 38 = slotOf c g

/-- After the slot's control byte (90): the scan past the bucket (EBP's lowest bit cleared, R11 one
less), the new table with the slot's byte `h2` but not yet its mirror nor its entry; RDX (ghost 41)
the hash's top bits, ghost 40 the mirror less 16. -/
structure P90 (c : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  base : Base c g d
  newt : NewT c g d
  scan : Scan c g (gn g 39 - gn g 27 + 1)
  pr : Pr c g
  slot : gn g 38 = slotOf c g
  top : gn g 41 = gn g 36 / 2 ^ 57
  mir : gn g 40 = (gn g 38 + 16 * mk g) % (mk g + 1)
  ctrl : CtrlAt d.dmem (g 24) (set1 (curT c g) (gn g 38) (h2 (gn g 36))).ctrl (mk g + 16)
  elems : ElemsAt d.dmem (g 24) (curT c g)

/-- After `fallible_with_capacity` (33): the new table empty. -/
abbrev P33 (c : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop := Cp c g d 0

/-- The scan's start (42): entries left, the new table empty. -/
structure P42 (c : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  cp : Cp c g d 0
  items : c.t.items ≠ 0

/-- The resize done (131): the new table holds every full bucket's entry. -/
abbrev P131 (c : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop := Cp c g d (c.t.mask + 1)

/-! ## The end -/

/-- **The table's end state** at `d`, the runtime at `σ'`, the table `t'` at `ctrl'`: what
`TablePost` asks of memory, the runtime and the table, but the header's words. -/
structure Fin (c : Ctx) (σ' : RtState) (L bl : List Region) (ctrl' : BitVec 64) (t' : Tab)
    (d : MachineData) : Prop where
  rt : RtNow c σ' L bl d
  live : σ'.live = block 32 ctrl' t'.mask ++ c.blk.foldl List.erase c.σ.live
  tab : RawTableAt 32 enc32 d.dmem c.hdr ctrl' t'
  rep : t'.Rep foldHash32 c.mp
  grow : 1 ≤ t'.growth
  moved : Moved c.n c.σ σ' c.m0 d c.blk (block 32 ctrl' t'.mask)
  disj : Disjoint ((c.hdr, 32) :: stackRegion c.m0 c.n :: regions 32 ctrl' t'.mask)
  blk : BlocksLive σ' d.dmem (block 32 ctrl' t'.mask)

/-- After `free` (150): the end state. -/
def P150 (c : Ctx) (_ : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ ∃ σ' L bl ctrl' t', Fin c σ' L bl ctrl' t' d

/-! ## The in-place rehash -/

/-- A control byte prepared: a full one `DELETED`, the others `EMPTY`. -/
def prep (b : UInt8) : UInt8 := if b.toNat < 0x80 then ctrlDeleted else ctrlEmpty

/-- The control bytes with those below `o` prepared. -/
def prepF (t : Tab) (o : Nat) (j : Nat) : UInt8 := if j < o then prep (t.ctrl j) else t.ctrl j

/-- **The in-place rehash's facts**: the path's condition, the runtime as at the entry, the old
table's entries kept; R14 (ghost 21) `ctrl`, R13 (ghost 42) the capacity of a table of 8 buckets or
more. -/
structure Ip (c : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  base : Base c g d
  path : c.t.items + 1 ≤ capOf c.t.mask / 2
  rt : RtNow c c.σ c.σ.live [] d
  g42 : gn g 42 = (c.t.mask + 1) / 8 * 7

/-- The preparation's groups: `⌈(mask + 1) / 16⌉`. -/
abbrev grps (c : Ctx) : Nat := (c.t.mask + 1 + 15) / 16

/-- At the preparation's two groups (`.LBB275_34`, 161): RDX (ghost 45) the offset, RSI (ghost 46)
twice the pairs left. -/
structure P161 (c : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  ip : Ip c g d
  g43 : gn g 43 = c.t.mask + 1
  g44 : gn g 44 = grps c
  off : gn g 45 % 32 = 0
  pairs : gn g 45 / 16 + gn g 46 = grps c / 2 * 2
  more : 2 ≤ gn g 46
  ctrl : CtrlAt d.dmem c.ctrl (prepF c.t (gn g 45)) (c.t.mask + 16)
  elems : LiveAt d.dmem c.ctrl c.t

/-- At the preparation's last group (`.LBB275_21`, 173). -/
structure P173 (c : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  ip : Ip c g d
  g43 : gn g 43 = c.t.mask + 1
  off : gn g 45 = 16 * (grps c - 1)
  ctrl : CtrlAt d.dmem c.ctrl (prepF c.t (gn g 45)) (c.t.mask + 16)
  elems : LiveAt d.dmem c.ctrl c.t

/-- The preparation done (`.LBB275_22`, 178). -/
structure P178 (c : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  ip : Ip c g d
  g43 : gn g 43 = c.t.mask + 1
  ctrl : CtrlAt d.dmem c.ctrl (prepF c.t (16 * grps c)) (c.t.mask + 16)
  elems : LiveAt d.dmem c.ctrl c.t

/-- **The loop's table `T` at bucket `i`**: in memory, the model's invariant, the old table's mask
and items. -/
structure Lp (c : Ctx) (T : Tab) (i : Nat) (d : MachineData) : Prop where
  ctrl : CtrlAt d.dmem c.ctrl T.ctrl (c.t.mask + 16)
  elems : LiveAt d.dmem c.ctrl T
  inv : Inv foldHash32 c.mp T i
  mask : T.mask = c.t.mask
  items : T.items = c.t.items

/-- After `memmove` (188): the table prepared. -/
structure P188 (c : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  ip : Ip c g d
  lp : Lp c c.t.prepare 0 d

/-- At bucket `i` (ghost 47, `.LBB275_23`, 264). -/
structure P264 (c : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  ip : Ip c g d
  ile : gn g 47 ≤ c.t.mask
  lp : ∃ T, Lp c T (gn g 47) d

/-- The probe in place: bucket `i`'s entry (RDI, ghost 48; R8 ghost 49 `ctrl - 32 i`), `DELETED`. -/
structure Bk (c : Ctx) (g : Nat → BitVec 64) (T : Tab) (d : MachineData) : Prop where
  ip : Ip c g d
  ile : gn g 47 ≤ c.t.mask
  lp : Lp c T (gn g 47) d
  del : T.ctrl (gn g 47) = ctrlDeleted
  g48 : g 48 = c.ctrl - BitVec.ofNat 64 (32 * (gn g 47 + 1))
  g49 : g 49 = c.ctrl - BitVec.ofNat 64 (32 * gn g 47)

/-- At a `DELETED` bucket's entry (`.LBB275_25`, 193). -/
def P193 (c : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop := ∃ T, Bk c g T d

/-- The probe's facts in place: the entry's hash (ghost 50). -/
structure PrI (c : Ctx) (g : Nat → BitVec 64) (T : Tab) : Prop where
  hash : gn g 50 = foldHash32 (T.key (gn g 47))

/-- The in-place slot search's target. -/
abbrev targetI (c : Ctx) (g : Nat → BitVec 64) (T : Tab) : Option Nat :=
  T.slotFrom (c.t.mask + 1) (gn g 50 &&& c.t.mask) 0

/-- At the probe's first group (199): R9 (ghost 51) the hash's group. -/
def P199 (c : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ T, Bk c g T d ∧ PrI c g T ∧ gn g 51 = gn g 50 &&& c.t.mask

/-- At the probe's next group (`.LBB275_27`, 239): R11 (ghost 53) the last group, RBP (ghost 52) the
stride. -/
def P239 (c : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ T, Bk c g T d ∧ PrI c g T ∧ gn g 51 = gn g 50 &&& c.t.mask ∧ gn g 53 ≤ c.t.mask ∧
    gn g 52 % 16 = 0 ∧ 16 ≤ gn g 52 ∧
    ∃ F, F + (gn g 52 - 16) / 16 = c.t.mask + 1 ∧
      T.slotFrom F ((gn g 53 + gn g 52) &&& c.t.mask) (gn g 52 - 16) = targetI c g T

/-- At a group with a special byte (`.LBB275_28`, 204): R11 (ghost 53) the group, R10 (ghost 54) its
special bytes. -/
def P204 (c : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ T, Bk c g T d ∧ PrI c g T ∧ gn g 51 = gn g 50 &&& c.t.mask ∧ gn g 53 ≤ c.t.mask ∧
    gn g 54 < 2 ^ 16 ∧
    targetI c g T = some ((gn g 53 + ((g 54).setWidth 32).ctz.toNat) &&& c.t.mask) ∧
    ∀ q < 16, (gn g 54).testBit q = decide (0x80 ≤ (T.ctrl (gn g 53 + q)).toNat)

/-- At the slot (`.LBB275_30`, 210): R10 (ghost 55) the slot. -/
def P210 (c : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ T, Bk c g T d ∧ PrI c g T ∧ gn g 51 = gn g 50 &&& c.t.mask ∧
    gn g 55 = (T.findInsertSlot (gn g 50)).getD 0

/-- The slot in the bucket's group (`.LBB275_36`, 254). -/
def P254 (c : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ T, Bk c g T d ∧ PrI c g T ∧ gn g 51 = gn g 50 &&& c.t.mask ∧
    gn g 55 = (T.findInsertSlot (gn g 50)).getD 0 ∧
    sameGroup c.t.mask (gn g 50 &&& c.t.mask) (gn g 47) (gn g 55) = true

/-- After the bucket's byte (259): `h2` there, not yet its mirror; ghost 56 the mirror less 16, RDX
(ghost 41) the hash's top bits. -/
def P259 (c : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ T, Ip c g d ∧ gn g 47 ≤ c.t.mask ∧
    CtrlAt d.dmem c.ctrl (set1 T (gn g 47) (h2 (gn g 50))).ctrl (c.t.mask + 16) ∧
    LiveAt d.dmem c.ctrl T ∧ Inv foldHash32 c.mp (T.setCtrl (gn g 47) (h2 (gn g 50))) (gn g 47 + 1) ∧
    T.mask = c.t.mask ∧ T.items = c.t.items ∧ gn g 41 = gn g 50 / 2 ^ 57 ∧
    gn g 56 = (gn g 47 + 16 * c.t.mask) % (c.t.mask + 1)

/-- After the slot's byte, the slot elsewhere (228): `h2` at the slot `ni` (ghost 55), not yet its
mirror (ghost 56 less 16); its old byte (ghost 57); RDI (ghost 48) the bucket's entry, R9 (ghost 58)
the slot's. -/
def P228 (c : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ T, Bk c g T d ∧ PrI c g T ∧ gn g 55 = (T.findInsertSlot (gn g 50)).getD 0 ∧
    sameGroup c.t.mask (gn g 50 &&& c.t.mask) (gn g 47) (gn g 55) = false ∧
    CtrlAt d.dmem c.ctrl (set1 T (gn g 55) (h2 (gn g 50))).ctrl (c.t.mask + 16) ∧
    gn g 57 = (T.ctrl (gn g 55)).toNat ∧ gn g 41 = gn g 50 / 2 ^ 57 ∧
    gn g 56 = (gn g 55 + 16 * c.t.mask) % (c.t.mask + 1) ∧
    g 58 = c.ctrl - BitVec.ofNat 64 (32 * (gn g 55 + 1))

/-- After the bucket's byte `EMPTY`, the slot `EMPTY` (280): the slot's byte and mirror `h2`, the
bucket's byte `EMPTY` but not yet its mirror (ghost 59 less 16); RDI (ghost 48) the bucket's entry,
R9 (ghost 58) the slot's. -/
def P280 (c : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ T, Ip c g d ∧ gn g 47 ≤ c.t.mask ∧ Inv foldHash32 c.mp T (gn g 47) ∧ T.mask = c.t.mask ∧
    T.items = c.t.items ∧ T.ctrl (gn g 47) = ctrlDeleted ∧ PrI c g T ∧
    gn g 55 = (T.findInsertSlot (gn g 50)).getD 0 ∧
    sameGroup c.t.mask (gn g 50 &&& c.t.mask) (gn g 47) (gn g 55) = false ∧
    T.ctrl (gn g 55) = ctrlEmpty ∧
    CtrlAt d.dmem c.ctrl (set1 (T.setCtrl (gn g 55) (h2 (gn g 50))) (gn g 47) ctrlEmpty).ctrl
      (c.t.mask + 16) ∧
    LiveAt d.dmem c.ctrl T ∧ gn g 59 = (gn g 47 + 16 * c.t.mask) % (c.t.mask + 1) ∧
    g 48 = c.ctrl - BitVec.ofNat 64 (32 * (gn g 47 + 1)) ∧
    g 58 = c.ctrl - BitVec.ofNat 64 (32 * (gn g 55 + 1))

/-- Every bucket placed (`.LBB275_38`, 284). -/
structure P284 (c : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  ip : Ip c g d
  lp : ∃ T, Lp c T (c.t.mask + 1) d

/-! ## The table of cuts -/

/-- At the entry: the runtime as the caller left it, the direction flag clear. -/
def Pe (c : Ctx) (_ : Nat → BitVec 64) (d : MachineData) : Prop :=
  RtNow c c.σ c.σ.live [] d ∧ d.df = false

/-- The cuts, by number. -/
def node : Nat → Cut2
  | 0 => entry | 1 => c33 | 2 => c42 | 3 => c54 | 4 => c61 | 5 => c73 | 6 => c103 | 7 => c77
  | 8 => c83 | 9 => c90 | 10 => c131 | 11 => c150 | 12 => c161 | 13 => c173 | 14 => c178
  | 15 => c188 | 16 => c264 | 17 => c193 | 18 => c199 | 19 => c239 | 20 => c204 | 21 => c210
  | 22 => c254 | 23 => c259 | 24 => c228 | 25 => c280 | _ => c284

/-- Each cut's facts. -/
def fact (c : Ctx) : Nat → (Nat → BitVec 64) → MachineData → Prop
  | 0 => Pe c | 1 => P33 c | 2 => P42 c | 3 => P54 c | 4 => P61 c | 5 => P73 c | 6 => P103 c
  | 7 => P77 c | 8 => P83 c | 9 => P90 c | 10 => P131 c | 11 => P150 c | 12 => P161 c
  | 13 => P173 c | 14 => P178 c | 15 => P188 c | 16 => P264 c | 17 => P193 c | 18 => P199 c
  | 19 => P239 c | 20 => P204 c | 21 => P210 c | 22 => P254 c | 23 => P259 c | 24 => P228 c
  | 25 => P280 c | _ => P284 c

/-- The block a cut's walks write: none at the entry, the new table's in the resize, the old
table's in place. -/
def heap (c : Ctx) : Nat → (Nat → BitVec 64) → BitVec 64 → Prop
  | 0 => fun _ _ ↦ False
  | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => fun g a ↦ InRange (nblk g).1 (nblk g).2 a
  | _ => fun _ a ↦ InRegions c.blk a

/-- The phases' scale. -/
abbrev TT : Nat := 2 ^ 400

/-- The number of `DELETED` control bytes among the buckets in `d`. -/
def cntDel (g : Nat → BitVec 64) (d : MachineData) : Nat :=
  ((List.range (gn g 22 + 1)).filter fun j ↦
    d.dmem.get? (g 21 + BitVec.ofNat 64 j) == some ctrlDeleted).length

/-- The in-place loop's measure at bucket `i`, with offset `o` among its steps. -/
def μI (g : Nat → BitVec 64) (d : MachineData) (o : Nat) : Nat :=
  (gn g 22 + 1 - gn g 47) * 2 ^ 140 + cntDel g d * 2 ^ 70 + o

/-- **The measure**: the phases in order; in the resize the entries left (R11) then the steps of an
entry; in place the buckets left, the `DELETED` bytes left, then the steps of a bucket. -/
def μ (_ : Ctx) : Nat → (Nat → BitVec 64) → MachineData → Nat
  | 0, _, _ => 10 * TT
  | 1, _, _ => 9 * TT
  | 2, _, _ => 8 * TT
  | 3, g, _ => gn g 29 * 2 ^ 70 + 2 ^ 66 + (2 ^ 64 - gn g 27)
  | 4, g, _ => gn g 29 * 2 ^ 70 + 2 ^ 65 + 1
  | 5, g, _ => gn g 29 * 2 ^ 70 + 2 ^ 65
  | 6, g, _ => gn g 29 * 2 ^ 70 + 3 + (2 ^ 64 - gn g 35)
  | 7, g, _ => gn g 29 * 2 ^ 70 + 2
  | 8, g, _ => gn g 29 * 2 ^ 70 + 1
  | 9, g, _ => (gn g 29 + 1) * 2 ^ 70
  | 10, _, _ => 2
  | 11, _, _ => 1
  | 12, g, _ => 7 * TT + gn g 46
  | 13, _, _ => 6 * TT + 2
  | 14, _, _ => 6 * TT + 1
  | 15, _, _ => 6 * TT
  | 16, g, d => μI g d 0 + 2 ^ 140
  | 17, g, d => μI g d (2 ^ 66)
  | 18, g, d => μI g d (2 ^ 66 - 1)
  | 19, g, d => μI g d (2 ^ 65 + (2 ^ 64 - gn g 52))
  | 20, g, d => μI g d 5
  | 21, g, d => μI g d 4
  | 22, g, d => μI g d 3
  | 23, g, d => μI g d 2
  | 24, g, d => μI g d (if gn g 57 = ctrlDeleted.toNat then 2 ^ 70 + 3 else 3)
  | 25, g, d => μI g d 2
  | _, _, _ => 0

/-- The return `LinksRehashSpec` asks for, or a stop. -/
def Q (c : Ctx) (st : MachineState) : Prop :=
  (st.pc = retOf c.m0 ∧ rspOf st.data = rspOf c.m0 + 8#64 ∧
    TablePost 32 (bytesE enc32) foldHash32 1 c.rt c.n c.σ c.ctrl c.t c.mp c.m0 st.data) ∨ AtStop st

end

@[expose] public section

/-- From cut `j` at `st`: the return, a stop, or a cut of lower measure. -/
def Goal [Host] (k : Nat) (c : Ctx) (j : Nat) (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  Eventually (step1 Host.exe) (fun st' ↦ Q c st' ∨ ∃ j' g',
    At2 k c.m0 frameSize (Out c) (heap c j') (node j') (fact c j') g' st' ∧
      μ c j' g' st'.data < μ c j g st.data) st

end

end ProverX64V3Clmul.Hash
