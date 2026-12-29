module

public import ProverX64V3Clmul.Hash.Rt
public import ProverX64V3Clmul.Hash.Model
public import ProverAsm.Runtime.Hole
public import ProverAsm.Runtime.HashTableRel

/-!
# hashbrown's `reserve_rehash` copies, x86v3clmul: what each cut carries

The function as a table of cuts (`Cfg.spec2`): `node C j` the cut, `fact c j` its facts, `heap c j`
the table block its walks write, `factW c j` its facts with its windows in live blocks, `μ c j` the measure each edge lowers.

A fact is stated of the ghosts' values, one argument each, so that an edge that keeps a ghost keeps
the facts on it by unfolding. Memory: `CtrlAt d ctrl f n`, the control bytes `f j` for `j < n` at
`ctrl`; `ElemsAt d ctrl t`, each full bucket of `t` its entry; `LiveAt d ctrl t`, each full or
`DELETED` bucket its entry (the in-place rehash moves the `DELETED` buckets' entries); `TabAt`, the
control bytes and the full buckets' entries.

Every cut has `Base`: the old table's ghosts (21, 22, 23: `ctrl`, `bucket_mask`, `items`), the
direction flag clear and the hole left alone (`HoleKept`).

The slot search for a hash `h` in a table `t`: `Look t h`, the bucket it finds before the fix-up;
`Probing t h pos st`, the group at `pos` and all before it full, `st` the next stride; `Hit t h pos M`,
the group at `pos` has the special bytes `M`, the lowest of them the search's.

The resize: `NewT`, the new table's block; `Cp ... nx`, the new table is `cur c.t mask' nx`;
`Scan c r8 bp r11 r10 lo`, the scan of the old table's group at R8 with its full buckets from `lo` on
left in EBP, R11 the entries left; `Ent`, the bucket whose entry is being placed and its hash.

The in-place rehash (`Ip`: the runtime as at the entry): the preparation (`prepF`), then `Lp c T i`,
`Inv` of the model table `T` at bucket `i`; `Bk`, bucket `i` `DELETED`.
-/

namespace ProverX64V3Clmul.Hash

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Runtime.HashTable ProverAsm.Runtime.HashTable.RawTable
open ProverAsm.Statement.TranscriptTier

@[expose] public section

/-! ## Memory -/

variable {C : Copy}

/-- The control bytes `f j`, `j < n`, at `ctrl`. -/
def CtrlAt (d : DataMem) (ctrl : BitVec 64) (f : Nat → UInt8) (n : Nat) : Prop :=
  ∀ j < n, d.get? (ctrl + BitVec.ofNat 64 j) = some (f j)

/-- Each full bucket of `t` holds its entry. -/
def ElemsAt (d : DataMem) (ctrl : BitVec 64) (t : Tab C) : Prop :=
  ∀ i ≤ t.mask, t.Full i → BytesAt d (bucketAt ctrl C.esz i) (C.enc (t.key i) (t.val i))

/-- Each full or `DELETED` bucket of `t` holds its entry. -/
def LiveAt (d : DataMem) (ctrl : BitVec 64) (t : Tab C) : Prop :=
  ∀ i ≤ t.mask, t.Live i → BytesAt d (bucketAt ctrl C.esz i) (C.enc (t.key i) (t.val i))

/-- The table `t` at `ctrl`: its control bytes and full buckets' entries. -/
def TabAt (d : DataMem) (ctrl : BitVec 64) (t : Tab C) : Prop :=
  CtrlAt d ctrl t.ctrl (t.mask + 16) ∧ ElemsAt d ctrl t

/-- The control bytes `f` with byte `j` set to `b` (and not its mirror). -/
def set1 (f : Nat → UInt8) (j : Nat) (b : UInt8) (x : Nat) : UInt8 := if x = j then b else f x

variable [Kraken.Labels]

/-- **Every cut's facts**: the old table's ghosts, the direction flag clear, the hole left alone. -/
structure Base (c : Ctx C) (x1 x2 x3 : BitVec 64) (d : MachineData) : Prop where
  ctrl : x1 = c.ctrl
  mask : x2.toNat = c.t.mask
  items : x3.toNat = c.t.items
  df : d.df = false
  hole : HoleKept c.m0 d

/-! ## The slot search -/

/-- The lowest set bit of a 32-bit value, `tzcnt`. -/
abbrev low1 (x : BitVec 64) : Nat := (x.setWidth 32).ctz.toNat

/-- The search for `h`'s insert slot, before the fix-up. -/
def Look (t : Tab C) (h : Nat) : Option Nat := t.slotFrom (t.mask + 1) (h &&& t.mask) 0

/-- The insert slot. -/
def slotOf (t : Tab C) (h : Nat) : Nat := (t.findInsertSlot h).getD 0

/-- **The search goes on**: past the group at `pos`, the next `st` away. -/
def Probing (t : Tab C) (h pos st : Nat) : Prop :=
  pos ≤ t.mask ∧ st % 16 = 0 ∧ ∃ F, F + st / 16 = t.mask + 1 ∧
    t.slotFrom F ((pos + st) &&& t.mask) st = Look t h

/-- **The search ends** in the group at `pos`, whose special bytes are the mask `M`. -/
def Hit (t : Tab C) (h pos : Nat) (M : BitVec 64) : Prop :=
  pos ≤ t.mask ∧ M.toNat < 2 ^ 16 ∧ M.toNat ≠ 0 ∧ Look t h = some ((pos + low1 M) &&& t.mask)

/-! ## The resize -/

/-- **The new table** at `nc`, of mask `nm`: a power of two of at least 4 buckets with room for the
items and one more; its block live, handed out from the entry; the old table's bytes as at the
entry. -/
structure NewT (c : Ctx C) (nc : BitVec 64) (nm : Nat) (d : MachineData) : Prop where
  pow2 : ∃ b, nm + 1 = 2 ^ b
  m3 : 3 ≤ nm
  cap : c.t.items + 1 ≤ capOf nm
  al : nc.toNat % 16 = 0
  rt : ∃ σ', RtNow c σ' c.σ.live [blkOf C.esz nc nm] d
  old : c.t.mask ≠ 0 → TabAt d.dmem c.ctrl c.t

/-- **The resize after the full buckets below `nx`**: the new table at `nc`, its `bucket_mask` `nk`
and capacity `ng`, is `cur c.t mask' nx`. -/
structure Cp (c : Ctx C) (x1 x2 x3 nc nk ng : BitVec 64) (d : MachineData) (nx : Nat) : Prop where
  base : Base c x1 x2 x3 d
  cap : ng.toNat = capOf nk.toNat
  newt : NewT c nc nk.toNat d
  tab : TabAt d.dmem nc (cur c.t nk.toNat nx)

/-- **The scan of the old table's group at R8** (its control bytes at R10): its full buckets from
byte `lo` on left in EBP's low 16 bits, R11 the entries left after the full buckets below
`R8 + lo`. -/
structure Scan (c : Ctx C) (r8 bp r11 r10 : BitVec 64) (lo : Nat) : Prop where
  al : r8.toNat % 16 = 0
  le : r8.toNat ≤ c.t.mask
  lo16 : lo ≤ 16
  r10 : r10 = c.ctrl + r8
  bits : ∀ q < 16, bp.toNat.testBit q = (decide (lo ≤ q) && decide (c.t.Full (r8.toNat + q)))
  left : r11.toNat + (done c.t (r8.toNat + lo)).length = c.t.items

/-- A scan with a full bucket left. -/
structure ScanL (c : Ctx C) (r8 bp r11 r10 : BitVec 64) : Prop where
  scan : ∃ lo, Scan c r8 bp r11 r10 lo
  nz : bp.toNat % 2 ^ 16 ≠ 0

/-- **The bucket `bk`, the scan's lowest left**, whose entry's hash is `h`. -/
structure Ent (c : Ctx C) (r8 bp bk h : BitVec 64) : Prop where
  nx : bk.toNat = r8.toNat + low1 bp
  full : c.t.Full bk.toNat
  le : bk.toNat ≤ c.t.mask
  hash : h.toNat = C.hash (c.t.key bk.toNat)

/-- At the old table's group (links' 54): the group at R8 done, entries left. -/
structure P54 (c : Ctx C) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  cp : Cp c (g 21) (g 22) (g 23) (g 24) (g 25) (g 26) d ((g 27).toNat + 16)
  scan : Scan c (g 27) (g 28) (g 29) (g 30) 16
  left : 0 < (g 29).toNat

/-- At a full bucket left in the group (links' 61). -/
structure P61 (c : Ctx C) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  cp : Cp c (g 21) (g 22) (g 23) (g 24) (g 25) (g 26) d ((g 27).toNat + low1 (g 28))
  scan : ScanL c (g 27) (g 28) (g 29) (g 30)

/-- At the probe's first group (links' 73). -/
structure P73 (c : Ctx C) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  cp : Cp c (g 21) (g 22) (g 23) (g 24) (g 25) (g 26) d (g 39).toNat
  scan : ScanL c (g 27) (g 28) (g 29) (g 30)
  ent : Ent c (g 27) (g 28) (g 39) (g 36)
  pos : (g 34).toNat = (g 36).toNat &&& (g 25).toNat

/-- At the probe's next group (links' 103): R13 (ghost 34) the last group, the stride (ghost 35) at
frame offset 16. -/
structure P103 (c : Ctx C) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  cp : Cp c (g 21) (g 22) (g 23) (g 24) (g 25) (g 26) d (g 39).toNat
  scan : ScanL c (g 27) (g 28) (g 29) (g 30)
  ent : Ent c (g 27) (g 28) (g 39) (g 36)
  prob : Probing (cur c.t (g 25).toNat (g 39).toNat) (g 36).toNat (g 34).toNat (g 35).toNat

/-- At a group with a special byte (links' 77): R13 (ghost 34) the group, ESI (ghost 37) its special
bytes. -/
structure P77 (c : Ctx C) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  cp : Cp c (g 21) (g 22) (g 23) (g 24) (g 25) (g 26) d (g 39).toNat
  scan : ScanL c (g 27) (g 28) (g 29) (g 30)
  ent : Ent c (g 27) (g 28) (g 39) (g 36)
  hit : Hit (cur c.t (g 25).toNat (g 39).toNat) (g 36).toNat (g 34).toNat (g 37)

/-- At the slot (links' 83): RSI (ghost 38) the slot. -/
structure P83 (c : Ctx C) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  cp : Cp c (g 21) (g 22) (g 23) (g 24) (g 25) (g 26) d (g 39).toNat
  scan : ScanL c (g 27) (g 28) (g 29) (g 30)
  ent : Ent c (g 27) (g 28) (g 39) (g 36)
  slot : (g 38).toNat = slotOf (cur c.t (g 25).toNat (g 39).toNat) (g 36).toNat

/-- After the slot's control byte (links' 90): the scan past the bucket `bk` (ghost 39; EBP's lowest
bit cleared, R11 one less), the new table with the slot's byte `h2` but not yet its mirror nor its
entry; RDX (ghost 41) the hash's top bits, ghost 40 the mirror less 16. -/
structure P90 (c : Ctx C) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  base : Base c (g 21) (g 22) (g 23) d
  cap : (g 26).toNat = capOf (g 25).toNat
  newt : NewT c (g 24) (g 25).toNat d
  bk : ∃ lo, Scan c (g 27) (g 28) (g 29) (g 30) lo ∧ (g 39).toNat + 1 = (g 27).toNat + lo
  full : c.t.Full (g 39).toNat
  le : (g 39).toNat ≤ c.t.mask
  hash : (g 36).toNat = C.hash (c.t.key (g 39).toNat)
  slot : (g 38).toNat = slotOf (cur c.t (g 25).toNat (g 39).toNat) (g 36).toNat
  top : (g 41).toNat = (g 36).toNat / 2 ^ 57
  mir : (g 40).toNat + 16 = mirrorPos (g 25).toNat (g 38).toNat
  ctrl : CtrlAt d.dmem (g 24) (set1 (cur c.t (g 25).toNat (g 39).toNat).ctrl (g 38).toNat
    (h2 (g 36).toNat)) ((g 25).toNat + 16)
  elems : ElemsAt d.dmem (g 24) (cur c.t (g 25).toNat (g 39).toNat)

/-- After `fallible_with_capacity` (links' 33): the new table empty. -/
def P33 (c : Ctx C) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Cp c (g 21) (g 22) (g 23) (g 24) (g 25) (g 26) d 0

/-- The scan's start (links' 42): entries left, the new table empty. -/
structure P42 (c : Ctx C) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  cp : Cp c (g 21) (g 22) (g 23) (g 24) (g 25) (g 26) d 0
  items : c.t.items ≠ 0

/-- The resize done (links' 131): the new table holds every full bucket's entry. -/
def P131 (c : Ctx C) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Cp c (g 21) (g 22) (g 23) (g 24) (g 25) (g 26) d (c.t.mask + 1)

/-! ## The end -/

/-- **The table's end state** at `d`, the runtime at `σ'`, the table `t'` at `ctrl'`: what
`TablePostRel` asks of memory, the runtime and the table. -/
structure Fin (c : Ctx C) (σ' : RtState) (L bl : List Region) (ctrl' : BitVec 64) (t' : Tab C)
    (d : MachineData) : Prop where
  rt : RtNow c σ' L bl d
  live : σ'.live.Perm (block C.esz ctrl' t'.mask ++ c.blk.foldl List.erase c.σ.live)
  tab : RawTableAt C.esz C.enc d.dmem c.hdr ctrl' t'
  rep : t'.Rep C.hash c.mp
  grow : 1 ≤ t'.growth
  moved : Moved c.n c.σ σ' c.m0 d c.blk (block C.esz ctrl' t'.mask)
  disj : Disjoint ((c.hdr, 32) :: stackRegion c.m0 c.n :: regions C.esz ctrl' t'.mask)
  blk : BlocksLive σ' d.dmem (block C.esz ctrl' t'.mask)

/-- In the resize, the walks write the new table's block. -/
def heapN (C : Copy) (g : Nat → BitVec 64) (a : BitVec 64) : Prop :=
  InRange (blkOf C.esz (g 24) (g 25).toNat).1 (blkOf C.esz (g 24) (g 25).toNat).2 a

/-- After `free` (links' 150): the end state; the new table's block was the runtime's or unmapped at the
entry. -/
def P150 (c : Ctx C) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  (∀ a, heapN C g a → Heapish c a) ∧ d.df = false ∧ HoleKept c.m0 d ∧ ∃ σ' L bl ctrl' t', Fin c σ' L bl ctrl' t' d

/-! ## The in-place rehash -/

/-- A control byte prepared: a full one `DELETED`, the others `EMPTY`. -/
def prep (b : UInt8) : UInt8 := if b.toNat < 0x80 then ctrlDeleted else ctrlEmpty

/-- The control bytes with those below `o` prepared. -/
def prepF (t : Tab C) (o : Nat) (j : Nat) : UInt8 := if j < o then prep (t.ctrl j) else t.ctrl j

/-- **The in-place rehash's facts**: the path's condition, the runtime as at the entry; R14 (ghost
21) `ctrl`, R13 (ghost 42) the capacity. -/
structure Ip (c : Ctx C) (x1 x2 x3 cp : BitVec 64) (d : MachineData) : Prop where
  base : Base c x1 x2 x3 d
  path : c.t.items + 1 ≤ capOf c.t.mask / 2
  rt : RtNow c c.σ c.σ.live [] d
  cap : cp.toNat = (c.t.mask + 1) / 8 * 7

/-- The preparation's groups: `⌈(mask + 1) / 16⌉`. -/
abbrev grps (c : Ctx C) : Nat := (c.t.mask + 1 + 15) / 16

/-- The table being prepared, the bytes below `o` done. -/
structure Prep (c : Ctx C) (d : MachineData) (o : Nat) : Prop where
  ctrl : CtrlAt d.dmem c.ctrl (prepF c.t o) (c.t.mask + 16)
  elems : ElemsAt d.dmem c.ctrl c.t

/-- At the preparation's two groups (links' 161): RDX (ghost 45) the offset, RSI (ghost 46) the
groups left of the pairs. -/
structure P161 (c : Ctx C) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  ip : Ip c (g 21) (g 22) (g 23) (g 42) d
  bk : (g 43).toNat = c.t.mask + 1
  grps : (g 44).toNat = grps c
  off : (g 45).toNat % 16 = 0
  pairs : (g 45).toNat / 16 + (g 46).toNat = Hash.grps c / 2 * 2
  even : (g 46).toNat % 2 = 0
  more : 2 ≤ (g 46).toNat
  prep : Prep c d (g 45).toNat

/-- At the preparation's last group (links' 173). -/
structure P173 (c : Ctx C) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  ip : Ip c (g 21) (g 22) (g 23) (g 42) d
  bk : (g 43).toNat = c.t.mask + 1
  off : (g 45).toNat + 16 = 16 * grps c
  prep : Prep c d (g 45).toNat

/-- The preparation done (links' 178). -/
structure P178 (c : Ctx C) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  ip : Ip c (g 21) (g 22) (g 23) (g 42) d
  bk : (g 43).toNat = c.t.mask + 1
  prep : Prep c d (16 * grps c)

/-- **The loop's table `T` at bucket `i`**: in memory, the model's invariant, the old table's mask
and items. -/
structure Lp (c : Ctx C) (T : Tab C) (i : Nat) (d : MachineData) : Prop where
  ctrl : CtrlAt d.dmem c.ctrl T.ctrl (c.t.mask + 16)
  elems : LiveAt d.dmem c.ctrl T
  inv : Inv C.hash c.mp T i
  mask : T.mask = c.t.mask
  items : T.items = c.t.items

/-- After `memmove` (links' 188): the table prepared. -/
structure P188 (c : Ctx C) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  ip : Ip c (g 21) (g 22) (g 23) (g 42) d
  lp : ∃ T, Lp c T 0 d

/-- At bucket `i` (ghost 47, links' 264). -/
structure P264 (c : Ctx C) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  ip : Ip c (g 21) (g 22) (g 23) (g 42) d
  le : (g 47).toNat ≤ c.t.mask
  lp : ∃ T, Lp c T (g 47).toNat d

/-- **Bucket `i` (RAX), `DELETED`**: RDI its entry, R8 the entry's end. -/
structure Bk (c : Ctx C) (x1 x2 x3 cp i di r8 : BitVec 64) (T : Tab C) (d : MachineData) : Prop where
  ip : Ip c x1 x2 x3 cp d
  le : i.toNat ≤ c.t.mask
  lp : Lp c T i.toNat d
  del : T.ctrl i.toNat = ctrlDeleted
  di : di = bucketAt c.ctrl C.esz i.toNat
  r8 : r8 = bucketAt c.ctrl C.esz i.toNat + BitVec.ofNat 64 C.esz

/-- At a `DELETED` bucket's entry (links' 193). -/
def P193 (c : Ctx C) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ T, Bk c (g 21) (g 22) (g 23) (g 42) (g 47) (g 48) (g 49) T d

/-- Bucket `i`'s entry's hash (RDX) and its group (R9). -/
structure HashI (c : Ctx C) (T : Tab C) (i h r9 : BitVec 64) : Prop where
  hash : h.toNat = C.hash (T.key i.toNat)
  pos : r9.toNat = h.toNat &&& c.t.mask

/-- At the probe's first group (links' 199). -/
def P199 (c : Ctx C) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ T, Bk c (g 21) (g 22) (g 23) (g 42) (g 47) (g 48) (g 49) T d ∧ HashI c T (g 47) (g 50) (g 51)

/-- At the probe's next group (links' 239): R11 (ghost 53) the last group, RBP (ghost 52) the
stride. -/
def P239 (c : Ctx C) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ T, Bk c (g 21) (g 22) (g 23) (g 42) (g 47) (g 48) (g 49) T d ∧ HashI c T (g 47) (g 50) (g 51) ∧
    Probing T (g 50).toNat (g 53).toNat (g 52).toNat

/-- At a group with a special byte (links' 204): R11 (ghost 53) the group, R10 (ghost 54) its special
bytes. -/
def P204 (c : Ctx C) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ T, Bk c (g 21) (g 22) (g 23) (g 42) (g 47) (g 48) (g 49) T d ∧ HashI c T (g 47) (g 50) (g 51) ∧
    Hit T (g 50).toNat (g 53).toNat (g 54)

/-- At the slot (links' 210): R10 (ghost 55) the slot. -/
def P210 (c : Ctx C) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ T, Bk c (g 21) (g 22) (g 23) (g 42) (g 47) (g 48) (g 49) T d ∧ HashI c T (g 47) (g 50) (g 51) ∧
    (g 55).toNat = slotOf T (g 50).toNat

/-- The slot in the bucket's group (links' 254): the bucket's own byte is set next. -/
def P254 (c : Ctx C) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ T, Bk c (g 21) (g 22) (g 23) (g 42) (g 47) (g 48) (g 49) T d ∧ HashI c T (g 47) (g 50) (g 51) ∧
    Inv C.hash c.mp (T.setCtrl (g 47).toNat (h2 (g 50).toNat)) ((g 47).toNat + 1)

/-- **A control byte set, its mirror not yet**: bucket `i` of `T` has the byte `b`, `mr` its mirror
less 16. -/
structure Half (c : Ctx C) (T : Tab C) (i : Nat) (b : UInt8) (mr : BitVec 64) (d : MachineData) :
    Prop where
  ctrl : CtrlAt d.dmem c.ctrl (set1 T.ctrl i b) (c.t.mask + 16)
  mir : mr.toNat + 16 = mirrorPos c.t.mask i
  mask : T.mask = c.t.mask
  items : T.items = c.t.items

/-- After the bucket's byte (links' 259): `h2` there, not yet its mirror (ghost 56 less 16); RDX
(ghost 41) the hash's top bits. -/
def P259 (c : Ctx C) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ T h, Ip c (g 21) (g 22) (g 23) (g 42) d ∧ (g 47).toNat ≤ c.t.mask ∧
    Half c T (g 47).toNat (h2 h) (g 56) d ∧ (g 41).toNat = h / 2 ^ 57 ∧
    LiveAt d.dmem c.ctrl T ∧ T.Live (g 47).toNat ∧
    Inv C.hash c.mp (T.setCtrl (g 47).toNat (h2 h)) ((g 47).toNat + 1)

/-- After the slot's byte, the slot `ni` elsewhere (links' 228): `h2` at `ni`, not yet its mirror
(ghost 56 less 16); its old byte (ghost 57); RDI (ghost 48) the bucket's entry, R9 (ghost 58) the
slot's. -/
def P228 (c : Ctx C) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ T h ni, Ip c (g 21) (g 22) (g 23) (g 42) d ∧ (g 47).toNat ≤ c.t.mask ∧
    T.Shape ∧ h < 2 ^ 64 ∧ T.ctrl (g 47).toNat = ctrlDeleted ∧ ni ≤ c.t.mask ∧ ni ≠ (g 47).toNat ∧
    Half c T ni (h2 h) (g 56) d ∧ (g 41).toNat = h / 2 ^ 57 ∧ LiveAt d.dmem c.ctrl T ∧
    (g 57).toNat = (T.ctrl ni).toNat ∧
    g 48 = bucketAt c.ctrl C.esz (g 47).toNat ∧ g 58 = bucketAt c.ctrl C.esz ni ∧
    g 49 = bucketAt c.ctrl C.esz (g 47).toNat + BitVec.ofNat 64 C.esz ∧
    ((T.ctrl ni = ctrlEmpty ∧ Inv C.hash c.mp
        (((T.setCtrl ni (h2 h)).setCtrl (g 47).toNat ctrlEmpty).move (g 47).toNat ni)
        ((g 47).toNat + 1)) ∨
      (T.ctrl ni = ctrlDeleted ∧
        Inv C.hash c.mp ((T.setCtrl ni (h2 h)).swap (g 47).toNat ni) (g 47).toNat ∧
        ((T.setCtrl ni (h2 h)).swap (g 47).toNat ni).ctrl (g 47).toNat = ctrlDeleted))

/-- After the bucket's byte `EMPTY`, the slot `ni` `EMPTY` before (links' 280): `T1` the table with
`ni`'s byte and mirror set; the bucket's byte `EMPTY` but not yet its mirror (ghost 59 less 16); RDI
(ghost 48) the bucket's entry, R9 (ghost 58) the slot's. -/
def P280 (c : Ctx C) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ T1 ni, Ip c (g 21) (g 22) (g 23) (g 42) d ∧ (g 47).toNat ≤ c.t.mask ∧
    T1.Shape ∧ ni ≤ c.t.mask ∧ ni ≠ (g 47).toNat ∧ Half c T1 (g 47).toNat ctrlEmpty (g 59) d ∧
    (∀ i ≤ c.t.mask, i ≠ ni → T1.Live i →
      BytesAt d.dmem (bucketAt c.ctrl C.esz i) (C.enc (T1.key i) (T1.val i))) ∧
    BytesAt d.dmem (bucketAt c.ctrl C.esz (g 47).toNat)
      (C.enc (T1.key (g 47).toNat) (T1.val (g 47).toNat)) ∧
    g 48 = bucketAt c.ctrl C.esz (g 47).toNat ∧ g 58 = bucketAt c.ctrl C.esz ni ∧
    Inv C.hash c.mp ((T1.setCtrl (g 47).toNat ctrlEmpty).move (g 47).toNat ni) ((g 47).toNat + 1)

/-- Every bucket placed (links' 284). -/
structure P284 (c : Ctx C) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  ip : Ip c (g 21) (g 22) (g 23) (g 42) d
  lp : ∃ T, Lp c T (c.t.mask + 1) d

/-! ## The table of cuts -/

/-- At the entry: the runtime as the caller left it, the direction flag clear. -/
def Pe (c : Ctx C) (_ : Nat → BitVec 64) (d : MachineData) : Prop := d = c.m0

/-- The cuts, by number. -/
def node (C : Copy) : Nat → Cut2
  | 0 => C.entry | 1 => C.c33 | 2 => C.c42 | 3 => C.c54 | 4 => C.c61 | 5 => C.c73 | 6 => C.c103
  | 7 => C.c77 | 8 => C.c83 | 9 => C.c90 | 10 => C.c131 | 11 => C.c150 | 12 => C.c161 | 13 => C.c173
  | 14 => C.c178 | 15 => C.c188 | 16 => C.c264 | 17 => C.c193 | 18 => C.c199 | 19 => C.c239
  | 20 => C.c204 | 21 => C.c210 | 22 => C.c254 | 23 => C.c259 | 24 => C.c228 | 25 => C.c280
  | _ => C.c284

/-- Each cut's facts. -/
def fact (c : Ctx C) : Nat → (Nat → BitVec 64) → MachineData → Prop
  | 0 => Pe c | 1 => P33 c | 2 => P42 c | 3 => P54 c | 4 => P61 c | 5 => P73 c | 6 => P103 c
  | 7 => P77 c | 8 => P83 c | 9 => P90 c | 10 => P131 c | 11 => P150 c | 12 => P161 c
  | 13 => P173 c | 14 => P178 c | 15 => P188 c | 16 => P264 c | 17 => P193 c | 18 => P199 c
  | 19 => P239 c | 20 => P204 c | 21 => P210 c | 22 => P254 c | 23 => P259 c | 24 => P228 c
  | 25 => P280 c | _ => P284 c

/-- A cut's windows (its regions from 5 on) lie in live blocks, in the function's outer memory or what was not mapped at the entry. -/
def AccW (c : Ctx C) (j : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∀ (r : Nat) (b : BitVec 64) (n : Nat), 5 ≤ r → ((node C j).regions g)[r]? = some (b, n) →
    (∃ σ', c.rt.Inv σ' d.dmem ∧ LiveApart σ' d.dmem ∧ ∀ i < n, InRegions σ'.live (b + BitVec.ofNat 64 i)) ∧
      ∀ i < n, Out c (b + BitVec.ofNat 64 i) ∨ c.m0.dmem.get? (b + BitVec.ofNat 64 i) = none

/-- Each cut's facts and its windows' blocks. -/
def factW (c : Ctx C) (j : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop := fact c j g d ∧ AccW c j g d

/-- In place, the walks write the old table's. -/
def heapO (c : Ctx C) (_ : Nat → BitVec 64) (a : BitVec 64) : Prop := InRegions c.blk a

/-- The block a cut's walks write: none at the entry, the new table's in the resize, the old
table's in place. -/
def heap (c : Ctx C) : Nat → (Nat → BitVec 64) → BitVec 64 → Prop
  | 0 => fun _ _ ↦ False
  | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => heapN C
  | _ => heapO c

/-- The phases' scale, above every measure inside a phase; `opaque`, so that no check unfolds the number. -/
opaque scale : { n : Nat // 2 ^ 210 ≤ n } := ⟨2 ^ 210, Nat.le_refl _⟩

/-- The phases' scale. -/
abbrev TT : Nat := scale.1

/-- The number of `DELETED` control bytes among the buckets in `d`. -/
def cntDel (g : Nat → BitVec 64) (d : MachineData) : Nat :=
  ((List.range ((g 22).toNat + 1)).filter fun j ↦
    d.dmem.get? (g 21 + BitVec.ofNat 64 j) == some ctrlDeleted).length

/-- The in-place loop's measure at bucket `i`, `n` the `DELETED` bytes left, `o` its steps. -/
def μI (m i n o : Nat) : Nat := (m + 1 - i) * 2 ^ 140 + n * 2 ^ 70 + o

/-- **The measure**: the phases in order; in the resize the entries left (R11) then the steps of an
entry; in place the buckets left, the `DELETED` bytes left, then the steps of a bucket. -/
def μ (_ : Ctx C) : Nat → (Nat → BitVec 64) → MachineData → Nat
  | 0, _, _ => 10 * TT
  | 1, _, _ => 9 * TT
  | 2, _, _ => 8 * TT
  | 3, g, _ => (g 29).toNat * 2 ^ 70 + 2 ^ 66 + (2 ^ 64 - (g 27).toNat)
  | 4, g, _ => (g 29).toNat * 2 ^ 70 + 2 ^ 65 + 1
  | 5, g, _ => (g 29).toNat * 2 ^ 70 + 2 ^ 65
  | 6, g, _ => (g 29).toNat * 2 ^ 70 + 3 + (2 ^ 64 - (g 35).toNat)
  | 7, g, _ => (g 29).toNat * 2 ^ 70 + 2
  | 8, g, _ => (g 29).toNat * 2 ^ 70 + 1
  | 9, g, _ => (g 29).toNat * 2 ^ 70 + 2 ^ 68
  | 10, _, _ => 2
  | 11, _, _ => 1
  | 12, g, _ => 7 * TT + (g 46).toNat
  | 13, _, _ => 6 * TT + 2
  | 14, _, _ => 6 * TT + 1
  | 15, _, _ => 6 * TT
  | 16, g, d => μI (g 22).toNat (g 47).toNat (cntDel g d) (2 ^ 67)
  | 17, g, d => μI (g 22).toNat (g 47).toNat (cntDel g d) (2 ^ 66)
  | 18, g, d => μI (g 22).toNat (g 47).toNat (cntDel g d) (2 ^ 66 - 1)
  | 19, g, d => μI (g 22).toNat (g 47).toNat (cntDel g d) (2 ^ 65 + (2 ^ 64 - (g 52).toNat))
  | 20, g, d => μI (g 22).toNat (g 47).toNat (cntDel g d) 5
  | 21, g, d => μI (g 22).toNat (g 47).toNat (cntDel g d) 4
  | 22, g, d => μI (g 22).toNat (g 47).toNat (cntDel g d) 3
  | 23, g, _ => μI (g 22).toNat (g 47).toNat 0 2
  | 24, g, d => μI (g 22).toNat (g 47).toNat (cntDel g d)
      (if (g 57).toNat = ctrlDeleted.toNat then 2 ^ 70 + 3 else 3)
  | 25, g, _ => μI (g 22).toNat (g 47).toNat 0 2
  | _, _, _ => 0

/-- The return the contract asks for, the hole left alone, or a stop. -/
def Q (c : Ctx C) (st : MachineState) : Prop :=
  (st.pc = retOf c.m0 ∧ rspOf st.data = rspOf c.m0 + 8#64 ∧
    TablePostRel C.esz (bytesE C.enc) C.hash 1 c.rt c.n c.σ c.ctrl c.t c.mp c.m0 st.data ∧
    HoleKept c.m0 st.data) ∨ c.Stp st

/-- From cut `j` at `st`: the return, a stop, or a cut of lower measure. -/
def Goal [Host] (k : Nat) (c : Ctx C) (j : Nat) (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  Eventually c.E.tr (fun st' ↦ Q c st' ∨ ∃ j' g',
    At2 k c.m0 frameSize (Out c) (heap c j') (node C j') (factW c j') g' st' c.rel ∧
      μ c j' g' st'.data < μ c j g st.data) st

end

end ProverX64V3Clmul.Hash
