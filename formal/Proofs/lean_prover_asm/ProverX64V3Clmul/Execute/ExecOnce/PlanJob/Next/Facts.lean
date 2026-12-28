module

public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next.Walks
public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Block

/-!
# `next` (x86-64): what each cut carries

A call of `next` (`NC`), as a function of the kit (`NC.x`): its arguments, its callees' stack `S`, its bytes `R` and `W`, the entry
state. While it holds the blocks `cur`, each cut `node j` past the entry has the facts `fact c cur j`:

- before the insert (`PhA`) memory is the entry's but for the frame, the iterator and the callees' stack, and `cur` the entry's blocks:
  the iterator (`FrontP`, `OuterP`, `HintP`), the name's hash (`LoopP`, `OddP`, `HashedP`), the probe (`ProbeP`, `HitsP`);
- in the insert (`InsS`) the state in memory is `St`: the names `vn` in the `Vec` `hn`, the table `t` at `ctrl`;
- `FoundS`: the name's number known, the state before its pops' increment.

`μ` is the measure that each edge lowers: the lists left, then within a hint the tiers `T` (the hash's bytes, the probe's groups and
matches, the insert's groups). `Goal`: from a cut the run returns (`Ret`) or reaches a cut of lower measure.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (RHint)
open ProverAsm.Model.End (StrRefAt ReadsIn)
open ProverAsm.Runtime.HashTable (RawTable RawTableAtBy ctrlEmpty)

@[expose] public section

/-! ## The call -/

/-- A call of `next`. -/
structure NC extends NextArgs where
  S : Nat
  R : BitVec 64 → Prop
  W : BitVec 64 → Prop
  m0 : MachineData

namespace NC

variable (c : NC)

/-- The iterator's address. -/
abbrev it : BitVec 64 := reg c.m0 .rdi

/-- The frame's base. -/
abbrev base : BitVec 64 := rspOf c.m0 - BitVec.ofNat 64 frameSize

/-- The hints left at the entry. -/
abbrev rem : List RHint := c.p.rem c.ls

/-- The state's blocks at the entry. -/
abbrev blocks : List Region := c.h.blocks

end NC

section
variable [Kraken.Labels]

/-- `.LCPI557_0`'s address. -/
abbrev poolAddr : BitVec 64 := (Kraken.label! nextPoolLabel).toBitVec

/-- The base regions: the frame, the iterator, the pool, `bcmp`'s GOT slot, the map's header, the names' `Vec`, the flag. -/
def baseList (c : NC) : List Region :=
  [(c.base, frameSize + 8), (c.it, 72), (poolAddr, 16), (gotAddr "bcmp", 8), (c.a.map, 32), (c.a.names, 24), (c.a.pr, 1)]

/-- **The call as a function of the kit.** -/
abbrev NC.x (c : NC) : Fun := ⟨c.S, frameSize, c.R, c.W, c.m0, baseRs, baseRo, baseList c⟩

/-- The entry's facts. -/
abbrev NC.Entry (c : NC) : Prop := NextPre (c.S + frameSize) c.toNextArgs c.R c.W c.blocks c.m0

/-- The base regions' ghosts. -/
structure BaseG (c : NC) (g : Nat → BitVec 64) : Prop where
  g17 : g 17 = c.base
  rdi : g Reg64.rdi.idx = c.it
  g18 : g 18 = poolAddr
  g19 : g 19 = gotAddr "bcmp"
  g22 : g 22 = c.a.map
  g23 : g 23 = c.a.names
  g24 : g 24 = c.a.pr

/-- The facts of every cut past the entry. -/
structure Base (c : NC) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  df : d.df = false
  bg : BaseG c g

/-- **The blocks `cur` in the function's hands**, in memory `d`: apart from its own bytes and from each other. -/
structure Held (c : NC) (cur : List Region) (d : DataMem) : Prop where
  own : c.x.Cur cur d
  pos : ∀ b ∈ cur, b.1 ≠ 0 ∧ 0 < b.2 ∧ b.1.toNat + b.2 < 2 ^ 64
  apart : cur.Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2

/-- `d'` is `d` on the function's own bytes and its blocks `cur`, but for the frame, the iterator and the callees' stack. -/
def SameBut (c : NC) (cur : List Region) (d d' : DataMem) : Prop :=
  ∀ q, c.x.Own q ∨ InWords cur q → ¬ InRange c.base (frameSize + 8) q → ¬ InRange c.it 72 q → ¬ c.x.Low q → d'.get? q = d.get? q

/-- **Before the insert.** -/
structure PhA (c : NC) (cur : List Region) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  base : Base c g d
  eq : cur = c.blocks
  same : SameBut c cur c.m0.dmem d.dmem
  held : Held c cur d.dmem

end

/-- The hash of a name's first `k` bytes: `Fold`'s steps from `0`. -/
def hashAcc (s : String) (k : Nat) : Nat :=
  (s.toUTF8.toList.take k).foldl (fun h b ↦ foldStep h b.toNat) 0

/-- A hint's address: list `i`'s hint `j`. -/
def hintAddr (hp : Nat → BitVec 64) (i j : Nat) : BitVec 64 := hp i + BitVec.ofNat 64 (40 * j)

/-- The number of hints of list `i`. -/
def lenOf (ls : List (List RHint × Nat)) (i : Nat) : Nat := (ls.getD i ([], 0)).1.length

/-! ## The iterator -/

/-- **At `.LBB557_2`**: list `i - 1`'s hints from hint `j` (cursor ghost 25, end 26), the lists'
cursor at `i` (27) and end (28); the hints left the entry's. -/
structure FrontP (c : NC) (g : Nat → BitVec 64) (i j : Nat) : Prop where
  i1 : 1 ≤ i
  ihi : i ≤ c.p.hi
  hi : c.p.hi ≤ c.ls.length
  jle : j ≤ lenOf c.ls (i - 1)
  g25 : g 25 = hintAddr c.hp (i - 1) j
  g26 : g 26 = hintAddr c.hp (i - 1) (lenOf c.ls (i - 1))
  g27 : g 27 = listAddr c.e i
  g28 : g 28 = listAddr c.e c.p.hi
  rem : (IterPos.mk i c.p.hi (some j)).rem c.ls = c.rem

/-- **At `.LBB557_3`**: the lists' cursor at `i` (27) and end (28), the front null (72); the hints
left the entry's. -/
structure OuterP (c : NC) (g : Nat → BitVec 64) (i : Nat) : Prop where
  ihi : i ≤ c.p.hi
  hi : c.p.hi ≤ c.ls.length
  g27 : g 27 = listAddr c.e i
  g28 : g 28 = listAddr c.e c.p.hi
  g72 : g 72 = 0#64
  rem : (IterPos.mk i c.p.hi none).rem c.ls = c.rem

/-- **At the hint**: hint `j` of list `i - 1`, `x` (region 7 at ghost 29), the hints' cursor past it
(30), the hints left the entry's: `x`, then those from the place past it. -/
structure HintP (c : NC) (g : Nat → BitVec 64) (i j : Nat) (x : RHint) : Prop where
  i1 : 1 ≤ i
  ihi : i ≤ c.p.hi
  hi : c.p.hi ≤ c.ls.length
  jlt : j < lenOf c.ls (i - 1)
  hx : (c.ls.getD (i - 1) ([], 0)).1[j]? = some x
  g26 : g 26 = hintAddr c.hp (i - 1) (lenOf c.ls (i - 1))
  g27 : g 27 = listAddr c.e i
  g28 : g 28 = listAddr c.e c.p.hi
  g29 : g 29 = hintAddr c.hp (i - 1) j
  g30 : g 30 = hintAddr c.hp (i - 1) (j + 1)
  rem : c.rem = x :: (IterPos.mk i c.p.hi (some (j + 1))).rem c.ls

/-- **The hint's name**: `x` pops the stream `s`, its `&str`'s pointer `q` (ghost 31) and length
(32), its bytes among the names `R`. -/
structure NameP (c : NC) (g : Nat → BitVec 64) (x : RHint) (s : String) : Prop where
  hs : x.streamName = some s
  lt : s.utf8ByteSize < 2 ^ 64
  g32 : g 32 = BitVec.ofNat 64 s.utf8ByteSize
  inR : ReadsIn c.N (g 31) s.utf8ByteSize
  bytes : BytesAt c.m0.dmem (g 31) s.toUTF8.toList
  noWrap : NoWrap (g 31) s.utf8ByteSize

section
variable [Kraken.Labels]

/-- At a hint of list `i - 1`: its place, its name. -/
def HName (c : NC) (cur : List Region) (g : Nat → BitVec 64) (d : MachineData) (s : String) : Prop :=
  PhA c cur g d ∧ ∃ i j x, HintP c g i j x ∧ NameP c g x s

end

/-! ## The hash -/

/-- **In the hash's loop over two bytes**: `k` bytes hashed (ghost 33), the cursor at byte `k`
(34), the even count left (35). -/
structure LoopP (c : NC) (g : Nat → BitVec 64) (s : String) (k : Nat) : Prop where
  even : k % 2 = 0
  lt : k + 2 ≤ s.utf8ByteSize
  g33 : g 33 = BitVec.ofNat 64 (hashAcc s k)
  g34 : g 34 = g 31 + BitVec.ofNat 64 k
  g35 : g 35 = BitVec.ofNat 64 (s.utf8ByteSize / 2 * 2 - k)

/-- **The odd byte**: all but the last of an odd count hashed. -/
structure OddP (c : NC) (g : Nat → BitVec 64) (s : String) : Prop where
  odd : s.utf8ByteSize % 2 = 1
  g33 : g 33 = BitVec.ofNat 64 (hashAcc s (s.utf8ByteSize - 1))
  g34 : g 34 = g 31 + BitVec.ofNat 64 (s.utf8ByteSize - 1)

/-- **The bytes hashed**: ghost 33 the hash of all of them xored with `0xff`, the last input. -/
def HashedP (g : Nat → BitVec 64) (s : String) : Prop :=
  g 33 = BitVec.ofNat 64 (hashAcc s s.utf8ByteSize ^^^ 0xff)

/-! ## The probe -/

/-- **The probe at group `n`** of the table at the entry: ghosts 36 the hash, 38 the control
bytes, 39 the mask, 40 the group's position (before the mask), 41 the stride `16 n`; the groups
before without `EMPTY` bytes and without the key. -/
structure ProbeP (c : NC) (g : Nat → BitVec 64) (s : String) (n : Nat) : Prop where
  g36 : g 36 = BitVec.ofNat 64 (strFoldHash s)
  g38 : g 38 = c.h.ctrl
  g39 : g 39 = BitVec.ofNat 64 c.h.t.mask
  pos : (g 40).toNat &&& c.h.t.mask = c.h.t.probeAt (strFoldHash s) n
  g41 : g 41 = BitVec.ofNat 64 (16 * n)
  g47 : g 47 = rep8bv (BitVec.ofNat 8 (HashTable.h2 (strFoldHash s)).toNat)
  nlt : n < c.h.t.mask + 1
  noEmpty : ∀ n' < n, ∀ j < 16, c.h.t.ctrl (c.h.t.probeAt (strFoldHash s) n' + j) ≠ ctrlEmpty
  noKey : ∀ n' < n, ∀ j < 16, c.h.t.Full ((c.h.t.probeAt (strFoldHash s) n' + j) &&& c.h.t.mask) →
    c.h.t.key ((c.h.t.probeAt (strFoldHash s) n' + j) &&& c.h.t.mask) ≠ s

/-- **The group's matches left** (ghost 44): its bytes `h2` (42, 43 the group's bytes, 46 its
position); those done hold other keys. -/
structure HitsP (c : NC) (g : Nat → BitVec 64) (s : String) (n : Nat) : Prop where
  g46 : g 46 = BitVec.ofNat 64 (c.h.t.probeAt (strFoldHash s) n)
  bytes : ∀ j < 16, (g (42 + j / 8)).toNat / 2 ^ (8 * (j % 8)) % 256 =
    (c.h.t.ctrl (c.h.t.probeAt (strFoldHash s) n + j)).toNat
  left : (g 44).toNat < 2 ^ 16
  nz : (g 44).toNat ≠ 0
  sub : ∀ b, (g 44).toNat.testBit b → b < 16 ∧
    c.h.t.ctrl (c.h.t.probeAt (strFoldHash s) n + b) = HashTable.h2 (strFoldHash s)
  done : ∀ b < 16, c.h.t.ctrl (c.h.t.probeAt (strFoldHash s) n + b) = HashTable.h2 (strFoldHash s) →
    ¬ (g 44).toNat.testBit b →
    c.h.t.key ((c.h.t.probeAt (strFoldHash s) n + b) &&& c.h.t.mask) ≠ s

/-- The lowest set bit of a mask. -/
def lowB (R : Nat) : Nat := (BitVec.ofNat 32 R).ctz.toNat

/-- The bucket of the lowest match left. -/
def hitB (c : NC) (g : Nat → BitVec 64) (s : String) (n : Nat) : Nat :=
  (c.h.t.probeAt (strFoldHash s) n + lowB (g 44).toNat) &&& c.h.t.mask

/-- **After `bcmp`**: EAX is `0` exactly when the lowest match left's bucket holds the key. -/
def CmpP (c : NC) (g : Nat → BitVec 64) (d : MachineData) (s : String) (n : Nat) : Prop :=
  (reg d .rax).setWidth 32 = 0#32 ↔ c.h.t.key (hitB c g s n) = s

/-! ## The state in memory -/

/-- **The names' `Vec`** in the header `hn`: the names `vn` with their pops, their strings among the hints' names, the capacity at most
`max 4 (2 len)`. -/
def VecP (c : NC) (d : DataMem) (hn : VecHdr) (vn : List (String × Nat)) : Prop :=
  VecHdrAt d c.a.names hn vn.length ∧ hn.cap.toNat ≤ max 4 (2 * vn.length) ∧
    ∀ i (hi : i < vn.length), NameIn c.N d (hn.ptr + BitVec.ofNat 64 (24 * i)) vn[i].1 ∧
      WordAt d (hn.ptr + BitVec.ofNat 64 (24 * i) + 16#64) 8 vn[i].2

section
variable [Kraken.Labels]

/-- **The task's state in memory `d`**: the names `vn` in `hn`, the table `t` at `ctrl` that holds `tm`, in the blocks `cur`; what the
function reads and the GOT slots are as at the entry. -/
structure St (c : NC) (cur : List Region) (d : DataMem) (hn : VecHdr) (vn : List (String × Nat)) (ctrl : BitVec 64)
    (t : RawTable String Nat) (tm : String → Option Nat) : Prop where
  eq : cur = hn.block 24 ++ HashTable.block 24 ctrl t.mask
  held : Held c cur d
  reads : ∀ q, c.R q ∨ HeapGot q → d.get? q = c.m0.dmem.get? q
  flag : WordAt d c.a.pr 1 c.printing.toNat
  vec : VecP c d hn vn
  tbl : RawTableAtBy 24 (strEntryIn c.N) d c.a.map ctrl t
  rep : t.Rep strFoldHash tm
  noDel : NoDeleted t
  empty : t.mask = 0 → ctrl = c.h.ctrl ∧ c.h.t.mask = 0

/-- **In the insert** of the hint's name `s`, which was no name so far (its hash in ghost 36). -/
structure InsS (c : NC) (cur : List Region) (g : Nat → BitVec 64) (d : MachineData) (s : String) (hn : VecHdr)
    (vn : List (String × Nat)) (ctrl : BitVec 64) (t : RawTable String Nat) : Prop where
  base : Base c g d
  hint : ∃ i j x, HintP c g i j x ∧ NameP c g x s
  g36 : g 36 = BitVec.ofNat 64 (strFoldHash s)
  absent : nameMap c.names s = none
  st : St c cur d.dmem hn vn ctrl t (nameMap c.names)
  room : 1 ≤ t.growth

/-- **After `reserve_rehash`**: the names the entry's, the table with room for one more. -/
def PreP (c : NC) (cur : List Region) (g : Nat → BitVec 64) (d : MachineData) (s : String) : Prop :=
  ∃ hn ctrl t, InsS c cur g d s hn c.names ctrl t

/-- **The names full** (`.LBB557_32`): ghost 49 the names' length, their `Vec`'s capacity. -/
def FullP (c : NC) (cur : List Region) (g : Nat → BitVec 64) (d : MachineData) (s : String) : Prop :=
  ∃ hn ctrl t, InsS c cur g d s hn c.names ctrl t ∧ c.names.length = hn.cap.toNat ∧ g 49 = BitVec.ofNat 64 c.names.length

/-- **At the push** (`.LBB557_33`): the names' `Vec` with room, ghost 49 its length. -/
def PushP (c : NC) (cur : List Region) (g : Nat → BitVec 64) (d : MachineData) (s : String) : Prop :=
  ∃ hn ctrl t, InsS c cur g d s hn c.names ctrl t ∧ c.names.length < hn.cap.toNat ∧ g 49 = BitVec.ofNat 64 c.names.length

/-- **Pushed**: the name pushed with no pops; ghost 49 the old length. -/
def PushedP (c : NC) (cur : List Region) (g : Nat → BitVec 64) (d : MachineData) (s : String)
    (more : RawTable String Nat → BitVec 64 → Prop) : Prop :=
  ∃ hn ctrl t, InsS c cur g d s hn (c.names ++ [(s, 0)]) ctrl t ∧ g 49 = BitVec.ofNat 64 c.names.length ∧ more t ctrl

/-- The table's control bytes and mask in ghosts 38 and 39. -/
def TblG (g : Nat → BitVec 64) (t : RawTable String Nat) (ctrl : BitVec 64) : Prop :=
  g 38 = ctrl ∧ g 39 = BitVec.ofNat 64 t.mask

/-- **The insert's probe at group `n ≥ 1`**: ghost 50 group `n - 1`'s position, 51 the stride
`16 n`; no special byte in the groups before. -/
def SlotNextG (g : Nat → BitVec 64) (s : String) (t : RawTable String Nat) (ctrl : BitVec 64)
    (n : Nat) : Prop :=
  TblG g t ctrl ∧ 1 ≤ n ∧ n < t.mask + 1 ∧ g 50 = BitVec.ofNat 64 (t.probeAt (strFoldHash s) (n - 1)) ∧
    g 51 = BitVec.ofNat 64 (16 * n) ∧ ∀ n' < n, t.firstSpecial (t.probeAt (strFoldHash s) n') = none

/-- **A group of the insert's probe with special bytes** (ghost 52, at the masked position 50):
group `n`, none in the groups before. -/
def SlotHitG (g : Nat → BitVec 64) (s : String) (t : RawTable String Nat) (ctrl : BitVec 64)
    (n : Nat) : Prop :=
  TblG g t ctrl ∧ n < t.mask + 1 ∧ g 50 = BitVec.ofNat 64 (t.probeAt (strFoldHash s) n) ∧
    (g 52).toNat < 2 ^ 16 ∧ 0 < (g 52).toNat ∧
    (∀ b < 16, (g 52).toNat.testBit b ↔ 0x80 ≤ (t.ctrl (t.probeAt (strFoldHash s) n + b)).toNat) ∧
    ∀ n' < n, t.firstSpecial (t.probeAt (strFoldHash s) n') = none

/-- **The insert slot before the fix-up** (`slotFrom`), full: the fix-up's group. -/
def FixG (g : Nat → BitVec 64) (s : String) (t : RawTable String Nat) (ctrl : BitVec 64) : Prop :=
  TblG g t ctrl ∧ ∃ i, t.slotFrom (t.mask + 1) (strFoldHash s &&& t.mask) 0 = some i ∧ t.Full i

/-- **The fix-up's slot** (ghost 55): the insert slot. -/
def FixByteG (g : Nat → BitVec 64) (s : String) (t : RawTable String Nat) (ctrl : BitVec 64) : Prop :=
  TblG g t ctrl ∧ t.findInsertSlot (strFoldHash s) = some (g 55).toNat

/-- **The insert slot** (ghost 53) and its old control byte (54). -/
def StoreG (g : Nat → BitVec 64) (s : String) (t : RawTable String Nat) (ctrl : BitVec 64) : Prop :=
  TblG g t ctrl ∧ t.findInsertSlot (strFoldHash s) = some (g 53).toNat ∧
    g 54 = BitVec.ofNat 64 (t.ctrl (g 53).toNat).toNat

/-- **The slot's byte stored**: memory is the insert's (`d0`) but for it, the key's `h2`; ghost 54 its old byte. -/
def MirrorP (c : NC) (cur : List Region) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ s hn ctrl t d0, InsS c cur g { d with dmem := d0 } s hn (c.names ++ [(s, 0)]) ctrl t ∧
    g 49 = BitVec.ofNat 64 c.names.length ∧ StoreG g s t ctrl ∧
    d.dmem.get? (ctrl + g 53) = some (HashTable.h2 (strFoldHash s)) ∧
    (∀ q, c.x.Own q ∨ InWords cur q → q ≠ ctrl + g 53 → ¬ InRange c.base (frameSize + 8) q → ¬ InRange c.it 72 q → ¬ c.x.Low q →
      d.dmem.get? q = d0.get? q) ∧ Held c cur d.dmem

/-- **The name found** (ghost 48 its index): the state before its pops' increment, the names `vn` in `hn` and the table holding them; the
hint's numbering is the names with that index's pops one more. -/
structure FoundS (c : NC) (cur : List Region) (g : Nat → BitVec 64) (d : MachineData) (hn : VecHdr) (vn : List (String × Nat))
    (ctrl : BitVec 64) (t : RawTable String Nat) : Prop where
  base : Base c g d
  hint : ∃ i j x, HintP c g i j x ∧ numberOne c.names c.printing x =
      ((vn.modify (g 48).toNat (fun q ↦ (q.1, q.2 + 1)), c.printing), (g 48).toNat)
  idx : (g 48).toNat < vn.length
  pops : ∀ x ∈ vn, x.2 + 1 < 2 ^ 64
  st : St c cur d.dmem hn vn ctrl t (nameMap vn)

/-! ## The cuts -/

/-- At the entry: the entry's state. -/
def Pe0 (c : NC) (cur : List Region) (_ : Nat → BitVec 64) (d : MachineData) : Prop := d = c.m0 ∧ cur = c.blocks

/-- The cuts, by number. -/
def node : Nat → Cut2
  | 0 => entry
  | 1 => front
  | 2 => outer
  | 3 => list
  | 4 => hint
  | 5 => hashLoop
  | 6 => hashOdd
  | 7 => hashed
  | 8 => group
  | 9 => group0
  | 10 => hits
  | 11 => compared
  | 12 => found
  | 13 => absent
  | 14 => rehashed
  | 15 => grown
  | 16 => push
  | 17 => slot0
  | 18 => slotNext
  | 19 => slotHit
  | 20 => fixup
  | 21 => fixByte
  | 22 => store
  | 23 => mirror
  | _ => growCall

/-- Each cut's facts, while the function holds the blocks `cur`. -/
def fact (c : NC) (cur : List Region) : Nat → (Nat → BitVec 64) → MachineData → Prop
  | 0 => Pe0 c cur
  | 1 => fun g d ↦ PhA c cur g d ∧ ∃ i j, FrontP c g i j
  | 2 => fun g d ↦ PhA c cur g d ∧ ∃ i, OuterP c g i
  | 3 => fun g d ↦ PhA c cur g d ∧ ∃ i, OuterP c g i ∧ i < c.p.hi
  | 4 => fun g d ↦ PhA c cur g d ∧ ∃ i j x, HintP c g i j x
  | 5 => fun g d ↦ ∃ s k, HName c cur g d s ∧ LoopP c g s k
  | 6 => fun g d ↦ ∃ s, HName c cur g d s ∧ OddP c g s
  | 7 => fun g d ↦ ∃ s, HName c cur g d s ∧ HashedP g s
  | 8 => fun g d ↦ ∃ s n, HName c cur g d s ∧ ProbeP c g s n ∧ c.h.t.mask ≠ 0
  | 9 => fun g d ↦ ∃ s n, HName c cur g d s ∧ ProbeP c g s n ∧ c.h.t.mask = 0
  | 10 => fun g d ↦ ∃ s n, HName c cur g d s ∧ ProbeP c g s n ∧ c.h.t.mask ≠ 0 ∧ HitsP c g s n
  | 11 => fun g d ↦ ∃ s n, HName c cur g d s ∧ ProbeP c g s n ∧ c.h.t.mask ≠ 0 ∧ HitsP c g s n ∧ CmpP c g d s n
  | 12 => fun g d ↦ ∃ hn vn ctrl t, FoundS c cur g d hn vn ctrl t
  | 13 => fun g d ↦ ∃ s, HName c cur g d s ∧ g 36 = BitVec.ofNat 64 (strFoldHash s) ∧ nameMap c.names s = none
  | 14 => fun g d ↦ ∃ s, PreP c cur g d s
  | 15 => fun g d ↦ ∃ s, PushP c cur g d s
  | 16 => fun g d ↦ ∃ s, PushP c cur g d s
  | 17 => fun g d ↦ ∃ s, PushedP c cur g d s fun _ _ ↦ True
  | 18 => fun g d ↦ ∃ s n, PushedP c cur g d s fun t ctrl ↦ SlotNextG g s t ctrl n
  | 19 => fun g d ↦ ∃ s n, PushedP c cur g d s fun t ctrl ↦ SlotHitG g s t ctrl n
  | 20 => fun g d ↦ ∃ s, PushedP c cur g d s (FixG g s)
  | 21 => fun g d ↦ ∃ s, PushedP c cur g d s (FixByteG g s)
  | 22 => fun g d ↦ ∃ s, PushedP c cur g d s (StoreG g s)
  | 23 => MirrorP c cur
  | _ => fun g d ↦ ∃ s, FullP c cur g d s

/-- A hint's weight. -/
abbrev W : Nat := 2 ^ 110

/-- A tier's weight within a hint. -/
abbrev T : Nat := 2 ^ 100

/-- The lists left, from the lists' cursor (ghost 27) and the end (28). -/
def listsLeft (g : Nat → BitVec 64) : Nat := (g 28 - g 27).toNat / 32

/-- The probe's group `n` (stride ghost 41)'s weight. -/
def grpW (g : Nat → BitVec 64) : Nat := (2 ^ 64 - (g 41).toNat / 16) * 2 ^ 20

/-- The measure. -/
def μ : Nat → (Nat → BitVec 64) → MachineData → Nat
  | 0, _, _ => W * (2 * 2 ^ 64 + 4)
  | 1, g, _ => W * (2 * listsLeft g + 1) + 9 * T
  | 2, g, _ => W * (2 * listsLeft g + 1)
  | 3, g, _ => W * (2 * listsLeft g)
  | 4, _, _ => 8 * T
  | 5, g, _ => 7 * T + (g 35).toNat + 2
  | 6, _, _ => 7 * T + 1
  | 7, _, _ => 7 * T
  | 8, g, _ => 5 * T + grpW g + 2 ^ 19
  | 9, g, _ => 5 * T + grpW g + 2 ^ 19
  | 10, g, _ => 5 * T + grpW g + 2 * ((g 44).toNat % 2 ^ 17) + 2
  | 11, g, _ => 5 * T + grpW g + 2 * ((g 44).toNat % 2 ^ 17) + 1
  | 12, _, _ => 0
  | 13, _, _ => 4 * T + 4
  | 14, _, _ => 4 * T + 3
  | 15, _, _ => 4 * T + 1
  | 16, _, _ => 4 * T
  | 17, _, _ => 3 * T + 2 ^ 67
  | 18, g, _ => 3 * T + (2 ^ 64 - (g 51).toNat / 16) * 4 + 2
  | 19, _, _ => 3 * T
  | 20, _, _ => 2 * T + 2
  | 21, _, _ => 2 * T + 1
  | 22, _, _ => 2 * T
  | 23, _, _ => T
  | _, _, _ => 4 * T + 2

/-- **`next` has returned** with the blocks `cur`. -/
def Ret (c : NC) (cur : List Region) (st : MachineState) : Prop :=
  st.pc = retOf c.m0 ∧ rspOf st.data = rspOf c.m0 + 8#64 ∧ (∀ r, calleeSaved r = true → st.data.regs.get64 r = c.m0.regs.get64 r) ∧
    NextPost c.toNextArgs c.m0 cur st.data

end

/-- From cut `j` at `st`, inside a segment: the return, or a cut of lower measure. -/
def Goal [Host] (rt : Runtime) (k : Nat) (c : NC) (cur : List Region) (j : Nat) (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  Eventually (c.x.tr rt cur) (fun st' ↦ Ret c cur st' ∨ ∃ j' g', c.x.At k cur (node j') (fact c cur j') g' st' ∧
    μ j' g' st'.data < μ j g st.data) st

end

end ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next
