module

public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next.Walks
public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Kit.Call
public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Model
public import ProverAsm.Runtime.HashTableInsert

/-!
# `next` (x86-64): what each cut carries

A call of `next` (`NC`): the runtime, its callees' stack `S`, the runtime's state, the hints' names
`R` and what the function reads `rd`, the lists, the captures `a`, the iterator's place `p`, the
state `(names, printing)` in its heap `h`, the entry state. Its outer memory (`Kit.Out` of `NC.call`)
holds the state's blocks, which `reserve_rehash` and `grow_one` may move.

Every cut past the entry has `Base`: the direction flag clear, ghosts 22 to 24 the captures.
Before the insert (`PhA`) memory is the entry's but for the frame, the iterator and the callees'
stack, and the runtime at the entry's state with the state's blocks current.

- the iterator (`FrontP`, `OuterP`, `HintP`): the place in the lists, its hints left as the entry's;
- the name's hash (`HashP`): the hint's name `s`, `k` of its bytes hashed (`hashAcc`);
- the probe (`ProbeP`, `HitsP`): `find` along the probe sequence of `strFoldHash s`, the groups
  before without the key;
- the insert (`InsP`, the table `t` after `reserve_rehash` holding the names, room for one more,
  the name pushed; `SlotP`, `StoreP`): `find_insert_slot` and `setSlot`.

`Goal c j g st`: from cut `j` the run returns as `NextPost` says, reaches an allocation failure, or
reaches a cut of lower measure.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (RHint)
open ProverAsm.Model.End (StrRefAt ReadsIn)
open ProverAsm.Runtime.HashTable (RawTable RawTableAtBy ctrlEmpty)
open ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Kit (RtNow)

@[expose] public section

/-- A call of `next`. -/
structure NC where
  rt : Runtime
  S : Nat
  σ : RtState
  R : BitVec 64 → Prop
  rd : BitVec 64 → Prop
  e : PlanEnv
  ls : List (List RHint × Nat)
  hp : Nat → BitVec 64
  a : NumHdr
  p : IterPos
  h : NumHeap
  names : List (String × Nat)
  printing : Bool
  m0 : MachineData

namespace NC

variable (c : NC)

/-- The call for the kit: the frame of `nextFrame` bytes, the state's blocks the old ones. -/
def call : Kit.Call := ⟨c.rt, c.S, nextFrame, c.σ, c.m0, c.h.blocks⟩

/-- The iterator's address. -/
abbrev it : BitVec 64 := reg c.m0 .rdi

/-- The frame's base. -/
abbrev base : BitVec 64 := rspOf c.m0 - BitVec.ofNat 64 frameSize

/-- The entry's facts. -/
abbrev Entry [Kraken.Labels] : Prop :=
  NextPre c.rt c.S c.σ c.R c.rd c.e c.ls c.hp c.a c.p c.h c.names c.printing c.m0

/-- The hints left at the entry. -/
abbrev rem : List RHint := c.p.rem c.ls

/-- The key's hash. -/
abbrev hash (s : String) : Nat := strFoldHash s

end NC

/-- The hash of a name's first `k` bytes: `Fold`'s steps from `0`. -/
def hashAcc (s : String) (k : Nat) : Nat :=
  (s.toUTF8.toList.take k).foldl (fun h b ↦ foldStep h b.toNat) 0

/-- A hint's address: list `i`'s hint `j`. -/
def hintAddr (hp : Nat → BitVec 64) (i j : Nat) : BitVec 64 := hp i + BitVec.ofNat 64 (40 * j)

/-- The number of hints of list `i`. -/
def lenOf (ls : List (List RHint × Nat)) (i : Nat) : Nat := (ls.getD i ([], 0)).1.length

variable [Kraken.Labels]

/-- The facts of every cut past the entry. -/
structure Base (c : NC) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  df : d.df = false
  g22 : g 22 = c.a.map
  g23 : g 23 = c.a.names
  g24 : g 24 = c.a.pr

/-- The callees' stack: the `S` bytes below the frame. -/
def Low (c : NC) (x : BitVec 64) : Prop :=
  InRange (rspOf c.m0 - BitVec.ofNat 64 (c.S + nextFrame)) c.S x

/-- **Before the insert**: memory the entry's but for the frame, the iterator and the callees'
stack; the runtime at the entry's state, the state's blocks current. -/
structure PhA (c : NC) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  base : Base c g d
  same : ∀ x, ¬ InRange c.base (frameSize + 8) x → ¬ InRange c.it 72 x → ¬ Low c x →
    d.dmem.get? x = c.m0.dmem.get? x
  rt : RtNow c.call c.σ c.h.blocks d
  hole : HoleKept c.m0 d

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
  g32 : g 32 = BitVec.ofNat 64 s.utf8ByteSize
  inR : ReadsIn c.R (g 31) s.utf8ByteSize
  bytes : BytesAt c.m0.dmem (g 31) s.toUTF8.toList
  noWrap : NoWrap (g 31) s.utf8ByteSize

/-- At a hint of list `i - 1`: its place, its name. -/
def HName (c : NC) (g : Nat → BitVec 64) (d : MachineData) (s : String) : Prop :=
  PhA c g d ∧ ∃ i j x, HintP c g i j x ∧ NameP c g x s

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
  g47 : g 47 = rep8bv (BitVec.ofNat 8 (HashTable.h2 (strFoldHash s)).toNat)
  left : (g 44).toNat < 2 ^ 16
  sub : ∀ b, (g 44).toNat.testBit b → b < 16 ∧
    c.h.t.ctrl (c.h.t.probeAt (strFoldHash s) n + b) = HashTable.h2 (strFoldHash s)
  done : ∀ b < 16, c.h.t.ctrl (c.h.t.probeAt (strFoldHash s) n + b) = HashTable.h2 (strFoldHash s) →
    ¬ (g 44).toNat.testBit b →
    c.h.t.key ((c.h.t.probeAt (strFoldHash s) n + b) &&& c.h.t.mask) ≠ s

/-! ## The insert -/

/-- **The names' `Vec`** at `d` in the header `hn`: the names `vn` with their pops, their strings
among the hints' names, the capacity at most `max 4 (2 len)`. -/
def VecP (c : NC) (d : MachineData) (hn : VecHdr) (vn : List (String × Nat)) : Prop :=
  VecHdrAt d.dmem c.a.names hn vn.length ∧ hn.cap.toNat ≤ max 4 (2 * vn.length) ∧
    ∀ i (hi : i < vn.length), NameIn c.R d.dmem (hn.ptr + BitVec.ofNat 64 (24 * i)) vn[i].1 ∧
      WordAt d.dmem (hn.ptr + BitVec.ofNat 64 (24 * i) + 16#64) 8 vn[i].2

/-- **The map** at `d`: the table `t` at `ctrl` holding `tm`, each key's string among the hints'
names. -/
def TblP (c : NC) (d : MachineData) (ctrl : BitVec 64) (t : RawTable String Nat)
    (tm : String → Option Nat) : Prop :=
  RawTableAtBy 24 (strEntryIn c.R) d.dmem c.a.map ctrl t ∧ t.Rep strFoldHash tm

/-- **In the insert**: the hint's name `s` hashed (ghost 36), not a name so far; memory the
entry's on what the function reads, the flag; the names `vn` in `hn`, the table `t` at `ctrl`
holding the names so far; the runtime at `σ'`, the state's blocks those of `hn` and the table. -/
structure InsS (c : NC) (g : Nat → BitVec 64) (d : MachineData) (s : String) (σ' : RtState)
    (hn : VecHdr) (vn : List (String × Nat)) (ctrl : BitVec 64) (t : RawTable String Nat) : Prop where
  base : Base c g d
  hint : ∃ i j x, HintP c g i j x ∧ NameP c g x s
  g36 : g 36 = BitVec.ofNat 64 (strFoldHash s)
  absent : nameMap c.names s = none
  reads : ∀ x, c.rd x → d.dmem.get? x = c.m0.dmem.get? x
  flag : WordAt d.dmem c.a.pr 1 c.printing.toNat
  vec : VecP c d hn vn
  tbl : TblP c d ctrl t (nameMap c.names)
  rt : RtNow c.call σ' (hn.block 24 ++ HashTable.block 24 ctrl t.mask) d
  hole : HoleKept c.m0 d

/-- **Before the push**: the names the entry's, the table with room for one more. -/
def PreP (c : NC) (g : Nat → BitVec 64) (d : MachineData) (s : String) : Prop :=
  ∃ σ' hn ctrl t, InsS c g d s σ' hn c.names ctrl t ∧ 1 ≤ t.growth

/-- **The names full** (`.LBB557_32`): the table with room for one more, ghost 49 the names'
length, their `Vec`'s capacity. -/
def FullP (c : NC) (g : Nat → BitVec 64) (d : MachineData) (s : String) : Prop :=
  ∃ σ' hn ctrl t, InsS c g d s σ' hn c.names ctrl t ∧ 1 ≤ t.growth ∧
    c.names.length = hn.cap.toNat ∧ g 49 = BitVec.ofNat 64 c.names.length

/-- **At the push** (`.LBB557_33`): the names' `Vec` with room, ghost 49 its length. -/
def PushP (c : NC) (g : Nat → BitVec 64) (d : MachineData) (s : String) : Prop :=
  ∃ σ' hn ctrl t, InsS c g d s σ' hn c.names ctrl t ∧ 1 ≤ t.growth ∧
    c.names.length < hn.cap.toNat ∧ g 49 = BitVec.ofNat 64 c.names.length

/-- **Pushed**: the name pushed with no pops; ghost 49 the old length, 38 and 39 the table's
control bytes and mask when known. -/
def PushedP (c : NC) (g : Nat → BitVec 64) (d : MachineData) (s : String)
    (more : RawTable String Nat → BitVec 64 → Prop) : Prop :=
  ∃ σ' hn ctrl t, InsS c g d s σ' hn (c.names ++ [(s, 0)]) ctrl t ∧ 1 ≤ t.growth ∧
    g 49 = BitVec.ofNat 64 c.names.length ∧ more t ctrl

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

end

end ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next
