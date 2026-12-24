module

public import ProverX64V3Clmul.Execute.ExecOnce.Callees
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecutePlanNext

/-!
# `Plan::new`'s numbering iterator: `next`'s contract

`<Map<FlatMap<slice::Iter<(&[RHint], u32)>, …>, …> as Iterator>::next`, ingested as
`ProverX64V3Clmul.Execute.ExecutePlanNext`: the iterator `Plan::new::{closure#0}` collects into a
task's `Vec<u32>`. Its 72 bytes at RDI (`IterAt`): the closure's captures (the task's
`FastMap<&str, u32>`, its names' `Vec<(&str, usize)>`, its `printing` flag), the lists' slice
iterator, the current list's hints' iterator (`front`, null for none) and `back` (null: the code
never fills it). The hints left are `rem` (`IterPos.rem`).

`next` takes the next hint: a witness hint's stream name found in the `FastMap` or, new, pushed to
the names (`grow_one` when full) and inserted (`reserve_rehash` when no room is left); its pops
counted; the name's number returned in EDX (`Some`, EAX `1`). Another hint sets `printing` if it
prints and returns `u32::MAX`. Without hints left it returns `None` (EAX `0`).

The task's state in memory is `NumAt`: the names (`numberTask`'s first component so far) with
their pops in the names' `Vec`, the `FastMap` holding each name's index (`nameMap`), the flag. A
name's `&str` points into the hints' names `R` (`strEntryIn`), which the function never writes.

Callees (hypotheses): `bcmp` (`BcmpSpec`), the names' `reserve_rehash` (`StrRehashSpec`), the
names' `grow_one` (`GrowOneSpecForAlloc`, a TEMPORARY local form of lane A's AllocForms contract).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.PlanJob

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverAsm.Model.Execute (RHint numberStep numberTask noMark)
open ProverAsm.Model.End (StrRefAt ReadsIn)
open ProverAsm.Runtime.HashTable (RawTable RawTableAtBy)

@[expose] public section

/-! ## `grow_one` in the `SpecOrAlloc` form -/

-- TEMPORARY: AllocForms' GrowOne SpecOrAlloc (lane A's `Statement/RawVecAlloc.lean`, a-allocforms
-- 75756f5a7a). This base's `GrownPost` predates its `HoleKept` conjunct (a-finishgrow-al df26e6f992),
-- so the post adds it here. Replace `minCap`, `GrowOnePreForAlloc` and `GrowOneSpecForAlloc` by lane
-- A's on arrival, and drop the added `HoleKept`.
/-- `RawVec`'s smallest nonzero capacity for elements of `size` bytes (`MIN_NON_ZERO_CAP`). -/
def minCap (size : Nat) : Nat := if size = 1 then 8 else if size ≤ 1024 then 4 else 1

-- TEMPORARY: AllocForms' GrowOne SpecOrAlloc.
/-- `grow_one`'s precondition with `Layout::array`'s bound: the new capacity's bytes plus the
alignment at most `2 ^ 63`. -/
def GrowOnePreForAlloc [Kraken.Labels] (size align : Nat) (rt : Runtime) (S : Nat) (σ : RtState)
    (h : VecHdr) (m : MachineData) : Prop :=
  GrowOnePreFor size rt S σ h m ∧ max (2 * h.cap.toNat) (minCap size) * size + align ≤ 2 ^ 63

-- TEMPORARY: AllocForms' GrowOne SpecOrAlloc.
/-- **`grow_one`'s contract whose only stops are allocation failures.** -/
def GrowOneSpecForAlloc [Host] (sym : Label) (size align : Nat) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ h, ProverX64V3Clmul.Shim.SpecOrAlloc (Kraken.label! sym)
    (GrowOnePreForAlloc size align rt S σ h)
    (fun m m' ↦ GrowOnePostFor size align rt S σ h m m' ∧ HoleKept m m')

/-! ## The task's numbering state -/

/-- The names' map: a name to its first index. -/
def nameMap (names : List (String × Nat)) (k : String) : Option Nat :=
  if names.findIdx (·.1 == k) < names.length then some (names.findIdx (·.1 == k)) else none

/-- A name's `&str` at `a` whose bytes are among `R`. -/
def NameIn (R : BitVec 64 → Prop) (d : DataMem) (a : BitVec 64) (s : String) : Prop :=
  StrRefAt d a s ∧ ∃ p : BitVec 64, WordAt d a 8 p.toNat ∧ ReadsIn R p s.utf8ByteSize

/-- The task's state's addresses: its `FastMap`'s header (32 bytes), its names' `Vec` (24), its
flag (1). -/
structure NumHdr where
  map : BitVec 64
  names : BitVec 64
  pr : BitVec 64

/-- The task's state's heap: the names' `Vec` and the `FastMap`'s control bytes and table. -/
structure NumHeap where
  hn : VecHdr
  ctrl : BitVec 64
  t : RawTable String Nat

/-- The blocks the state owns: the names' and the `FastMap`'s. -/
def NumHeap.blocks (h : NumHeap) : List Region :=
  h.hn.block 24 ++ HashTable.block 24 h.ctrl h.t.mask

/-- **The task's numbering state in memory**: the names `names` with their pops in the names'
`Vec` (its capacity at most `max 4 (2 len)`), the `FastMap` holding `nameMap names` without a
`DELETED` control byte (`NoDeleted`: `next` only inserts), the flag `printing`; their blocks live. -/
def NumAt (R : BitVec 64 → Prop) (σ : RtState) (d : DataMem) (a : NumHdr) (h : NumHeap)
    (names : List (String × Nat)) (printing : Bool) : Prop :=
  VecHdrAt d a.names h.hn names.length ∧ h.hn.cap.toNat ≤ max 4 (2 * names.length) ∧
    (∀ i (hi : i < names.length), NameIn R d (h.hn.ptr + BitVec.ofNat 64 (24 * i)) names[i].1 ∧
      WordAt d (h.hn.ptr + BitVec.ofNat 64 (24 * i) + 16#64) 8 names[i].2) ∧
    RawTableAtBy 24 (strEntryIn R) d a.map h.ctrl h.t ∧ h.t.Rep strFoldHash (nameMap names) ∧
    WordAt d a.pr 1 printing.toNat ∧ NoDeleted h.t ∧ BlocksLive σ d h.blocks

/-! ## The iterator -/

/-- The iterator's place: the next list `i`, the lists' end `hi`, the current list's next hint
(`front`, in list `i - 1`). -/
structure IterPos where
  i : Nat
  hi : Nat
  front : Option Nat

/-- The hints left. -/
def IterPos.rem (ls : List (List RHint × Nat)) (p : IterPos) : List RHint :=
  (match p.front with
    | none => []
    | some j => ((ls.getD (p.i - 1) ([], 0)).1).drop j) ++
  ((ls.drop p.i).take (p.hi - p.i)).flatMap (·.1)

/-- The address of list `i`'s 32 bytes. -/
def listAddr (e : PlanEnv) (i : Nat) : BitVec 64 := e.lists + BitVec.ofNat 64 (32 * i)

/-- **The iterator's 72 bytes at `it`**: the captures `a`, the lists' iterator `[i, hi)`, the
current list's hints' iterator from hint `j` of list `i - 1` (or null), `back` null. -/
def IterAt (d : DataMem) (it : BitVec 64) (a : NumHdr) (e : PlanEnv)
    (ls : List (List RHint × Nat)) (hp : Nat → BitVec 64) (p : IterPos) : Prop :=
  Mapped d it 72 ∧ WordAt d it 8 a.map.toNat ∧ WordAt d (it + 8#64) 8 a.names.toNat ∧
    WordAt d (it + 16#64) 8 a.pr.toNat ∧ WordAt d (it + 24#64) 8 (listAddr e p.i).toNat ∧
    WordAt d (it + 32#64) 8 (listAddr e p.hi).toNat ∧ p.i ≤ p.hi ∧ p.hi ≤ ls.length ∧
    (match p.front with
      | none => WordAt d (it + 40#64) 8 0
      | some j => 1 ≤ p.i ∧ j ≤ (ls.getD (p.i - 1) ([], 0)).1.length ∧
        WordAt d (it + 40#64) 8 (hp (p.i - 1) + BitVec.ofNat 64 (40 * j)).toNat ∧
        WordAt d (it + 48#64) 8
          (hp (p.i - 1) + BitVec.ofNat 64 (40 * (ls.getD (p.i - 1) ([], 0)).1.length)).toNat) ∧
    WordAt d (it + 56#64) 8 0

/-! ## The contract -/

/-- `next`'s frame below the entry's RSP: six pushes, 88 bytes of locals, a callee's return
slot. -/
def nextFrame : Nat := 144

/-- `next`'s constants: `.LCPI557_0` and the names' `reserve_rehash` pool. -/
def nextPools : List (Label × List UInt8) :=
  (nextPoolLabel, List.replicate 8 0 ++ List.replicate 8 0xff) :: strPools

/-- The memory `next` writes for its caller: the iterator, the state's headers and flag. -/
def nextObjs (it : BitVec 64) (a : NumHdr) : List Region :=
  [(it, 72), (a.map, 32), (a.names, 24), (a.pr, 1)]

/-- **`next`'s precondition**, with `S` bytes of stack for its callees below its frame: the runtime
at `σ`; the iterator at RDI at `p` over the lists `ls` (`ListsAt`); the state `(names, printing)`
in `h` (`NumAt`), its names among the hints' names `R`, fewer than `2 ^ 32` with the hints left;
the pops below `2 ^ 64` with the hints left; the constants; the caller's objects, the blocks, the
stack and the constants apart, the objects
and the constants none of the runtime's or a GOT slot's; what the function reads (`R`, `rd`)
apart from all it writes (the objects and the blocks) and none of the runtime's. -/
structure NextPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (R rd : BitVec 64 → Prop)
    (e : PlanEnv) (ls : List (List RHint × Nat)) (hp : Nat → BitVec 64) (a : NumHdr) (p : IterPos)
    (h : NumHeap) (names : List (String × Nat)) (printing : Bool) (m : MachineData) : Prop where
  rt : RtPre rt (S + nextFrame) σ m
  df : m.df = false
  align : (rspOf m).toNat % 16 = 8
  it : IterAt m.dmem (reg m .rdi) a e ls hp p
  lists : ListsAt m.dmem e ls hp
  num : NumAt R σ m.dmem a h names printing
  fits : names.length + (p.rem ls).length < 2 ^ 32
  /-- Each name's pops, with one more per hint left, below `2 ^ 64`: the found path's 8-byte
  increment of a name's pops never wraps to `0`. -/
  pops : ∀ x ∈ names, x.2 + (p.rem ls).length < 2 ^ 64
  pools : HashTable.PoolsAt m.dmem nextPools
  apart : Disjoint (stackRegion m (S + nextFrame) :: nextObjs (reg m .rdi) a ++ h.hn.block 24 ++
    HashTable.regions 24 h.ctrl h.t.mask ++ HashTable.poolRegions nextPools)
  objs : NotOwned σ (nextObjs (reg m .rdi) a ++ HashTable.regions 24 h.ctrl h.t.mask ++
    HashTable.poolRegions nextPools)
  got : ∀ q ∈ nextObjs (reg m .rdi) a, GotApart q.1 q.2
  -- the hints' names and what else the function reads (the lists, the hints)
  rdR : ∀ q, R q → rd q
  names : ∀ i (hi : i < ls.length), ∀ j (hj : j < ls[i].1.length), ∀ s,
    ls[i].1[j].streamName = some s → ∀ q : BitVec 64,
      WordAt m.dmem (hp i + BitVec.ofNat 64 (40 * j) + 24#64) 8 q.toNat → ReadsIn R q s.utf8ByteSize
  hints : ∀ i (hi : i < ls.length), ReadsIn rd (hp i) (40 * ls[i].1.length) ∧
    ReadsIn rd (listAddr e i) 32
  rdOk : ∀ q, rd q → (m.dmem.get? q).isSome ∧ ¬ σ.own q ∧ ¬ scratchRet m (S + nextFrame) q ∧
    ¬ InRegions (nextObjs (reg m .rdi) a ++ h.hn.block 24 ++ HashTable.block 24 h.ctrl h.t.mask) q

/-- One hint's numbering: the names and the flag after it, and its stream's number. -/
def numberOne (names : List (String × Nat)) (printing : Bool) (x : RHint) :
    (List (String × Nat) × Bool) × Nat :=
  let r := numberStep (names, [], printing) x
  ((r.1, r.2.2), r.2.1.headD noMark)

/-- **`next`'s postcondition**: with no hint left, EAX `0`; else EAX `1`, EDX the next hint's
number (`numberOne`), the iterator past it, the state after it in some heap `h'` whose blocks are
old ones or handed out of the runtime's memory, unmapped memory or the old blocks, replacing them
among the live blocks (`LiveSwap`). Memory changes as
`RtPost` allows with the caller's objects and the old blocks given, the runtime owning only what
it owned, what was unmapped or the old blocks; the objects stay apart from the runtime. -/
def NextPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (R : BitVec 64 → Prop)
    (e : PlanEnv) (ls : List (List RHint × Nat)) (hp : Nat → BitVec 64) (a : NumHdr) (p : IterPos)
    (h : NumHeap) (names : List (String × Nat)) (printing : Bool) (m m' : MachineData) : Prop :=
  ∃ σ', RtPost rt (S + nextFrame) σ σ'
      (fun q ↦ InRegions (nextObjs (reg m .rdi) a) q ∨ InRegions h.blocks q) m m' ∧
    (∀ q, σ'.own q → σ.own q ∨ (m.dmem.get? q).isNone ∨ InRegions h.blocks q) ∧
    m'.df = false ∧ HoleKept m m' ∧ NotOwned σ' (nextObjs (reg m .rdi) a) ∧
    match p.rem ls with
    | [] => (reg m' .rax).setWidth 32 = 0#32 ∧ σ'.live = σ.live ∧
        ∃ p', IterAt m'.dmem (reg m .rdi) a e ls hp p' ∧ p'.rem ls = [] ∧
          NumAt R σ' m'.dmem a h names printing
    | x :: _ => (reg m' .rax).setWidth 32 = 1#32 ∧
        (reg m' .rdx).setWidth 32 = BitVec.ofNat 32 (numberOne names printing x).2 ∧
        ∃ p' h', IterAt m'.dmem (reg m .rdi) a e ls hp p' ∧ p'.rem ls = (p.rem ls).tail ∧
          NumAt R σ' m'.dmem a h' (numberOne names printing x).1.1 (numberOne names printing x).1.2 ∧
          (∀ b ∈ h'.blocks, b ∈ h.blocks ∨
            Handed (S + nextFrame) σ σ' (InRegions h.blocks) m m' b.1 b.2) ∧
          LiveSwap σ σ' h.blocks h'.blocks

/-- **`next`'s contract.** -/
def NextSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ R rd e ls hp a p h names printing, ProverX64V3Clmul.Shim.SpecOrAlloc
    (Kraken.label! ProverX64V3Clmul.Execute.ExecutePlanNext.entryLabel)
    (NextPre rt S σ R rd e ls hp a p h names printing)
    (NextPost rt S σ R e ls hp a p h names printing)

end

end ProverX64V3Clmul.Execute.ExecOnce.PlanJob
