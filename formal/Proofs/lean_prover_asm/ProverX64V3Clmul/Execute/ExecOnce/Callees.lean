module

public import ProverX64V3Clmul.Execute.WalkMem.Contract
public import ProverX64V3Clmul.Execute.WalkMem.EndsGlue
public import ProverAsm.Runtime.HashTable
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteMemMem
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecutePlanClosure0
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteFoldClosure0
public import ProverX64V3Clmul.Execute.SegRun.Args.Contract
public import ProverAsm.Model.End.ProgramLaws
public import ProverX64V3Clmul.Shim.Contracts

/-!
# `execute_once`'s callees: the `Mem`'s drop and `Plan::new`'s job

The contracts `execute_once` (`execute.rs:820`) takes of two callees it calls whose contracts no
other module states:

- `drop_glue::<Mem>` (`MemDropSpec`), ingested as `ProverX64V3Clmul.Execute.ExecuteMemMem`: it
  frees each page and the page table's buffer, each full bucket's `Vec<u32>` of the links and the
  links' table, the unwritten reads' buffer and the g-power table's five buffers, inline. Its
  form is `WalkMem.Glue.GlueSpec`'s (as `RowSetDropSpec`'s), its object a `Mem` as `walk::<Mem>`
  holds it (`WalkMem.MemFullAt`), the blocks it frees exactly the `Mem`'s (`MemHdrs.blocks`), with
  `HoleKept`.
- `Plan::new::{closure#0}` under `map_collect` (`PlanClaimSpec`), ingested as
  `ProverX64V3Clmul.Execute.ExecutePlanClosure0`: on the tasks `[start, stop)` (RSI, RDX), task `t`
  numbers the hints of the lists `[1024 t, min (len, 1024 (t + 1)))` (`Model.Execute.numberTask`)
  into its 56-byte slot of the output: the streams' names in first-pop order with their pops
  (`Vec<(&str, usize)>`), each hint's stream (`Vec<u32>`, `u32::MAX` for none), whether one prints.
  Its two `Vec`s are blocks it hands out; its `FastMap<&str, u32>` it frees. A name is a `&str` into
  the hint that first pops it; the slot states its bytes (`Model.End.StrRefAt`). Its only stops are
  allocation failures (`Shim.SpecOrAlloc`): a failed growth of its `Vec`s or of the `FastMap`
  reaches `raw_vec::handle_error`; its slice index check (`slice_index_fail`) is dead.

`StrRehashSpec` is the contract of the `FastMap<&str, u32>`'s `reserve_rehash` copy
(`ProverX64V3Clmul.Execute.ExecuteFoldClosure0`): `HashTable.RehashSpecFor`'s pre and post for
24-byte entries hashed by `Fold` over the name's bytes (`strFoldHash`), its only stops allocation
failures (`Shim.SpecOrAlloc`, as the closure's own contract); `Plan::new::{closure#0}`'s proof takes
it as a hypothesis.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (RHint numberTask listsPerTask)
open ProverX64V3Clmul.Execute.WalkMem (MemFullAt MemHdrs memBytes hintTag)
open ProverX64V3Clmul.Execute.WalkMem.Glue (GluePre GluePost)
open ProverAsm.Model.End (StrRefAt ReadsIn)

@[expose] public section

/-! ## `drop_glue::<Mem>` -/

/-- **`drop_glue::<Mem>`'s precondition**: the `Mem` at RDI holds `y` in the blocks `hm`
(`MemFullAt`), the blocks it frees `bl` the `Mem`'s (`MemHdrs.blocks`), and `GluePre` with the
`Mem`'s 768 bytes the caller's object and the blocks' addresses the frees. -/
def MemDropPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (hm : MemHdrs)
    (y : ProverAsm.Model.Execute.Mem ProverAsm.Model.Hints.GPow) (bl : List Region)
    (m : MachineData) : Prop :=
  MemFullAt m.dmem (reg m .rdi) hm y ∧ bl = hm.blocks y ∧
    GluePre rt S σ [(reg m .rdi, memBytes)] (bl.map (·.1)) bl bl m

/-- **`drop_glue::<Mem>`'s contract**: the runtime takes the `Mem`'s blocks back (`GluePost`), the
hole left alone (`HoleKept`). -/
def MemDropSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ hm y bl, Spec (Kraken.label! ProverX64V3Clmul.Execute.ExecuteMemMem.entryLabel)
    (MemDropPre rt S σ hm y bl) (fun m m' ↦ GluePost rt S σ bl m m' ∧ HoleKept m m')

/-! ## `Fold` over a name's bytes -/

/-- `Fold`'s step (`execute.rs:34`): the 128-bit product of the state xored with the input by
`0x9e3779b97f4a7c15`, its halves xored. -/
def foldStep (h x : Nat) : Nat :=
  let p := (h ^^^ x) % 2 ^ 64 * 0x9e3779b97f4a7c15
  p % 2 ^ 64 ^^^ p / 2 ^ 64

/-- **`Fold`'s hash of a `&str`** (`impl Hash for str`): each byte, then `0xff`. -/
def strFoldHash (s : String) : Nat :=
  foldStep (s.toUTF8.toList.foldl (fun h b ↦ foldStep h b.toNat) 0) 0xff

/-- A `FastMap<&str, u32>`'s entry of 24 bytes at `a`: the key's `&str`, the value a `u32` at
`16`. -/
def strEntryAt (d : DataMem) (a : BitVec 64) (k : String) (v : Nat) : Prop :=
  StrRefAt d a k ∧ WordAt d (a + 16#64) 4 v

/-- `strEntryAt` with the key's bytes in `R`. -/
def strEntryIn (R : BitVec 64 → Prop) (d : DataMem) (a : BitVec 64) (k : String) (v : Nat) : Prop :=
  strEntryAt d a k v ∧ ∃ p : BitVec 64, WordAt d a 8 p.toNat ∧ ∀ i < k.utf8ByteSize, R (p + BitVec.ofNat 64 i)

/-- The names' `reserve_rehash`'s own facts: the keys' bytes `R` none of the runtime's, off the
stack, apart from the header and the old block (nothing the copy writes or hands back). -/
def strRehashExtra (R : BitVec 64 → Prop) (σ : RtState) (S : Nat) (ctrl : BitVec 64) (mask : Nat)
    (m : MachineData) : Prop :=
  ∀ p, R p → ¬ σ.own p ∧ ¬ scratchRet m S p ∧ ¬ InRange (reg m .rdi) 32 p ∧
    ¬ InRegions (HashTable.block 24 ctrl mask) p

/-- `RawTable<(&str, u32)>::reserve_rehash::<make_hasher<&str, u32, Fold>>`, the names' copy. -/
def strRehashLabel : Label := ProverX64V3Clmul.Execute.ExecuteFoldClosure0.entryLabel

/-- The names' `reserve_rehash` constant pools. -/
def strPools : List (Label × List UInt8) := [(".LCPI273_0", List.replicate 16 HashTable.ctrlDeleted)]

/-- No control byte of a table is `DELETED`. -/
def NoDeleted {K V : Type} (t : HashTable.RawTable K V) : Prop :=
  t.count (some HashTable.ctrlDeleted) = 0

/-- **The names' `reserve_rehash` contract**: one more entry, for the 24-byte entries of
`(&str, u32)` hashed by `Fold` over the name's bytes, the keys' bytes in a region `R` the copy
neither writes nor hands back (`strRehashExtra`): it copies each entry's 24 bytes as they are, so
the keys still name their bytes in `R`; `HashTable.RehashSpecFor`'s pre and post with an
allocation failure's entry its only stop, the hole left alone (`HoleKept`). As `next` calls it, the
table has no room left (`growth_left` `0`) and no `DELETED` byte (the names' map is only inserted
into), so the copy resizes; the new table has no `DELETED` byte either (`NoDeleted` of every table
the header names in `m'`). -/
def StrRehashSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ (R : BitVec 64 → Prop) σ ctrl (t : HashTable.RawTable String Nat) mp,
    ProverX64V3Clmul.Shim.SpecOrAlloc (Kraken.label! strRehashLabel)
      (HashTable.TablePre 24 (strEntryIn R) strFoldHash strPools
        (fun m ↦ strRehashExtra R σ S ctrl t.mask m ∧ t.growth = 0 ∧ NoDeleted t) rt S σ ctrl t mp)
      (fun m m' ↦ HashTable.TablePost 24 (strEntryIn R) strFoldHash 1 rt S σ ctrl t mp m m' ∧
        HoleKept m m' ∧ ∀ (ctrl' : BitVec 64) (t' : HashTable.RawTable String Nat),
          HashTable.RawTableAtBy 24 (strEntryIn R) m'.dmem (reg m .rdi) ctrl' t' → NoDeleted t')

/-! ## `Plan::new::{closure#0}` -/

/-- **The closure's environment**: RDI points to the captures' address `cap`; the captures hold the
address `outp` of the output's slots' address `slots`, and the address `lp` of the lists' `Vec` at
`vec`: its pointer `lists`, its length `n`. -/
structure PlanEnv where
  env : BitVec 64
  cap : BitVec 64
  outp : BitVec 64
  slots : BitVec 64
  lp : BitVec 64
  vec : BitVec 64
  lists : BitVec 64
  n : Nat

namespace PlanEnv

variable (e : PlanEnv)

/-- The words the closure reads, with their values: the environment's word (the captures'
address), then the captures'. -/
def words : List (BitVec 64 × Nat) :=
  [(e.env, e.cap.toNat), (e.cap, e.outp.toNat), (e.outp, e.slots.toNat), (e.cap + 8#64, e.lp.toNat),
    (e.lp, e.vec.toNat), (e.vec + 8#64, e.lists.toNat), (e.vec + 16#64, e.n)]

/-- Task `t`'s slot: 56 bytes. -/
def slot (t : Nat) : BitVec 64 := e.slots + BitVec.ofNat 64 (56 * t)

/-- The slots of the tasks `[start, stop)`. -/
def Slots (start stop : Nat) (p : BitVec 64) : Prop :=
  InRange (e.slot start) (56 * (stop - start)) p

/-- The tasks: one per `1024` lists. -/
def tasks : Nat := (e.n + listsPerTask - 1) / listsPerTask

end PlanEnv

/-- **A hint's stream name at `a`**: a witness hint's name (`String` at `16`) as a `&str` at `24`. -/
def HintNameAt (d : DataMem) (a : BitVec 64) (h : RHint) : Prop :=
  ∀ s, h.streamName = some s → StrRefAt d (a + 24#64) s

/-- **The lists at `e.lists` are `ls`**, list `i`'s hints at `hp i`: each list's 32 bytes, its hints'
pointer at `0` and length at `8`; each hint's tag (`u32` at `0`) and stream name; the hints'
bytes not wrapping around; the lists' pointer and each list's hints' pointer not null (a `Vec`'s
never is; the code's `FlatMap` takes a null one for an exhausted iterator). -/
def ListsAt (d : DataMem) (e : PlanEnv) (ls : List (List RHint × Nat)) (hp : Nat → BitVec 64) :
    Prop :=
  e.n = ls.length ∧ NoWrap e.lists (32 * e.n) ∧ e.lists ≠ 0#64 ∧
    ∀ i (hi : i < ls.length), WordAt d (e.lists + BitVec.ofNat 64 (32 * i)) 8 (hp i).toNat ∧
      hp i ≠ 0#64 ∧
      WordAt d (e.lists + BitVec.ofNat 64 (32 * i) + 8#64) 8 ls[i].1.length ∧
      NoWrap (hp i) (40 * ls[i].1.length) ∧
      ∀ j (hj : j < ls[i].1.length),
        WordAt d (hp i + BitVec.ofNat 64 (40 * j)) 4 (hintTag ls[i].1[j]) ∧
          HintNameAt d (hp i + BitVec.ofNat 64 (40 * j)) ls[i].1[j]

/-- The bytes the closure reads besides the captures: the lists' headers, the hints' first 40
bytes and their names' bytes. -/
def PlanReads (d : DataMem) (e : PlanEnv) (ls : List (List RHint × Nat)) (hp : Nat → BitVec 64)
    (p : BitVec 64) : Prop :=
  InRange e.lists (32 * e.n) p ∨
    ∃ i, ∃ hi : i < ls.length, InRange (hp i) (40 * ls[i].1.length) p ∨
      ∃ j, ∃ hj : j < ls[i].1.length, ∃ q : Nat, ∃ len : Nat,
        WordAt d (hp i + BitVec.ofNat 64 (40 * j) + 24#64) 8 q ∧
          WordAt d (hp i + BitVec.ofNat 64 (40 * j) + 32#64) 8 len ∧
          (ls[i].1[j]).streamName.isSome ∧ InRange (BitVec.ofNat 64 q) len p

/-- **The hints' names' bytes** in `d`: what a witness hint's `&str` at `24` points to. They are the
program's, where `PlanReads` holds the lists' headers too (a buffer of `Plan::new`'s own). -/
def HintNames (d : DataMem) (ls : List (List RHint × Nat)) (hp : Nat → BitVec 64)
    (p : BitVec 64) : Prop :=
  ∃ i, ∃ hi : i < ls.length, ∃ j, ∃ hj : j < ls[i].1.length, ∃ q : Nat, ∃ len : Nat,
    WordAt d (hp i + BitVec.ofNat 64 (40 * j) + 24#64) 8 q ∧
      WordAt d (hp i + BitVec.ofNat 64 (40 * j) + 32#64) 8 len ∧
      (ls[i].1[j]).streamName.isSome ∧ InRange (BitVec.ofNat 64 q) len p

theorem HintNames.reads {d : DataMem} {e : PlanEnv} {ls : List (List RHint × Nat)}
    {hp : Nat → BitVec 64} {p : BitVec 64} (h : HintNames d ls hp p) : PlanReads d e ls hp p := by
  obtain ⟨i, hi, j, hj, h⟩ := h
  exact .inr ⟨i, hi, .inr ⟨j, hj, h⟩⟩

/-- Task `t`'s hints: those of the lists `[1024 t, 1024 (t + 1))`. -/
def taskHints (ls : List (List RHint × Nat)) (t : Nat) : List RHint :=
  ((ls.drop (t * listsPerTask)).take listsPerTask).flatMap (·.1)

/-- A task's part's `Vec`s: the names' (24-byte entries) and the hints' streams' (`u32`s). -/
structure PartHdr where
  names : VecHdr
  ids : VecHdr

/-- The blocks a part owns. -/
def PartHdr.blocks (h : PartHdr) : List Region := h.names.block 24 ++ h.ids.block 4

/-- **The slot at `a` holds the part `(names, ids, printing)`** in the `Vec`s `h`: the names'
`Vec<(&str, usize)>` at `0` (each name's `&str` and its pops), the streams' `Vec<u32>` at `24`,
`printing` a byte at `48`; each `Vec`'s capacity below `2^63` bytes. -/
def PartAt (d : DataMem) (a : BitVec 64) (h : PartHdr)
    (part : List (String × Nat) × List Nat × Bool) : Prop :=
  VecHdrAt d a h.names part.1.length ∧ 24 * h.names.cap.toNat < 2 ^ 63 ∧
    (∀ i (hi : i < part.1.length),
      StrRefAt d (h.names.ptr + BitVec.ofNat 64 (24 * i)) part.1[i].1 ∧
        WordAt d (h.names.ptr + BitVec.ofNat 64 (24 * i) + 16#64) 8 part.1[i].2) ∧
    VecHdrAt d (a + 24#64) h.ids part.2.1.length ∧ 4 * h.ids.cap.toNat < 2 ^ 63 ∧
    (∀ i (hi : i < part.2.1.length), WordAt d (h.ids.ptr + BitVec.ofNat 64 (4 * i)) 4 part.2.1[i]) ∧
    WordAt d (a + 48#64) 1 part.2.2.toNat

/-- **A part's names' bytes among `R`**: each entry's `&str` (the `Vec` `h.names`) points at bytes
of `R`. Under `HintNames`, they are bytes of a hint's name (`HintNameAt`): the first hint's of the
task's to pop the stream. -/
def PartNamesIn (R : BitVec 64 → Prop) (d : DataMem) (h : PartHdr) (names : List (String × Nat)) :
    Prop :=
  ∀ i (hi : i < names.length), ∃ p : BitVec 64,
    WordAt d (h.names.ptr + BitVec.ofNat 64 (24 * i)) 8 p.toNat ∧
      ReadsIn R p names[i].1.utf8ByteSize

/-- `.LCPI557_0`, the names' `next`'s constant: eight `0` bytes, eight `0xff` (it lowers
`growth_left` by the slot's `EMPTY` bit and adds one to `items`). -/
def nextPoolLabel : Label := ".LCPI557_0"

/-- **The closure's read-only constants**: the empty `FastMap` (`emptyTableLabel`, 32 bytes: the
static group's address, then zeros) it starts from, the static group of sixteen `EMPTY` bytes
(`emptyGroupLabel`), `next`'s constant and the names' `reserve_rehash` pool (`strPools`), each
16-aligned (`HashTable.PoolsAt`). -/
def PlanConsts [Kraken.Labels] (d : DataMem) : Prop :=
  let tb := (Kraken.label! SegRun.Args.emptyTableLabel).toBitVec
  let gp := (Kraken.label! SegRun.Args.emptyGroupLabel).toBitVec
  WordAt d tb 8 gp.toNat ∧ BytesAt d (tb + 8#64) (List.replicate 24 0) ∧
    BytesAt d gp (List.replicate 16 HashTable.ctrlEmpty) ∧ gp.toNat % 16 = 0 ∧
    HashTable.PoolsAt d ((nextPoolLabel, List.replicate 8 0 ++ List.replicate 8 0xff) :: strPools)

/-- The constants' regions. -/
def planConstRegions [Kraken.Labels] : List Region :=
  [((Kraken.label! SegRun.Args.emptyTableLabel).toBitVec, 32),
    ((Kraken.label! SegRun.Args.emptyGroupLabel).toBitVec, 16), ((Kraken.label! nextPoolLabel).toBitVec, 16),
    ((Kraken.label! ".LCPI273_0").toBitVec, 16)]

/-- **The closure's precondition** on the tasks `[start, stop)` (RSI, RDX), `stop` at most the
tasks, with `S` bytes of stack: the runtime's; RDI the environment; the words (`PlanEnv.words`: the
environment's, holding the captures' address, and the captures'), off the stack and the runtime's
memory (the closure pushes before it reads RDI's word); the lists `ls` (`ListsAt`), their hints
fewer than `2^32`; the tasks' slots
data memory, apart from the words, what the closure reads and the stack, none of them the
runtime's or a GOT slot's; what it reads apart from the stack, not the runtime's and data memory. -/
def PlanClaimPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (e : PlanEnv)
    (ls : List (List RHint × Nat)) (hp : Nat → BitVec 64) (start stop : Nat) (m : MachineData) :
    Prop :=
  RtPre rt S σ m ∧ m.df = false ∧ (rspOf m).toNat % 16 = 8 ∧
    reg m .rdi = e.env ∧ (reg m .rsi).toNat = start ∧ (reg m .rdx).toNat = stop ∧
    stop ≤ e.tasks ∧
    (∀ w ∈ e.words, WordAt m.dmem w.1 8 w.2 ∧ NoWrap w.1 8) ∧
    ListsAt m.dmem e ls hp ∧ (ls.flatMap (·.1)).length < 2 ^ 32 ∧ PlanConsts m.dmem ∧
    Disjoint planConstRegions ∧ NotOwned σ planConstRegions ∧
    (∀ p, InRegions planConstRegions p → ¬ e.Slots start stop p ∧ ¬ scratchRet m S p) ∧
    Mapped m.dmem (e.slot start) (56 * (stop - start)) ∧ NoWrap (e.slot start) (56 * (stop - start)) ∧
    GotApart (e.slot start) (56 * (stop - start)) ∧
    (∀ p, PlanReads m.dmem e ls hp p → (m.dmem.get? p).isSome) ∧
    ∀ p, e.Slots start stop p ∨ PlanReads m.dmem e ls hp p ∨ (∃ w ∈ e.words, InRange w.1 8 p) →
      ¬ σ.own p ∧ ¬ scratchRet m S p ∧
        (e.Slots start stop p → ¬ PlanReads m.dmem e ls hp p ∧ ¬ ∃ w ∈ e.words, InRange w.1 8 p)

/-- **The closure's postcondition**: the runtime from `σ` to some `σ'`, memory changed only in the
tasks' slots (and the runtime's, the stack, the handed-out blocks: `RtPost`), the slots not the
runtime's; task `t`'s slot holds `numberTask` of its hints in the parts `hs t`, their names' bytes
the hints' names' the closure read (`PartNamesIn` of `HintNames`), whose blocks are
handed out, now live, pairwise apart (the closure's own `FastMap` freed); the hole left alone, the
direction flag clear. -/
def PlanClaimPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (e : PlanEnv)
    (ls : List (List RHint × Nat)) (hp : Nat → BitVec 64) (start stop : Nat)
    (m m' : MachineData) : Prop :=
  ∃ σ', ∃ hs : Nat → PartHdr,
    let nb := (List.range' start (stop - start)).flatMap fun t ↦ (hs t).blocks
    RtPost rt S σ σ' (e.Slots start stop) m m' ∧ m'.df = false ∧ HoleKept m m' ∧
      NotOwned σ' [(e.slot start, 56 * (stop - start))] ∧
      (∀ t, start ≤ t → t < stop → PartAt m'.dmem (e.slot t) (hs t) (numberTask (taskHints ls t)) ∧
        PartNamesIn (HintNames m.dmem ls hp) m'.dmem (hs t) (numberTask (taskHints ls t)).1) ∧
      LiveSwap σ σ' [] nb ∧ ProverX64V3Clmul.Hints.HandedAll S σ σ' m m' nb ∧ Disjoint nb

/-- **`Plan::new::{closure#0}`'s contract** on a claim of the tasks `[start, stop)`; an allocation
that fails reaches an allocation failure's entry. -/
def PlanClaimSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ e ls hp start stop, ProverX64V3Clmul.Shim.SpecOrAlloc
    (Kraken.label! ProverX64V3Clmul.Execute.ExecutePlanClosure0.entryLabel)
    (PlanClaimPre rt S σ e ls hp start stop) (PlanClaimPost rt S σ e ls hp start stop)

end

end ProverX64V3Clmul.Execute.ExecOnce
