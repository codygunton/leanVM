module

public import ProverAsm.Model.End.ProgramLaws
public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.PlanCalleesPart
public import ProverX64V3Clmul.Execute.WalkMem.Plan
public import ProverX64V3Clmul.Shim.Start.Statics

/-!
# Part of `State` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.ExecOnce.PlanJob.State`:
`PlanEnv`, `words`, `slot`, `Slots`, `tasks`, `HintNameAt`, `ListsAt`, `PlanReads`, `HintNames`, `HintNames.reads`,
`taskHints`, `PartHdr`, `PartHdr.blocks`, `PartAt`, `PartNamesIn`, `nextPoolLabel`, `PlanConsts`, `planConstRegions`,
`NameIn`, `listAddr`.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.PlanJob

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (RHint numberStep numberTask noMark listsPerTask)
open ProverAsm.Model.End (StrRefAt ReadsIn)
open ProverAsm.Runtime.HashTable (RawTable RawTableAtBy)
open ProverX64V3Clmul.Execute.WalkMem (hintTag)
open ProverX64V3Clmul.Shim (emptyTableLabel emptyGroupLabel)

@[expose] public section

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
  let tb := (Kraken.label! emptyTableLabel).toBitVec
  let gp := (Kraken.label! emptyGroupLabel).toBitVec
  WordAt d tb 8 gp.toNat ∧ BytesAt d (tb + 8#64) (List.replicate 24 0) ∧
    BytesAt d gp (List.replicate 16 HashTable.ctrlEmpty) ∧ gp.toNat % 16 = 0 ∧
    HashTable.PoolsAt d ((nextPoolLabel, List.replicate 8 0 ++ List.replicate 8 0xff) :: strPools)

/-- The constants' regions. -/
def planConstRegions [Kraken.Labels] : List Region :=
  [((Kraken.label! emptyTableLabel).toBitVec, 32),
    ((Kraken.label! emptyGroupLabel).toBitVec, 16), ((Kraken.label! nextPoolLabel).toBitVec, 16),
    ((Kraken.label! ".LCPI273_0").toBitVec, 16)]

/-- A name's `&str` at `a` whose bytes are among `R`. -/
def NameIn (R : BitVec 64 → Prop) (d : DataMem) (a : BitVec 64) (s : String) : Prop :=
  StrRefAt d a s ∧ ∃ p : BitVec 64, WordAt d a 8 p.toNat ∧ ReadsIn R p s.utf8ByteSize

/-- The address of list `i`'s 32 bytes. -/
def listAddr (e : PlanEnv) (i : Nat) : BitVec 64 := e.lists + BitVec.ofNat 64 (32 * i)

end

end ProverX64V3Clmul.Execute.ExecOnce.PlanJob
