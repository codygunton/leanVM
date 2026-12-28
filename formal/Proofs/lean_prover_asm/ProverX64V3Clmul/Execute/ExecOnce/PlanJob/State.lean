module

public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.PlanCallees
public import ProverX64V3Clmul.Execute.WalkMem.Plan
public import ProverX64V3Clmul.Shim.Start.Statics

/-!
# `Plan::new`'s numbering in memory (x86-64)

What `Plan::new::{closure#0}` and its iterator's `next` read and write, as values:

- `PlanEnv`, `ListsAt`: the closure's environment, and the lists of hints; `PlanReads`, `HintNames`: their bytes;
- `NumAt`: a task's state so far: the names with their pops, the `FastMap` of their indices, the flag;
- `IterAt`: the iterator's 72 bytes at a place (`IterPos`), the hints left there (`IterPos.rem`);
- `numberOne`: one hint's numbering; `numberTask` runs it over a task's hints (`numberStep_eq`).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.PlanJob

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (RHint numberStep numberTask noMark listsPerTask)
open ProverAsm.Model.End (StrRefAt ReadsIn)
open ProverAsm.Runtime.HashTable (RawTable RawTableAtBy)
open ProverX64V3Clmul.Execute.WalkMem (hintTag)
open ProverX64V3Clmul.Shim (emptyTableLabel emptyGroupLabel)

@[expose] public section

/-! ## The environment and the lists -/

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

/-! ## The task's state -/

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
`DELETED` control byte (`NoDeleted`: `next` only inserts), the flag `printing`. -/
def NumAt (R : BitVec 64 → Prop) (d : DataMem) (a : NumHdr) (h : NumHeap)
    (names : List (String × Nat)) (printing : Bool) : Prop :=
  VecHdrAt d a.names h.hn names.length ∧ h.hn.cap.toNat ≤ max 4 (2 * names.length) ∧
    (∀ i (hi : i < names.length), NameIn R d (h.hn.ptr + BitVec.ofNat 64 (24 * i)) names[i].1 ∧
      WordAt d (h.hn.ptr + BitVec.ofNat 64 (24 * i) + 16#64) 8 names[i].2) ∧
    RawTableAtBy 24 (strEntryIn R) d a.map h.ctrl h.t ∧ h.t.Rep strFoldHash (nameMap names) ∧
    WordAt d a.pr 1 printing.toNat ∧ NoDeleted h.t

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

/-- One hint's numbering: the names and the flag after it, and its stream's number. -/
def numberOne (names : List (String × Nat)) (printing : Bool) (x : RHint) :
    (List (String × Nat) × Bool) × Nat :=
  let r := numberStep (names, [], printing) x
  ((r.1, r.2.2), r.2.1.headD noMark)

end

/-! ## The model -/

public section

theorem findIdx_lt_iff {α : Type} {l : List α} {p : α → Bool} :
    l.findIdx p < l.length ↔ ∃ x ∈ l, p x := by
  simp [List.findIdx_lt_length]

theorem findIdx_fst_eq : ∀ {l l' : List (String × Nat)}, l.map (·.1) = l'.map (·.1) → ∀ k : String,
    l.findIdx (·.1 == k) = l'.findIdx (·.1 == k)
  | [], [], _, _ => rfl
  | a :: l, b :: l', h, k => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp [List.findIdx_cons, h.1, findIdx_fst_eq h.2 k]
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h

/-- The names' keys after a change of pops. -/
theorem nameMap_modify (names : List (String × Nat)) (i : Nat) (f : String × Nat → String × Nat)
    (hf : ∀ x, (f x).1 = x.1) : nameMap (names.modify i f) = nameMap names := by
  have hk : (names.modify i f).map (·.1) = names.map (·.1) := by
    apply List.ext_getElem (by simp)
    intro j h1 h2
    simp only [List.getElem_map, List.getElem_modify]
    split <;> simp [hf]
  funext k
  have hl : (names.modify i f).length = names.length := by simp
  unfold nameMap
  rw [findIdx_fst_eq hk k, hl]

theorem modify_concat_length {α : Type} (l : List α) (a : α) (f : α → α) :
    (l ++ [a]).modify l.length f = l ++ [f a] := by
  induction l with
  | nil => simp
  | cons x l ih => simp [List.modify_succ_cons, ih]

/-- The names' map after a new name `k`: `k` the last index, the others kept. -/
theorem nameMap_push (names : List (String × Nat)) (k : String) (hk : nameMap names k = none) :
    nameMap (names ++ [(k, 0)]) = fun x ↦ if x = k then some names.length else nameMap names x := by
  have hnot : ¬ names.findIdx (·.1 == k) < names.length := by
    intro h; unfold nameMap at hk; simp [h] at hk
  funext x
  unfold nameMap
  by_cases hx : x = k
  · subst hx
    rw [List.findIdx_append]
    simp only [hnot, ↓reduceIte, List.length_append, List.length_singleton]
    simp [List.findIdx_cons]
  · simp only [hx, ↓reduceIte]
    rw [List.findIdx_append]
    by_cases hin : names.findIdx (·.1 == x) < names.length
    · simp [hin, Nat.lt_succ_of_lt hin]
    · simp only [hin, ↓reduceIte, List.length_append, List.length_singleton]
      have : List.findIdx (fun p : String × Nat ↦ p.1 == x) [(k, 0)] = 1 := by
        simp [List.findIdx_cons, Ne.symm hx]
      rw [this]
      simp

/-- `nameMap` gives an index of the names holding the name. -/
theorem nameMap_some {names : List (String × Nat)} {k : String} {s : Nat}
    (h : nameMap names k = some s) : ∃ hs : s < names.length, names[s].1 = k := by
  unfold nameMap at h
  split at h
  · rename_i hlt
    cases h
    refine ⟨hlt, ?_⟩
    have := List.findIdx_getElem (w := hlt)
    simpa using this
  · cases h

/-- **A witness hint whose name is numbered**: its number, the name's pops one more. -/
theorem numberOne_found {names : List (String × Nat)} {printing : Bool} {x : RHint} {n : String}
    (hx : x.streamName = some n) {s : Nat} (hs : nameMap names n = some s) :
    numberOne names printing x =
      ((names.modify s (fun p ↦ (p.1, p.2 + 1)), printing), s) := by
  have hlt : names.findIdx (·.1 == n) < names.length := by
    refine Classical.byContradiction fun h ↦ ?_
    unfold nameMap at hs; simp [h] at hs
  have hseq : names.findIdx (·.1 == n) = s := by
    unfold nameMap at hs; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h)] at hs; exact Option.some.inj hs
  have hs' : s < names.length := hseq ▸ hlt
  simp [numberOne, numberStep, hx, hseq, hs']

/-- **A witness hint whose name is new**: the name appended with one pop, its number the old
count. -/
theorem numberOne_new {names : List (String × Nat)} {printing : Bool} {x : RHint} {n : String}
    (hx : x.streamName = some n) (hs : nameMap names n = none) :
    numberOne names printing x = ((names ++ [(n, 1)], printing), names.length) := by
  have hlt : ¬ names.findIdx (·.1 == n) < names.length := by
    intro h; unfold nameMap at hs; simp [h] at hs
  have hge : names.length ≤ names.findIdx (·.1 == n) := Nat.le_of_not_lt hlt
  have heq : names.findIdx (·.1 == n) = names.length :=
    Nat.le_antisymm (List.findIdx_le_length) hge
  simp only [numberOne, numberStep, hx, heq, Nat.lt_irrefl, ↓reduceIte]
  simp [modify_concat_length]

/-- **A hint that pops no stream**: `u32::MAX`, the flag set if it prints. -/
theorem numberOne_other {names : List (String × Nat)} {printing : Bool} {x : RHint}
    (hx : x.streamName = none) :
    numberOne names printing x = ((names, printing || x.isPrint), noMark) := by
  simp [numberOne, numberStep, hx]

/-- **`numberStep` is `numberOne`** with the number appended. -/
theorem numberStep_eq (names : List (String × Nat)) (ids : List Nat) (printing : Bool) (x : RHint) :
    numberStep (names, ids, printing) x =
      ((numberOne names printing x).1.1, ids ++ [(numberOne names printing x).2],
        (numberOne names printing x).1.2) := by
  unfold numberOne numberStep
  cases hx : x.streamName <;> simp

end

end ProverX64V3Clmul.Execute.ExecOnce.PlanJob
