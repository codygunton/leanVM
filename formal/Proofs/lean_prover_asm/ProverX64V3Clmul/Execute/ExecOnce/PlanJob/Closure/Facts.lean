module

public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Closure.Step
public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Closure.Model

/-!
# `Plan::new::{closure#0}` (x86-64): what each cut carries

The closure's state across tasks (`Done`): the parts of the tasks `[start, t)` in their slots
(`PartAt`), their blocks and the current task's live and pairwise apart, the runtime (`RtNow`), the
hole left alone. Within task `t`: the numbering state `next` keeps in the frame (`NumAt` at `hdr`:
the `FastMap`'s header at 168, the names' `Vec` at 48, the flag at 15), the iterator (`IterAt` at
96 in phase one, at 200 in phase two), the hints done so far numbered (`Prog`), the ids stored in
their block (`Ids`).

The measure: the tasks left (`W` each), then the task's hints left (`iterRem`, read from the
iterator in memory, 16 per hint), then the cut's rank.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Closure

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (RHint numberStep numberTask noMark listsPerTask)
open ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Kit (RtNow Heapish Clean Within)

@[expose] public section

/-- The numbering state's headers in the frame: the `FastMap` at 168, the names' `Vec` at 48, the
flag at 15. -/
def hdr (c : CC) : NumHdr := ⟨c.base + 168#64, c.base + 48#64, c.base + 15#64⟩

/-- The first iterator, at 96. -/
abbrev it1 (c : CC) : BitVec 64 := c.base + 96#64

/-- The second iterator, at 200. -/
abbrev it2 (c : CC) : BitVec 64 := c.base + 200#64

/-- The blocks of the parts of the tasks `[start, t)`. -/
def prevBlocks (c : CC) (hs : Nat → PartHdr) (t : Nat) : List Region :=
  (List.range' c.start (t - c.start)).flatMap fun t' ↦ (hs t').blocks

/-- An ids' block. -/
def idsBlock (ptr : BitVec 64) (cap : Nat) : List Region := [(ptr, 4 * cap)]

variable [Kraken.Labels]

/-- **A part in its slot**, each name's bytes among what the callees read. -/
structure PartIn (c : CC) (d : DataMem) (a : BitVec 64) (h : PartHdr)
    (part : List (String × Nat) × List Nat × Bool) : Prop where
  at' : PartAt d a h part
  names : ∀ i (hi : i < part.1.length), NameIn c.Rd d (h.names.ptr + BitVec.ofNat 64 (24 * i)) part.1[i].1

/-- **The closure's state across tasks** at `d`, before task `t`'s end: the parts of the tasks
before in their slots, their blocks and the current ones `cur` live and pairwise apart. -/
structure Done (c : CC) (d : MachineData) (t : Nat) (σ' : RtState) (hs : Nat → PartHdr)
    (cur : List Region) : Prop where
  rt : RtNow c.call σ' (prevBlocks c hs t ++ cur) d
  disj : Disjoint (prevBlocks c hs t ++ cur)
  parts : ∀ t', c.start ≤ t' → t' < t →
    PartIn c d.dmem (c.e.slot t') (hs t') (numberTask (taskHints c.ls t'))
  hole : HoleKept c.m0 d

/-- The ghosts and facts of a cut in task `t`. -/
structure Tb (c : CC) (g : Nat → BitVec 64) (d : MachineData) (t : Nat) : Prop where
  df : d.df = false
  g22 : g 22 = c.e.cap
  g32 : g 32 = BitVec.ofNat 64 c.stop
  g33 : g 33 = BitVec.ofNat 64 t
  lo : c.start ≤ t
  hi : t < c.stop

/-- **The task's hints so far numbered**: those done and those left (`p.rem`) are the task's;
the numbering of those done is `(names, ids, printing)`. -/
def Prog (c : CC) (t : Nat) (p : IterPos) (names : List (String × Nat)) (ids : List Nat)
    (printing : Bool) : Prop :=
  ∃ dn, dn ++ p.rem c.ls = taskHints c.ls t ∧ numberTask dn = (names, ids, printing)

/-- **The numbering state in the frame** and the iterator at `it` at `p`. -/
structure Num (c : CC) (d : MachineData) (σ' : RtState) (h : NumHeap) (names : List (String × Nat))
    (printing : Bool) (it : BitVec 64) (p : IterPos) : Prop where
  num : NumAt c.Rd σ' d.dmem (hdr c) h names printing
  iter : IterAt d.dmem it (hdr c) c.e c.ls c.hp p

/-- **The ids stored** at `ptr` in a block of `cap` `u32`s. -/
structure Ids (d : MachineData) (ptr : BitVec 64) (cap : Nat) (ids : List Nat) : Prop where
  len : ids.length ≤ cap
  pos : 0 < cap
  small : cap < 2 ^ 35
  vals : ∀ i (h : i < ids.length), WordAt d.dmem (ptr + BitVec.ofNat 64 (4 * i)) 4 ids[i]

/-- The number `next` returned: EDX's low 32 bits. -/
abbrev numOf (g : Nat → BitVec 64) : Nat := (g 35).toNat % 2 ^ 32

/-- **`next`'s result** (ghosts 34, 35) after the ids `ids` stored: none (EAX `0`) with no hint
left, the numbering the stored ids'; or one (EAX `1`), the numbering with EDX's number. -/
def Res (c : CC) (g : Nat → BitVec 64) (t : Nat) (p : IterPos) (names : List (String × Nat))
    (ids : List Nat) (printing : Bool) : Prop :=
  ((g 34).toNat % 2 ^ 32 = 0 ∧ p.rem c.ls = [] ∧ Prog c t p names ids printing) ∨
    ((g 34).toNat % 2 ^ 32 = 1 ∧ Prog c t p names (ids ++ [numOf g]) printing)

/-! ## The cuts' facts -/

/-- **At a task's start** (`task`, `caps`, `lists`): the state across tasks, no current block. -/
def TaskP (c : CC) (g : Nat → BitVec 64) (d : MachineData) (more : Nat → Prop) : Prop :=
  ∃ t σ' hs, Tb c g d t ∧ Done c d t σ' hs [] ∧ more t

/-- **In phase one** (after the first `next`): the numbering state, the iterator at 96, the
current blocks the state's and `extra`, the cut's own facts `ex`. -/
def P1 (c : CC) (g : Nat → BitVec 64) (d : MachineData) (extra : List Region)
    (ex : Nat → IterPos → List (String × Nat) → Bool → Prop) : Prop :=
  ∃ t σ' hs h names printing p, Tb c g d t ∧ g 29 = c.e.slots ∧
    Num c d σ' h names printing (it1 c) p ∧ Done c d t σ' hs (h.blocks ++ extra) ∧
    ex t p names printing

/-- **In phase two** (the ids in a block): the numbering state, the iterator at 200, the ids'
pointer (ghost 43), capacity (44) and length (45), `ex`. -/
def P2 (c : CC) (g : Nat → BitVec 64) (d : MachineData)
    (ex : Nat → IterPos → List (String × Nat) → List Nat → Bool → Prop) : Prop :=
  ∃ t σ' hs h names printing p ids, Tb c g d t ∧ g 29 = c.e.slots ∧
    Num c d σ' h names printing (it2 c) p ∧
    Done c d t σ' hs (h.blocks ++ idsBlock (g 43) (g 44).toNat) ∧ Ids d (g 43) (g 44).toNat ids ∧
    g 45 = BitVec.ofNat 64 ids.length ∧ ex t p names ids printing

/-- **At the task's end** (`freed`): the task's numbering in the names' `Vec` (copied to 200), the
ids (ghost 44 their capacity, at 16 and 24 their pointer and length) and the flag (ghost 49);
the `FastMap` freed; ghost 48 the task's slot. -/
def EndP (c : CC) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ t σ' hs, ∃ hn ih : VecHdr, Tb c g d t ∧ g 29 = c.e.slots ∧
    g 48 = c.e.slot t ∧ Done c d t σ' hs (hn.block 24 ++ ih.block 4) ∧
    let part := numberTask (taskHints c.ls t)
    VecHdrAt d.dmem (c.base + 200#64) hn part.1.length ∧ 24 * hn.cap.toNat < 2 ^ 63 ∧
    (∀ i (hi : i < part.1.length),
      NameIn c.Rd d.dmem (hn.ptr + BitVec.ofNat 64 (24 * i)) part.1[i].1 ∧
        WordAt d.dmem (hn.ptr + BitVec.ofNat 64 (24 * i) + 16#64) 8 part.1[i].2) ∧
    g 44 = ih.cap ∧ WordAt d.dmem (c.base + 16#64) 8 ih.ptr.toNat ∧
    WordAt d.dmem (c.base + 24#64) 8 part.2.1.length ∧ part.2.1.length ≤ ih.cap.toNat ∧
    4 * ih.cap.toNat < 2 ^ 63 ∧
    (∀ i (hi : i < part.2.1.length), WordAt d.dmem (ih.ptr + BitVec.ofNat 64 (4 * i)) 4 part.2.1[i]) ∧
    (g 49).toNat % 256 = part.2.2.toNat

/-- **After `realloc`** (ghost 47): on success the ids in the new block of capacity ghost 44, on
failure nothing more (the run reaches `handle_error`). The number is EDX's at the call, in R13D. -/
def GrownP (c : CC) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  g 47 = 0#64 ∨ ∃ t σ' hs h names printing p ids, Tb c g d t ∧ g 29 = c.e.slots ∧
    Num c d σ' h names printing (it2 c) p ∧
    Done c d t σ' hs (h.blocks ++ idsBlock (g 47) (g 44).toNat) ∧ Ids d (g 47) (g 44).toNat ids ∧
    g 45 = BitVec.ofNat 64 ids.length ∧ ids.length < (g 44).toNat ∧
    Prog c t p names (ids ++ [numOf g]) printing

/-- The ids' first capacity, from `malloc`'s cut (ghost 40 less one). -/
abbrev cap1 (g : Nat → BitVec 64) : Nat := (g 40).toNat + 1

/-- Each cut's facts. -/
def fact (c : CC) : Nat → (Nat → BitVec 64) → MachineData → Prop
  | 0 => fun _ d ↦ d = c.m0
  | 1 => fun g d ↦ TaskP c g d fun _ ↦ True
  | 2 => fun g d ↦ TaskP c g d fun _ ↦ g 24 = c.e.outp ∧ g 25 = c.e.lp
  | 3 => fun g d ↦ TaskP c g d fun _ ↦ g 28 = c.e.vec ∧ g 29 = c.e.slots
  | 4 => fun g d ↦ TaskP c g d fun t ↦ g 28 = c.e.vec ∧ g 29 = c.e.slots ∧
      listsPerTask * t ≤ c.e.n ∧ g 30 = BitVec.ofNat 64 (min (listsPerTask * t + listsPerTask) c.e.n)
  | 5 => fun g d ↦ P1 c g d [] fun t p names pr ↦ Res c g t p names [] pr
  | 6 => fun g d ↦ P1 c g d [] fun t p names pr ↦ Prog c t p names [numOf g] pr ∧
      (g 52).toNat + (g 53).toNat ≤ (p.rem c.ls).length
  | 7 => fun g d ↦ P1 c g d (if g 39 = 0#64 then [] else idsBlock (g 39) (cap1 g))
      fun t p names pr ↦ Prog c t p names [numOf g] pr ∧ cap1 g < 2 ^ 34 ∧
        g 41 = BitVec.ofNat 64 (4 * cap1 g)
  | 8 => fun g d ↦ P1 c g d (idsBlock (g 39) (cap1 g))
      fun t p names pr ↦ Prog c t p names [numOf g] pr ∧ cap1 g < 2 ^ 34 ∧ g 39 ≠ 0#64
  | 9 => fun g d ↦ P2 c g d fun t p names ids pr ↦ Prog c t p names ids pr
  | 10 => fun g d ↦ P2 c g d fun t p names ids pr ↦ Res c g t p names ids pr
  | 11 => fun g d ↦ P2 c g d fun t p names ids pr ↦
      Prog c t p names (ids ++ [(g 51).toNat % 2 ^ 32]) pr ∧ ids.length < (g 44).toNat ∧
        g 46 = g 43 + BitVec.ofNat 64 (4 * ids.length)
  | 12 => fun g d ↦ P2 c g d fun t p names ids pr ↦
      Prog c t p names (ids ++ [numOf g]) pr ∧ ids.length = (g 44).toNat ∧ (g 50).toNat ≤ 2 ^ 32 + 1
  | 13 => fun g d ↦ P2 c g d fun t p names ids pr ↦
      Prog c t p names (ids ++ [numOf g]) pr ∧ ids.length = (g 44).toNat ∧
        (g 44).toNat < (g 54).toNat ∧ (g 54).toNat < 2 ^ 35
  | 14 => GrownP c
  | _ => EndP c

/-- The cuts, by number. -/
def node : Nat → Cut2
  | 0 => entry
  | 1 => task
  | 2 => caps
  | 3 => lists
  | 4 => iter
  | 5 => next1
  | 6 => hint1
  | 7 => mal
  | 8 => first
  | 9 => loop
  | 10 => next2
  | 11 => store
  | 12 => hint2
  | 13 => grow
  | 14 => grown
  | _ => freed

/-! ## The measure -/

/-- The hints an iterator at `it` has left, read from memory: its front's (cursor and end at 40
and 48), then the lists' from its lists' cursor (24) to their end (32). -/
def iterRem (c : CC) (d : DataMem) (it : BitVec 64) : Nat :=
  let i := (BitVec.ofNat 64 (wordOf d (it + 24#64) 8) - c.e.lists).toNat / 32
  let hi := (BitVec.ofNat 64 (wordOf d (it + 32#64) 8) - c.e.lists).toNat / 32
  let fr := wordOf d (it + 40#64) 8
  (if fr = 0 then 0
    else (BitVec.ofNat 64 (wordOf d (it + 48#64) 8) - BitVec.ofNat 64 fr).toNat / 40) +
    (((c.ls.drop i).take (hi - i)).flatMap (·.1)).length

/-- A task's weight. -/
abbrev W : Nat := 2 ^ 41

/-- The tasks left, from ghost 33. -/
abbrev tasksLeft (c : CC) (g : Nat → BitVec 64) : Nat := c.stop - (g 33).toNat

/-- The measure. -/
def μ (c : CC) : Nat → (Nat → BitVec 64) → MachineData → Nat
  | 0, _, _ => W * (2 ^ 64 + 1)
  | 1, g, _ => W * tasksLeft c g + 2 ^ 40 + 4
  | 2, g, _ => W * tasksLeft c g + 2 ^ 40 + 3
  | 3, g, _ => W * tasksLeft c g + 2 ^ 40 + 2
  | 4, g, _ => W * tasksLeft c g + 2 ^ 40 + 1
  | 5, g, d => W * tasksLeft c g + 16 * iterRem c d.dmem (it1 c) + 15
  | 6, g, d => W * tasksLeft c g + 16 * iterRem c d.dmem (it1 c) + 14
  | 7, g, d => W * tasksLeft c g + 16 * iterRem c d.dmem (it1 c) + 13
  | 8, g, d => W * tasksLeft c g + 16 * iterRem c d.dmem (it1 c) + 12
  | 9, g, d => W * tasksLeft c g + 16 * iterRem c d.dmem (it2 c) + 10
  | 10, g, d => W * tasksLeft c g + 16 * iterRem c d.dmem (it2 c) + 15
  | 11, g, d => W * tasksLeft c g + 16 * iterRem c d.dmem (it2 c) + 11
  | 12, g, d => W * tasksLeft c g + 16 * iterRem c d.dmem (it2 c) + 14
  | 13, g, d => W * tasksLeft c g + 16 * iterRem c d.dmem (it2 c) + 13
  | 14, g, d => W * tasksLeft c g + 16 * iterRem c d.dmem (it2 c) + 12
  | _, g, _ => W * tasksLeft c g

/-- The return `PlanClaimSpec` asks for, or an allocation failure. -/
def Q (c : CC) (st : MachineState) : Prop :=
  (st.pc = retOf c.m0 ∧ rspOf st.data = rspOf c.m0 + 8#64 ∧
    PlanClaimPost c.rt (c.S + frameSize) c.σ c.e c.ls c.hp c.start c.stop c.m0 st.data) ∨
    ProverAsm.Statement.AtAllocFailure st

end

@[expose] public section

variable [Host]

/-- From cut `j` at `st`: the return, an allocation failure, or a cut of lower measure. -/
def Goal (k : Nat) (c : CC) (j : Nat) (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  Eventually (step1 Host.exe) (fun st' ↦ Q c st' ∨ ∃ j' g',
    At2 k c.m0 frameSize (Kit.Out c.call) (heap c j') (node j') (fact c j') g' st' ∧
      μ c j' g' st'.data < μ c j g st.data) st

end

end ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Closure
