module

public import ProverX64V3Clmul.PlanNew.Task
public import Bridge.ProverAsm.Statement.Runtime.Pool

/-!
# `Plan::new`'s job: the pool's contract (x86-64)

The dispatch of `Plan::new`'s `map_collect` (`execute.rs`, `parallel::map_collect`) as the pool's
`JobSpec`: the job (`planJob`) is the shim on the environment's word `data` (holding `E.clo`), one
task per run of `1024` lists; a claim writes its tasks' parts into their slots of the output
buffer `out`, each part owning two blocks the claim allocates.

- `PlanInv`: what the claims read (`TEnv.EnvAt`, the word at `data`) and the slots mapped, apart.
- `PlanJ`: the job's bytes, the word at `data`, what the closure reads and every slot.
- `Done d0 d t`: slot `t` was written, as memory `d` shows it against the slots' bytes `d0` at the
  dispatch's start (`map_collect`'s buffer is uninitialized: its bytes are whatever `d0` holds), and
  its two buffers lie outside the job's bytes.
- `planHeap d0`: the buffers of the written slots, which the job keeps across claims.
- `PartIn d t p`: slot `t` holds the part `p`, its names' strings in the hints.
- `planEff d0`: a claim's effect: memory that agrees with `d` but in the claim's slots' first 49
  bytes and in some blocks `B` apart from the job's bytes and its heap, each slot of the claim
  holding its part with its buffers in `B` (`EffOk`); the allocator decides `B`, so the effect
  chooses one.
- `PlanSame d0`: equal up to the allocator's choice of blocks (the `MerkleSame` pattern): the same
  job's bytes but for the slots' first 49 bytes (the two `Vec`s, whose capacity and pointer words a
  renaming changes, and the flag), and on each slot written in either memory the same part.

`PlanSame` is reflexive and symmetric. It is transitive but when slot `t` is written (`Done`) in
the outer two memories and not in the middle one: the middle slot holds `d0`'s 56 bytes (an
allocator that hands out blocks at the addresses, with the capacities, that the uninitialized slot
held) or buffers that hold job bytes. Then the outer two memories' parts in slot `t` are not
compared.

`plan_jobSpec`: the shim's contract (`PlanShimSpec`) gives the job's.
-/

namespace ProverX64V3Clmul.PlanNew

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.HashTable ProverAsm.Statement.TranscriptTier
open ProverAsm.Statement.RawVec ProverAsm.Model.Execute

@[expose] public section

namespace TEnv

variable (E : TEnv)

/-- The `Vec`'s capacity and pointer in the 16 bytes at `a`. -/
def hdrAt (d : DataMem) (a : BitVec 64) : VecHdr :=
  ⟨BitVec.ofNat 64 (wordOf d a 8), BitVec.ofNat 64 (wordOf d (a + 8#64) 8)⟩

/-- Slot `t`'s two buffers, as its words in `d` give them. -/
def slotBlocks (d : DataMem) (t : Nat) : List Region :=
  partBlocks (hdrAt d (E.slot t)) (hdrAt d (E.slot t + 24#64))

/-- The slots' first 49 bytes, the two `Vec`s and the flag: a renaming of the blocks changes their
capacity and pointer words, and `PlanSame` compares their parts instead. -/
def SlotW (q : BitVec 64) : Prop := ∃ t < E.tasks, InRange (E.slot t) 49 q

/-- **The job's bytes**: the word at `data`, what the closure reads, every slot. -/
def PlanJ [Kraken.Labels] (data : BitVec 64) (q : BitVec 64) : Prop :=
  InRange data 8 q ∨ E.Rd q ∨ E.Slots 0 E.tasks q

/-- **Slot `t` is written in `d`**: its 56 bytes are not `d0`'s, and its two buffers do not wrap
around and hold none of the job's bytes. -/
def Done [Kraken.Labels] (data : BitVec 64) (d0 d : DataMem) (t : Nat) : Prop :=
  (∃ i < 56, d.get? (E.slot t + BitVec.ofNat 64 i) ≠ d0.get? (E.slot t + BitVec.ofNat 64 i)) ∧
    ∀ b ∈ E.slotBlocks d t, NoWrap b.1 b.2 ∧ ∀ i < b.2, ¬ E.PlanJ data (b.1 + BitVec.ofNat 64 i)

/-- **The job's heap**: the buffers of the written slots. -/
noncomputable def planHeap [Kraken.Labels] (data : BitVec 64) (d0 : DataMem) (d : DataMem) :
    List Region := by
  classical
  exact (List.range E.tasks).flatMap fun t ↦ if E.Done data d0 d t then E.slotBlocks d t else []

/-- **Slot `t` holds the part `p`** in `d`, its names' strings in the hints. -/
def PartIn (d : DataMem) (t : Nat) (p : List (String × Nat) × List Nat × Bool) : Prop :=
  ∃ hn hi np, PartAt d (E.slot t) hn hi np p ∧
    ∀ i (hk : i < p.1.length), ∀ b < (nameBytes p.1[i].1).length, E.HintMem (np i + BitVec.ofNat 64 b)

/-- **A claim's effect from `d` may be `d'`**: `d'` is `d` but in the claim's slots' first 49 bytes
and the blocks `B`, which do not wrap around and hold none of the job's bytes nor of its heap; each
slot of the claim holds its part, its buffers among `B`. -/
def EffOk [Kraken.Labels] (data : BitVec 64) (d0 : DataMem) (c : Claim) (d d' : DataMem) : Prop :=
  ∃ B : List Region,
    SameOutside d d' (fun q ↦ E.Written c.start c.stop q ∨ InRegions B q) ∧
    (∀ b ∈ B, NoWrap b.1 b.2 ∧ ∀ i < b.2, ¬ E.PlanJ data (b.1 + BitVec.ofNat 64 i) ∧
      ¬ InRegions (E.planHeap data d0 d) (b.1 + BitVec.ofNat 64 i)) ∧
    ∀ t, c.start ≤ t → t < c.stop → E.PartIn d' t (part E.L t) ∧ ∀ b ∈ E.slotBlocks d' t, b ∈ B

/-- **A claim's effect**: one memory `EffOk` allows (`d` if none does: never, for a claim that
returns). -/
noncomputable def planEff [Kraken.Labels] (data : BitVec 64) (d0 : DataMem) (c : Claim) (d : DataMem) :
    DataMem := by
  classical
  exact if h : ∃ d', E.EffOk data d0 c d d' then h.choose else d

/-- **Equal up to the allocator's choice of blocks**: the same job's bytes but for the slots'
first 49 bytes; on a slot written in either memory, the same part. -/
structure PlanSame [Kraken.Labels] (data : BitVec 64) (d0 : DataMem) (a b : DataMem) : Prop where
  outside : ∀ q, E.PlanJ data q → ¬ E.SlotW q → a.get? q = b.get? q
  parts : ∀ t < E.tasks, E.Done data d0 a t ∨ E.Done data d0 b t →
    ∀ p, E.PartIn a t p ↔ E.PartIn b t p

end TEnv

section
variable [Kraken.Labels]

/-- **The job's invariant**: the word at `data` holds `E.clo` and does not wrap around, memory
holds the environment, every slot is data memory that does not wrap around, apart from what the
claims read. -/
structure PlanInv (E : TEnv) (data : BitVec 64) (d : DataMem) : Prop where
  data : WordAt d data 8 E.clo.toNat ∧ NoWrap data 8
  envAt : E.EnvAt d
  slots : Mapped d E.out (56 * E.tasks) ∧ NoWrap E.out (56 * E.tasks)
  apart : ∀ q, InRange data 8 q ∨ E.Rd q → ¬ E.Slots 0 E.tasks q

/-- The job: the shim on `data`, one task per run of `1024` lists. -/
def planJob (E : TEnv) (data vt : BitVec 64) : Job :=
  ⟨data, vt, E.tasks, Kraken.label! ProverX64V3Clmul.Execute.ExecutePlanShim.entryLabel⟩

end

end

end ProverX64V3Clmul.PlanNew
