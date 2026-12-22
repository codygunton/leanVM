module

public import ProverX64V3Clmul.PlanNew.Specs
public import Bridge.ProverAsm.Statement.Runtime.Alloc

/-!
# `Plan::new`'s job: the claim's loop and the shim (x86-64)

The job's machine code is `map_collect`'s claim closure (`for_each`'s closure with `map_collect`'s
and `Plan::new`'s closures inlined, `ExecutePlanClosure0`) and the shim that calls it
(`call_once`, `ExecutePlanShim`). The closure, on the tasks `[start, stop)` (RSI, RDX), reads the
job's environment through RDI: `[[&out, &f]]`, `out` the parts' buffer, `f` holding the lists'
`Vec` (`TEnv`). For each task `t` it builds the names' `Vec`, the index (the empty `RawTable`, its
32 bytes `emptyTableLabel`'s constant) and the printing flag on its frame, runs the hints'
iterator (`PlanNextSpec`) over the lists `[1024 t, min (1024 (t + 1)) n)` collecting the hints'
numbers into a `Vec<u32>` (`malloc`, then `realloc` as it grows), frees the index's table, and
writes the part `(names, ids, printing)` at `out + 56 t`.

- `TaskPre`: the closure's precondition, the environment's words, the lists, the empty table's
  constant, the parts' slots of the claim, and how they lie apart.
- `TaskPost`: each slot `t` holds `part L t` (`PartAt`), its names pointing into the hints, its two
  buffers blocks handed out during the call and live; the live blocks are the old ones and these;
  memory changed only in the slots, the runtime's memory, the stack and the unmapped.
- `PlanTaskSpec`: the closure's contract, `PlanShimSpec`: the shim's, the same pre- and
  postcondition at the shim's entry.
-/

namespace ProverX64V3Clmul.PlanNew

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.HashTable ProverAsm.Statement.TranscriptTier
open ProverAsm.Statement.RawVec ProverAsm.Model.Execute

@[expose] public section

/-- The 32 bytes the closure copies into its frame as the empty index: the static empty group's
address, then a mask, a growth and a count of `0`. -/
def emptyTableLabel : Label := ".Lanon.607ba1a7bd7acfc380732952602b524f.15"

/-- **The job's environment**: the closure's words `clo` (`[&base, &f]`), `base` holding the parts'
buffer `out`, `f` holding the lists' `Vec` at `lists` (pointer at `8`, length at `16`); the lists
`L` at `lp`, their hints at `hp`, their names at `sp`; the static empty group `grp`. -/
structure TEnv where
  clo : BitVec 64
  base : BitVec 64
  f : BitVec 64
  lists : BitVec 64
  out : BitVec 64
  lp : BitVec 64
  hp : Nat → BitVec 64
  sp : Nat → Nat → BitVec 64
  L : List (List RHint)
  grp : BitVec 64

namespace TEnv

variable (E : TEnv)

/-- The job's tasks: one per run of `1024` lists. -/
def tasks : Nat := (E.L.length + listsPerTask - 1) / listsPerTask

/-- Task `t`'s slot, 56 bytes. -/
def slot (t : Nat) : BitVec 64 := E.out + BitVec.ofNat 64 (56 * t)

/-- The iterator's view of the lists (the iterator's own words do not matter here). -/
def ghost : NGhost := ⟨0, 0, 0, 0, E.lp, E.hp, E.sp, E.L, 0⟩

/-- The bytes of the lists, their hints and their names. -/
def HintMem (q : BitVec 64) : Prop := E.ghost.HintMem q

/-- The words the closure reads: the environment's chain, the empty table's constant and the static
empty group. -/
def rdRegions [Kraken.Labels] : List Region :=
  [(E.clo, 16), (E.base, 8), (E.f, 8), (E.lists, 24), ((Kraken.label! emptyTableLabel).toBitVec, 32),
    (E.grp, 16)]

/-- The bytes the job reads: `rdRegions` and the hints. -/
def Rd [Kraken.Labels] (q : BitVec 64) : Prop := InRegions E.rdRegions q ∨ E.HintMem q

/-- The slots of the tasks `[start, stop)`. -/
def Slots (start stop : Nat) (q : BitVec 64) : Prop := InRange (E.slot start) (56 * (stop - start)) q

/-- The bytes the closure writes in the slots of the tasks `[start, stop)`: each slot's first 49
(the two `Vec`s and the flag; the 7 bytes of padding are kept). -/
def Written (start stop : Nat) (q : BitVec 64) : Prop :=
  ∃ t, start ≤ t ∧ t < stop ∧ InRange (E.slot t) 49 q

/-- **Memory holds the environment**: the chain's words, the lists, the empty table's constant
(the group's address, then three zero words), the group's 16 `EMPTY` bytes, 16-aligned; what the
job reads is data memory, the group apart from the hints. -/
structure EnvAt [Kraken.Labels] (d : DataMem) : Prop where
  clo : WordAt d E.clo 8 E.base.toNat ∧ WordAt d (E.clo + 8#64) 8 E.f.toNat
  base : WordAt d E.base 8 E.out.toNat
  f : WordAt d E.f 8 E.lists.toNat
  lists : WordAt d (E.lists + 8#64) 8 E.lp.toNat ∧ WordAt d (E.lists + 16#64) 8 E.L.length
  lsAt : ListsAt d E.lp E.hp E.sp E.L
  empty : WordAt d (Kraken.label! emptyTableLabel).toBitVec 8 E.grp.toNat ∧
    ∀ i < 3, WordAt d ((Kraken.label! emptyTableLabel).toBitVec + BitVec.ofNat 64 (8 + 8 * i)) 8 0
  grpAlign : E.grp.toNat % 16 = 0
  grpBytes : ∀ j < 16, d.get? (E.grp + BitVec.ofNat 64 j) = some 0xFF
  noWrap : ∀ r ∈ E.rdRegions, NoWrap r.1 r.2
  mapped : ∀ q, E.Rd q → (d.get? q).isSome
  grpApart : ∀ q, E.HintMem q → ¬ InRange E.grp 16 q

end TEnv

section
variable [Kraken.Labels]

/-- **The closure's precondition** on the tasks `[start, stop)` with `S` bytes of stack, the runtime
at `σ`: RDI points at the closure's words' address `E.clo`, RSI and RDX the range, inside the
tasks; the direction flag clear, RSP `8` modulo `16`, the runtime's precondition; memory holds the
environment; the claim's slots are data memory that does not wrap around, apart from what the job
reads; what the job reads and writes is not the runtime's, off its GOT slots and off the stack. -/
structure TaskPre (rt : Runtime) (S : Nat) (E : TEnv) (σ : RtState) (start stop : Nat)
    (m : MachineData) : Prop where
  env : WordAt m.dmem (reg m .rdi) 8 E.clo.toNat
  rsi : (reg m .rsi).toNat = start
  rdx : (reg m .rdx).toNat = stop
  range : start < stop ∧ stop ≤ E.tasks
  df : m.df = false
  align : (rspOf m).toNat % 16 = 8
  rt : RtPre rt S σ m
  envAt : E.EnvAt m.dmem
  slots : Mapped m.dmem (E.slot start) (56 * (stop - start)) ∧ NoWrap (E.slot start) (56 * (stop - start))
  apart : ∀ q, E.Rd q → ¬ E.Slots start stop q
  off : ∀ q, E.Rd q ∨ E.Slots start stop q → ¬ σ.own q ∧ GotApart q 1 ∧ ¬ scratchRet m S q

/-- Task `t`'s two buffers: the names' (24-byte elements) and the hints' numbers' (`u32`s). -/
def partBlocks (hn hi : VecHdr) : List Region := hn.block 24 ++ hi.block 4

/-- **The closure's postcondition** from the runtime at `σ`: the runtime goes to `σ'`, memory changed
only in the claim's slots' first 49 bytes (`RtPost`; the runtime owns none of the slots after);
each slot `t` holds the
part `part L t`, the names' strings in the hints, its buffers `hn t`, `hi t` live and handed out
during the call; the live blocks are the old ones and these (the index's tables and the replaced
buffers freed); the callee-saved registers kept, the direction flag clear. -/
def TaskPost (rt : Runtime) (S : Nat) (E : TEnv) (σ : RtState) (start stop : Nat)
    (m m' : MachineData) : Prop :=
  ∃ (σ' : RtState) (hn hi : Nat → VecHdr) (np : Nat → Nat → BitVec 64),
    RtPost rt S σ σ' (E.Written start stop) m m' ∧ NotOwned σ' [(E.slot start, 56 * (stop - start))] ∧
    (∀ t, start ≤ t → t < stop →
      PartAt m'.dmem (E.slot t) (hn t) (hi t) (np t) (part E.L t) ∧
      (∀ i (hk : i < (part E.L t).1.length), ∀ b < (nameBytes (part E.L t).1[i].1).length,
        E.HintMem (np t i + BitVec.ofNat 64 b)) ∧
      BlocksLive σ' m'.dmem (partBlocks (hn t) (hi t)) ∧
      ∀ b ∈ partBlocks (hn t) (hi t), Handed S σ σ' (fun _ ↦ False) m m' b.1 b.2) ∧
    (∀ b, b ∈ σ'.live ↔ b ∈ σ.live ∨ ∃ t, start ≤ t ∧ t < stop ∧ b ∈ partBlocks (hn t) (hi t)) ∧
    m'.df = false

end

section
variable [Host]

/-- **The claim's loop's contract**: from every runtime state, on every range of tasks, the parts
written; or a stop (a failed allocation, a capacity overflow). -/
def PlanTaskSpec (rt : Runtime) (S : Nat) (E : TEnv) : Prop :=
  ∀ σ start stop, SpecOrStop (Kraken.label! ProverX64V3Clmul.Execute.ExecutePlanClosure0.entryLabel)
    (TaskPre rt S E σ start stop) (TaskPost rt S E σ start stop)

/-- **The shim's contract**: the claim's loop's, at the shim's entry (RDI the job's environment,
the word holding `E.clo`). -/
def PlanShimSpec (rt : Runtime) (S : Nat) (E : TEnv) : Prop :=
  ∀ σ start stop, SpecOrStop (Kraken.label! ProverX64V3Clmul.Execute.ExecutePlanShim.entryLabel)
    (TaskPre rt S E σ start stop) (TaskPost rt S E σ start stop)

end

end

end ProverX64V3Clmul.PlanNew
