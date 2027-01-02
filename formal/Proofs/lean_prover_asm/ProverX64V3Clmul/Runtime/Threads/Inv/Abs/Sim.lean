import ProverX64V3Clmul.Runtime.Threads.Inv.Abs.Machine
import ProverX64V3Clmul.Runtime.Threads.Design.X64

/-!
# From x86-64 to the abstract pool: a simulation between two instances of our `Arch`

`Abs.arch` is an instance of `Design/Run.lean`'s `Arch`: its `Step`, `Flush`, `Reach` and `Run` are ours, buffers,
`Ent.Pass` and draining steps included. It is a SECOND instance beside `X64.arch lib Call Spawn`, with other types
(`TL` for `MachineState`, `Abs.Ent` for `X64.Ent`, `Abs.Mem` for `DataMem`). An invariant proved on `Abs.arch` reaches
the x86 runs only through a simulation between the two instances, stated here:

- `Sim A B R`: every step of `A` from related states is matched by a step of the same thread of `B` or by none
  (a stutter), and every flush by a flush of the same thread or by none, the ends related again; `R` relates the buffers entry by entry (cut to the tracked bytes, fence markers kept: `bufOf`), so a matched flush moves the
  matched entry and an x86 flush of an untracked entry is a stutter (the store buffer is on both sides);
- `reach_sim` (proved): a simulation carries reachability, so every state an x86 run reaches is related to one the
  abstract pool reaches, where the invariant holds;
- `PoolSim` (stated, not proved): for a site's layout and claims, a relation with the initial states related, and a
  simulation of `X64.arch` by `Abs.arch` on it. Its proof is the link of the walks: per pool instruction of the pin
  (`Pool/*` walks), the x86 step's entries (`entriesOf`) against the abstract step's, and the claims' x86 steps as
  the abstract `cl` step.
-/

namespace ProverAsm.Threads.Inv.Abs

open NativeRustcX64 ProverAsm.Threads

/-- **A simulation of `A` by `B` on `R`**, step for step and flush for flush, or a stutter. -/
def Sim {L M E G L' M' E' G' : Type} (A : Arch L M E G) (B : Arch L' M' E' G')
    (R : Sys L M E G → Sys L' M' E' G' → Prop) : Prop :=
  ∀ S T, R S T →
    (∀ i S', Step A i S S' → ∃ T', (Step B i T T' ∨ T' = T) ∧ R S' T') ∧
    (∀ i S', Flush A i S S' → ∃ T', (Flush B i T T' ∨ T' = T) ∧ R S' T')

/-- **A simulation carries reachability.** -/
theorem reach_sim {L M E G L' M' E' G' : Type} {A : Arch L M E G} {B : Arch L' M' E' G'}
    {R : Sys L M E G → Sys L' M' E' G' → Prop} (hs : Sim A B R) {S0 S : Sys L M E G} (h : Reach A S0 S)
    {T0 : Sys L' M' E' G'} (h0 : R S0 T0) : ∃ T, Reach B T0 T ∧ R S T := by
  induction h with
  | refl => exact ⟨T0, .refl _, h0⟩
  | tail i _ hst ih =>
    obtain ⟨T, hT, hR⟩ := ih
    obtain ⟨T', hT', hR'⟩ := (hs _ _ hR).1 i _ hst
    rcases hT' with hT' | rfl
    · exact ⟨T', .tail i hT hT', hR'⟩
    · exact ⟨_, hT, hR'⟩
  | flush i _ hfl ih =>
    obtain ⟨T, hT, hR⟩ := ih
    obtain ⟨T', hT', hR'⟩ := (hs _ _ hR).2 i _ hfl
    rcases hT' with hT' | rfl
    · exact ⟨T', .flush i hT hT', hR'⟩
    · exact ⟨_, hT, hR'⟩

/-- An x86 entry as an abstract one, cut to the bytes `B` the abstract pool tracks, with the same two flags. -/
def entOf (B : Addr → Prop) [DecidablePred B] (e : X64.Ent) : Ent := ⟨e.bytes.filter fun x ↦ B x.1, e.nt, e.fence⟩

/-- An abstract entry the abstract buffer keeps: one with a tracked byte, or a fence marker (it orders the rest). -/
def Ent.kept (e : Ent) : Bool := !e.bytes.isEmpty || e.fence

/-- An x86 buffer as an abstract one: each group's entries cut to `B`, those with nothing left and no fence dropped
(their flushes are the abstract side's stutters); the groups kept, so a flush's group structure is the same. -/
def bufOf (B : Addr → Prop) [DecidablePred B] (b : List (List X64.Ent)) : List (List Ent) :=
  b.map fun g ↦ (g.map (entOf B)).filter Ent.kept

/-- **The relation's frame**: the memories agree on the bytes `B` (the pool's words, the workers' own bytes, the
claims' input and outputs), each thread's buffer is the abstract one entry by entry (`entOf`), and each thread is at
the abstract place `pc` names, its registers as `regs` reads them. -/
def Frame [Host] {G : Type} (B : Addr → Prop) [DecidablePred B] (pc : Nat → MachineState → Option TL)
    (S : Sys MachineState DataMem X64.Ent G) (T : Sys TL Mem Ent Unit) : Prop :=
  (∀ q, B q → T.mem q = S.mem.get? q) ∧ (∀ i, T.buf i = bufOf B (S.buf i)) ∧
    (∀ i, (∃ t, S.thr i = some t) ↔ (∃ t, T.thr i = some t)) ∧
    ∀ i t t', S.thr i = some t → T.thr i = some t' → pc i t.st = some t'.st ∧ t'.mode = t.mode

/-- **The pool's simulation** (stated, not proved): for the site `Si` of the abstract pool, the x86 code of the pin
laid out at the site, its claims, and a start `S0`: a relation inside `Frame`, with `S0` related to an abstract
start where every worker is at its loop or start, and a simulation of `X64.arch` by `Abs.arch Si`. -/
def PoolSim [Host] (lib : Int64 → Prop) {G : Type} (Call : X64.LibCalls G)
    (Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop) (Si : Site)
    (B : Addr → Prop) [DecidablePred B] (pc : Nat → MachineState → Option TL) (S0 : Sys MachineState DataMem X64.Ent G)
    (T0 : Sys TL Mem Ent Unit) : Prop :=
  ∃ R, (∀ S T, R S T → Frame B pc S T) ∧ R S0 T0 ∧ Sim (X64.arch lib Call Spawn) (arch Si) R

end ProverAsm.Threads.Inv.Abs
