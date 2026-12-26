module

public import ProverX64V3Clmul.Execute.SegRun.Top.Cuts
public import ProverX64V3Clmul.Execute.WalkMem.CallHoleErr
public import ProverX64V3Clmul.Execute.WalkMem.OfContractsAll
import ProverAsm.Heavy

/-!
# The merge's calls of `Mem::conflict` and `Mem::spread`, from the runtime's contracts

The merge's events (`Top/Merge/EventCuts.lean`) call `Mem::conflict` on a written cell that holds
another word and `Mem::spread` on a linked one, with `c.S + walkFrame` bytes of stack, and leave the
hole alone. Both calls' errors own a new block (`eb`), which the merge drops.

- `memConflict_run`: `Mem::conflict`'s contract there: its 80 bytes and `ExecError::new`'s 544;
- `memSpread_run`: `Mem::spread`'s: its 352 bytes and `Mem::conflict`'s.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.X64
open ProverX64V3Clmul.Hints (HeapCalls)
open ProverX64V3Clmul.Execute.WalkMem

public section

variable [Host] {rt : Runtime} {c : Ctx} {S0 S : Nat}

/-- `Mem::conflict`'s contract from the runtime's: 624 bytes of stack above `S0`. -/
theorem memConflict_of_calls (hp : WalkMemPlaced) (hc : HeapCalls rt S0) (h32 : 32 ≤ S0)
    (hS : S0 + 624 ≤ S) : MemConflictSpec rt S := by
  obtain ⟨_, hk⟩ := hp.conflict
  have h := Conflict.memConflict_spec hk (execErrorNew_of_calls hp hc h32 (S := S - 80) (by omega))
  rwa [Nat.sub_add_cancel (by omega)] at h

/-- `Mem::spread`'s contract from the runtime's: 976 bytes of stack above `S0`. -/
theorem memSpread_of_calls (hp : WalkMemPlaced) (hc : HeapCalls rt S0) (h32 : 32 ≤ S0)
    (hS : S0 + 976 ≤ S) : MemSpreadSpec rt S := by
  obtain ⟨_, hk⟩ := hp.spread
  obtain ⟨_, hg⟩ := hp.memGrow
  obtain ⟨_, hcg⟩ := hp.cellGrowOne
  obtain ⟨_, hu⟩ := hp.u32GrowOne
  obtain ⟨_, hf⟩ := hp.finishGrow
  have h := Spread.mem_spread_spec hk (S := S - 352) (hc.malloc.up (by omega)) (hc.free.up (by omega))
    (memGrow_of_contracts hg hcg hf hc.malloc hc.calloc hc.realloc (by omega))
    (memConflict_of_calls hp hc h32 (by omega))
    (GrowOneU32.u32_spec hu (FinishGrow.fg_spec hf hc.malloc hc.realloc (Nat.le_refl _)) (by omega))
  rwa [Nat.sub_add_cancel (by omega)] at h

/-- **`Mem::conflict` at the merge**: `walk::<Mem>`'s frame holds what it needs above `S0`. -/
theorem memConflict_run (hp : WalkMemPlaced) (hc : HeapCalls c.rt S0) (h32 : 32 ≤ S0) (hS : S0 ≤ c.S) :
    MemConflictHoleSpec c.rt (c.S + walkFrame) :=
  memConflictHole_of_holed fun _ hH ↦ memConflict_of_calls hp (hc.holed hH) h32 (by
    show S0 + 624 ≤ c.S + 2688; omega)

/-- **`Mem::spread` at the merge**: `walk::<Mem>`'s frame holds what it needs above `S0`. -/
theorem memSpread_run (hp : WalkMemPlaced) (hc : HeapCalls c.rt S0) (h32 : 32 ≤ S0) (hS : S0 ≤ c.S) :
    MemSpreadHoleSpec c.rt (c.S + walkFrame) :=
  memSpreadHole_of_holed fun _ hH ↦ memSpread_of_calls hp (hc.holed hH) h32 (by
    show S0 + 976 ≤ c.S + 2688; omega)

end

#guard_axioms memConflict_run
#guard_axioms memSpread_run

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
