module

public import ProverX64V3Clmul.Runtime.GrowOneAbort
public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.Entry
public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.PopStep
public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.StoreOk
public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.StoreErr
import ProverAsm.Heavy

/-!
# `Mem::spread` (x86-64): the contract

`mem_spread_spec`: `Mem::spread` meets `MemSpreadSpec` with `S + 352` bytes of stack, from the
contracts of its callees with `S`: `malloc` and `free`, `Mem::grow`, `Mem::conflict` and
`RawVec<u32>::grow_one`. Each call's pieces (`spread_of_pieces`): the entry (`entry_step`), the head
to the pop (`top_step`), the pop (`pop_step`), the stores (`store_ok`, `store_err`), the free
(`free_step`) and the end of an empty stack (`done_step`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.Spread

open ProverX64V3Clmul.Runtime (GrowOneAbortFor GrowFits)
open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.MemSpread

section
variable [Host] {k : Nat}

/-- **`Mem::spread` meets its contract**, for each fact `B` of the program that reads only its sites, the table of `g`'s powers kept. -/
public theorem mem_spread_keepOf {B : DataMem → BitVec 64 → Prop} (hB : Framed B) (hp : Placed code k) {rt : Runtime} {S : Nat}
    (hmal : MallocSpec rt S) (hfree : FreeSpec rt S) (hg : MemGrowSpec rt S)
    (hc : MemConflictSpecOf B rt S) (hgo : GrowOneAbortFor u32GrowOneLabel 4 4 rt S) :
    MemSpreadKeepSpecOf B rt (S + 352) := by
  refine spread_of_pieces hp fun c hrt hS hP ↦ ?_
  subst hrt hS
  exact ⟨entry_step hP hp hmal, top_step hP hp, pop_step hP hp, store_ok hP hp hg hgo,
    store_err hB hP hp hg hc hfree, free_step hP hp hfree, done_step hP hp hfree⟩

/-- **`Mem::spread` meets its contract**, the table of `g`'s powers kept. -/
public theorem mem_spread_keep (hp : Placed code k) {rt : Runtime} {S : Nat}
    (hmal : MallocSpec rt S) (hfree : FreeSpec rt S) (hg : MemGrowSpec rt S)
    (hc : MemConflictBareSpec rt S) (hgo : GrowOneAbortFor u32GrowOneLabel 4 4 rt S) :
    MemSpreadKeepSpec rt (S + 352) :=
  mem_spread_keepOf SitesShort.of_foot hp hmal hfree hg hc hgo

/-- **`Mem::spread` meets `MemSpreadSpec`.** -/
public theorem mem_spread_spec (hp : Placed code k) {rt : Runtime} {S : Nat}
    (hmal : MallocSpec rt S) (hfree : FreeSpec rt S) (hg : MemGrowSpec rt S)
    (hc : MemConflictBareSpec rt S) (hgo : GrowOneAbortFor u32GrowOneLabel 4 4 rt S) :
    MemSpreadSpec rt (S + 352) :=
  (mem_spread_keep hp hmal hfree hg hc hgo).spread

end

#guard_axioms mem_spread_keepOf
#guard_axioms mem_spread_keep
#guard_axioms mem_spread_spec

end ProverX64V3Clmul.Execute.WalkMem.Spread
