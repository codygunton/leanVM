module

public import ProverX64V3Clmul.Runtime.FirstOutReturn
public import ProverX64V3Clmul.Trace.Append.Body.Whole
public import ProverX64V3Clmul.Runtime.StopAbort
public import ProverX64V3Clmul.Shim.PoolEntry.EntryStatement
import ProverAsm.Runtime.ClaimDrains
import ProverAsm.Heavy
public meta import ProverX64V3Clmul.Trace.Append.Body.Whole
public meta import ProverX64V3Clmul.Runtime.StopAbort
public meta import ProverX64V3Clmul.Runtime.AllocAbort

/-!
# P.05: the first return of `RowSet::append` (x86-64)

**`P05AppendReturnFirst`**: the clause of P.05 on `RowSet::append`, for one execution. **`p05_appendReturn_first`** proves it, from `append_whole_in` at each host.
-/

namespace Wave0.Runtime

open NativeRustcX64 ProverAsm.Runtime
open ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Trace.Append

@[expose] public section

/-- **The functions that `RowSet::append` runs**, but for `drain`: itself, the three trampolines of its jobs, and the three that grow a `Vec`. -/
def AppendBodies : List (List Directive) :=
  [ProverX64V3Clmul.Execute.RowSetAppend.code, ProverX64V3Clmul.Execute.TraceRowsClosure0.code, ProverX64V3Clmul.Execute.TraceRowsClosure03.code, ProverX64V3Clmul.Execute.TraceRowsClosure02.code,
    ProverX64V3Clmul.Execute.SegmentsEventGrowOne.code, ProverX64V3Clmul.Runtime.ReserveCore.code, ProverX64V3Clmul.Runtime.FinishGrowCore.code]

/-- **The return of `RowSet::append`** in one execution `r` that is at its entry at the place `i`, in a state `m` with the call's precondition (`AppendCallSite`): `r` comes to the return address with the result (`AppendRetOff`), or it is at a failed allocation (`AllocAbort`).
Each place before, from `i` on, at the return address is inside a dispatch of the pool (`InDispatch`).

**Premises on the code and the library**: the functions that the call runs are placed, and the return address is in none of them and is no entry of the C library (`BackOff`); the C library answers as its contracts say (`LibraryAnswers`); the linkage table's entry of `__tls_get_addr` does not pass the return address (`StubOff`).
No contract of a function of the program is a premise, but those in `RuntimeContracts`, of which `drain`'s is used. -/
def P05AppendReturnFirst [Host] (rt : Runtime) (S Sw : Nat) (tb cell : BitVec 64) (off : Nat) : Prop :=
  BodiesPlaced (ProverX64V3Clmul.Pool.ParallelDrain.code :: AppendBodies) → RuntimeContracts rt S Sw tb cell off → LibraryAnswers rt rt.budget tb →
  ∀ Sappend Sd (C : CallG), C.tbk = tb → C.cell = cell → C.off = off → S ≤ Sd → Sd ≤ Sw → Sd + drainFrame ≤ Sappend → 56 ≤ Sd →
    ∀ r : Nat → MachineState, Trace r → (r 0).data.fsBase = Host.tp → ∀ i m, r i = ⟨m, Kraken.label! rowSetAppendSym⟩ → AppendCallSite rt Sappend Sw Sd C m →
      BackOff (ProverX64V3Clmul.Pool.ParallelDrain.code :: AppendBodies) (retOf m) → StubOff (retOf m) →
      FirstBack rt S Sw cell off r i (retOf m) fun st ↦ AllocAbort st ∨ ∃ (σ' : RtState) (l' : Nat → BitVec 64 × Nat), Body.AppendRetOff rt Sappend C m σ' l' st

end

host_same AllocAbort AppendCallSite Body.AppendRetOff

private theorem bodies_apart : (AppendBodies.all fun F ↦ apart F ProverX64V3Clmul.Pool.ParallelDrain.code) = true := by heavy_decide

public section

/-- **The clause holds.** -/
theorem p05_appendReturn_first [H : Host] {rt : Runtime} {S Sw : Nat} {tb cell : BitVec 64} {off : Nat} : P05AppendReturnFirst rt S Sw tb cell off := by
  intro hb C L Sa Sd G ht hc ho h1 h2 h3 h4 r hr hbase i m hi hm hO hs
  refine firstBack hr hbase hb bodies_apart C L hO hs fun H' W ↦ ?_
  have hm' : @AppendCallSite H' rt Sa Sw Sd G m := by rw [AppendCallSite.hostSame W.same]; exact hm
  have pl : ∀ {c}, c ∈ AppendBodies → ∃ k, @Placed H' c k := fun hc ↦ W.code _ hc
  have hbud : rt.budget ≤ S := C.1.1.1
  have e : drainFrame = 128 := rfl
  have hSa : S ≤ Sa := by omega
  have hl : @Kraken.label! (@instLabelsOfHost H) rowSetAppendSym = @Kraken.label! (@instLabelsOfHost H') rowSetAppendSym := by rw [W.same.labels]
  obtain ⟨_, p1⟩ := pl (c := ProverX64V3Clmul.Execute.RowSetAppend.code) (by simp [AppendBodies])
  obtain ⟨_, p2⟩ := pl (c := ProverX64V3Clmul.Execute.TraceRowsClosure0.code) (by simp [AppendBodies])
  obtain ⟨_, p3⟩ := pl (c := ProverX64V3Clmul.Execute.TraceRowsClosure03.code) (by simp [AppendBodies])
  obtain ⟨_, p4⟩ := pl (c := ProverX64V3Clmul.Execute.TraceRowsClosure02.code) (by simp [AppendBodies])
  obtain ⟨_, p5⟩ := pl (c := ProverX64V3Clmul.Execute.SegmentsEventGrowOne.code) (by simp [AppendBodies])
  obtain ⟨_, p6⟩ := pl (c := ProverX64V3Clmul.Runtime.ReserveCore.code) (by simp [AppendBodies])
  obtain ⟨_, p7⟩ := pl (c := ProverX64V3Clmul.Runtime.FinishGrowCore.code) (by simp [AppendBodies])
  have hd := W.drain Sd h1 h2
  have X := W.library
  rw [← hc, ← ho] at hd
  have run := @Body.append_whole_in H' (@AllocAbort H') _ rt Sa Sw Sd _ _ _ _ G (r i) p1 p2 p3 p4 (@DrainSpecMachine.claims H' _ _ _ _ hd) (@ProverX64V3Clmul.Runtime.GrowOneAbortFor.stop H' _ _ _ _ _ (ProverX64V3Clmul.Runtime.event_abort p5 p7 X.malloc X.realloc (by omega)))
    (MallocSpec.up X.malloc (by omega)) (ProverX64V3Clmul.Runtime.reserve_core_few p6 p7 X.malloc X.realloc (by omega) (by decide) (by decide) (by decide) (by decide)) (ht ▸ TlsGetAddrSpec.up X.tls (by omega)) X.plt (FreeSpec.up X.free (by omega)) h4 (by omega) (by rw [hi]; exact hm') (by rw [hi, hl])
  rw [AllocAbort.hostSame W.same] at run
  simp only [Body.AppendRetOff.hostSame W.same, hi] at run ⊢
  exact run

end

end Wave0.Runtime

#guard_axioms Wave0.Runtime.p05_appendReturn_first
