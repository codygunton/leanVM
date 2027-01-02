module

public import ProverX64V3Clmul.Runtime.FirstOutReturn
public import ProverX64V3Clmul.Shim.PoolEntry.FrozenFixed
import ProverX64V3Clmul.Shim.PoolEntry.Fill
import ProverX64V3Clmul.Shim.PoolEntry.FillPart
import ProverAsm.Layout.TableFill.Spec
import ProverAsm.Layout.TableFill.Keccak.Claim
import ProverAsm.Heavy
public meta import ProverX64V3Clmul.Shim.PoolEntry.FrozenFixed

/-!
# P.05: the first return of a table's fill (x86-64)

**`P05TableFillReturnFirst`**: the clause of P.05 on the fills, for one execution. **`p05_tableFillReturn_first`** proves it, from the theorem on a fill at each host.
-/

namespace Frozen.P05

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64
open ProverAsm.Contract.Layout
open ProverX64V3Clmul.DispKit
open Wave0.Runtime

@[expose] public section

/-- **The state at the call of a fill**: the entry that the fill's proof starts from, and the pool's placement. -/
def FillCallAt [Host] (rt : Runtime) (Sf : Nat) (σ : RtState) (T : Nat) (p wp cell tb : BitVec 64) (sc : Scratches) (kind : ProverAsm.Model.Witness.Tables.TableKind) (a : FillArgs) (m : MachineData) : Prop :=
  ProverAsm.Layout.TableFill.Entry ⟨rt, Sf, σ, T, p, wp, cell, tb, sc, kind, a, m, none⟩ ∧ PoolPlacement σ T p wp cell sc m.dmem

/-- **The result of a fill**, from the state `m` at its call to `m'` at its return: what the dispatch leaves, with the pool placed and `IN_TASK` clear; the table of powers; the number of the columns; and each window of the table's height holds its column (`kind.fill`). -/
def FillResult [Host] (rt : Runtime) (Sf : Nat) (σ : RtState) (T : Nat) (p wp cell tb : BitVec 64) (sc : Scratches) (kind : ProverAsm.Model.Witness.Tables.TableKind) (a : FillArgs) (m m' : MachineData) : Prop :=
  let ctx := reg m .rsi
  let cols := kind.fill (a.ctx kind) a.out
  ∃ σ' lines, DispatchPostAt rt Sf σ σ' p wp cell T sc
    (fun q => InRegions a.regions q ∨ InRange (ctx + 96#64) 8 q ∨ InRange (addrOf gPowTablesLabel) 56 q ∨ InRegions (gPowBlocks m'.dmem) q) m.dmem lines m m' ∧
    PoolPlacement σ' T p wp cell { sc with lines := lines } m'.dmem ∧
    WordAt m'.dmem (tb + addrOf inTaskDtpoffLabel) 1 0 ∧ GPowTablesAt σ' m'.dmem ∧
    ProverAsm.Statement.Commit.UsizeAt m'.dmem (ctx + 96#64) kind.nCommittedColumns ∧
    ∀ i (h : i < a.windows.length), a.windows[i].2 = a.height → ProverAsm.Statement.Commit.KsAt m'.dmem a.windows[i].1 (cols.getD i #[]).toList

/-- **The return of a table's fill** in one execution `r` that is at its entry at the place `i`, in a state `m` as `FillCallAt` says: `r` comes to the return address, with RSP 8 above, with the result (`FillResult`). Only where some row of the trace is not one of its table (`OpsFit` fails) it can be at a stop instead: then the fill panics.
Each place before, from `i` on, at the return address is inside a dispatch of the pool (`InDispatch`).

**Premises on the code and the library**: the functions that the fill runs are placed, and the return address is in none of them and is no entry of the C library (`BackOff`); the C library answers as its contracts say (`LibraryAnswers`); the linkage table's entry of `__tls_get_addr` does not pass the return address (`StubOff`).
`ClaimStack`: a worker's stack holds a claim of `KECCAK`. -/
def P05TableFillReturnFirst [Host] (rt : Runtime) (S Sw Sf Sd : Nat) (cell tb : BitVec 64) (off : Nat) : Prop :=
  BodiesPlaced (ProverX64V3Clmul.Pool.ParallelDrain.code :: (FillBodies ++ FillBodiesMore)) → RuntimeContracts rt S Sw tb cell off → LibraryAnswers rt rt.budget tb →
  S ≤ Sd → Sd ≤ Sw → S + 72464 ≤ Sf → 72464 + Sd + drainFrame ≤ Sf → ClaimStack rt Sd →
  ∀ v kind, (v, kind) ∈ tableKinds → ∀ σ T p wp (sc : Scratches) a, sc.tbs 0 = tb → sc.off = off →
    ∀ r : Nat → MachineState, Trace r → (r 0).data.fsBase = Host.tp → ∀ i m, r i = ⟨m, Kraken.label! v.fill⟩ → FillCallAt rt Sf σ T p wp cell tb sc kind a m →
      BackOff (ProverX64V3Clmul.Pool.ParallelDrain.code :: (FillBodies ++ FillBodiesMore)) (retOf m) → StubOff (retOf m) →
      FirstBack rt S Sw cell off r i (retOf m) fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ FillResult rt Sf σ T p wp cell tb sc kind a m st.data) ∨ (AtStop st ∧ ¬ OpsFit a.trace a.prog)

end

host_same FillCallAt FillResult

private theorem bodies_apart : ((FillBodies ++ FillBodiesMore).all fun F ↦ apart F ProverX64V3Clmul.Pool.ParallelDrain.code) = true := by heavy_decide

public section

/-- A fill at a host, from the contracts that it uses. -/
private theorem fill_run [Host] {rt : Runtime} {S Sf Sd off : Nat} {cell tb : BitVec 64} (hb : BodiesPlaced (FillBodies ++ FillBodiesMore)) (hbS : rt.budget ≤ S) (L : ProverAsm.Runtime.X64.PoolInit.LibraryAt rt rt.budget tb) (hbc : BcmpSpecDf rt.budget)
    (hd : DrainSpec rt Sd cell off) (h1 : S ≤ Sd) (h3 : S + 72464 ≤ Sf) (h4 : 72464 + Sd + drainFrame ≤ Sf) (hs : ClaimStack rt Sd) {v : TableVtable} {kind : ProverAsm.Model.Witness.Tables.TableKind} (hk : (v, kind) ∈ tableKinds)
    {σ : RtState} {T : Nat} {p wp : BitVec 64} {sc : Scratches} {a : FillArgs} (ho : sc.off = off) {m : MachineData} (h : FillCallAt rt Sf σ T p wp cell tb sc kind a m) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ FillResult rt Sf σ T p wp cell tb sc kind a m st.data) ∨ (AtStop st ∧ ¬ OpsFit a.trace a.prog)) ⟨m, Kraken.label! v.fill⟩ := by
  have b1 : BodiesPlaced FillBodies := fun c hc ↦ hb c (List.mem_append_left _ hc)
  have b2 : BodiesPlaced FillBodiesMore := fun c hc ↦ hb c (List.mem_append_right _ hc)
  have run := fun {Stp} hst hok ↦ ProverX64V3Clmul.Shim.PoolEntry.fillReturn_of_clause
    (ProverX64V3Clmul.Shim.PoolEntry.fillClause_of b1 hbS hd (L.memcpy.up hbS) (L.tls.up hbS) L.plt h1 h3 h4 ⟨L.memcpy, L.memmove, L.memset, hbc⟩ hk
      ((ProverAsm.Layout.TableFill.fillClaimS_placed b1 (b2 _ (List.mem_singleton_self _)) hs.1 hs.2 kind).claimAt Stp)) σ T p wp sc a ho hst hok m h
  by_cases hO : OpsFit a.trace a.prog
  · exact (run (hO.stop fun _ ↦ False) ⟨fun _ h ↦ h.elim, .inl fun _ h ↦ h.elim⟩).mono fun _ h ↦ h.imp_right False.elim
  · exact (run (Stp := AtStop) inferInstance ProverAsm.Layout.TableFill.stopsOk_atStop).mono fun _ h ↦ h.imp_right (⟨·, hO⟩)

/-- **The clause holds.** -/
theorem p05_tableFillReturn_first [H : Host] {rt : Runtime} {S Sw Sf Sd : Nat} {cell tb : BitVec 64} {off : Nat} : P05TableFillReturnFirst rt S Sw Sf Sd cell tb off := by
  intro hb C L h1 h2 h3 h4 hs v kind hk σ T p wp sc a _ ho r hr hbase i m hi hm hO hS
  refine firstBack hr hbase hb bodies_apart C L hO hS fun H' W ↦ ?_
  have hl : @Kraken.label! (@instLabelsOfHost H) v.fill = @Kraken.label! (@instLabelsOfHost H') v.fill := by rw [W.same.labels]
  have run := @fill_run H' rt S Sf Sd off cell tb W.code C.1.1.1 W.library W.bcmp (W.drain Sd h1 h2) h1 h3 h4 hs v kind hk σ T p wp sc a ho m (by rw [FillCallAt.hostSame W.same]; exact hm)
  rw [FillResult.hostSame W.same, W.same.labels] at run
  rw [hi]
  exact run

end

end Frozen.P05

#guard_axioms Frozen.P05.p05_tableFillReturn_first
