module

public import ProverX64V3Clmul.Execute.ExecOnce.CallEnds
public import ProverX64V3Clmul.Runtime.BodyOff
public import Bridge.ProverX64V3Clmul.Code.Prove.CpuProve
public import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution
public import ProverX64V3Clmul.Runtime.OwnEnd
import Bridge.ProverAsm.StatementX64.Functions
public meta import ProverX64V3Clmul.Runtime.BodyOff
public meta import Bridge.ProverX64V3Clmul.Code.Prove.CpuProve
public meta import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution
public meta import Bridge.ProverX64V3Clmul.Code.Pool.TopologyTopologyClosure0
public meta import Bridge.ProverX64V3Clmul.Code.Pool.ParallelPoolClosure0
import ProverAsm.Heavy

/-!
# A listed stop between 23 and 69, or between 69 and 118, is inside the one call of that stretch (x86-64)

From 23 of `cpu::prove` to 69 of `prove_execution` the code makes one call, `memcpy`, and has no allocation. From 69 to 118 or 112 it makes one call, `layout_of`.

- `SetupKind`: a setup's ends are stop entries, or the setup's own entry. `TopoOwn` and `PoolOwn` are of this kind (`topoOwn_kind`, `poolOwn_kind`);
- **`listed_in_memcpy`**: on the way from 23 to 69 a listed stop is in the call of `memcpy`; **`stop_in_layout`**: on the way from 69 to 118 or 112 a stop entry is in the call of `layout_of`.

The premise `LabelsAlone stopLabels` is on the loaded program: no other label is at the address of such an entry. **Not said**: that `memcpy` comes to no such address. Its contract says only that it returns.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Contract.Bus.Callees (layoutOfLabel)
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced)
open ProverX64V3Clmul.DispKit

public section

private theorem setup_sites : offOk ProverX64V3Clmul.Prove.CpuProve.code 67 ProverX64V3Clmul.Pool.TopologyTopologyClosure0.code 0 = true ∧ offOk ProverX64V3Clmul.Prove.CpuProveExecution.code 69 ProverX64V3Clmul.Pool.TopologyTopologyClosure0.code 0 = true ∧
    offOk ProverX64V3Clmul.Prove.CpuProve.code 67 ProverX64V3Clmul.Pool.ParallelPoolClosure0.code 0 = true ∧ offOk ProverX64V3Clmul.Prove.CpuProveExecution.code 69 ProverX64V3Clmul.Pool.ParallelPoolClosure0.code 0 = true :=
  ⟨by heavy_decide, by heavy_decide, by heavy_decide, by heavy_decide⟩

private theorem no_stops : (noStops ProverX64V3Clmul.Prove.CpuProve.code = true ∧ 67 ≤ ProverX64V3Clmul.Prove.CpuProve.code.length) ∧ noStops ProverX64V3Clmul.Prove.CpuProveExecution.code = true ∧ 112 ≤ ProverX64V3Clmul.Prove.CpuProveExecution.code.length :=
  ⟨⟨by heavy_decide, by heavy_decide⟩, by heavy_decide, by heavy_decide⟩

variable [Host] {r : Nat → MachineState} {kp ke p d z n off : Nat} {tb : BitVec 64} {b : ProverX64V3Clmul.Shim.Ctx} {Et Ep : MachineState → Prop}

/-- No instruction of `cpu::prove` before 67 and none of `prove_execution` before 69 is at a stop entry. -/
private theorem off69 (hkp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp) (hke : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code ke) (hs : LabelsAlone stopLabels) (q : Int64) (h : InBody kp 67 q ∨ InBody ke 69 q) : ∀ l ∈ stopLabels, q ≠ Kraken.label! l :=
  h.elim (off_stops hs no_stops.1.1 no_stops.1.2 hkp) (off_stops hs no_stops.2.1 (Nat.le_trans (by decide) no_stops.2.2) hke)

private theorem pool_body (j : Nat) {l : String} {B : Program} (h : ProverAsm.Statement.X64.poolFns[j]? = some (l, B)) (hl : ListPlaced) : ∃ k, Placed B k :=
  hl (l, B) (List.mem_flatten.2 ⟨_, List.mem_of_getElem? (l := ProverAsm.Statement.X64.proverDirs) (i := 8) rfl, List.mem_of_getElem? h⟩)

/-- **The kinds of end that a setup of the entry `e` has here**: a stop entry, or the setup's own entry (the end of a call that does not return, `OwnEnd.own`). -/
@[expose] def SetupKind (e : Int64) (E : MachineState → Prop) : Prop := ∀ q, E q → AtStop q ∨ q.pc = e

theorem topoOwn_kind {t : Nat → MachineState} {rt : Runtime} : SetupKind (Kraken.label! topologyInitLabel) (TopoOwn t rt tb) := fun _ h ↦ by
  rcases h with ⟨at_, entered, -, -, -⟩ | ⟨stop, -, -, -, -⟩
  · exact .inr (at_ ▸ entered.1)
  · exact .inl stop

theorem poolOwn_kind {t : Nat → MachineState} {rt : Runtime} : SetupKind (Kraken.label! poolInitLabel) (PoolOwn t rt tb off) := fun _ h ↦ by
  rcases h with ⟨at_, entered, -, -, -⟩ | ⟨stop, -, -, -, -⟩
  · exact .inr (at_ ▸ entered.1)
  · exact .inl stop

/-- **A listed stop between 23 and 69 is in the call of `memcpy`.** At a setup's own entry too: `cpu::prove` before 67 and `prove_execution` before 69 are not there. -/
theorem listed_in_memcpy (hl : ListPlaced) (hkp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp) (hke : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code ke) (hs : LabelsAlone stopLabels)
    (ht : SetupKind (Kraken.label! topologyInitLabel) Et) (hp : SetupKind (Kraken.label! poolInitLabel) Ep)
    (h : Own r (OnTo69 kp ke) (Kraken.label! "memcpy") (Host.addrOf (kp + 31)) p d) (hn : p ≤ n) (hd : n < d) (hstop : ListedStop Et Ep b tb off (r n)) :
    InCall r (Kraken.label! "memcpy") (Host.addrOf (kp + 31)) p d n := by
  obtain ⟨s1, s2, s3, s4⟩ := setup_sites
  obtain ⟨k1, h1⟩ := pool_body 17 rfl hl
  obtain ⟨k2, h2⟩ := pool_body 11 rfl hl
  have e1 : Kraken.label! topologyInitLabel = Host.addrOf k1 := h1.label (j := 0) rfl
  have e2 : Kraken.label! poolInitLabel = Host.addrOf k2 := h2.label (j := 0) rfl
  refine (h.clear (exits := [Host.addrOf k1, Host.addrOf k2]) ?_ (off69 hkp hke hs) hn hd).resolve_left fun hc ↦ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨fun hx ↦ hx.elim (off_first s1 hkp h1) (off_first s2 hke h1), fun hx ↦ hx.elim (off_first s3 hkp h2) (off_first s4 hke h2)⟩
  · obtain ⟨c1, c2, c3⟩ := hc
    rcases hstop with h | ⟨_, -, -, _, h⟩ | ⟨_, -, -, _, _, h⟩
    · exact c3 h.1
    · exact (ht _ h.1).elim c2 fun e ↦ c1 (by rw [e, e1]; exact List.mem_cons_self)
    · exact (hp _ h.1).elim c2 fun e ↦ c1 (by rw [e, e2]; exact List.mem_cons_of_mem _ List.mem_cons_self)

/-- **A stop between 69 and 118 or 112 is in the call of `layout_of`.** -/
theorem stop_in_layout (hke : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code ke) (hs : LabelsAlone stopLabels)
    (h : Own r (OnTo118 ke) (Kraken.label! layoutOfLabel) (Host.addrOf (ke + 104)) d z) (hn : d ≤ n) (hz : n < z) (hstop : AtStop (r n) ∨ ProverAsm.Statement.AtAllocFailure (r n)) :
    InCall r (Kraken.label! layoutOfLabel) (Host.addrOf (ke + 104)) d z n :=
  (h.clear (exits := []) (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ off_stops hs no_stops.2.1 no_stops.2.2 hke h) hn hz).resolve_left fun hc ↦ hstop.elim hc.2.1 hc.2.2

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.listed_in_memcpy
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.stop_in_layout
