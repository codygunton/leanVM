module

public import ProverX64V3Clmul.Execute.ExecOnce.CallEnds
public import ProverX64V3Clmul.Runtime.BodyOff
public import Bridge.ProverX64V3Clmul.Code.Prove.CpuProve
public import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution
public import ProverX64V3Clmul.Runtime.OwnEnd
public import ProverAsm.Runtime.X64.LoadedStops
import Bridge.ProverAsm.StatementX64.Functions
public meta import ProverX64V3Clmul.Runtime.BodyOff
public meta import Bridge.ProverX64V3Clmul.Code.Prove.CpuProve
public meta import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution
public meta import Bridge.ProverX64V3Clmul.Code.Pool.TopologyTopologyClosure0
public meta import Bridge.ProverX64V3Clmul.Code.Pool.ParallelPoolClosure0
public meta import Bridge.ProverX64V3Clmul.Code.Pool.ParallelPoolClosure02
import ProverAsm.Heavy

/-!
# A listed stop between 23 and 69, or between 69 and 118, is inside the one call of that stretch (x86-64)

From 23 of `cpu::prove` to 69 of `prove_execution` the code makes one call, `memcpy`, and has no allocation. From 69 to 118 or 112 it makes one call, `layout_of`.

- `SetupKind`: a setup's ends are stop entries, the setup's own entry, or entries of `topoEndLabels`. `TopoOwn` is of this kind (`topoOwn_kind`). `PoolKind`: or places of the named ends of `POOL`'s setup, as for `PoolOwn` (`poolOwn_kind`);
- **`listed_in_memcpy`**: on the way from 23 to 69 a listed stop is in the call of `memcpy`; **`stop_in_layout`**: on the way from 69 to 118 or 112 a stop entry is in the call of `layout_of`.

The premise `LabelsAlone stopLabels` is on the loaded program: no other label is at the address of such an entry. `LabelsAlone poolEndLabels` says it of three functions of std at which `POOL`'s setup can end. `TopoEndsOff` says that the code before 69 is at none of the functions at which `TOPOLOGY`'s can end. **Not said**: that `memcpy` comes to no such address. Its contract says only that it returns.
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

private theorem pool_sites : ∀ j ∈ [646, 657, 675, 694, 700], offOk ProverX64V3Clmul.Prove.CpuProve.code 67 ProverX64V3Clmul.Pool.ParallelPoolClosure02.code j = true ∧ offOk ProverX64V3Clmul.Prove.CpuProveExecution.code 69 ProverX64V3Clmul.Pool.ParallelPoolClosure02.code j = true := by heavy_decide

/-- **The functions of std at which `POOL`'s setup can end and that are no stop entries**: a used up count of thread ids, a failed thread-local key, and the print of a message on keys. -/
@[expose] def poolEndLabels : List Label := [ProverAsm.Runtime.X64.PoolInit.idExhaustedLabel, ProverAsm.Runtime.Spawn.keyFailLabel, ProverAsm.Runtime.Spawn.stderrFmtLabel]

/-- The list that the certificate shows `LabelsAlone` of (`ProverAsm.Runtime.X64.endsApart`). -/
theorem poolEnds_eq : ProverAsm.Runtime.X64.poolEnds = poolEndLabels := rfl

/-- The code `F` has none of the labels `poolEndLabels`. A test that the kernel evaluates: on `∀ d ∈ F` its recursion is too deep. -/
private def noEnds (F : List Directive) : Bool := F.all fun d ↦ poolEndLabels.all fun l ↦ !d.isLabel l

private theorem no_ends : (∀ d ∈ ProverX64V3Clmul.Prove.CpuProve.code, ∀ l ∈ poolEndLabels, d.isLabel l = false) ∧ ∀ d ∈ ProverX64V3Clmul.Prove.CpuProveExecution.code, ∀ l ∈ poolEndLabels, d.isLabel l = false :=
  have of {F : List Directive} (h : noEnds F = true) : ∀ d ∈ F, ∀ l ∈ poolEndLabels, d.isLabel l = false := fun d hd l hl ↦ by
    simpa using List.all_eq_true.1 (List.all_eq_true.1 h d hd) l hl
  ⟨of (by heavy_decide), of (by heavy_decide)⟩

/-- **The functions at which `TOPOLOGY`'s setup can end and that are no stop entries** (`TopologyInitEnd`): the requests to the system, and std's two functions of the ends `mounts` and `mount`. -/
def topoEndLabels : List Label := [Topo.findMountLabel, Topo.PathFwd.startsWithLabel] ++ topoRequests

/-- **No instruction of `cpu::prove` before 67, and none of `prove_execution` before 69, is at the address of one of `topoEndLabels`.** A fact on the loaded program: these are other functions.
It is proved for the linked file with the C library from the certificate (`topo_of_lib`, `P08File.lean`), with one named premise, `hE`: each import in `topoRequests` has an address. `statx` is a weak import, so a library may have none; the recorded process has one
(`topo_entries`, in the text that `scripts/p03record` writes). -/
def TopoEndsOff [Host] (kp ke : Nat) : Prop := ∀ l ∈ topoEndLabels, ¬ (InBody kp 67 (Kraken.label! l) ∨ InBody ke 69 (Kraken.label! l))

private theorem entry_labels : (∃ l, ProverX64V3Clmul.Prove.CpuProve.code[0]? = some (.label l)) ∧ ∃ l, ProverX64V3Clmul.Prove.CpuProveExecution.code[0]? = some (.label l) := ⟨⟨_, rfl⟩, _, rfl⟩

/-- The code `F` has none of the labels `L`. A test that the kernel evaluates. -/
def noLabels (F : List Directive) (L : List Label) : Bool := F.all fun d ↦ L.all fun l ↦ !d.isLabel l

theorem noLabels_mono {F : List Directive} {L L' : List Label} (h : noLabels F L = true) (hs : ∀ l ∈ L', l ∈ L) : noLabels F L' = true :=
  List.all_eq_true.2 fun d hd ↦ List.all_eq_true.2 fun l hl ↦ List.all_eq_true.1 (List.all_eq_true.1 h d hd) l (hs l hl)

theorem noLabels_sound {F : List Directive} {L : List Label} (h : noLabels F L = true) : ∀ d ∈ F, ∀ l ∈ L, d.isLabel l = false := fun d hd l hl ↦ by
  simpa using List.all_eq_true.1 (List.all_eq_true.1 h d hd) l hl

variable [Host] {r : Nat → MachineState} {kp ke p d z n off : Nat} {tb : BitVec 64} {b : ProverX64V3Clmul.Shim.Ctx} {Et Ep : MachineState → Prop}

/-- No instruction of `cpu::prove` before 67 and none of `prove_execution` before 69 is at a stop entry. -/
private theorem off69 (hkp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp) (hke : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code ke) (hs : LabelsAlone stopLabels) (q : Int64) (h : InBody kp 67 q ∨ InBody ke 69 q) : ∀ l ∈ stopLabels, q ≠ Kraken.label! l :=
  h.elim (off_stops hs no_stops.1.1 no_stops.1.2 hkp) (off_stops hs no_stops.2.1 (Nat.le_trans (by decide) no_stops.2.2) hke)

/-- No instruction of a function without these labels is at one of them. -/
theorem off_ends_in {ls : List Label} {F : List Directive} {k N : Nat} {q : Int64} (hF : Placed F k) (h0 : ∃ l, F[0]? = some (.label l)) (no : ∀ d ∈ F, ∀ l ∈ ls, d.isLabel l = false) (hN : N ≤ F.length) (hs : LabelsAlone ls)
    (h : InBody k N q) : ∀ l ∈ ls, q ≠ Kraken.label! l := by
  obtain ⟨j, hj, hz, rfl⟩ := h
  obtain ⟨_, h0⟩ := h0
  exact off_labels hs hF h0 (fun l hl h' ↦ Bool.noConfusion ((no _ hl l h').symm.trans (Kraken.Directive.isLabel_iff.2 rfl))) (Nat.lt_of_lt_of_le hj hN) hz

/-- No such instruction is at one of `poolEndLabels`. -/
private theorem off_ends (hkp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp) (hke : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code ke) (hs : LabelsAlone poolEndLabels) (q : Int64) (h : InBody kp 67 q ∨ InBody ke 69 q) : ∀ l ∈ poolEndLabels, q ≠ Kraken.label! l :=
  h.elim (off_ends_in hkp entry_labels.1 no_ends.1 no_stops.1.2 hs) (off_ends_in hke entry_labels.2 no_ends.2 (Nat.le_trans (by decide) no_stops.2.2) hs)

private theorem pool_body (j : Nat) {l : String} {B : Program} (h : ProverAsm.Statement.X64.poolFns[j]? = some (l, B)) (hl : ListPlaced) : ∃ k, Placed B k :=
  hl (l, B) (List.mem_flatten.2 ⟨_, List.mem_of_getElem? (l := ProverAsm.Statement.X64.proverDirs) (i := 8) rfl, List.mem_of_getElem? h⟩)

/-- **The kinds of end that a setup of the entry `e` has here**: a stop entry, the setup's own entry (the end of a call that does not return, `OwnEnd.own`), or an entry of `topoEndLabels`. -/
@[expose] def SetupKind (e : Int64) (E : MachineState → Prop) : Prop := ∀ q, E q → AtStop q ∨ q.pc = e ∨ ∃ l ∈ topoEndLabels, q.pc = Kraken.label! l

/-- **The kinds of end that `POOL`'s setup has here**: a stop entry; its own entry; a place in the closure that makes the threads where the code has just seen a refusal; or an entry of `poolEndLabels`. -/
@[expose] def PoolKind (E : MachineState → Prop) : Prop :=
  ∀ q, E q → AtStop q ∨ q.pc = Kraken.label! poolInitLabel ∨ (∃ k, Placed ProverX64V3Clmul.Pool.ParallelPoolClosure02.code k ∧ ∃ j ∈ [646, 657, 675, 694, 700], q.pc = Host.addrOf (k + j)) ∨ ∃ l ∈ poolEndLabels, q.pc = Kraken.label! l

/-- The named ends of `POOL`'s setup are of this kind. -/
theorem poolInitEnd_kind {s0 q : MachineState} (h : PoolInitEnd s0 q) :
    AtStop q ∨ (∃ k, Placed ProverX64V3Clmul.Pool.ParallelPoolClosure02.code k ∧ ∃ j ∈ [646, 657, 675, 694, 700], q.pc = Host.addrOf (k + j)) ∨ ∃ l ∈ poolEndLabels, q.pc = Kraken.label! l := by
  cases h with
  | alloc h => exact .inl (h.elim (fun h ↦ ⟨_, by decide +kernel, h⟩) fun h ↦ ⟨_, by decide +kernel, h.1⟩)
  | thread code h => exact .inr (.inl ⟨_, code, h.elim (fun h ↦ ⟨_, by decide, h.1⟩) fun h ↦ ⟨_, by decide, h.1⟩⟩)
  | attr code h => exact .inr (.inl ⟨_, code, h.elim (fun h ↦ ⟨_, by decide, h.1⟩) fun h ↦ h.elim (fun h ↦ ⟨_, by decide, h.1⟩) fun h ↦ ⟨_, by decide, h.1⟩⟩)
  | ids _ h => exact .inr (.inr ⟨_, by simp [poolEndLabels], h⟩)
  | start _ _ h =>
    rcases h with h | h | h
    · exact .inr (.inr ⟨_, by simp [poolEndLabels], h⟩)
    · exact .inr (.inr ⟨_, by simp [poolEndLabels], h.1⟩)
    · exact .inl ⟨_, by decide +kernel, h⟩
  | dtor _ _ _ h => exact .inl ⟨_, by decide +kernel, h.1⟩
  | capacity h => exact .inl ⟨_, by decide +kernel, h⟩

omit [Host] in
private theorem entry_site : siteOk ProverX64V3Clmul.Prove.CpuProve.code 0 = true := by decide +kernel

/-- **`TopoEndsOff`, from `LabelsAlone` of a list that has the ends**: `cpu::prove` and `prove_execution` have none of its labels. -/
theorem topoEndsOff_of {ls : List Label} (hs : LabelsAlone ls) (hsub : ∀ l ∈ topoEndLabels, l ∈ ls)
    (hkp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp) (hke : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code ke)
    (h1 : noLabels ProverX64V3Clmul.Prove.CpuProve.code ls = true) (h2 : noLabels ProverX64V3Clmul.Prove.CpuProveExecution.code ls = true) : TopoEndsOff kp ke := fun l hl h ↦
  h.elim (fun h ↦ off_ends_in hkp entry_labels.1 (noLabels_sound h1) no_stops.1.2 hs h l (hsub l hl) rfl)
    fun h ↦ off_ends_in hke entry_labels.2 (noLabels_sound h2) (Nat.le_trans (by decide) no_stops.2.2) hs h l (hsub l hl) rfl

/-- **`cpu::prove`'s entry is at none of `topoEndLabels`.** -/
theorem entry_off_topoEnds (hkp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp) (h : TopoEndsOff kp ke) : ¬ ∃ l ∈ topoEndLabels, Host.addrOf kp = Kraken.label! l := fun ⟨l, hl, e⟩ ↦
  h l hl (.inl (e ▸ first_in entry_site hkp (by decide)))

/-- **`cpu::prove`'s entry is at no end of `POOL`'s setup.** -/
theorem poolInitEnd_off_entry (hkp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp) (hs : LabelsAlone stopLabels) (hs' : LabelsAlone poolEndLabels) {s0 q : MachineState} (e : q.pc = Host.addrOf kp) : ¬ PoolInitEnd s0 q := fun h ↦ by
  have hq : InBody kp 67 q.pc := e ▸ first_in entry_site hkp (by decide)
  rcases poolInitEnd_kind h with ⟨l, hl, e⟩ | ⟨k, hk, j, hj, e⟩ | ⟨l, hl, e⟩
  · exact off_stops hs no_stops.1.1 no_stops.1.2 hkp hq l (List.mem_append_left _ hl) e
  · exact off_site (pool_sites j hj).1 hkp hk (e ▸ hq)
  · exact off_ends_in hkp entry_labels.1 no_ends.1 no_stops.1.2 hs' hq l hl e

theorem topoOwn_kind {t : Nat → MachineState} {rt : Runtime} : SetupKind (Kraken.label! topologyInitLabel) (TopoOwn t rt tb) := fun _ h ↦ by
  rcases h with ⟨at_, entered, -, -, -⟩ | ⟨stop, -, -, -, -⟩
  · exact .inr (.inl (at_ ▸ entered.1))
  · cases stop with
    | stop h => exact .inl h
    | request h => exact let ⟨l, hl, e, _⟩ := h; .inr (.inr ⟨l, List.mem_append_right _ hl, e⟩)
    | mounts h => exact .inr (.inr ⟨_, by simp [topoEndLabels], h⟩)
    | mount h => exact .inr (.inr ⟨_, by simp [topoEndLabels], h⟩)

theorem poolOwn_kind {t : Nat → MachineState} {rt : Runtime} : PoolKind (PoolOwn t rt tb off) := fun _ h ↦ by
  rcases h with ⟨at_, entered, -, -, -⟩ | ⟨stop, -, -, -, -⟩
  · exact .inr (.inl (at_ ▸ entered.1))
  · exact (poolInitEnd_kind stop).imp_right .inr

/-- **A listed stop between 23 and 69 is in the call of `memcpy`.** At a setup's own entry and at a named end of a setup too: `cpu::prove` before 67 and `prove_execution` before 69 are not there. -/
theorem listed_in_memcpy (hl : ListPlaced) (hkp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp) (hke : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code ke) (hs : LabelsAlone stopLabels) (hs' : LabelsAlone poolEndLabels) (hs'' : TopoEndsOff kp ke)
    (ht : SetupKind (Kraken.label! topologyInitLabel) Et) (hp : PoolKind Ep)
    (h : Own r (OnTo69 kp ke) (Kraken.label! "memcpy") (Host.addrOf (kp + 31)) p d) (hn : p ≤ n) (hd : n < d) (hstop : ListedStop Et Ep b tb off (r n)) :
    InCall r (Kraken.label! "memcpy") (Host.addrOf (kp + 31)) p d n := by
  obtain ⟨s1, s2, s3, s4⟩ := setup_sites
  obtain ⟨k1, h1⟩ := pool_body 17 rfl hl
  obtain ⟨k2, h2⟩ := pool_body 11 rfl hl
  have e1 : Kraken.label! topologyInitLabel = Host.addrOf k1 := h1.label (j := 0) rfl
  have e2 : Kraken.label! poolInitLabel = Host.addrOf k2 := h2.label (j := 0) rfl
  -- a place that is none of the own code is in the call
  have away (hx : ¬ (InBody kp 67 (r n).pc ∨ InBody ke 69 (r n).pc)) : InCall r (Kraken.label! "memcpy") (Host.addrOf (kp + 31)) p d n :=
    (h.clear (exits := [(r n).pc]) (fun x hm ↦ by rw [List.mem_singleton.1 hm]; exact hx) (off69 hkp hke hs) hn hd).resolve_left fun hc ↦ hc.1 (List.mem_singleton.2 rfl)
  refine (h.clear (exits := [Host.addrOf k1, Host.addrOf k2]) ?_ (off69 hkp hke hs) hn hd).elim (fun hc ↦ ?_) id
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨fun hx ↦ hx.elim (off_first s1 hkp h1) (off_first s2 hke h1), fun hx ↦ hx.elim (off_first s3 hkp h2) (off_first s4 hke h2)⟩
  · obtain ⟨c1, c2, c3⟩ := hc
    rcases hstop with h | ⟨_, -, -, _, h⟩ | ⟨_, -, -, _, _, h⟩
    · exact (c3 h.1).elim
    · rcases ht _ h.1 with h | e | ⟨l, hl, e⟩
      · exact (c2 h).elim
      · exact (c1 (by rw [e, e1]; exact List.mem_cons_self)).elim
      · exact away (e ▸ hs'' l hl)
    · rcases hp _ h.1 with h | e | ⟨k, hk, j, hj, e⟩ | ⟨l, hl, e⟩
      · exact (c2 h).elim
      · exact (c1 (by rw [e, e2]; exact List.mem_cons_of_mem _ List.mem_cons_self)).elim
      · exact away (e ▸ fun hx ↦ hx.elim (off_site (pool_sites j hj).1 hkp hk) (off_site (pool_sites j hj).2 hke hk))
      · exact away fun hx ↦ off_ends hkp hke hs' _ hx l hl e

/-- **A stop between 69 and 118 or 112 is in the call of `layout_of`.** -/
theorem stop_in_layout (hke : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code ke) (hs : LabelsAlone stopLabels)
    (h : Own r (OnTo118 ke) (Kraken.label! layoutOfLabel) (Host.addrOf (ke + 104)) d z) (hn : d ≤ n) (hz : n < z) (hstop : AtStop (r n) ∨ ProverAsm.Statement.AtAllocFailure (r n)) :
    InCall r (Kraken.label! layoutOfLabel) (Host.addrOf (ke + 104)) d z n :=
  (h.clear (exits := []) (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ off_stops hs no_stops.2.1 no_stops.2.2 hke h) hn hz).resolve_left fun hc ↦ hstop.elim hc.2.1 hc.2.2

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.listed_in_memcpy
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.stop_in_layout
