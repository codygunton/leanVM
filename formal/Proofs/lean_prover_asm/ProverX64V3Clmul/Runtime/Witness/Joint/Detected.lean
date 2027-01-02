import ProverAsm.Witness.LaterCall
import ProverX64V3Clmul.Execute.ExecOnce.TopoKnown
import ProverX64V3Clmul.Execute.ExecOnce.AfterError
import ProverX64V3Clmul.Runtime.Publish
import ProverAsm.Runtime.X64.Hrk.Kit
import ProverAsm.Heavy

/-!
# A process that has counted two processors and has no pool (x86-64)

`KeptState.detected`: from a state between two calls in which `TOPOLOGY` is not set up, the state with `TOPOLOGY` set up for two threads, and nothing else changed, is again one between two calls. `POOL` stays as it is. So the setup of the pool that the
next call makes is one for two threads (`PoolInitSpec` takes the number from `TOPOLOGY`). A process is in such a state after a call that asked for the number of threads and had no work to share.

The state is built, not reached.
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.LibcWitness ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverX64V3Clmul.Hints (GPowHdr DlogTableAt TableMem tableLabel tableBytes)
open ProverX64V3Clmul.Execute.ExecOnce

public section

/-- The memory `m` with `TOPOLOGY` set up: two workers of the first kind, none of the second. -/
def detect [Kraken.Labels] (m : MachineData) : MachineData := { m with dmem := writeBytes m.dmem (addrOf topologyLabel) (fun i ↦ if i = 0 then 2 else 0) 24 }

private theorem topo_mem : (topologyLabel, 24) ∈ proveImageAll.statics := by decide +kernel
private theorem statics_in : ∀ l ∈ readyStatics, l ∈ proveImageAll.statics := by decide +kernel
private theorem table_mem : (tableLabel, tableBytes) ∈ proveImageAll.statics := by decide +kernel
private theorem locals_mem : (scratchDtpoffLabel, scratchCellBytes) ∈ proveImageAll.locals ∧ (workerIdDtpoffLabel, 8) ∈ proveImageAll.locals ∧
    (inTaskDtpoffLabel, 1) ∈ proveImageAll.locals ∧ (spawnHooksDtpoffLabel, 16) ∈ proveImageAll.locals := by decide +kernel

theorem detect_get [Kraken.Labels] (m : MachineData) (q : BitVec 64) :
    (detect m).dmem.get? q = if (q - addrOf topologyLabel).toNat < 24 then some (if (q - addrOf topologyLabel).toNat = 0 then 2 else 0) else m.dmem.get? q := get?_writeBytes _ _ _ _ _ (by decide)

theorem detect_same [Kraken.Labels] (m : MachineData) : SameOutside m.dmem (detect m).dmem (InRange (addrOf topologyLabel) 24) := fun q hq ↦ (detect_get m q).trans (ite_eq_right hq)

theorem detect_kept [Kraken.Labels] (m : MachineData) : ∀ q, (m.dmem.get? q).isSome → ((detect m).dmem.get? q).isSome := fun q hq ↦ by
  rw [detect_get]
  split
  · rfl
  · exact hq

private theorem detect_word [Kraken.Labels] (m : MachineData) {o n v : Nat} (ho : o + n ≤ 24) (hv : v < 256 ^ n) (h : ∀ i < n, (if o + i = 0 then (2 : UInt8) else 0) = UInt8.ofNat (v / 256 ^ i)) :
    ProverAsm.Runtime.WordAt (detect m).dmem (addrOf topologyLabel + BitVec.ofNat 64 o) n v := by
  refine wordAt_of_digits hv fun i hi ↦ ?_
  have e : (addrOf topologyLabel + BitVec.ofNat 64 o + BitVec.ofNat 64 i - addrOf topologyLabel).toNat = o + i := by bv_omega
  rw [detect_get, e, ite_eq_left (by omega), h i hi]

theorem detect_topology [Kraken.Labels] (m : MachineData) : TopologyAt 2 (detect m).dmem := by
  refine ⟨2, 0, ?_, detect_word m (o := 8) (by decide) (by decide) (by decide), detect_word m (o := 16) (by decide) (by decide) (by decide), rfl, by decide⟩
  have h := detect_word m (o := 0) (n := 8) (v := 2) (by decide) (by decide) (by decide)
  exact BitVec.add_zero (addrOf topologyLabel) ▸ h

section
variable [Host] {σ : RtState} {tb : BitVec 64} {off : Nat} {M : BitVec 64 → Prop} {t : Option GPowHdr} {m : MachineData} {rt : Runtime}

/-- **The state between two calls with two processors counted.** `hc`: they were not counted yet. `hx`: the executor's read-only objects are off `TOPOLOGY`. -/
theorem _root_.ProverX64V3Clmul.Execute.ExecOnce.KeptState.detected (K : KeptState σ tb off M t m) (hr : RtAt rt σ m.dmem) (hl : ImageLink proveImageAll tb)
    (hx : ∀ r ∈ execOnly.readOnly, ∀ q, InRange r.1 r.2 q → ¬ InRange (addrOf topologyLabel) 24 q)
    (hc : ProverAsm.Runtime.WordAt m.dmem (addrOf topologyLabel + BitVec.ofNat 64 16) 4 3) :
    KeptState σ tb off M t (detect m) ∧ RtAt rt σ (detect m).dmem ∧ (PoolUninit m.dmem → PoolUninit (detect m).dmem) := by
  have hs := detect_same m
  have hk := detect_kept m
  have reg : (addrOf topologyLabel, 24) ∈ (proveImageAll.fixed ++ proveImageAll.writable) ++ proveImageAll.cells tb :=
    List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨_, topo_mem, rfl⟩))
  have own : ∀ q, InRange (addrOf topologyLabel) 24 q → ¬ σ.own q ∧ ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q := (K.image _ reg).2
  have cell' : ∀ {l : Label × Nat}, l ∈ proveImageAll.locals → ∀ p, InRange (tb + addrOf l.1) l.2 p → ¬ InRange (addrOf topologyLabel) 24 p := fun {l} h p hp ht ↦
    hl.cellsOff (addrOf topologyLabel, 24) (List.mem_append_right _ (List.mem_map.2 ⟨_, topo_mem, rfl⟩)) _ (List.mem_map.2 ⟨l, h, rfl⟩) p ht hp
  have stat : ∀ {l : Label × Nat}, l ∈ proveImageAll.statics → l ≠ (topologyLabel, 24) → ∀ p, InRange (addrOf l.1) l.2 p → ¬ InRange (addrOf topologyLabel) 24 p := fun {l} h hne p hp ↦
    ProverAsm.Runtime.Hrk.not_inRange_of_apart (hl.link.noWrap _ (List.mem_append_right _ (List.mem_map.2 ⟨l, h, rfl⟩))) (hl.link.noWrap _ (List.mem_append_right _ (List.mem_map.2 ⟨_, topo_mem, rfl⟩))) (hl.link.apart _ h _ topo_mem hne) hp
  obtain ⟨l1, l2, l3, l4⟩ := locals_mem
  have A : TopoApart σ tb (tb + addrOf workerIdDtpoffLabel) off := by
    refine ⟨fun b hb p hp ht ↦ (own p ht).2 b hb hp, fun l h hn p hp ↦ stat (statics_in l h) (fun e ↦ hn (by rw [e])) p hp, fun p hp ↦ ?_⟩
    rcases hp with hp | hp | hp | hp
    · refine cell' l1 p ?_
      unfold scratchCell at hp
      rwa [show BitVec.ofNat 64 off = addrOf scratchDtpoffLabel from K.loader.scratch] at hp
    · exact cell' l2 p hp
    · exact cell' l3 p hp
    · exact cell' l4 p hp
  have fix : ∀ r ∈ proveImageAll.fixed, ∀ q, InRange r.1 r.2 q → (detect m).dmem.get? q = m.dmem.get? q := fun r h q hq ↦
    hs q (hl.link.off r h _ (List.mem_map.2 ⟨_, topo_mem, rfl⟩) q hq)
  have isn : ∀ q, ((detect m).dmem.get? q).isNone → (m.dmem.get? q).isNone := fun q hq ↦ by
    cases h : m.dmem.get? q with
    | none => rfl
    | some _ =>
      have h2 := hk q (by rw [h]; rfl)
      rw [Option.isNone_iff_eq_none.1 hq] at h2
      cases h2
  refine ⟨{
    ready := K.ready.detect A hc hk hs (by decide) (detect_topology m) fun b hb ↦ gPow_live K.ready.tables hb
    safe := K.safe
    map := fun p hp ↦ hk p (K.map p hp)
    image := fun r h ↦ ⟨fun i hi ↦ hk _ ((K.image r h).1 i hi), (K.image r h).2⟩
    hole := fun q hq ↦ by
      have h1 := K.hole q hq
      rw [hs q fun ht ↦ ?_]
      · exact h1
      · exact ProverAsm.Runtime.not_none_of_some (ProverAsm.Runtime.BarFix.mapped (K.image _ reg).1 ht) h1
    file := K.file.of_same fix
    loader := K.loader.of_same fix
    execFile := K.execFile.of_same fun r h q hq ↦ hs q (hx r (by
      simpa only [Image.fixed, Image.loaderWords, execOnly_objects.got, execOnly_objects.weak, execOnly_objects.tls, List.map_nil, List.append_nil] using h) q hq)
    table := K.table.of_agree fun q hq ↦ hs q (by
      rcases hq with hq | ⟨g, rfl, b, hb, hq⟩
      · exact stat table_mem (by decide +kernel) q hq
      · obtain ⟨-, -, -, -, -, hT⟩ := id K.table
        exact fun ht ↦ (own q ht).2 b (hT.2.2.1 b hb).1 hq)
    tableApart := K.tableApart
    keys := K.keys
    objects := ⟨K.objects.1, fun q hq ↦ K.objects.2 q (hq.imp_right (.imp_left (isn q)))⟩ }, ?_, fun h ↦ h.of_agree fun i hi ↦ ?_⟩
  · refine ProverX64V3Clmul.Runtime.RtAt.of_same hr hk hs (fun q hq ↦ (own q hq).1) fun l h i hi hq ↦ ?_
    exact hl.link.got _ (List.mem_append_right _ (List.mem_map.2 ⟨_, topo_mem, rfl⟩)) l h i hi hq
  · refine hs _ (stat (l := (poolLabel, 16)) (statics_in _ (by decide +kernel)) (by decide +kernel) _ ?_)
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ProverAsm.Runtime.add_ofNat_add]
    exact ProverAsm.Runtime.inRange_add (by omega)

end

end

#guard_axioms detect_topology
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.KeptState.detected

end ProverX64V3Clmul.Runtime.Witness.Joint
