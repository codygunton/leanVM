import ProverAsm.Witness.ColdFill
import ProverAsm.Witness.ColdLibFacts
import ProverX64V3Clmul.Runtime.Witness.Joint.PoolTwo
import ProverX64V3Clmul.Shim.PoolEntry.EntryFrozen
import ProverAsm.Heavy

/-!
# P.05: a setup of a pool of two threads that has succeeded (x86-64)

**`fresh_placement_two`**: all premises of `P05FreshPlacementFrozen` at one pair of states of the model host: `cold`, a process with no pool where `TOPOLOGY` has two threads, and `done`, the memory with
the pool of two that the model library's setup leaves (`WarmProve.dW`). Between them only the runtime's memory and `POOL`'s static change.

`done` is the end of a run on the model library (`LibcWitness.Two`), from another memory of the image: that the run from `cold` on this host ends there is not shown.
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint.FreshPool

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.LibcWitness
open ProverAsm.Runtime.LibcWitness.Two (End σ2 tbE pE wE own2 live2)
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.Commit.X64 (InRegions)
open ProverAsm.Statement.Build.X64 (gPowBlocks gPowTablesLabel)
open ProverAsm.Witness ProverAsm.Witness.EntryProve ProverAsm.Witness.WarmProve ProverAsm.Witness.ColdLib
open ProverAsm.Witness.ColdFill (firstC linkC setup_all)
open Wave0.Runtime

section
variable [Kraken.Labels] (G C : Label → Nat)

/-- The process with no pool, where the processors are counted. -/
def cold : MachineData := { mP G C with dmem := writeBytes (dP G C) (addrOf topologyLabel) (fun i ↦ if i = 0 then 2 else 0) 24 }

/-- The same process after the setup. -/
def done [End] : MachineData := { cold G C with dmem := dW G C }

end

section
variable [Kraken.Labels] {G C : Label → Nat}

omit [Kraken.Labels] in
private theorem topo_mem : ((topologyLabel, 24) : Label × Nat) ∈ proveImageAll.statics := dispatch_statics _ List.mem_cons_self

theorem cold_off {q : BitVec 64} (h : ¬ InRange (addrOf topologyLabel) 24 q) : (cold G C).dmem.get? q = (dP G C).get? q := by
  show (writeBytes _ _ _ _).get? q = _
  rw [get?_writeBytes _ _ _ _ _ (by decide)]
  exact ite_eq_right h

theorem cold_kept : Kept (dP G C) (cold G C).dmem := kept_writeBytes _ _ _ _

theorem cold_none {q : BitVec 64} (h : 0x40001000 ≤ q.toNat) (h1 : ¬ InRange (addrOf topologyLabel) 24 q) : (cold G C).dmem.get? q = none := by
  rw [cold_off h1, dP_get, ite_eq_right (by omega)]

/-- **The pool's setup changes only the runtime's memory and `POOL`.** -/
theorem done_same [End] (hF : HostFacts G C) {q : BitVec 64} (h : ¬ σ0.own q) (hp : ¬ InRange (addrOf poolLabel) 16 q) : (dW G C).get? q = (cold G C).dmem.get? q := by
  obtain ⟨⟨t1, t2⟩, ⟨p1, p2⟩, -⟩ := windows_at hF
  have m2 := dispatch_statics (poolLabel, 16) (List.mem_cons_of_mem _ List.mem_cons_self)
  have et := (static_at hF topo_mem).1
  by_cases ht : InRange (addrOf topologyLabel) 24 q
  · obtain ⟨i, hi, rfl⟩ := ProverAsm.Runtime.range_exists ht
    have h1 : (dW G C).get? (addrOf topologyLabel + BitVec.ofNat 64 i) = some (if i = 0 then 2 else 0) := by
      rw [et]
      show (dW G C).get? (BitVec.ofNat 64 topoAt + BitVec.ofNat 64 i) = _
      rw [← BitVec.ofNat_add, dW_at (by omega), bytW_topo t2 hi]
    rw [h1]
    show _ = (writeBytes _ _ _ _).get? _
    rw [get?_writeBytes _ _ _ _ _ (by decide)]
    have e : (addrOf topologyLabel + BitVec.ofNat 64 i - addrOf topologyLabel).toNat = i := by bv_omega
    rw [e, ite_eq_left hi]
  · rw [cold_off ht]
    refine dW_off (Classical.byContradiction fun h' ↦ h (heap_own (by omega))) (Classical.byContradiction fun h' ↦ ht ?_) (Classical.byContradiction fun h' ↦ hp ?_)
    · rw [et]
      exact window_in (A := topoAt) (by omega) t2 (by decide)
    · rw [(static_at hF m2).1]
      exact window_in (A := poolAt) (by omega) p2 (by decide)

end

section
variable [Host] {G C : Label → Nat}

omit [Host] in
private theorem cold_sub : coldObjs ⊆ setupObjs := by decide +kernel

omit [Host] in
private theorem topo_cold : ∀ o ∈ coldObjs, o ≠ .static (topologyLabel, 24) := by decide +kernel

/-- The cold state. -/
theorem cold_at (hF : HostFacts G C) : ColdAt proveImageAll (wrt 1712) σ0 tbP (C scratchDtpoffLabel) scratchEmpty (cold G C) := by
  have h := firstC hF
  have hL := linkC hF
  have low : ∀ q, InRange (addrOf topologyLabel) 24 q → q.toNat < 0x5000000 := fun q hq ↦ by
    have := static_rg hF topo_mem hq
    have := (static_at hF topo_mem).2
    omega
  have off : ∀ q, σ0.own q → (cold G C).dmem.get? q = (dP G C).get? q := fun q hq ↦ cold_off fun hx ↦ (h.image _ (Obj.region (o := .static (topologyLabel, 24)) topo_mem)).2 q hx |>.1 hq
  have hfix : ∀ r ∈ proveImageAll.fixed, ∀ q, InRange r.1 r.2 q → (cold G C).dmem.get? q = (mP G C).dmem.get? q := fun r hr q hq ↦ cold_off fun hx ↦
    (link_ok hF).off r hr (addrOf topologyLabel, 24) (List.mem_map.mpr ⟨_, topo_mem, rfl⟩) q hq hx
  obtain ⟨v1, v2, v3, v4, v5⟩ := cold_values (tb := tbP) (d := dP G C) (d' := (cold G C).dmem) fun o ho q hq ↦ cold_off fun hx ↦
    obj_disjoint hL (setupObj_in setup_all (cold_sub ho)) (b := .static (topologyLabel, 24)) topo_mem (topo_cold o ho) hq hx
  obtain ⟨⟨b, hb⟩, a1, a2⟩ := h.run
  refine {
    run := ⟨⟨b, hb.frame off⟩, ⟨a1.1, a1.2.1, fun _ hb ↦ (nomatch hb)⟩, ⟨fun l hl ↦ ⟨(a2.1 l hl).1.of_agree fun i hi ↦ cold_off fun hx ↦ ?_, (a2.1 l hl).2⟩, a2.2⟩⟩
    once := v3 h.once
    std := v1 h.std
    worker := v5 h.worker
    threads := h.threads
    scratch := scratch_after (σ := σ0) (σ' := σ0) h.scratch a1 (fun q hq ↦ cold_off fun hx ↦ ?_) (fun q hm _ ↦ cold_kept _ hm) (fun _ hb ↦ nomatch hb) rfl (fun _ _ hn ↦ hn) (fun _ hb ↦ nomatch hb)
    panic := v4 h.panic
    random := v2 h.random
    file := h.file.of_same hfix
    loader := h.loader.of_same hfix
    image := fun r hr ↦ ⟨fun i hi ↦ cold_kept _ ((h.image r hr).1 i hi), (h.image r hr).2⟩
    hole := fun p hp ↦ by
      have hp : 2 ^ 62 ≤ p.toNat := hp.1
      rw [cold_none (by omega) fun hx ↦ by have := low p hx; omega]
      rfl }
  · obtain ⟨e1, -, h2⟩ := hF.slot l (List.mem_append_right _ hl)
    have hb : (gotAddr l + BitVec.ofNat 64 i).toNat < 4744 := by
      rw [e1, ← BitVec.ofNat_add, BitVec.toNat_ofNat]
      omega
    have := low _ hx
    have := (static_at hF topo_mem).2
    have := static_rg hF topo_mem hx
    omega
  · obtain ⟨e, h1⟩ := ColdFill.scratch_addr hF
    have hq : InRange (scratchCell tbP (C scratchDtpoffLabel)) 40 q := hq
    rw [e] at hq
    have := rgN hq (by omega)
    have := low _ hx
    omega

omit [Host] in
private theorem not_own0 {q : BitVec 64} (h : ¬ σ0.own q) : ¬ σ2.own q := fun ho ↦ h (heap_own (own2 ho).1)

/-- std's private statics are as before where these bytes are. -/
theorem std_kept {d d' : DataMem} {tb : BitVec 64} (hag : ∀ o ∈ coldObjs, o ≠ .static (poolLabel, 16) → ∀ q, InRange (o.at tb).1 (o.at tb).2 q → d'.get? q = d.get? q) (h : StdUsable tb d) : StdUsable tb d' := by
  have w : ∀ {o : Obj}, o ∈ coldObjs → o ≠ .static (poolLabel, 16) → ∀ {n v : Nat}, n ≤ (o.at tb).2 → ProverAsm.Runtime.WordAt d (o.at tb).1 n v → ProverAsm.Runtime.WordAt d' (o.at tb).1 n v := fun ho hp _ _ hk hw ↦
    hw.of_agree fun i hi ↦ hag _ ho hp _ (ProverAsm.Runtime.inRange_add (by omega))
  have a1 : Obj.static (spawnMinLabel, 8) ∈ coldObjs ∧ Obj.static (spawnMinLabel, 8) ≠ .static (poolLabel, 16) := by decide +kernel
  have a2 : Obj.static (minStackDlsymLabel, 8) ∈ coldObjs ∧ Obj.static (minStackDlsymLabel, 8) ≠ .static (poolLabel, 16) := by decide +kernel
  have a3 : Obj.static (envLockLabel, 12) ∈ coldObjs ∧ Obj.static (envLockLabel, 12) ≠ .static (poolLabel, 16) := by decide +kernel
  have a4 : Obj.cell (spawnHooksDtpoffLabel, 16) ∈ coldObjs ∧ Obj.cell (spawnHooksDtpoffLabel, 16) ≠ .static (poolLabel, 16) := by decide +kernel
  obtain ⟨h1, h2, h3, ⟨b, hb, h4⟩, h5⟩ := h
  refine ⟨w a3.1 a3.2 (show 4 ≤ 12 by decide) h1, h2.imp (w a2.1 a2.2 (Nat.le_refl 8)) fun h ↦ h.imp (w a2.1 a2.2 (Nat.le_refl 8)) (w a2.1 a2.2 (Nat.le_refl 8)),
    w a4.1 a4.2 (show 8 ≤ 16 by decide) h3, ⟨b, hb, h4.of_agree fun i hi ↦ ?_⟩, h5.imp (w a1.1 a1.2 (Nat.le_refl 8)) (w a1.1 a1.2 (Nat.le_refl 8))⟩
  rw [BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
  exact hag _ a4.1 a4.2 _ (ProverAsm.Runtime.inRange_add (show 8 + i < 16 by omega))

/-- **The setup's result.** -/
theorem set_up [End] (hF : HostFacts G C) (hT : ThreadFacts C) : SetUpFrozen proveImageAll (wrt 1712) 1712 σ0 σ2 tbP (C scratchDtpoffLabel) scratchEmpty 2 pE wE (cold G C) (done G C) := by
  have L := left_ready hF hT
  have e : ProverAsm.Runtime.setUpScratches σ2 (C scratchDtpoffLabel) scratchEmpty = scW C := by
    unfold ProverAsm.Runtime.setUpScratches scW
    congr 1
    funext i
    split <;> rfl
  have C0 := cold_at hF
  refine ⟨by rw [e]; exact pool_ready hF hT, by rw [e]; exact (poolPlaces_iff.mp (pool_places hF hT)).1, fun q hq ↦ ?_, rfl, L.run, L.file, L.loader, L.image, L.hole, std_kept (fun o ho hp q hq ↦ ?_) C0.std, L.ready.random, fun _ _ ↦ rfl, ?_⟩
  · rw [e] at hq
    have hm : memW G C q := hq.elim .inl fun hq ↦ .inr (hq.imp_right (·.imp_right .inl))
    have hs := (mem_safe hF hT q hm).1
    by_cases hh : 0x10000000 ≤ q.toNat ∧ q.toNat < 0x20000000
    · exact .inr (.inr ⟨.inl (heap_own hh), hs⟩)
    rcases hq with h | ⟨r, hr, h⟩ | ⟨i, hi, h⟩ | ⟨-, h⟩
    · have := pool_mem h
      omega
    · obtain ⟨i, hi, hr⟩ := List.mem_flatMap.mp hr
      have hi : i < 2 := List.mem_range.mp hi
      rcases List.mem_cons.mp hr with rfl | hr
      · have h2 : InRange (scratchCell (tbE i) (C scratchDtpoffLabel)) scratchCellBytes q := h
        have h3 := h2
        rw [cell_eq hT i] at h3
        have h4 := local_at hT hi scratch_mem h3
        obtain rfl : i = 0 := by omega
        rw [← tb_eq] at h2
        exact .inl (.inl h2)
      · obtain rfl := List.mem_singleton.mp hr
        exact absurd h (no_line (i := i))
    · obtain ⟨l, hl, -, h2⟩ := word_local h
      have h3 := local_at hT hi hl h2
      obtain rfl : i = 0 := by omega
      rcases h with h | ⟨h0, -⟩
      · have h : InRange (tbP + addrOf workerIdDtpoffLabel) 8 q := by
          rw [tb_eq]
          exact h
        exact .inl (.inr h)
      · exact absurd h0 (Nat.lt_irrefl 0)
    · have := own_at hT h
      omega
  · have hin := setupObj_in setup_all (cold_sub ho)
    have hne : ¬ InRange (addrOf poolLabel) 16 q := fun hx ↦ obj_disjoint (linkC hF) hin (b := .static (poolLabel, 16)) (dispatch_statics _ (List.mem_cons_of_mem _ List.mem_cons_self)) hp hq hx
    exact done_same hF (((C0.image _ (Obj.region hin)).2 q hq).1) hne
  · refine ⟨fun q _ ho _ hn ↦ done_same hF ho (hn (.static (poolLabel, 16)) List.mem_cons_self), fun q hq _ ↦ dW_some (Classical.byContradiction fun hx ↦ ?_), fun q hq ↦ .inl (heap_own (own2 hq).1),
      fun b hb _ q hq ↦ .inl (heap_own (by have := live2 hb hq; omega)), (fun _ hb ↦ nomatch hb), ?_⟩
    · by_cases ht : InRange (addrOf topologyLabel) 24 q
      · have := static_rg hF topo_mem ht
        have := (static_at hF topo_mem).2
        omega
      · rw [cold_none (by omega) ht] at hq
        cases hq
    · exact fun p hp _ ↦ L.hole p hp

end

attribute [local instance high] host2

/-- **All premises of `P05FreshPlacementFrozen` hold together**, with a pool of two threads, for the runtime and the host of `outer_two`. `e` is Prove's entry: its image is a part of this image. -/
theorem fresh_placement_two : ∃ σ σ' line p wp m m', ImageLink proveImage tbP ∧ ColdAt proveImage (wrt 1712) σ tbP offT line m ∧ SetUpFrozen proveImage (wrt 1712) 1712 σ σ' tbP offT line 2 p wp m m' ∧
    (∀ b ∈ gPowBlocks m'.dmem, b ∈ σ.live) ∧ (∀ q, InRange (lineBlock line).1 (lineBlock line).2 q → ¬ InRegions (gPowBlocks m'.dmem) q) ∧
      TopologyAt 2 m'.dmem ∧ ProverAsm.Statement.Commit.X64.PoolReady σ' 2 p wp (tbP + addrOf workerIdDtpoffLabel) (setUpScratches σ' offT line) m'.dmem := by
  obtain ⟨_⟩ := end_exists
  have hF := hostFacts2
  have hS := set_up hF ColdFill.threads2
  have hC := cold_at hF
  have h0 : gPowBlocks (done Place.All.slotOf (PlaceCells.startOf Place.All.cellsAt)).dmem = [] := by
    obtain ⟨g1, g2, g3⟩ := ready_dispatch (gPowTablesLabel, 56) (by simp)
    have hg := low_word hF g1 g2 g3 (o := 48) (n := 4) (by decide) (tables_word (loaded hF) proveImageAll_statics)
    exact gPowBlocks_none (by
      show ¬ wordOf (dW _ _) (addrOf gPowTablesLabel + BitVec.ofNat 64 48) 4 = 0
      rw [hg.2]
      decide)
  have img : ∀ r ∈ imageRegions proveImage tbP, r ∈ imageRegions proveImageAll tbP := fun r hr ↦
    (List.mem_append.1 hr).elim (fun hr ↦ List.mem_append_left _ (prove_sub_all.all hr)) fun hr ↦ List.mem_append_right _ (prove_sub_all.cells tbP hr)
  refine ⟨σ0, σ2, scratchEmpty, pE, wE, cold Place.All.slotOf (PlaceCells.startOf Place.All.cellsAt), done Place.All.slotOf (PlaceCells.startOf Place.All.cellsAt), (linkC hF).of_sub prove_sub_all, ?_, ?_, fun b hb ↦ ?_, fun _ h ↦ absurd h ColdFill.no_line, topology_at hF, hS.ready⟩
  · exact { hC with file := hC.file.of_sub prove_sub_all, loader := hC.loader.of_sub prove_sub_all, image := fun r hr ↦ hC.image r (img r hr) }
  · exact { hS with file := hS.file.of_sub prove_sub_all, loader := hS.loader.of_sub prove_sub_all, image := fun r hr ↦ hS.image r (img r hr) }
  · rw [h0] at hb
    cases hb

#guard_axioms fresh_placement_two

end ProverX64V3Clmul.Runtime.Witness.Joint.FreshPool
