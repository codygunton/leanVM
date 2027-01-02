module

public import ProverAsm.Witness.StopTopology
public import ProverAsm.Witness.StopPoolRun
public import ProverAsm.Witness.StopPoolLibrary
public import ProverAsm.Witness.ColdFillState
import ProverAsm.Contract.Prove.ColdPool
import ProverAsm.Contract.Prove.LayoutWarm
import ProverAsm.Witness.ColdFill
import ProverAsm.Witness.ColdPoolEntry
import ProverAsm.Heavy

/-!
# The conditions of the two setups hold together, in runs that stop early (x86-64)

`SetupConditions` lists the conditions on the system and the parts of the library with which the two setups end by name. On the host `hostS`, in a process whose heap is full:

- **`topology_conditions_stops_early`**: they hold for the runs from the entry of `TOPOLOGY`'s setup at a first call;
- **`pool_conditions_stops_early`**: they hold for the runs from the entry of `POOL`'s setup at a first call, with two threads detected.

So the conditions do not contradict each other, nor the entry of either setup.

**Each run stops at its first allocation**: `malloc` returns null, and the run is at `raw_vec::handle_error`. **What this does not show**:

- that the conditions can hold for a run that completes a setup;
- that they can hold for the runs from the entry of Prove. A theorem on a call of Prove takes them for a start whose run gets to the build of the tables. Here the start is a setup's own entry, and no run from Prove's entry is looked at;
- anything of a real process or of a real C library. No thread is made on this host.
-/

namespace ProverAsm.Witness.StopRun

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.LibcWitness ProverAsm.Runtime.LibcWitness.Threads
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Runtime.Spawn
open ProverAsm.Runtime.X64.PoolInit
open ProverAsm.Witness.ColdFill (mC dC σC coldC linkC topology_at dC_static two_statics dispatch_statics)
open ProverAsm.Witness.EntryProve (HostFacts tbP)
open ProverAsm.Witness.StopLib (hostS)
open ProverAsm.Witness.Abort (ChainPlaced)
open ProverAsm.Witness.StopPool
open ProverX64V3Clmul.DispKit

public section

section
variable [Host] {G C : Label → Nat}

/-- The bump word of the state with the tables built leaves room. -/
theorem heap_built {x : Nat} (hi : HeapInv σC (dC G C) x) : x ≤ 0x1fffffe0 := by
  have h : HeapInv σC (dC G C) 0x10100030 := ColdFill.heap_inv
  exact Nat.le_trans (Nat.le_of_eq (hi.bump.2.symm.trans h.bump.2)) (by decide)

omit [Host] in
private theorem counter_ne : ((threadIdCounterLabel, 8) : Label × Nat) ≠ (topologyLabel, 24) ∧ ((threadIdCounterLabel, 8) : Label × Nat) ≠ (ProverAsm.Statement.Build.X64.gPowTablesLabel, 56) := by decide +kernel

theorem counter_built (hF : HostFacts G C) : ProverAsm.Runtime.WordAt (dC G C) (addrOf threadIdCounterLabel) 8 0 :=
  (counter_zero hF).of_agree fun _ hi ↦ dC_static hF counter_static counter_ne.1 counter_ne.2 (ProverAsm.Runtime.inRange_add hi)

end

/-- **Each state of the run of `POOL`'s setup with a full heap.** -/
theorem pool_states [H : Host] {B Sc : Nat} {σ : RtState} {tb : BitVec 64} {m0 : MachineData} {k kc ko kl k0 k1 k2 k3 k4 : Nat} (hp : Placed codeE k) (hp' : Placed codeL kc)
    (hq : Placed ProverX64V3Clmul.Isa.OnceCall.code ko) (hl : Placed lib0 kl) (hE : EndsPlaced) (hch : ChainPlaced k0 k1 k2 k3 k4) (ha : AbortApart)
    (hc : ∀ F ∈ [codeE, codeL, ProverX64V3Clmul.Isa.OnceCall.code, lib0], Clear Ends F) (hP : addrOf poolLabel ≠ 0)
    (hlib : ∀ a, ¬ Host.library.entry a) (hR : Host.refuses) (hb : m0.fsBase = Host.tp) (h : Entry (wrt B) Sc σ 2 tb m0) (hf : Full m0.dmem) (hSc : 64 ≤ Sc) (hr : (rspOf m0).toNat < 2 ^ 56) : FirstStop (WP Sc m0) ⟨m0, Kraken.label! poolInitLabel⟩ := by
  rw [show Kraken.label! poolInitLabel = Host.addrOf (k + 0) from hp.label (j := 0) rfl]
  have ms : ∀ {F : List Directive} {k : Nat}, F ∈ [codeE, codeL, ProverX64V3Clmul.Isa.OnceCall.code, lib0] → Placed F k → @Placed (H.mask (AtBad Ends)) F k := fun hF hp ↦
    hp.mask fun i hi hz ↦ hc _ hF _ hp i hi hz
  have hm := @pool_full (H.mask (AtBad Ends)) k Sc σ tb m0 B kc ko kl (ms (by simp) hp) (ms (by simp) hp') (ms (by simp) hq) (ms (by simp) hl)
    (by rw [mask_inst]; exact hP) (by rw [mask_inst]; exact h) hf hSc
  rw [mask_addrOf] at hm
  refine stopRun_of hE hch ha hlib hb (pool_full hp hp' hq hl hP h hf hSc) (letI := H.mask (AtBad Ends); hm.step1) (fun _ h ↦ .of_raw h.1 (by rw [h.2.1]; decide) hR) (fun _ h ↦ h.2.2.2) fun st hs ↦ ?_
  have h1 := hs.1
  rw [mask_inst] at h1
  refine ⟨.of_raw h1 (by rw [hs.2.1]; decide) hR, h1, ?_⟩
  have h1 : (reg st.data .r13).toNat ≤ (rspOf m0).toNat := hs.2.2.1
  omega

/-- **The same where the allocation is a call of a C library beside the program** that refuses a `malloc` (`back`: the return with null and the memory as it is). The heap need not be full. -/
theorem pool_states_call [H : Host] {B Sc : Nat} {σ : RtState} {tb : BitVec 64} {m0 : MachineData} {k kc ko k0 k1 k2 k3 k4 : Nat} (hp : Placed codeE k) (hp' : Placed codeL kc)
    (hq : Placed ProverX64V3Clmul.Isa.OnceCall.code ko) (hE : EndsPlaced) (hch : ChainPlaced k0 k1 k2 k3 k4) (ha : AbortApart)
    (hc : ∀ F ∈ [codeE, codeL, ProverX64V3Clmul.Isa.OnceCall.code], Clear Ends F) (hP : addrOf poolLabel ≠ 0) (hlib : ∀ a, Ends a → ¬ Host.library.entry a) (hR : Host.refuses)
    (hmal : ∀ s, s.pc = Kraken.label! "malloc" → Host.library.entry s.pc ∧ ∀ t, Host.library.ans s t → t = back s.data 0#64 s.data.dmem)
    (hb : m0.fsBase = Host.tp) (h : Entry (wrt B) Sc σ 2 tb m0) (hSc : 64 ≤ Sc) (hr : (rspOf m0).toNat < 2 ^ 56) : FirstStop (WP Sc m0) ⟨m0, Kraken.label! poolInitLabel⟩ := by
  rw [show Kraken.label! poolInitLabel = Host.addrOf (k + 0) from hp.label (j := 0) rfl]
  have ms : ∀ {F : List Directive} {k : Nat}, F ∈ [codeE, codeL, ProverX64V3Clmul.Isa.OnceCall.code] → Placed F k → @Placed (H.mask (AtBad Ends)) F k := fun hF hp ↦
    hp.mask fun i hi hz ↦ hc _ hF _ hp i hi hz
  have hm := @to_firstP (H.mask (AtBad Ends)) k (wrt B) Sc σ tb m0 kc ko (ms (by simp) hp) (ms (by simp) hp') (ms (by simp) hq) (by rw [mask_inst]; exact hP) (by rw [mask_inst]; exact h)
  rw [mask_addrOf] at hm
  have rb : ∀ m : MachineData, (back m 0#64 m.dmem).data.regs.get64 .rax = 0#64 ∧ (back m 0#64 m.dmem).data.regs.get64 .r13 = m.regs.get64 .r13 ∧ rspOf (back m 0#64 m.dmem).data = rspOf m + 8#64 := fun m ↦ by
    refine ⟨?_, ?_, ?_⟩ <;> simp [back, rspOf, reg]
  refine stopRun_call (g := fun s ↦ back s.data 0#64 s.data.dmem) hE hch ha hlib hb (to_firstP hp hp' hq hP h) (letI := H.mask (AtBad Ends); hm.step1) (fun s hs ↦ hmal s ?_) (fun _ ↦ ⟨rfl, rfl⟩)
    (fun s hs ↦ from_refusedP hp' hSc hs.1 rfl (rb _).2.2 rfl (rb _).1 (rb _).2.1)
    (fun s hs ↦ letI := H.mask (AtBad Ends); (from_refusedP (ms (by simp) hp') hSc hs.1 rfl (rb _).2.2 rfl (rb _).1 (rb _).2.1).step1) (fun _ h ↦ .of_raw h.1 (by rw [h.2.1]; decide) hR) (fun _ h ↦ h.2.2.2) fun st hs ↦ ?_
  · rcases hs with hs | hs
    · exact hs.1.1
    · have h1 := hs.1.1
      rw [mask_inst] at h1
      exact h1
  have h1 := hs.1
  rw [mask_inst] at h1
  refine ⟨.of_raw h1 (by rw [hs.2.1]; decide) hR, h1, ?_⟩
  have h1 : (reg st.data .r13).toNat ≤ (rspOf m0).toNat := hs.2.2.1
  omega

attribute [local instance high] instLabelsOfHost
attribute [local instance high] hostS

/-- `POOL`'s setup is at none of the ends. -/
theorem clearP : ∀ F ∈ [codeE, codeL, ProverX64V3Clmul.Isa.OnceCall.code, lib0], Clear Ends F := by
  intro F hF
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl <;> exact clear_ends endsS (by decide +kernel)

/-- **The start of `POOL`'s setup in a process whose heap is full**: the entry of a first call with two threads detected, the conditions on the system for each state of its run, and where the run ends. -/
theorem pool_start : ∃ (σ : RtState) (off : Nat) (m : MachineData), ProverAsm.Runtime.PoolInitPre (wrt 4096) 4096 σ 2 tbP off m ∧
    ColdPool 4096 σ 2 tbP (tbP + addrOf workerIdDtpoffLabel) off scratchEmpty m ∧ SetupSystem ⟨m, Kraken.label! poolInitLabel⟩ ∧
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Kraken.label! rawVecHandleErrorLabel ∧ reg st.data .rdi = 8#64) ⟨m, Kraken.label! poolInitLabel⟩ := by
  have hF : HostFacts Place.All.slotOf (PlaceCells.startOf Place.All.cellsAt) := StopLib.hostFactsS
  have h := coldC (B := 4096) hF
  have hl := (linkC hF).of_sub prove_sub_all
  have hs := ColdCall.setupStackC hF (S := 4096) (by decide)
  obtain ⟨x, hi⟩ := h.run.1
  obtain ⟨own', d', h', hs', hf, same, sub⟩ := cold_full h setup_sub_prove hs hi (heap_built hi)
  have hst : ∀ {s : Label × Nat}, s ∈ proveImage.statics → ∀ q, InRange (addrOf s.1) s.2 q → d'.get? q = (dC Place.All.slotOf (PlaceCells.startOf Place.All.cellsAt)).get? q := fun hm q hq ↦
    same q ((h.image _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨_, hm, rfl⟩)))).2 q hq).1
  have ht0 : ((topologyLabel, 24) : Label × Nat) ∈ proveImage.statics := by decide +kernel
  have hc0 : ((threadIdCounterLabel, 8) : Label × Nat) ∈ proveImage.statics := by decide +kernel
  have ht : TopologyAt 2 d' := topo_congr (topology_at hF) fun q hq ↦ hst ht0 q (Nat.lt_of_lt_of_le hq (by decide))
  have hpre := poolPre_of_cold h' hl hs' setup_sub_prove ht (by decide)
  have he : Entry (wrt 4096) 3200 _ 2 tbP _ := Entry.of_pre (off := PlaceCells.startOf Place.All.cellsAt scratchDtpoffLabel) hpre
  obtain ⟨k, hp⟩ := StopLib.placedS (f := Place.Pool1.fParallelPoolClosure0) (StopLib.inPool1 _ (by simp [Place.Pool1.fns]))
  obtain ⟨kc, hp'⟩ := StopLib.placedS (f := Place.Pool1.fParallelPoolClosure02) (StopLib.inPool1 _ (by simp [Place.Pool1.fns]))
  obtain ⟨ko, hq⟩ := StopLib.setupCodeS.once
  obtain ⟨kl, hlib⟩ := StopLib.libc_in
  obtain ⟨k0, k1, k2, k3, k4, hch⟩ := chainS
  have run := pool_states hp hp' hq hlib endsS hch abortS clearP StopLib.poolS_ne (fun _ h ↦ h) trivial rfl he hf (by decide) (show (0x40000008#64).toNat < 2 ^ 56 by decide)
  obtain ⟨a, b, ta, tb, -, hab, -⟩ := id ht
  -- the watched words are off what the run writes
  have offT : ∀ i < 20, ¬ WP 3200 _ (addrOf topologyLabel + BitVec.ofNat 64 i) := fun i hi hx ↦ by
    have hin : InRange (addrOf topologyLabel) topoBytes (addrOf topologyLabel + BitVec.ofNat 64 i) := ProverAsm.Runtime.inRange_add (show i < topoBytes from hi)
    exact hx.elim (he.tOff _ hin).1 fun hx ↦ (he.tOff _ hin).2 (word_in hx)
  have offC : ∀ i < 8, ¬ WP 3200 _ (addrOf threadIdCounterLabel + BitVec.ofNat 64 i) := fun i hi hx ↦ by
    have hin : InRange (addrOf threadIdCounterLabel) 8 (addrOf threadIdCounterLabel + BitVec.ofNat 64 i) := ProverAsm.Runtime.inRange_add hi
    rcases hx with hx | hx
    · exact (hs'.off _ hx).2.1 ⟨_, List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨_, hc0, rfl⟩)), hin⟩
    · have h1 := static_window hF dispatch_statics.1 (static_in (word_in hx))
      have h2 := static_window hF counter_static hin
      have h3 := counter_apart
      dsimp only at h1 h2
      omega
  obtain ⟨hsys, -⟩ := run.system endsS (fun p hx ↦ hx.elim (fun hx ↦ (istack_mine he.rtp hx).1) fun hx ↦ mapped_inRange he.map (static_in (word_in hx)))
    (fun p hp ↦ by
      have h1 := sub p hp
      rw [show (mC Place.All.slotOf (PlaceCells.startOf Place.All.cellsAt)).dmem = dC _ _ from rfl, dC, ColdFill.dX_get] at h1
      by_cases hp : p.toNat < 0x40001000
      · omega
      · rw [ite_eq_right hp] at h1
        cases h1)
    ta tb (by omega) (fun i hi ↦ offT i (by omega)) (fun i hi ↦ by
      rw [show addrOf topologyLabel + 8#64 + BitVec.ofNat 64 i = addrOf topologyLabel + BitVec.ofNat 64 (8 + i) by rw [BitVec.add_assoc, ← BitVec.ofNat_add]]
      exact offT (8 + i) (by omega))
    ((counter_built hF).of_agree fun i hi ↦ hst hc0 _ (ProverAsm.Runtime.inRange_add hi)) (by decide) offC
  refine ⟨_, _, _, hpre, coldPool_of h' hl hs' setup_sub_prove ht, hsys, ?_⟩
  rw [show Kraken.label! poolInitLabel = Host.addrOf (k + 0) from hp.label (j := 0) rfl]
  exact (pool_full hp hp' hq hlib StopLib.poolS_ne he hf (by decide)).step1.monoR fun _ h ↦ ⟨h.1, h.2.1⟩

/-- **The code and the library of both setups are on the host**, for each place `kl` of the closure that makes the threads. -/
theorem partsS {kl : Nat} (hl : LoopPlaced kl) (off : Nat) : SetupParts (wrt 4096) tbP off kl StartRefused :=
  let ⟨Sp, S0, k0, k1, St, lib, h⟩ := StopLib.poolLibrary_kl (B := 4096) hl (by decide) (by decide)
  ⟨StopLib.setupCodeS, topology_ne, ⟨832, bumpW, setupLibcS 4096 832, by decide⟩, ⟨Sp, S0, k0, k1, St, lib, refAttrs, noKeys, h off⟩⟩

/-- **`SetupConditions` holds for the runs from the entry of `TOPOLOGY`'s setup at a first call, which stop at their first allocation.** No premise is left. It is no example of a setup that completes, nor of a call of Prove. -/
theorem topology_conditions_stops_early : ∃ (kl : Nat) (σ : RtState) (m : MachineData), ColdTopology (wrt 4096) 0x4000 tbP σ m ∧
    (∀ off, SetupConditions (wrt 4096) tbP off kl StartRefused ⟨m, Kraken.label! topologyInitLabel⟩) ∧
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Kraken.label! rawVecHandleErrorLabel ∧ reg st.data .rdi = 1#64) ⟨m, Kraken.label! topologyInitLabel⟩ :=
  let ⟨kl, hl⟩ := StopLib.loopS
  let ⟨σ, m, hc, hs, _, hr⟩ := topology_start 4096
  ⟨kl, σ, m, hc, fun off ↦ ⟨hs, partsS hl off⟩, hr⟩

/-- **`SetupConditions` holds for the runs from the entry of `POOL`'s setup at a first call, which stop at their first allocation**, with the entry that `coldPool_ends` asks for. No premise is left. It is no example of a setup
that completes, nor of a call of Prove. -/
theorem pool_conditions_stops_early : ∃ (kl : Nat) (σ : RtState) (off : Nat) (m : MachineData), ProverAsm.Runtime.PoolInitPre (wrt 4096) 4096 σ 2 tbP off m ∧
    ColdPool 4096 σ 2 tbP (tbP + addrOf workerIdDtpoffLabel) off scratchEmpty m ∧ SetupConditions (wrt 4096) tbP off kl StartRefused ⟨m, Kraken.label! poolInitLabel⟩ ∧
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Kraken.label! rawVecHandleErrorLabel ∧ reg st.data .rdi = 8#64) ⟨m, Kraken.label! poolInitLabel⟩ :=
  let ⟨kl, hl⟩ := StopLib.loopS
  let ⟨σ, off, m, hp, hc, hs, hr⟩ := pool_start
  ⟨kl, σ, off, m, hp, hc, ⟨hs, partsS hl off⟩, hr⟩

end

#guard_axioms pool_start
#guard_axioms topology_conditions_stops_early
#guard_axioms pool_conditions_stops_early

end ProverAsm.Witness.StopRun
