module

public import ProverAsm.Witness.FullHeap
public import ProverAsm.Witness.StopLibFacts
public import ProverAsm.Runtime.X64.MaskedCall
public import ProverX64V3Clmul.Runtime.ColdSetups
public import ProverX64V3Clmul.Runtime.EachState
import ProverAsm.Contract.Prove.ColdPool
import ProverAsm.Contract.Prove.LayoutWarm
import ProverAsm.Witness.ColdFill
import ProverAsm.Witness.ColdHost
import ProverAsm.Witness.ColdRandom
import ProverAsm.Runtime.LibcWitness.AnyHost
import ProverAsm.Runtime.LibcWitness.SetupRun
import Elf.X64.Sym.Cfg.Step1
public meta import ProverAsm.Runtime.LibcWitness.Pinned.TopoStop
public meta import ProverAsm.Witness.StopLib
import ProverAsm.Heavy

/-!
# The premises of `coldTopology_ends_named` hold together, in a run that stops early (x86-64)

**`topology_premises_stops_early`**: on the host `hostS` and in one state, all premises of `coldTopology_ends` and of `coldTopology_ends_named` hold: the placed code, the C library and the kernel, the entry at a first call, and the
three that speak of each state of the run (`FewTopology`, `SmallMemory`, `SmallCpuRanges`).

**The run stops at its first allocation.** The heap of the model library is full, `malloc(128)` in `perf_cores` returns null, and the run is at `raw_vec::handle_error`. So this shows that the premises do not contradict each other. It shows
nothing about a run that completes the setup: that `FewTopology`, `SmallMemory` and `SmallCpuRanges` can hold for one with these premises is not shown here, nor refuted.
-/

namespace ProverAsm.Witness.StopRun

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverAsm.Runtime.Topo ProverAsm.Runtime.LibcWitness ProverAsm.Runtime.LibcWitness.TopoStop ProverAsm.Runtime.LibcWitness.StopFull
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Witness.EntryProve (HostFacts tbP)
open ProverAsm.Witness.StopLib (haltCode handleL panicL panicCode hostS)
open ProverX64V3Clmul.DispKit
open NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The entries of `raw_vec::handle_error` and `panic_fmt`. -/
def Ends [Kraken.Labels] (a : Int64) : Prop := a = Kraken.label! handleL ∨ a = Kraken.label! panicL

/-- **No instruction of `F` is at an address of `Bad`**, where `F` is placed. -/
def Clear [Host] (Bad : Int64 → Prop) (F : List Directive) : Prop := ∀ k, Placed F k → ∀ i < F.length, 0 < Host.layout.size (k + i) → ¬ Bad (Host.addrOf (k + i))

end

public section
section
variable [Host]

/-! ## Addresses -/

private theorem at_index {F : List Directive} {k e : Nat} {d : Directive} (hp : Placed F k) (h : F[e]? = some d) : Host.prog[k + e]? = some d := by
  obtain ⟨he, rfl⟩ := List.getElem?_eq_some_iff.1 h
  exact List.isInfixAt_iff_getElem?.1 hp.1 e he

/-- A label has the address of the next directive. -/
theorem label_next {G : List Directive} {k e : Nat} {l : Label} (hG : Placed G k) (h : G[e]? = some (.label l)) : Kraken.label! l = Host.addrOf (k + (e + 1)) := by
  have h0 : Host.layout.size (k + e) = 0 := by simp only [Kraken.Layout.size, at_index hG h]
  have h1 := Host.addrOf_succ (at_index hG h)
  rw [h0] at h1
  exact (hG.label h).trans (h1.trans (by simp)).symm

/-- **No instruction of a placed function is at the entry of another one**, if neither has the other's entry label. `j`: the first directive of the other that has code. -/
theorem off_entry {F G : List Directive} {k b j : Nat} (hF : Placed F k) (hG : Placed G b) (h : apart F G = true) (hj : j < G.length) (hz : 0 < Host.layout.size (b + j)) :
    ∀ i < F.length, 0 < Host.layout.size (k + i) → Host.addrOf (k + i) ≠ Host.addrOf (b + j) :=
  fun i hi hi' e ↦ off_of_apart hF hG h hj i hi (addr_unique hi' hz e)

/-- **The loop does not leave its state.** -/
theorem halt_step {k : Nat} (hp : Placed haltCode k) (m : MachineData) : step1 Host.exe ⟨m, Kraken.label! handleL⟩ (· = ⟨m, Kraken.label! handleL⟩) := by
  have hd := at_index hp (e := 2) rfl
  have h1 : Kraken.label! handleL = Host.addrOf (k + 1) := label_next hp (e := 0) rfl
  have h2 : Kraken.label! ".Lcw_halt" = Host.addrOf (k + 2) := label_next hp (e := 1) rfl
  have h3 : Kraken.label! ".Lcw_halt" = Host.addrOf (k + 1) := hp.label (j := 1) rfl
  rw [h1, ← h3, h2]
  refine (step_at hd (Sym.instr_size_pos hd)).2 ?_
  have e : ∀ a b : Int64, Int64.ofBitVec (b + (a - b)).toBitVec = a := fun a b ↦ by rw [Int64.add_comm, Int64.sub_add_cancel, Int64.ofBitVec_toBitVec]
  exact congrArg (fun x ↦ (⟨m, x⟩ : MachineState)) ((e (Kraken.label! ".Lcw_halt") (Host.addrOf (k + 2) + Int64.ofNat (Host.layout.size (k + 2)))).trans h2)

theorem clear_ends {F : List Directive} {kh kp : Nat} (hh : Placed haltCode kh) (hp : Placed panicCode kp) (h1 : apart F haltCode = true) (h2 : apart F panicCode = true) : Clear Ends F := by
  intro k hF i hi hz hb
  have hd := at_index hh (e := 2) rfl
  have e1 : Kraken.label! handleL = Host.addrOf (kh + 2) := by
    rw [label_next hh (e := 0) rfl, ← hh.label (j := 1) rfl]
    exact label_next hh (e := 1) rfl
  have e2 : Kraken.label! panicL = Host.addrOf (kp + 1) := label_next hp (e := 0) rfl
  rcases hb with hb | hb
  · exact off_entry hF hh h1 (j := 2) (by decide) (Sym.instr_size_pos hd) i hi hz (hb.trans e1)
  · refine off_entry hF hp h2 (j := 1) (by decide) ?_ i hi hz (hb.trans e2)
    simp only [Kraken.Layout.size, at_index hp (e := 1) (d := .nops 16) rfl]
    decide

/-! ## Each state of the run -/

/-- The entry of the setup with `TOPOLOGY` fresh has the clauses that the run to the first allocation needs. -/
theorem entry_of_cold {rt : Runtime} {Sc : Nat} {tb : BitVec 64} {σ : RtState} {m0 : MachineData} (h : ColdTopology rt (Sc + 176) tb σ m0) : Entry rt Sc σ m0 := by
  obtain ⟨pre, -, map, nw, off, got, word, -, -, us, ⟨vt, vnw, voff⟩, rnd, im, err, errOff, df, al⟩ := h
  have img : ∀ {a : BitVec 64} {n : Nat}, (a, n) ∈ topoImageReads →
      CallerBytes σ (Sc + 176) m0 a n ∧ ∀ i < n, ¬ InRange (addrOf topologyLabel) 24 (a + BitVec.ofNat 64 i) := fun hr ↦
    have hi := im.1 _ hr
    ⟨⟨hi.1, hi.2.1, fun i h ↦ have h := hi.2.2 _ (inRange_at hi.2.1 h); ⟨h.2.1, h.1⟩⟩, fun i h ↦ (hi.2.2 _ (inRange_at hi.2.1 h)).2.2.1⟩
  have hor : (gotAddr "open64", 8) ∈ hrkReads := by simp [hrkReads, hrkImageReads]
  have hog := rnd.2.2.2.2.2.2.1 _ (List.mem_append_right hrkWrites hor)
  have hob : SlotBound m0 "open64" := rnd.2.2.2.2.2.2.2.2.2.1
  refine ⟨pre, map, nw, fun p hp ↦ (off p hp).1, fun p hp ↦ (off p hp).2.1, got, err, errOff, df, al, word, vt, vnw, fun p hp ↦ ⟨(voff p hp).1, (voff p hp).2.2⟩, fun r hr ↦ ?_,
    im.2.2.2.2.2.2.1 _ (by simp [topoMessages, nulL]), im.2.1 _ (by simp [topoLibcSyms]), hob⟩
  simp only [coreReads, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact img (List.mem_append_right _ (List.mem_map.mpr ⟨(pathL, 17), by simp [topoImageOwn, pathL], rfl⟩))
  · exact img (by simp [topoImageReads, topoLibcSyms])
  · exact ⟨⟨hob.1, hog.1, fun i hi ↦ ⟨(hog.2 i hi).2, (hog.2 i hi).1⟩⟩, fun i hi hq ↦ (off _ hq).2.2 _ hor (inRange_at hog.1 hi)⟩

end

/-- **Each state of the setup's run with a full heap**: only `WF` is written, and the run is at no address of `Ends`, or it is in the loop, with R13 not above RBP. -/
theorem topology_states [H : Host] {B Sc : Nat} {σ : RtState} {m0 : MachineData} {k k' kp ko kl kh : Nat} (hp : Placed codeI k) (hp' : Placed codeC k') (hpp : Placed codeP kp)
    (hq : Placed ProverX64V3Clmul.Isa.OnceCall.code ko) (hl : Placed lib0 kl) (hh : Placed haltCode kh)
    (hc : ∀ F ∈ [codeI, codeC, codeP, ProverX64V3Clmul.Isa.OnceCall.code, lib0], Clear Ends F) (ht0 : addrOf topologyLabel ≠ 0) (hS : 832 ≤ Sc)
    (h : Entry (wrt B) Sc σ m0) (hf : Full m0.dmem) {st : MachineState} (hr : Runs Host.exe ⟨m0, Kraken.label! topologyInitLabel⟩ st) :
    SameOutside m0.dmem st.data.dmem (WF Sc m0) ∧ (¬ Ends st.pc ∨ Low st.data) := by
  have e0 : Kraken.label! topologyInitLabel = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  rw [e0] at hr
  have halt : ∀ p : MachineState, p.pc = Kraken.label! handleL → step1 Host.exe p (· = p) := fun ⟨m, pc⟩ e ↦ by
    simp only at e
    subst e
    exact halt_step hh m
  refine ⟨runs_within (topology_full hp hp' hpp hq hl ht0 hS h hf) (fun p hp ↦ halt p hp.1) hr, ?_⟩
  have ms : ∀ {F : List Directive} {k : Nat}, F ∈ [codeI, codeC, codeP, ProverX64V3Clmul.Isa.OnceCall.code, lib0] → Placed F k → @Placed (H.mask (AtBad Ends)) F k := fun hF hp ↦
    hp.mask fun i hi hz ↦ hc _ hF _ hp i hi hz
  have hm := @topology_full (H.mask (AtBad Ends)) k k' Sc σ m0 B kp ko kl (ms (by simp) hp) (ms (by simp) hp') (ms (by simp) hpp) (ms (by simp) hq) (ms (by simp) hl)
    (by rw [mask_inst]; exact ht0) hS (by rw [mask_inst]; exact h) hf
  rw [mask_addrOf] at hm
  have hm := eventually_shut (hm.step1.monoR fun st hs ↦ (⟨by have h1 := hs.1; rwa [mask_inst] at h1, hs.2.2⟩ : st.pc = Kraken.label! handleL ∧ Low st.data)) 
  rcases each_state (I := fun s ↦ ¬ Ends s.pc) hm hr with h1 | ⟨p, hp, hr'⟩
  · exact .inl h1
  · rw [runs_fixed hr' (halt p hp.1)]
    exact .inr hp.2

/-! ## The memory of the first entry -/

section
variable [Kraken.Labels] {G C : Label → Nat}
open ProverAsm.Witness.ImageWindows ProverAsm.Witness.EntryProve ProverAsm.Witness.EntryLoaded

omit [Kraken.Labels] in
private theorem topo_keys : NativeRustc.ElfWitness.labelKey topologyLabel ∉ (proveImageAll.tables.map (·.1) ++ (proveImageAll.parts.map (·.1) ++ (proveImageAll.slots.map (·.1) ++
    proveImageAll.jumps.map (·.1)))).map NativeRustc.ElfWitness.labelKey := by decide +kernel

omit [Kraken.Labels] in
private theorem topo_once : ∀ o ∈ proveImageAll.onces, o.1 = topologyLabel → 16 ≤ o.2 := by decide +kernel

omit [Kraken.Labels] in
/-- The image has no byte for the first two words of `TOPOLOGY`. -/
theorem topo_piece : ∀ q ∈ ImageWindows.pieces proveImageAll, q.label = topologyLabel → 16 ≤ q.off := fun q hq e ↦ by
  have hn : topologyLabel ∉ proveImageAll.tables.map (·.1) ++ (proveImageAll.parts.map (·.1) ++ (proveImageAll.slots.map (·.1) ++ proveImageAll.jumps.map (·.1))) :=
    fun h ↦ topo_keys (List.mem_map_of_mem h)
  simp only [List.mem_append, not_or] at hn
  rcases List.mem_append.mp hq with hq | hq
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hq
    exact absurd (List.mem_map.mpr ⟨t, ht, e⟩) hn.1
  rcases List.mem_append.mp hq with hq | hq
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hq
    exact absurd (List.mem_map.mpr ⟨t, ht, e⟩) hn.2.1
  rcases List.mem_append.mp hq with hq | hq
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hq
    exact absurd (List.mem_map.mpr ⟨t, ht, e⟩) hn.2.2.1
  rcases List.mem_append.mp hq with hq | hq
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hq
    exact absurd (List.mem_map.mpr ⟨t, ht, e⟩) hn.2.2.2
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hq
    exact topo_once t ht e

/-- The bytes before the first piece of a label are `0`. -/
theorem img_before {L : List Label} {P : List Piece} {d : DataMem} (h : Holds L P d) {l : Label} (hl : l ∈ L) {n : Nat} (hn : n ≤ 0x4000) (hP : ∀ q ∈ P, q.label = l → n ≤ q.off) :
    ∀ i < n, d.get? (BitVec.ofNat 64 (idxAddr L l) + BitVec.ofNat 64 i) = some 0 := fun i hi ↦ by
  have hx := List.idxOf_lt_length_of_mem hl
  have e : idxAddr L l + i = 0x1000000 + 0x4000 * L.idxOf l + i := rfl
  rw [← BitVec.ofNat_add, e, h _ (by omega) (by omega)]
  refine congrArg some ?_
  obtain ⟨e1, e2⟩ := window (b := 0x1000000) (k := L.idxOf l) (show i < 0x4000 by omega)
  unfold imgByte
  rw [e1, e2, getD_idxOf hl]
  cases hf : P.find? (covers l i) with
  | none => rfl
  | some q =>
    have h1 := covers_iff.mp (List.find?_some hf)
    have := hP q (List.mem_of_find?_eq_some hf) h1.1
    omega

/-- **`TOPOLOGY`'s two counts are `0`** at the first entry. -/
theorem topo_zero (hF : HostFacts G C) : ∀ i < 16, (dP G C).get? (addrOf topologyLabel + BitVec.ofNat 64 i) = some 0 := by
  have hl : topologyLabel ∈ proveLabels := static_labels ColdFill.two_statics.1
  rw [hF.data _ hl]
  exact img_before (holds hF) hl (by decide) topo_piece

omit [Kraken.Labels] in
/-- The bump word of the first entry is at the start of the heap. -/
theorem heap_first {d : DataMem} {x : Nat} (hi : HeapInv σ0 d x) : x ≤ 0x1fffffe0 := by
  have ho : σ0.own (BitVec.ofNat 64 0x10000010) := (ProverAsm.Runtime.LibcWitness.SetupRun.heapInvS.free _ (by decide) (by decide)).1
  obtain ⟨hs, xs, v, hw, hv, ht, h⟩ := hi.owns
  obtain ⟨rfl, rfl⟩ := ht.none (Nat.lt_of_le_of_lt hi.hi (by decide)) rfl
  have hS : heapStart = 0x10000010 := rfl
  have hE : heapEnd = 0x20000000 := rfl
  have hp : (BitVec.ofNat 64 0x10000010).toNat = 0x10000010 := rfl
  have hx := hi.hi
  rcases (h _).1 ho with h1 | h1 | ⟨b, hb, h1⟩
  · exact absurd h1 (by unfold InRange; decide)
  · omega
  · have := hw.bounds b hb
    unfold InRange at h1
    rw [BitVec.toNat_sub, hp, BitVec.toNat_ofNat] at h1
    omega

end

/-! ## The premises of `coldTopology_ends_named` -/

/-- **The premises of `coldTopology_ends_named`** for the setup's entry in the state `m`. -/
structure TopologyPremises [Host] {rt : Runtime} (R : Retries rt) (M : MountInfo rt) (S Sc : Nat) (tb e : BitVec 64) (σ : RtState) (m : MachineData) : Prop where
  code : SetupCode
  libc : SetupLibc R M Sc tb e
  stack : 2400 + Sc ≤ S
  place : addrOf topologyLabel ≠ 0
  few : FewTopology ⟨m, Kraken.label! topologyInitLabel⟩
  memory : SmallMemory ⟨m, Kraken.label! topologyInitLabel⟩
  cpus : SmallCpuRanges ⟨m, Kraken.label! topologyInitLabel⟩
  entry : ColdTopology rt S tb σ m

/-- They are the premises of that theorem. -/
example [Host] {rt : Runtime} {R : Retries rt} {M : MountInfo rt} {S Sc : Nat} {tb e : BitVec 64} {σ : RtState} {m : MachineData} (h : TopologyPremises R M S Sc tb e σ m) :=
  coldTopology_ends_named h.code h.libc h.stack h.place h.few h.memory h.cpus h.entry

/-- A byte range as long as `BigRange`'s is not in a memory whose bytes are all below `2 ^ 32`. -/
theorem no_big {d : DataMem} (h : ∀ p, (d.get? p).isSome → p.toNat < 2 ^ 32) : ¬ BigRange d := fun ⟨a, ha, hn⟩ ↦ by
  unfold NoWrap at hn
  have h1 := h _ (ha (2 ^ 61 - 1) (by decide))
  rw [BitVec.toNat_add, BitVec.toNat_ofNat] at h1
  omega

attribute [local instance high] instLabelsOfHost
attribute [local instance high] hostS

/-- The setup's functions are at neither end. -/
theorem clearS : ∀ F ∈ [codeI, codeC, codeP, ProverX64V3Clmul.Isa.OnceCall.code, lib0], Clear Ends F := by
  obtain ⟨_, hh⟩ := StopLib.halt_in
  obtain ⟨_, hp⟩ := StopLib.panic_in
  intro F hF
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl <;> exact clear_ends hh hp (by decide +kernel) (by decide +kernel)

/-- **All premises of `coldTopology_ends_named` hold together, in a run that stops at its first allocation**, and that run is at `raw_vec::handle_error` then. No premise is left. It is no example of a setup that completes. -/
theorem topology_premises_stops_early : ∃ (σ : RtState) (m : MachineData), TopologyPremises (againE (wrt 64)) (emptyMount (wrt 64)) 0x4000 0x2000 tbP bumpW σ m ∧
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Kraken.label! rawVecHandleErrorLabel ∧ reg st.data .rdi = 1#64) ⟨m, Kraken.label! topologyInitLabel⟩ := by
  have hF : HostFacts Place.All.slotOf (PlaceCells.startOf Place.All.cellsAt) := StopLib.hostFactsS
  obtain ⟨h, hl, hs⟩ := EntryProve.cold_premises hF (S := 0x4000) (Nat.le_refl _)
  obtain ⟨x, hi⟩ := h.run.1
  obtain ⟨own', d', h', hs', hf, same, sub⟩ := cold_full h ColdFill.setup_all hs hi (heap_first hi)
  have hreg : ∀ q, InRange (addrOf topologyLabel) 24 q → d'.get? q = (EntryProve.dP Place.All.slotOf (PlaceCells.startOf Place.All.cellsAt)).get? q := fun q hq ↦
    same q ((h.image _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨_, ColdFill.two_statics.1, rfl⟩)))).2 q hq).1
  have hw : ProverAsm.Runtime.WordAt d' (addrOf topologyLabel + 16#64) 4 3 := by
    have h3 := (EntryProve.loaded hF).first.once (topologyLabel, 16) (by decide +kernel)
    refine ProverAsm.Runtime.WordAt.of_agree h3 fun i hi ↦ hreg _ ?_
    rw [show addrOf topologyLabel + 16#64 + BitVec.ofNat 64 i = addrOf topologyLabel + BitVec.ofNat 64 (16 + i) by rw [BitVec.add_assoc, ← BitVec.ofNat_add]]
    exact ProverAsm.Runtime.inRange_add (by omega)
  obtain ⟨a1, a2, a3, a4, a5, a6, -, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ := topologyPre_of_cold h' hl hs' ColdFill.setup_all (.inl hw)
  have hc : ColdTopology (wrt 64) 0x4000 tbP _ _ := ⟨a1, a2, a3, a4, a5, a6, hw, a2.symm ▸ a7, a2.symm ▸ a8, a2.symm ▸ a9, a10, a11, a2.symm ▸ a12, a13, a14, a15, a16⟩
  have he := entry_of_cold (Sc := 16208) hc
  have ht0 : addrOf topologyLabel ≠ 0 := fun h0 ↦ by
    have := (ColdFill.static_low hF ColdFill.two_statics.1 (q := addrOf topologyLabel) (by unfold InRange; rw [BitVec.sub_self]; decide)).1
    rw [h0] at this
    exact absurd this (by decide)
  obtain ⟨k, hp⟩ := StopLib.setupCodeS.init
  obtain ⟨k', hp'⟩ := StopLib.setupCodeS.closure
  obtain ⟨kp, hpp⟩ := StopLib.setupCodeS.core
  obtain ⟨ko, hq⟩ := StopLib.setupCodeS.once
  obtain ⟨kl, hlib⟩ := StopLib.libc_in
  obtain ⟨kc, hmc⟩ := StopLib.memcpy_in
  obtain ⟨ks, hms⟩ := StopLib.memset_in
  obtain ⟨kh, hh⟩ := StopLib.halt_in
  have states := fun {st : MachineState} (hr : Runs Host.exe _ st) ↦ topology_states hp hp' hpp hq hlib hh clearS ht0 (by decide) he hf hr
  have low : ∀ p, (d'.get? p).isSome → p.toNat < 2 ^ 32 := fun p hp ↦ by
    have h1 := sub p hp
    rw [show (EntryProve.mP Place.All.slotOf (PlaceCells.startOf Place.All.cellsAt)).dmem = EntryProve.dP _ _ from rfl, EntryProve.dP_get] at h1
    by_cases hp : p.toNat < 0x40001000
    · omega
    · rw [ite_eq_right hp] at h1
      cases h1
  refine ⟨_, _, ⟨StopLib.setupCodeS, setupLibc_of StopLib.dfKeptS StopLib.kernelS (ColdCall.ownsBump 64) (cContracts hlib Place.All.lib_flags hmc hms), by decide, ht0, fun st T hr ht ↦ ?_, fun st hr ↦ ?_, fun st hr c hc hat hb ↦ ?_, hc⟩, ?_⟩
  · obtain ⟨hs, -⟩ := states hr
    obtain ⟨perf, eff, t1, t2, -, rfl, -⟩ := ht
    have z : ∀ i < 16, st.data.dmem.get? (addrOf topologyLabel + BitVec.ofNat 64 i) = some 0 := fun i hi ↦ by
      have hin : InRange (addrOf topologyLabel) 24 (addrOf topologyLabel + BitVec.ofNat 64 i) := ProverAsm.Runtime.inRange_add (by omega)
      refine (hs _ fun hx ↦ ?_).trans ((hreg _ hin).trans (topo_zero hF i hi))
      rcases hx with hx | hx
      · exact he.off _ hin hx
      · unfold InRange at hx
        rw [show addrOf topologyLabel + BitVec.ofNat 64 i - (addrOf topologyLabel + 16#64) = BitVec.ofNat 64 i - 16#64 by bv_omega, BitVec.toNat_sub] at hx
        have : (BitVec.ofNat 64 i).toNat = i := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have : (16#64).toNat = 16 := rfl
        omega
    have w1 : ProverAsm.Runtime.WordAt st.data.dmem (addrOf topologyLabel) 8 0 := EntryProve.zero_word fun i hi ↦ z i (by omega)
    have w2 : ProverAsm.Runtime.WordAt st.data.dmem (addrOf topologyLabel + 8#64) 8 0 := EntryProve.zero_word fun i hi ↦ by
      rw [show addrOf topologyLabel + 8#64 + BitVec.ofNat 64 i = addrOf topologyLabel + BitVec.ofNat 64 (8 + i) by rw [BitVec.add_assoc, ← BitVec.ofNat_add]]
      exact z (8 + i) (by omega)
    rw [← t1.2, ← t2.2, w1.2, w2.2]
    decide
  · obtain ⟨hs, -⟩ := states hr
    refine no_big fun p hp ↦ low p ?_
    by_cases hx : WF (16208) { EntryProve.mP Place.All.slotOf (PlaceCells.startOf Place.All.cellsAt) with dmem := d' } p
    · rcases hx with hx | hx
      · exact ProverX64V3Clmul.KeccakGkr.stackOk_mapped he.pre.1 hx
      · exact (he.wr.1 p (.inr (word_part he hx))).1
    · rwa [hs p hx] at hp
  · obtain ⟨-, hs⟩ := states hr
    have hend : Ends st.pc := by
      simp only [cpuCalls, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl
      · exact .inl hat.1
      · exact .inl hat.1
      · exact .inr hat.1
    have h1 := hs.resolve_left fun h ↦ h hend
    unfold Low at h1
    unfold BigCpuRange at hb
    omega
  · rw [show Kraken.label! topologyInitLabel = Host.addrOf (k + 0) from hp.label (j := 0) rfl]
    exact (topology_full hp hp' hpp hq hlib ht0 (by decide) he hf).step1.monoR fun _ h ↦ ⟨h.1, h.2.1⟩

end

#guard_axioms topology_states
#guard_axioms topology_premises_stops_early

end ProverAsm.Witness.StopRun
