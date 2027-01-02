module

public import ProverAsm.Witness.FullHeap
public import ProverAsm.Witness.StopLibFacts
public import ProverAsm.Runtime.X64.MaskedCall
public import ProverX64V3Clmul.Runtime.ColdSetups
public import ProverX64V3Clmul.Runtime.EachState
public import ProverAsm.Witness.SetupConditions
public import ProverAsm.Runtime.X64.PoolInit.Many
public import ProverAsm.Runtime.LibcWitness.Threads.Code
import ProverAsm.Contract.Prove.ColdPool
import ProverAsm.Contract.Prove.LayoutWarm
import ProverAsm.Witness.ColdFill
import ProverAsm.Witness.ColdHost
import ProverAsm.Witness.ColdRandom
import ProverAsm.Witness.WarmProve
import ProverAsm.Runtime.LibcWitness.AnyHost
import ProverAsm.Runtime.LibcWitness.SetupRun
import Elf.X64.Sym.Cfg.Step1
public meta import ProverAsm.Runtime.LibcWitness.Pinned.TopoStop
public meta import ProverAsm.Witness.StopLib
import ProverAsm.Heavy
public meta import ProverAsm.Witness.EntryProve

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
open ProverAsm.Witness.StopLib (panicL hostS)
open ProverAsm.Witness.Abort (ChainPlaced chain abort_runs at_index label_next)
open ProverX64V3Clmul.DispKit
open NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The entries of `raw_vec::handle_error` and `panic_fmt`, and of the C library's functions for a thread's attributes. -/
def endLabels : List Label := [rawVecHandleErrorLabel, panicL, "pthread_attr_init", "pthread_attr_setstacksize", "pthread_attr_destroy"]

/-- One of these entries. -/
def Ends [Kraken.Labels] (a : Int64) : Prop := ∃ l ∈ endLabels, a = Kraken.label! l

/-- **No instruction of `F` is at an address of `Bad`**, where `F` is placed. -/
def Clear [Host] (Bad : Int64 → Prop) (F : List Directive) : Prop := ∀ k, Placed F k → ∀ i < F.length, 0 < Host.layout.size (k + i) → ¬ Bad (Host.addrOf (k + i))

end

public section
section
variable [Host]

/-! ## Addresses -/

/-- **No instruction of a placed function is at the entry of another one**, if neither has the other's entry label. `j`: the first directive of the other that has code. -/
theorem off_entry {F G : List Directive} {k b j : Nat} (hF : Placed F k) (hG : Placed G b) (h : apart F G = true) (hj : j < G.length) (hz : 0 < Host.layout.size (b + j)) :
    ∀ i < F.length, 0 < Host.layout.size (k + i) → Host.addrOf (k + i) ≠ Host.addrOf (b + j) :=
  fun i hi hi' e ↦ off_of_apart hF hG h hj i hi (addr_unique hi' hz e)

/-- The code of `raw_vec::handle_error`. -/
abbrev errorCode : List Directive := ProverX64V3Clmul.Isa.RawVecHandleError.code

/-- The five functions behind `endLabels` are placed. -/
structure EndsPlaced : Prop where
  error : ∃ k, Placed errorCode k
  panic : ∃ k, Placed ProverAsm.Witness.StopLib.panicCode k
  init : ∃ k, Placed Threads.attrInitCode k
  stack : ∃ k, Placed Threads.attrStackCode k
  destroy : ∃ k, Placed Threads.attrDestroyCode k

/-- `F` has the entry label of none of the five functions, nor they its. -/
@[expose] def apartEnds (F : List Directive) : Bool :=
  [errorCode, ProverAsm.Witness.StopLib.panicCode, Threads.attrInitCode, Threads.attrStackCode, Threads.attrDestroyCode].all (apart F)

private theorem off_instr {F G : List Directive} {k b : Nat} {l : Label} {i0 : Instr} (hF : Placed F k) (hG : Placed G b) (h : apart F G = true) (h0 : G[0]? = some (.label l)) (h1 : G[1]? = some (.instr i0)) :
    ∀ i < F.length, 0 < Host.layout.size (k + i) → Host.addrOf (k + i) ≠ Kraken.label! l := fun i hi hz ↦ by
  rw [label_next hG h0]
  exact off_entry hF hG h (List.getElem?_eq_some_iff.1 h1).1 (Sym.instr_size_pos (at_index hG h1)) i hi hz

theorem clear_ends {F : List Directive} (hE : EndsPlaced) (h : apartEnds F = true) : Clear Ends F := by
  intro k hF i hi hz ⟨l, hl, hb⟩
  obtain ⟨⟨kh, hh⟩, ⟨kp, hp⟩, ⟨_, h1⟩, ⟨_, h2⟩, ⟨_, h3⟩⟩ := hE
  simp only [apartEnds, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
  obtain ⟨a1, a2, a3, a4, a5⟩ := h
  simp only [endLabels, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl
  · exact off_entry hF hh a1 (j := 1) (by decide) (Sym.instr_size_pos (at_index hh (e := 1) rfl)) i hi hz (hb.trans (label_next hh (e := 0) rfl))
  · refine off_entry hF hp a2 (j := 1) (by decide) ?_ i hi hz (hb.trans (label_next hp (e := 0) rfl))
    simp only [Kraken.Layout.size, at_index hp (e := 1) (d := .nops 16) rfl]
    decide
  · exact off_instr hF h1 a3 rfl rfl i hi hz hb
  · exact off_instr hF h2 a4 rfl rfl i hi hz hb
  · exact off_instr hF h3 a5 rfl rfl i hi hz hb

/-- `raw_vec::handle_error` is at the entry of none of the C library's three functions. -/
theorem error_off (hE : EndsPlaced) : ∀ l ∈ ["pthread_attr_init", "pthread_attr_setstacksize", "pthread_attr_destroy"], Kraken.label! rawVecHandleErrorLabel ≠ Kraken.label! l := by
  intro l hl
  obtain ⟨⟨kh, hh⟩, -, ⟨_, h1⟩, ⟨_, h2⟩, ⟨_, h3⟩⟩ := hE
  have hz := Sym.instr_size_pos (at_index hh (e := 1) rfl)
  rw [show Kraken.label! rawVecHandleErrorLabel = _ from label_next hh (e := 0) rfl]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl
  · exact off_instr hh h1 (by decide +kernel) rfl rfl 1 (by decide) hz
  · exact off_instr hh h2 (by decide +kernel) rfl rfl 1 (by decide) hz
  · exact off_instr hh h3 (by decide +kernel) rfl rfl 1 (by decide) hz

/-- The chain after a failed allocation is at none of the ends but the entry of `raw_vec::handle_error`. -/
theorem chain_off (hE : EndsPlaced) {k0 k1 k2 k3 k4 : Nat} (hp : ChainPlaced k0 k1 k2 k3 k4) {r : BitVec 64} {d : DataMem} {st : MachineState} (h : Abort.In k0 k1 k2 k3 k4 r d st) : ¬ Ends st.pc := by
  obtain ⟨⟨⟨F, hF, k, hk, i, hi, hz, e⟩, hn⟩, -⟩ := h.at hp
  obtain ⟨-, ⟨kp, hpn⟩, ⟨_, h1⟩, ⟨_, h2⟩, ⟨_, h3⟩⟩ := hE
  have ha : ∀ F ∈ chain, [ProverAsm.Witness.StopLib.panicCode, Threads.attrInitCode, Threads.attrStackCode, Threads.attrDestroyCode].all (apart F) = true := by decide +kernel
  have ha := ha F hF
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at ha
  obtain ⟨a2, a3, a4, a5⟩ := ha
  rintro ⟨l, hl, hb⟩
  simp only [endLabels, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl
  · exact hn (hb.trans (label_next hp.error (e := 0) rfl))
  all_goals rw [e] at hb
  · refine off_entry hk hpn a2 (j := 1) (by decide) ?_ i hi hz (hb.trans (label_next hpn (e := 0) rfl))
    simp only [Kraken.Layout.size, at_index hpn (e := 1) (d := .nops 16) rfl]
    decide
  · exact off_instr hk h1 a3 rfl rfl i hi hz hb
  · exact off_instr hk h2 a4 rfl rfl i hi hz hb
  · exact off_instr hk h3 a5 rfl rfl i hi hz hb

/-- **What a run to the first failed allocation leaves true in each state**: only `W` is written, and the run is at no address of `Ends`, or it is at `raw_vec::handle_error` with a small R13 or one not above RBP. -/
structure FirstStop (W : BitVec 64 → Prop) (s0 : MachineState) : Prop where
  same : ∀ st, Runs Host.exe s0 st → SameOutside s0.data.dmem st.data.dmem W
  place : ∀ st, Runs Host.exe s0 st → ¬ Ends st.pc ∨ st.pc = Kraken.label! rawVecHandleErrorLabel ∧ (reg st.data .r13).toNat - (reg st.data .rbp).toNat < 2 ^ 56

omit [Host] in
/-- A byte range as long as `BigRange`'s is not in a memory whose bytes are all below `2 ^ 32`. -/
theorem no_big {d : DataMem} (h : ∀ p, (d.get? p).isSome → p.toNat < 2 ^ 32) : ¬ BigRange d := fun ⟨a, ha, hn⟩ ↦ by
  unfold NoWrap at hn
  have h1 := h _ (ha (2 ^ 61 - 1) (by decide))
  rw [BitVec.toNat_add, BitVec.toNat_ofNat] at h1
  omega

/-- **The conditions on the system hold for such a run**: `low`, `topo` and `ids` are of the first state. -/
theorem FirstStop.system {W : BitVec 64 → Prop} {s0 : MachineState} (h : FirstStop W s0) (hE : EndsPlaced) (hW : ∀ p, W p → (s0.data.dmem.get? p).isSome) (low : ∀ p, (s0.data.dmem.get? p).isSome → p.toNat < 2 ^ 32)
    {a b : Nat} (ta : ProverAsm.Runtime.WordAt s0.data.dmem (addrOf topologyLabel) 8 a) (tb : ProverAsm.Runtime.WordAt s0.data.dmem (addrOf topologyLabel + 8#64) 8 b) (hab : a + b < 2 ^ 32)
    (wa : ∀ i < 8, ¬ W (addrOf topologyLabel + BitVec.ofNat 64 i)) (wb : ∀ i < 8, ¬ W (addrOf topologyLabel + 8#64 + BitVec.ofNat 64 i))
    {c : Nat} (tc : ProverAsm.Runtime.WordAt s0.data.dmem (addrOf X64.PoolInit.threadIdCounterLabel) 8 c) (hc : c < 2 ^ 32)
    (wc : ∀ i < 8, ¬ W (addrOf X64.PoolInit.threadIdCounterLabel + BitVec.ofNat 64 i)) : SetupSystem s0 ∧ FewTopology s0 := by
  have few : FewTopology s0 := fun st T hr ⟨p, e, t1, t2, _, ht, _⟩ ↦ by
    have h1 := (ta.of_agree fun i hi ↦ h.same st hr _ (wa i hi)).2.symm.trans t1.2
    have h2 := (tb.of_agree fun i hi ↦ h.same st hr _ (wb i hi)).2.symm.trans t2.2
    omega
  have off : ∀ l ∈ ["pthread_attr_init", "pthread_attr_setstacksize", "pthread_attr_destroy"], ∀ st, Runs Host.exe s0 st → st.pc ≠ Kraken.label! l := fun l hl st hr e ↦
    (h.place st hr).elim (fun hn ↦ hn ⟨l, by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl <;> simp [endLabels], e⟩) fun hn ↦ error_off hE l hl (hn.1.symm.trans e)
  refine ⟨.of_runs (fun st T hr ht ↦ Nat.lt_trans (few st T hr ht) (by decide)) (fun st hr ht ↦ ?_) (fun e st ↦ ⟨?_, ?_, ?_⟩) (fun st hr ↦ no_big fun p hp ↦ low p ?_) (fun st hr c hc hat hb ↦ ?_), few⟩
  · have := (tc.of_agree fun i hi ↦ h.same st hr _ (wc i hi)).2.symm.trans ht.2
    omega
  · exact fun ⟨c, hr, hg⟩ ↦ off _ (by simp) c hr hg.1
  · exact fun ⟨c, hr, hg⟩ ↦ off _ (by simp) c hr hg.1
  · exact fun ⟨c, hr, hg⟩ ↦ off _ (by simp) c hr hg.1
  · by_cases hx : W p
    · exact hW p hx
    · rwa [h.same st hr p hx] at hp
  · have hend : Ends st.pc := by
      simp only [cpuCalls, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl
      · exact ⟨rawVecHandleErrorLabel, List.mem_cons_self, hat.1⟩
      · exact ⟨rawVecHandleErrorLabel, List.mem_cons_self, hat.1⟩
      · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, hat.1⟩
    have h1 := (h.place st hr).resolve_left fun h ↦ h hend
    unfold BigCpuRange at hb
    omega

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

/-- std's `process::abort` and `abort_internal` and the C library's `abort` are not at the address of `raw_vec::handle_error`. -/
@[expose] def AbortApart [Host] : Prop := Kraken.label! "_RNvNtCs8ZKwes1zzDd_3std7process5abort" ≠ Kraken.label! rawVecHandleErrorLabel ∧ Kraken.label! "abort" ≠ Kraken.label! rawVecHandleErrorLabel ∧
  Kraken.label! "_RNvNtNtNtCs8ZKwes1zzDd_3std3sys3pal4unix14abort_internal" ≠ Kraken.label! rawVecHandleErrorLabel

/-- **A run to the first failed allocation**, from its proof on this host and on the one where `Ends` is masked. `hW`: the 64 bytes below RSP there are in `W`; what the run calls after it writes only these. -/
theorem stopRun_of [H : Host] {W : BitVec 64 → Prop} {m0 : MachineData} {e : Int64} {k0 k1 k2 k3 k4 : Nat} {P P' : MachineState → Prop} (hE : EndsPlaced) (hc : ChainPlaced k0 k1 k2 k3 k4) (ha : AbortApart)
    (hlib : ∀ a, ¬ Host.library.entry a) (hb : m0.fsBase = Host.tp) (h : Eventually (OnlyW W) P ⟨m0, e⟩) (h' : Eventually (@NativeRustcX64.step1 (H.mask (AtBad Ends)) (@Host.exe (H.mask (AtBad Ends)))) P' ⟨m0, e⟩)
    (hP : ∀ st, P st → ProverX64V3Clmul.Runtime.AllocAbort st) (hW : ∀ st, P st → ∀ p, InRange (rspOf st.data - 64#64) 64 p → W p)
    (hP' : ∀ st, P' st → ProverX64V3Clmul.Runtime.AllocAbort st ∧ st.pc = Kraken.label! rawVecHandleErrorLabel ∧ (reg st.data .r13).toNat - (reg st.data .rbp).toNat < 2 ^ 56) : FirstStop W ⟨m0, e⟩ := by
  refine ⟨fun st hr ↦ ?_, fun st hr ↦ ?_⟩
  · rcases runs_past h hr with h1 | ⟨p, ⟨hp, h1⟩, hr'⟩
    · exact h1
    rcases abort_runs hc ha.1 ha.2.1 ha.2.2 (hP p hp) hr' with rfl | h2
    · exact h1
    · exact fun q hq ↦ ((h2.at hc).2 q fun hx ↦ hq (hW p hp q hx)).trans (h1 q hq)
  · rcases each_state (I := fun s ↦ ¬ Ends s.pc) (eventually_shut (fun a _ ↦ hlib a) hb h') hr with h1 | ⟨p, hp, hr'⟩
    · exact .inl h1
    rcases abort_runs hc ha.1 ha.2.1 ha.2.2 (hP' p hp).1 hr' with rfl | h2
    · exact .inr (hP' _ hp).2
    · exact .inl (chain_off hE hc h2)

/-- **The same run where the allocation is a call of a C library beside the program**, whose one answer to the call at `s` is `g s`. -/
theorem stopRun_call [H : Host] {W : BitVec 64 → Prop} {m0 : MachineData} {e : Int64} {k0 k1 k2 k3 k4 : Nat} {A A' P P' : MachineState → Prop} {g : MachineState → MachineState} (hE : EndsPlaced) (hc : ChainPlaced k0 k1 k2 k3 k4) (ha : AbortApart)
    (hlib : ∀ a, Ends a → ¬ Host.library.entry a) (hb : m0.fsBase = Host.tp) (h : Eventually (OnlyW W) A ⟨m0, e⟩) (h' : Eventually (@NativeRustcX64.step1 (H.mask (AtBad Ends)) (@Host.exe (H.mask (AtBad Ends)))) A' ⟨m0, e⟩)
    (hA : ∀ s, A s ∨ A' s → Host.library.entry s.pc ∧ ∀ t, Host.library.ans s t → t = g s) (hg : ∀ s, (g s).data.dmem = s.data.dmem ∧ (g s).data.fsBase = s.data.fsBase)
    (k : ∀ s, A s → Eventually (OnlyW W) P (g s)) (k' : ∀ s, A' s → Eventually (@NativeRustcX64.step1 (H.mask (AtBad Ends)) (@Host.exe (H.mask (AtBad Ends)))) P' (g s))
    (hP : ∀ st, P st → ProverX64V3Clmul.Runtime.AllocAbort st) (hW : ∀ st, P st → ∀ p, InRange (rspOf st.data - 64#64) 64 p → W p)
    (hP' : ∀ st, P' st → ProverX64V3Clmul.Runtime.AllocAbort st ∧ st.pc = Kraken.label! rawVecHandleErrorLabel ∧ (reg st.data .r13).toNat - (reg st.data .rbp).toNat < 2 ^ 56) : FirstStop W ⟨m0, e⟩ := by
  have next : ∀ {p st : MachineState}, A p ∨ A' p → Runs Host.exe p st → st = p ∨ Runs Host.exe (g p) st := fun hp hr ↦ by
    cases hr with
    | refl => exact .inl rfl
    | step _ _ h3 h4 =>
      have e := h3 (· = g _) (.inl (hA _ hp))
      subst e
      exact .inr h4
  refine ⟨fun st hr ↦ ?_, fun st hr ↦ ?_⟩
  · rcases runs_past h hr with h1 | ⟨p, ⟨hp, h1⟩, hr'⟩
    · exact h1
    rcases next (.inl hp) hr' with rfl | hr'
    · exact h1
    rcases runs_past (k p hp) hr' with h2 | ⟨q, ⟨hq, h2⟩, hr2⟩ <;> rw [(hg p).1] at h2
    · exact fun x hx ↦ (h2 x hx).trans (h1 x hx)
    rcases abort_runs hc ha.1 ha.2.1 ha.2.2 (hP q hq) hr2 with rfl | h3
    · exact fun x hx ↦ (h2 x hx).trans (h1 x hx)
    · exact fun x hx ↦ ((h3.at hc).2 x fun hy ↦ hx (hW q hq x hy)).trans ((h2 x hx).trans (h1 x hx))
  · rcases each_state (I := fun s ↦ ¬ Ends s.pc) (eventually_shut hlib hb h') hr with h1 | ⟨p, hp, hr'⟩
    · exact .inl h1
    have hbp : (g p).data.fsBase = Host.tp := (hg p).2.trans ((runs_base hr').symm.trans ((runs_base hr).trans hb))
    rcases next (.inr hp) hr' with rfl | hr'
    · exact .inl fun hx ↦ hlib _ hx (hA _ (.inr hp)).1
    rcases each_state (I := fun s ↦ ¬ Ends s.pc) (eventually_shut hlib hbp (k' p hp)) hr' with h1 | ⟨q, hq, hr2⟩
    · exact .inl h1
    rcases abort_runs hc ha.1 ha.2.1 ha.2.2 (hP' q hq).1 hr2 with rfl | h2
    · exact .inr (hP' _ hq).2
    · exact .inl (chain_off hE hc h2)

/-- **Each state of the run of `TOPOLOGY`'s setup with a full heap.** -/
theorem topology_states [H : Host] {B Sc : Nat} {σ : RtState} {m0 : MachineData} {k k' kp ko kl k0 k1 k2 k3 k4 : Nat} (hp : Placed codeI k) (hp' : Placed codeC k') (hpp : Placed codeP kp)
    (hq : Placed ProverX64V3Clmul.Isa.OnceCall.code ko) (hl : Placed lib0 kl) (hE : EndsPlaced) (hch : ChainPlaced k0 k1 k2 k3 k4) (ha : AbortApart)
    (hc : ∀ F ∈ [codeI, codeC, codeP, ProverX64V3Clmul.Isa.OnceCall.code, lib0], Clear Ends F) (ht0 : addrOf topologyLabel ≠ 0) (hS : 896 ≤ Sc)
    (hlib : ∀ a, ¬ Host.library.entry a) (hR : Host.refuses) (hb : m0.fsBase = Host.tp) (h : Entry (wrt B) Sc σ m0) (hf : Full m0.dmem) : FirstStop (WF Sc m0) ⟨m0, Kraken.label! topologyInitLabel⟩ := by
  rw [show Kraken.label! topologyInitLabel = Host.addrOf (k + 0) from hp.label (j := 0) rfl]
  have ms : ∀ {F : List Directive} {k : Nat}, F ∈ [codeI, codeC, codeP, ProverX64V3Clmul.Isa.OnceCall.code, lib0] → Placed F k → @Placed (H.mask (AtBad Ends)) F k := fun hF hp ↦
    hp.mask fun i hi hz ↦ hc _ hF _ hp i hi hz
  have hm := @topology_full (H.mask (AtBad Ends)) k k' Sc σ m0 B kp ko kl (ms (by simp) hp) (ms (by simp) hp') (ms (by simp) hpp) (ms (by simp) hq) (ms (by simp) hl)
    (by rw [mask_inst]; exact ht0) hS (by rw [mask_inst]; exact h) hf
  rw [mask_addrOf] at hm
  refine stopRun_of hE hch ha hlib hb (topology_full hp hp' hpp hq hl ht0 hS h hf) (letI := H.mask (AtBad Ends); hm.step1) (fun _ h ↦ .of_raw h.1 (by rw [h.2.1]; decide) hR) (fun _ h ↦ h.2.2.2) fun st hs ↦ ?_
  have h1 := hs.1
  rw [mask_inst] at h1
  refine ⟨.of_raw h1 (by rw [hs.2.1]; decide) hR, h1, ?_⟩
  have := hs.2.2.1
  unfold Low at this
  omega

/-! ## The memory of the first entry -/

section
variable [Host] {G C : Label → Nat}
open ProverAsm.Witness.ImageWindows ProverAsm.Witness.EntryProve ProverAsm.Witness.EntryLoaded

omit [Host] in
private theorem topo_keys : NativeRustc.ElfWitness.labelKey topologyLabel ∉ (proveImageAll.tables.map (·.1) ++ (proveImageAll.parts.map (·.1) ++ (proveImageAll.slots.map (·.1) ++
    proveImageAll.jumps.map (·.1)))).map NativeRustc.ElfWitness.labelKey := by heavy_decide

omit [Host] in
private theorem topo_once : ∀ o ∈ proveImageAll.onces, o.1 = topologyLabel → 16 ≤ o.2 := by heavy_decide

omit [Host] in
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

omit [Host] in
private theorem counter_keys : ∀ k ∈ [X64.PoolInit.threadIdCounterLabel].map NativeRustc.ElfWitness.labelKey, k ∉ pieceLabels.map NativeRustc.ElfWitness.labelKey := by heavy_decide

omit [Host] in
/-- The counter of the thread ids is a static of the image. -/
theorem counter_static : ((X64.PoolInit.threadIdCounterLabel, 8) : Label × Nat) ∈ proveImageAll.statics := by heavy_decide

omit [Host] in
/-- It has another window than `TOPOLOGY` and `POOL`. -/
theorem counter_apart : proveLabels.idxOf X64.PoolInit.threadIdCounterLabel ≠ proveLabels.idxOf topologyLabel ∧ proveLabels.idxOf X64.PoolInit.threadIdCounterLabel ≠ proveLabels.idxOf poolLabel := by heavy_decide

/-- **The counter of the thread ids is `0`** at the first entry. -/
theorem counter_zero (hF : HostFacts G C) : ProverAsm.Runtime.WordAt (dP G C) (addrOf X64.PoolInit.threadIdCounterLabel) 8 0 := by
  have hl : X64.PoolInit.threadIdCounterLabel ∈ proveLabels := static_labels counter_static
  have h := zero_img (holds hF) hl (fun q hq e ↦ not_mem_of_keys counter_keys (List.mem_singleton_self _) (e ▸ piece_label hq)) (o := 0) (n := 8) (by decide)
  rw [hF.data _ hl]
  rwa [show BitVec.ofNat 64 (idxAddr proveLabels X64.PoolInit.threadIdCounterLabel) + BitVec.ofNat 64 0 = _ from BitVec.add_zero _] at h

/-- The window of a static, by numbers. -/
theorem static_window (hF : HostFacts G C) {s : Label × Nat} (hs : s ∈ proveImageAll.statics) {q : BitVec 64} (h : InRange (addrOf s.1) s.2 q) :
    0x1000000 + 0x4000 * proveLabels.idxOf s.1 ≤ q.toNat ∧ q.toNat < 0x1000000 + 0x4000 * proveLabels.idxOf s.1 + 0x4000 := by
  have h1 := WarmProve.static_rg hF hs h
  have h2 := WarmProve.static_at hF hs
  unfold idxAddr at h1 h2
  omega

omit [Host] in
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
structure TopologyPremises [Host] (rt : Runtime) (S Sc : Nat) (tb e : BitVec 64) (σ : RtState) (m : MachineData) : Prop where
  code : SetupCode
  libc : SetupLibc rt Sc tb e
  stack : 2400 + Sc ≤ S
  place : addrOf topologyLabel ≠ 0
  few : FewTopology ⟨m, Kraken.label! topologyInitLabel⟩
  memory : SmallMemory ⟨m, Kraken.label! topologyInitLabel⟩
  cpus : SmallCpuRanges ⟨m, Kraken.label! topologyInitLabel⟩
  entry : ColdTopology rt S tb σ m

/-- They are the premises of that theorem. -/
example [Host] {rt : Runtime} {S Sc : Nat} {tb e : BitVec 64} {σ : RtState} {m : MachineData} (h : TopologyPremises rt S Sc tb e σ m) :=
  coldTopology_ends_named h.code h.libc h.stack h.place h.few h.memory h.cpus h.entry

attribute [local instance high] instLabelsOfHost
attribute [local instance high] hostS

theorem endsS : EndsPlaced :=
  ⟨StopLib.placedS (f := Place.Isa1.fRawVecHandleError) (StopLib.inIsa1 _ (by simp [Place.Isa1.fns])), StopLib.panic_in, StopLib.attrInit_in, StopLib.attrStack_in, StopLib.attrDestroy_in⟩

/-- The functions that end a run with no memory are placed. -/
theorem chainS : ∃ k0 k1 k2 k3 k4, ChainPlaced k0 k1 k2 k3 k4 :=
  let ⟨k0, h0⟩ := StopLib.placedS (f := Place.Isa1.fRawVecHandleError) (StopLib.inIsa1 _ (by simp [Place.Isa1.fns]))
  let ⟨k1, h1⟩ := StopLib.placedS (f := Place.Isa1.fAllocHandleAllocError) (StopLib.inIsa1 _ (by simp [Place.Isa1.fns]))
  let ⟨k2, h2⟩ := StopLib.placedS (f := Place.Isa1.fRustcRustAllocErrorHandler) (StopLib.inIsa1 _ (by simp [Place.Isa1.fns]))
  let ⟨k3, h3⟩ := StopLib.placedS (f := Place.Isa1.fAllocRustOom) (StopLib.inIsa1 _ (by simp [Place.Isa1.fns]))
  let ⟨k4, h4⟩ := StopLib.back_in
  ⟨k0, k1, k2, k3, k4, h0, h1, h2, h3, h4⟩

theorem abortS : AbortApart := ⟨fun e ↦ by
  obtain ⟨ka, ha⟩ := StopLib.process_in
  obtain ⟨kh, hh⟩ := endsS.error
  refine off_entry hh ha (by decide +kernel) (j := 1) (by decide) ?_ 1 (by decide) (Sym.instr_size_pos (at_index hh (e := 1) rfl)) ((label_next hh (e := 0) rfl).symm.trans (e.symm.trans (label_next ha (e := 0) rfl)))
  simp only [Kraken.Layout.size, at_index ha (e := 1) (d := .nops 16) rfl]
  decide, fun e ↦ by
  obtain ⟨ka, ha⟩ := StopLib.abort_in
  obtain ⟨kh, hh⟩ := endsS.error
  exact off_entry hh ha (by decide +kernel) (j := 1) (by decide) (Sym.instr_size_pos (at_index ha (e := 1) rfl)) 1 (by decide) (Sym.instr_size_pos (at_index hh (e := 1) rfl)) ((label_next hh (e := 0) rfl).symm.trans (e.symm.trans (label_next ha (e := 0) rfl))), fun e ↦ by
  obtain ⟨ka, ha⟩ := StopLib.placedS (f := Place.Runtime1.fAbortInternal) (ProverAsm.Witness.ColdLib.in_Runtime1 (by simp [Place.Runtime1.fns]))
  obtain ⟨kh, hh⟩ := endsS.error
  exact off_entry hh ha (by decide +kernel) (j := 1) (by decide) (Sym.instr_size_pos (at_index ha (e := 1) rfl)) 1 (by decide) (Sym.instr_size_pos (at_index hh (e := 1) rfl)) ((label_next hh (e := 0) rfl).symm.trans (e.symm.trans (label_next ha (e := 0) rfl)))⟩

/-- The setup's functions are at none of the ends. -/
theorem clearS : ∀ F ∈ [codeI, codeC, codeP, ProverX64V3Clmul.Isa.OnceCall.code, lib0], Clear Ends F := by
  intro F hF
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl <;> exact clear_ends endsS (by decide +kernel)

theorem topology_ne : addrOf topologyLabel ≠ 0 := fun h0 ↦ by
  have := (ColdFill.static_low StopLib.hostFactsS ColdFill.two_statics.1 (q := addrOf topologyLabel) (by unfold InRange; rw [BitVec.sub_self]; decide)).1
  rw [h0] at this
  exact absurd this (by decide)

/-- The C library and the kernel of `TOPOLOGY`'s setup, for each budget and each stack. -/
theorem setupLibcS (B Sc : Nat) : SetupLibc (wrt B) Sc tbP bumpW :=
  let ⟨_, hlib⟩ := StopLib.libc_in
  let ⟨_, hmc⟩ := StopLib.memcpy_in
  let ⟨_, hms⟩ := StopLib.memset_in
  setupLibc_of StopLib.dfKeptS StopLib.kernelS (ColdCall.ownsBump B) (cContracts hlib Place.All.lib_flags hmc hms)

private theorem word8 {d : DataMem} {a : BitVec 64} {n : Nat} (h : ∀ i < 16, d.get? (a + BitVec.ofNat 64 i) = some 0) (hn : n ≤ 8) : ProverAsm.Runtime.WordAt d (a + BitVec.ofNat 64 n) 8 0 :=
  EntryProve.zero_word fun i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact h (n + i) (by omega)

/-- **The start of `TOPOLOGY`'s setup in a process whose heap is full**: the entry of a first call, the conditions on the system for each state of its run, and where the run ends. -/
theorem topology_start (B : Nat) : ∃ (σ : RtState) (m : MachineData), ColdTopology (wrt B) 0x4000 tbP σ m ∧ SetupSystem ⟨m, Kraken.label! topologyInitLabel⟩ ∧ FewTopology ⟨m, Kraken.label! topologyInitLabel⟩ ∧
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Kraken.label! rawVecHandleErrorLabel ∧ reg st.data .rdi = 1#64) ⟨m, Kraken.label! topologyInitLabel⟩ := by
  have hF : HostFacts Place.All.slotOf (PlaceCells.startOf Place.All.cellsAt) := StopLib.hostFactsS
  obtain ⟨h0, hl, hs⟩ := EntryProve.cold_premises hF (S := 0x4000) (Nat.le_refl _)
  have h : ColdAt proveImageAll (wrt B) σ0 tbP _ _ _ := { h0 with run := h0.run }
  obtain ⟨x, hi⟩ := h.run.1
  obtain ⟨own', d', h', hs', hf, same, sub⟩ := cold_full h ColdFill.setup_all hs hi (heap_first hi)
  have hst : ∀ {s : Label × Nat}, s ∈ proveImageAll.statics → ∀ q, InRange (addrOf s.1) s.2 q → d'.get? q = (EntryProve.dP Place.All.slotOf (PlaceCells.startOf Place.All.cellsAt)).get? q := fun hm q hq ↦
    same q ((h.image _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨_, hm, rfl⟩)))).2 q hq).1
  have hreg := hst ColdFill.two_statics.1
  have hw : ProverAsm.Runtime.WordAt d' (addrOf topologyLabel + 16#64) 4 3 := by
    have h3 := (EntryProve.loaded hF).first.once (topologyLabel, 16) (by decide +kernel)
    refine ProverAsm.Runtime.WordAt.of_agree h3 fun i hi ↦ hreg _ ?_
    rw [show addrOf topologyLabel + 16#64 + BitVec.ofNat 64 i = addrOf topologyLabel + BitVec.ofNat 64 (16 + i) by rw [BitVec.add_assoc, ← BitVec.ofNat_add]]
    exact ProverAsm.Runtime.inRange_add (by omega)
  obtain ⟨a1, a2, a3, a4, a5, a6, -, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ := topologyPre_of_cold h' hl hs' ColdFill.setup_all (.inl hw)
  have hc : ColdTopology (wrt B) 0x4000 tbP _ _ := ⟨a1, a2, a3, a4, a5, a6, hw, a2.symm ▸ a7, a2.symm ▸ a8, a2.symm ▸ a9, a10, a11, a2.symm ▸ a12, a13, a14, a15, a16⟩
  have he := entry_of_cold (Sc := 16208) hc
  obtain ⟨k, hp⟩ := StopLib.setupCodeS.init
  obtain ⟨k', hp'⟩ := StopLib.setupCodeS.closure
  obtain ⟨kp, hpp⟩ := StopLib.setupCodeS.core
  obtain ⟨ko, hq⟩ := StopLib.setupCodeS.once
  obtain ⟨kl, hlib⟩ := StopLib.libc_in
  obtain ⟨k0, k1, k2, k3, k4, hch⟩ := chainS
  have run := topology_states hp hp' hpp hq hlib endsS hch abortS clearS topology_ne (by decide) (fun _ h ↦ h) trivial rfl he hf
  have z : ∀ i < 16, d'.get? (addrOf topologyLabel + BitVec.ofNat 64 i) = some 0 := fun i hi ↦ (hreg _ (ProverAsm.Runtime.inRange_add (by omega))).trans (topo_zero hF i hi)
  have z1 : ProverAsm.Runtime.WordAt d' (addrOf topologyLabel) 8 0 := by
    have := word8 z (n := 0) (by decide)
    rwa [show addrOf topologyLabel + BitVec.ofNat 64 0 = addrOf topologyLabel from BitVec.add_zero _] at this
  have offW : ∀ i < 16, ¬ WF 16208 _ (addrOf topologyLabel + BitVec.ofNat 64 i) := fun i hi hx ↦ by
    rcases hx with hx | hx
    · exact he.off _ (ProverAsm.Runtime.inRange_add (by omega)) hx
    · unfold InRange at hx
      rw [show addrOf topologyLabel + BitVec.ofNat 64 i - (addrOf topologyLabel + 16#64) = BitVec.ofNat 64 i - 16#64 by bv_omega, BitVec.toNat_sub] at hx
      have : (BitVec.ofNat 64 i).toNat = i := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have : (16#64).toNat = 16 := rfl
      omega
  have offC : ∀ i < 8, ¬ WF 16208 _ (addrOf X64.PoolInit.threadIdCounterLabel + BitVec.ofNat 64 i) := fun i hi hx ↦ by
    have hin : InRange (addrOf X64.PoolInit.threadIdCounterLabel) 8 (addrOf X64.PoolInit.threadIdCounterLabel + BitVec.ofNat 64 i) := ProverAsm.Runtime.inRange_add hi
    rcases hx with hx | hx
    · exact (hs'.off _ hx).2.1 ⟨_, List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨_, counter_static, rfl⟩)), hin⟩
    · have h1 := static_window hF ColdFill.two_statics.1 (word_part he hx)
      have h2 := static_window hF counter_static hin
      have h3 := counter_apart
      dsimp only at h1 h2
      omega
  obtain ⟨hsys, hfew⟩ := run.system endsS (fun p hx ↦ hx.elim (fun hx ↦ ProverX64V3Clmul.KeccakGkr.stackOk_mapped he.pre.1 hx) fun hx ↦ (he.wr.1 p (.inr (word_part he hx))).1)
    (fun p hp ↦ by
      have h1 := sub p hp
      rw [show (EntryProve.mP Place.All.slotOf (PlaceCells.startOf Place.All.cellsAt)).dmem = EntryProve.dP _ _ from rfl, EntryProve.dP_get] at h1
      by_cases hp : p.toNat < 0x40001000
      · omega
      · rw [ite_eq_right hp] at h1
        cases h1)
    z1 (word8 z (n := 8) (Nat.le_refl _)) (by decide) (fun i hi ↦ offW i (by omega)) (fun i hi ↦ by
      rw [show addrOf topologyLabel + 8#64 + BitVec.ofNat 64 i = addrOf topologyLabel + BitVec.ofNat 64 (8 + i) by rw [BitVec.add_assoc, ← BitVec.ofNat_add]]
      exact offW (8 + i) (by omega))
    ((counter_zero hF).of_agree fun i hi ↦ hst counter_static _ (ProverAsm.Runtime.inRange_add hi)) (by decide) offC
  · refine ⟨_, _, hc, hsys, hfew, ?_⟩
    rw [show Kraken.label! topologyInitLabel = Host.addrOf (k + 0) from hp.label (j := 0) rfl]
    exact (topology_full hp hp' hpp hq hlib topology_ne (by decide) he hf).step1.monoR fun _ h ↦ ⟨h.1, h.2.1⟩

/-- **All premises of `coldTopology_ends_named` hold together, in a run that stops at its first allocation**, and that run is at `raw_vec::handle_error` then. No premise is left. It is no example of a setup that completes. -/
theorem topology_premises_stops_early : ∃ (σ : RtState) (m : MachineData), TopologyPremises (wrt 64) 0x4000 0x2000 tbP bumpW σ m ∧
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Kraken.label! rawVecHandleErrorLabel ∧ reg st.data .rdi = 1#64) ⟨m, Kraken.label! topologyInitLabel⟩ :=
  let ⟨σ, m, hc, hs, hf, hr⟩ := topology_start 64
  ⟨σ, m, ⟨StopLib.setupCodeS, setupLibcS 64 0x2000, by decide, topology_ne, hf, (hs.topology m (.refl _)).memory, (hs.topology m (.refl _)).cpus, hc⟩, hr⟩

end

#guard_axioms topology_states
#guard_axioms FirstStop.system
#guard_axioms topology_start
#guard_axioms topology_premises_stops_early

end ProverAsm.Witness.StopRun
