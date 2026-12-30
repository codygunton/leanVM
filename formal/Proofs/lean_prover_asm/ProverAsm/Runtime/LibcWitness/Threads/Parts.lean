module

public import ProverAsm.Contract.Prove.RuntimeParts
public import ProverAsm.Runtime.LibcWitness.Threads.Cold
import ProverAsm.Runtime.LibcWitness.Pinned.Drain
import ProverAsm.Heavy

/-!
# `RuntimeParts` holds on a host whose library makes no thread (x86-64)

`perfCores_in`: where `open64` and `sched_getaffinity` stop, the pinned `perf_cores` stops, so its contract holds there.
`cold_parts`: on each host with `ColdPlaced`, `RuntimeParts` holds, with the end theorem's bound `B + 51888 ≤ Sw`.

**What it shows**: the parts do not contradict each other, nor the placed code. **What it does not show** is listed at `Threads.cold_contracts`: no thread
is made, `perf_cores` never returns, and three functions are stand-ins.
-/

namespace ProverAsm.Runtime.LibcWitness.Threads

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Spawn ProverAsm.Runtime.X64.PoolInit
open ProverAsm.Runtime.LibcWitness.TopoStop (codeP codeO pathL nulL)
open ProverAsm.Runtime.Hrk (CallerBytes)
open ProverAsm.Runtime.Topo (PerfCoresIn)
open ProverAsm.Contract.Prove.PlacedCode (RuntimeParts)

public section

variable [Host] {rt : Runtime} {k : Nat}

/-- **`perf_cores`' contract where the calls it makes stop**: it never returns. -/
theorem perfCores_in {kp kf Sa : Nat} (hpp : NativeRustcX64.Placed codeP kp) (hpf : NativeRustcX64.Placed codeO kf) (hm : MallocSpec rt Sa)
    (hf : FreeSpec rt Sa) (ho : TopoStop.OpenStops) (ha : TopoStop.StopsAt "sched_getaffinity") (tb : BitVec 64) :
    PerfCoresIn AtStop rt (832 + 80 + Sa) tb := by
  rintro σ m ⟨pre, -, -, -, -, -, rnd, -, im⟩
  have img : ∀ {a : BitVec 64} {n : Nat}, (a, n) ∈ topoImageReads → CallerBytes σ (832 + 80 + Sa) m a n := fun hr ↦
    have hi := im.1 _ hr
    ⟨hi.1, hi.2.1, fun i h ↦ have h := hi.2.2 _ (Hrk.inRange_at hi.2.1 h); ⟨h.2.1, h.1⟩⟩
  have hog := rnd.2.2.2.2.2.2.1 (gotAddr "open64", 8) (List.mem_append_right hrkWrites (by simp [hrkReads, hrkImageReads]))
  have hob : SlotBound m "open64" := rnd.2.2.2.2.2.2.2.2.2.1
  rw [show Kraken.label! Topo.perfCoresLabel = Host.addrOf (kp + 0) from hpp.label (j := 0) rfl]
  exact (TopoStop.perfCores_stops hpp hpf hm hf ho ha (σ0 := σ)
    { pre
      path := img (List.mem_append_right _ (List.mem_map.mpr ⟨(pathL, 17), by simp [topoImageOwn, pathL], rfl⟩))
      nul := im.2.2.2.2.2.2.1 _ (by simp [topoMessages, nulL])
      aff := img (a := gotAddr "sched_getaffinity") (by simp [topoImageReads, topoLibcSyms])
      affB := im.2.1 _ (by simp [topoLibcSyms])
      opn := ⟨hob.1, hog.1, fun i hi ↦ ⟨(hog.2 i hi).2, (hog.2 i hi).1⟩⟩
      opnB := hob } (Nat.le_refl _)).mono fun _ h ↦ .inr ⟨h, h⟩

/-- **The parts hold together** on each host with this code, `TOPOLOGY` not at the address `0`. -/
theorem cold_parts (hp : ColdPlaced k) (hcur : ∀ B, (wrt B).current = addrOf currentDtpoffLabel)
    (htn : NoWrap (addrOf topologyLabel) topoBytes) (hT : addrOf topologyLabel ≠ 0) {Sl lib : Nat} (hl : Sl + lib + 53664 ≤ 2097152)
    (off : Nat) : ∃ Sc B Sw, B = Sl + 1312 ∧ B + 51888 ≤ Sw ∧
      RuntimeParts (wrt B) Sl Sc (832 + 80 + Sl) Sw lib (BitVec.ofNat 64 tlsBase) off refAttrs noKeys := by
  obtain ⟨Sc, B, Sw, h1, h2, h3, h4, h5, h6, hstk⟩ := budgets_fit hl
  obtain ⟨_, hon⟩ := hp.setup.once
  obtain ⟨_, hdr⟩ := hp.drain
  obtain ⟨-, -, ⟨_, t3⟩, ⟨_, t4⟩⟩ := hp.topo
  obtain ⟨N, _, hlib, hno⟩ := hp.libc
  obtain ⟨_, hmc⟩ := hp.memcpy
  obtain ⟨_, hms⟩ := hp.memset
  obtain ⟨_, hge⟩ := hp.getenv
  obtain ⟨_, haf⟩ := hp.affinity
  obtain ⟨⟨_, a1⟩, ⟨_, a2⟩, ⟨_, a3⟩, -, ⟨_, a5⟩, ⟨_, a6⟩, ⟨_, a7⟩, ⟨_, a8⟩⟩ := hp.threads
  obtain ⟨_, hst⟩ := hp.start
  obtain ⟨_, hid⟩ := hp.ids
  obtain ⟨_, hdi⟩ := hp.dropInit
  have C := cContracts (B := B) (S := Sl) hlib hno hmc hms
  have hlc : SpawnLibc (wrt B) refAttrs Sc := spawnLibc_threads a1 a2 a3 a5 a6 a7
  have st : TopoStop.StopsAt "sched_getaffinity" := fun m ↦
    (stopAt_spec haf (P := fun _ ↦ True) (Q := fun _ _ ↦ False) m trivial).mono fun _ h ↦ h.elim (fun h ↦ h.2.2.elim) id
  have hB : (wrt B).budget = B := rfl
  exact ⟨Sc, B, Sw, h6, h5, {
    fits := ⟨Nat.le_refl _, hcur B, fun _ ↦ trivial⟩
    library := ⟨C.memcpy, C.memmove, C.memset, C.bcmp, C.malloc, C.calloc, C.realloc, C.memalign, C.free, C.futexWake, C.tls, C.plt, C.log10, C.cxa⟩
    cores := perfCores_in t3 t4 C.malloc C.free hp.opens st _
    drain := fun _ _ _ ↦ drain_code hlib hno hmc hms hon hdr htn
    threads := ⟨hlc, create_refuses a8, getenv_unset hge _, hstk _ rfl, start_stops hst fun _ h ↦ ⟨"abort", by decide +kernel, h⟩⟩
    refused := ⟨ids_stop hid, fun _ hk _ _ _ _ _ _ _ h hs ↦ ⟨refused_twice hk hdi hlc.attrDestroy h hs, create_fails hk hdi h⟩⟩
    topologyAt := hT
    roomLibrary := h1
    roomSetup := h2
    roomPool := h3
    roomCores := by omega
    roomWorker := by omega }⟩

end

#guard_axioms perfCores_in
#guard_axioms cold_parts

end ProverAsm.Runtime.LibcWitness.Threads
