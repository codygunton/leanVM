module

public import ProverAsm.Runtime.LibcWitness.Threads.Cold
public import ProverAsm.Runtime.X64.Drain.Alone
public import ProverX64V3Clmul.Runtime.LibraryAnswers
import ProverAsm.Runtime.Mono
import ProverAsm.Runtime.X64.OnceCall
import ProverAsm.Runtime.X64.PoolInit.SpecOf
import ProverAsm.Heavy

/-!
# The runtime's code beside a library that answers (x86-64)

**`runtimeCode_cold`**: on each host with the code of a cold setup (`ColdCode`) and a library that answers as `LibraryAnswers` says, `RuntimeCode` holds: the pinned setups of `TOPOLOGY` and `POOL`, the pinned `drain` and `Once::call` meet their contracts there.

It is `cold_contracts_at` (`Threads/Cold.lean`) for a host whose C library is beside the program. What that theorem does not show this one does not either: `open64` of a cgroup path and `sched_getaffinity` stop, each request for a thread is refused, and `drain` is run by one thread.
-/

namespace ProverAsm.Runtime.LibcWitness.Threads

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Spawn ProverAsm.Runtime.X64.PoolInit
open ProverAsm.Runtime.LibcWitness.TopoStop (codeI codeC codeP codeO)
open ProverX64V3Clmul.DispKit

@[expose] public section

/-- **The code of a cold setup, without the C library's**: the pinned functions, and the functions about threads and the environment of `Threads/Code.lean`. `opens`, `affinity`: a path that is not `/dev/urandom`, and the request for the processors, stop. -/
structure ColdCode [Host] (k : Nat) : Prop where
  setup : SetupPlaced k
  drain : ∃ i, NativeRustcX64.Placed ProverX64V3Clmul.Pool.ParallelDrain.code i
  topo : (∃ i, NativeRustcX64.Placed codeI i) ∧ (∃ i, NativeRustcX64.Placed codeC i) ∧ (∃ i, NativeRustcX64.Placed codeP i) ∧ ∃ i, NativeRustcX64.Placed codeO i
  getenv : ∃ i, NativeRustcX64.Placed getenvCode i
  opens : TopoStop.OpenStops
  affinity : ∃ i, NativeRustcX64.Placed (stopAt "sched_getaffinity") i
  threads : (∃ i, NativeRustcX64.Placed attrInitCode i) ∧ (∃ i, NativeRustcX64.Placed attrStackCode i) ∧ (∃ i, NativeRustcX64.Placed attrDestroyCode i) ∧ (∃ i, NativeRustcX64.Placed sysconfCode i) ∧
    (∃ i, NativeRustcX64.Placed dlsymCode i) ∧ (∃ i, NativeRustcX64.Placed minStackCode i) ∧ ∃ i, NativeRustcX64.Placed createCode i
  start : ∃ i, NativeRustcX64.Placed (jumpTo threadStartLabel keyFailLabel) i

end

public section

variable [Host] {k : Nat} {rt : Runtime} {tb : BitVec 64}

/-- **The pinned `drain` beside a library that answers**, run by one thread, at every stack and for every job. -/
theorem drain_answers (L : LibraryAnswers rt rt.budget tb) (hplt : PltJmp "__tls_get_addr") (hown : OwnFixed rt) {ko kd S off : Nat} (ho : NativeRustcX64.Placed ProverX64V3Clmul.Isa.OnceCall.code ko)
    (hd : NativeRustcX64.Placed ProverX64V3Clmul.Pool.ParallelDrain.code kd) (htn : NoWrap (addrOf topologyLabel) topoBytes) : DrainSpec rt S (tb + addrOf workerIdDtpoffLabel) off := by
  intro T job c σ tbs lines Post slot out priv J I stop μ wp o m hpre hce hrt _ _ hoff P _ hen hex hqo hq _ hsafe
  have htb : tbs 0 = tb := by
    generalize addrOf workerIdDtpoffLabel = x at hce
    bv_omega
  obtain ⟨C, Cb⟩ := L.contracts hplt
  have A : LoneLib rt tb := ⟨⟨C.memcpy, C.memmove, C.memset, Cb⟩, C.plt, C.tls, C.cxa, C.memalign, C.malloc, C.calloc, C.free, C.realloc⟩
  refine (DrainWalk.drain_alone hd ho A C.futexWake hown htn htb hpre hce hrt hoff P hen hex hqo hq (hsafe Host.refuses)).mono ?_
  rintro st (h | ⟨h1, h2, h3, γ, h4, h5⟩)
  · exact .inl ⟨_, id, h⟩
  · exact .inr ⟨h1, h2, ⟨0, by decide, h3⟩, _, h5 _ _ (Late.refl h4)⟩

/-- **All of `RuntimeCode`**, for each runtime `rt` that fixes the bytes that it owns. The premises on the stacks are those of `cold_contracts_at`. -/
theorem runtimeCode_cold (hp : ColdCode k) (L : ∀ S, LibraryAnswers rt S tb) (hplt : PltJmp "__tls_get_addr") (hcur : rt.current = addrOf currentDtpoffLabel) (hpre : ∀ σ, rt.pre σ) (hown : OwnFixed rt)
    (htn : NoWrap (addrOf topologyLabel) topoBytes) (hP : addrOf poolLabel ≠ 0) {Sl lib Sc Sw : Nat} (h1 : Sl + 400 ≤ Sc) (h2 : 416 ≤ Sc) (h3 : Sc + 896 ≤ rt.budget) (hstk : StackLeft rt Sc Sw lib)
    (off : Nat) : RuntimeCode rt rt.budget Sw tb (tb + addrOf workerIdDtpoffLabel) off := by
  obtain ⟨_, hpe⟩ := hp.setup.entry
  obtain ⟨_, hon⟩ := hp.setup.once
  obtain ⟨_, hdr⟩ := hp.drain
  obtain ⟨⟨_, t1⟩, ⟨_, t2⟩, ⟨_, t3⟩, ⟨_, t4⟩⟩ := hp.topo
  obtain ⟨_, hge⟩ := hp.getenv
  obtain ⟨_, haf⟩ := hp.affinity
  obtain ⟨⟨_, a1⟩, ⟨_, a2⟩, ⟨_, a3⟩, ⟨_, a5⟩, ⟨_, a6⟩, ⟨_, a7⟩, ⟨_, a8⟩⟩ := hp.threads
  obtain ⟨_, hst⟩ := hp.start
  have C := fun S ↦ ((L S).contracts hplt).1
  have H : SpawnExternal rt Sc Sl off refAttrs noKeys Sw lib StartRefused := ⟨spawnLibc_threads a1 a2 a3 a5 a6 a7, create_refuses a8, getenv_unset hge _, hstk, start_refused hst⟩
  have st : ∀ {l : Label} {n : Nat}, NativeRustcX64.Placed (stopAt l) n → TopoStop.StopsAt l := fun h m ↦
    (stopAt_spec h (P := fun _ ↦ True) (Q := fun _ _ ↦ False) m trivial).mono fun _ h ↦ h.elim (fun h ↦ h.2.2.elim) id
  have hD := fun S' ↦ drain_answers (S := S') (off := off) (L rt.budget) hplt hown hon hdr htn
  refine ⟨⟨Nat.le_refl _, hcur, hpre⟩, rfl, hplt, ?_, ?_, hD _, fun S' _ _ ↦ hD S', fun _ ↦ OnceWalk.onceCall_spec hon⟩
  · obtain ⟨Sa, hSa⟩ : ∃ Sa, rt.budget = 832 + 80 + Sa + 176 := ⟨rt.budget - 1088, by omega⟩
    have := TopoStop.topologyInit_stops_df (rt := rt) (tb := tb) t1 t2 t3 t4 (OnceWalk.onceCall_spec hon) (C Sa).malloc (C Sa).free hp.opens (st haf)
    rwa [← hSa] at this
  · exact (poolInitEnds_of_spawn hpe hon hp.setup.loop hP H h1 h2 (C Sl).malloc (C Sl).realloc (C Sc).memalign (C Sl).memcpy (C Sl).cxa (C Sc).tls hplt).up (show Sc + 896 ≤ rt.budget from h3)

end

end ProverAsm.Runtime.LibcWitness.Threads

#guard_axioms ProverAsm.Runtime.LibcWitness.Threads.runtimeCode_cold
