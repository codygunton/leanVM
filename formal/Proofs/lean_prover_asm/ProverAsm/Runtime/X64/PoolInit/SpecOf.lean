module

public import ProverAsm.Runtime.X64.PoolInit.TurnPool
public import ProverX64V3Clmul.Runtime.DispKit.InitInvDef
public import Bridge.ProverX64V3Clmul.Code.Isa.OnceCall
import ProverAsm.Runtime.X64.PoolInit.Named
import ProverX64V3Clmul.Runtime.SetupStopIn
import ProverAsm.Runtime.X64.OnceCall
import ProverAsm.Heavy

/-!
# `POOL`'s setup meets its trusted contract (x86-64)

**`poolInitEnds_of_spawn`**: the pinned setup returns with the pool ready, or it is at an end of `PoolInitEnd`, each with its cause, for the setup entered at its own entry. `PoolInitEnds.spec`: so it meets `PoolInitSpec`.

The premises are the placed code, contracts of the C library and `SpawnExternal`: the thread functions, `pthread_create`, and the start of a new thread with the ends `StartRefused`, a premise on pinned code. `hP`: `POOL` is not at the
address `0`. Nothing is asked of what follows a refusal. No bound on the number of threads is asked.
-/

namespace ProverAsm.Runtime.X64.PoolInit

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Spawn
open ProverX64V3Clmul.DispKit (Runs RunsBy Returned PoolInitEnds eventually_runsBy)

public section

variable [Host] {rt : Runtime} {tb : BitVec 64} {off Sc S0 k k0 k1 : Nat} {A : Attrs} {K : PthreadKeys} {Sw lib : Nat} {a b s0 st : MachineState} {E : MachineState → Prop}

/-- A run of the proofs is one of the trusted text. -/
theorem reaches_of_runs (h : Runs Host.exe a b) : Reaches a b := by
  induction h with
  | refl a => exact .refl a
  | step _ h2 h3 _ ih => exact .step h2 h3 ih

/-- **A call that gave a code**, at a state that is no end or is on no run from `s0`: the run from `s0` makes it. -/
theorem answered_of {C : BitVec 32 → Prop} {l : Label} {e : Int64} (h : CallGave (fun st ↦ E st ∨ ¬ Runs Host.exe s0 st) C l e st) : Answered s0 l e C st := by
  obtain ⟨c, h0, h1, h2, r, ⟨r1, r2, r3⟩, r4, r5⟩ := h
  exact ⟨c, r, ⟨reaches_of_runs (Classical.byContradiction fun hn ↦ h0 (.inr hn)), h1, h2⟩, reaches_of_runs r4, r1.trans h2, r2, r3, reaches_of_runs r5⟩

/-- `PoolInitSpec` does not state the flag. -/
theorem _root_.ProverX64V3Clmul.DispKit.PoolInitEnds.spec {S : Nat} (h : PoolInitEnds rt S tb off) : PoolInitSpec rt S tb off :=
  poolInitSpec_iff.2 fun σ T m hm ↦ (h σ T m hm).mono fun _ h ↦ h.imp_left fun ⟨h1, h2, h3, _⟩ ↦ ⟨h1, h2, h3⟩

/-- **One turn of the thread loop on the runs from `s0`**, its ends those of `PoolInitEnd`. -/
theorem spawnTurn_named_ends (hp : LoopPlaced k) (H : SpawnExternal rt Sc S0 off A K Sw lib StartRefused) (hS : S0 + 400 ≤ Sc) (hS' : 416 ≤ Sc)
    (hmal : MallocSpec rt S0) (hre : ReallocSpec rt S0) (hmc : MemcpySpec rt S0) (hcxa : CxaThreadAtexitSpec rt S0) (hln : CxaThreadAtexitLinked) :
    SpawnTurnOr rt Sc off k tb (fun st ↦ PoolInitEnd s0 st ∨ ¬ Runs Host.exe s0 st) := fun σ c P T m p wp h hs ↦
  spawnTurn_known_at hp H (fun _ h ↦ .inl (.alloc h.1))
    (fun c h1 h2 ↦ (Classical.em (Runs Host.exe s0 c)).imp (fun hr _ h ↦ .inl (.start hp.closure ⟨reaches_of_runs hr, h1, h2⟩ h)) .inr)
    (fun c h1 h2 ↦ (Classical.em (Runs Host.exe s0 c)).imp (fun hr _ h ↦ .inl (.dtor (reaches_of_runs hr) h1 h2 h)) .inr)
    (fun _ h _ _ _ ↦ .done _ (.inl (.ids hp.closure h.1 h.2.1 h.2.2)))
    (fun _ _ _ hpc _ hc ↦ .done _ (.inl (.attr hp.closure (by
      rcases hc with ⟨rfl, hc⟩ | ⟨rfl, hc⟩ | ⟨rfl, hc⟩
      · exact .inl ⟨hpc, answered_of hc⟩
      · exact .inr (.inl ⟨hpc, answered_of hc⟩)
      · exact .inr (.inr ⟨hpc, answered_of hc⟩)))))
    h hs
    ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ h _ _ _ _ hc ↦ .done _ (.inl (.thread hp.closure (.inr ⟨h, answered_of hc⟩))),
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ h _ _ _ _ hc ↦ .done _ (.inl (.thread hp.closure (.inl ⟨h, answered_of hc⟩)))⟩ hS hS' hmal hre hmc hcxa hln

/-- **The pinned setup meets its trusted contract**, with the direction flag clear at the return. -/
theorem poolInitEnds_of_spawn (hp0 : NativeRustcX64.Placed ProverX64V3Clmul.Pool.ParallelPoolClosure0.code k0)
    (hp1 : NativeRustcX64.Placed ProverX64V3Clmul.Isa.OnceCall.code k1) (hp : LoopPlaced k) (hP : addrOf poolLabel ≠ 0) (H : SpawnExternal rt Sc S0 off A K Sw lib StartRefused)
    (hS : S0 + 400 ≤ Sc) (hS' : 416 ≤ Sc) (hmal : MallocSpec rt S0) (hre : ReallocSpec rt S0) (hpos : PosixMemalignSpec rt Sc) (hmc : MemcpySpec rt S0) (hcxa : CxaThreadAtexitSpec rt S0)
    (htls : TlsGetAddrSpec rt Sc tb) (hplt : PltJmp "__tls_get_addr") : PoolInitEnds rt (initStack Sc) tb off := fun σ T m hm ↦ by
  obtain rfl : σ.tls 0 = tb := hm.2.1
  refine (eventually_runsBy (R := fun _ ↦ False) (fun _ h ↦ h.elim) (poolInit_or (E := fun st ↦ PoolInitEnd ⟨m, Kraken.label! poolInitLabel⟩ st ∨ ¬ Runs Host.exe ⟨m, Kraken.label! poolInitLabel⟩ st)
    hp0 hp.closure (OnceWalk.onceCallOr_of_placed hp1) (hmal.up (S' := Sc) (by omega)) hpos htls hplt
    { alloc := fun _ h ↦ .inl (.alloc h.1), empty := fun h ↦ absurd h hP, cap := fun hT _ h1 h2 ↦ .inl (.capacity h1 (by unfold threadCap at hT; omega) h2) }
    (fun hT2 ↦ spawnTurn_named_ends hp H hS hS' hmal hre hmc hcxa (hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hT2).1) σ m hm)).mono fun _ ⟨h, hr⟩ ↦ ?_
  exact h.imp_right fun h ↦ h.resolve_right fun hn ↦ hn hr

end

#guard_axioms poolInitEnds_of_spawn

end ProverAsm.Runtime.X64.PoolInit
