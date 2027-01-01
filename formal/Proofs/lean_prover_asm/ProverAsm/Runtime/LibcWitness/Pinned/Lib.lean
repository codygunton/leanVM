module

public import ProverAsm.Witness.BcmpDf
public import ProverAsm.Runtime.X64.OnceMoves
import ProverAsm.Heavy

/-!
# The library with the pinned `Once::call`, and `drain`'s contract with it

- `lib_pinned`: on each host that places the witness's C library, rustc's `memcpy` and `memset`, and the pinned
  `Once::call`, all that a claim's run needs of the host holds (`LibOk`). The moves of `Once::call` are runs of its
  pinned code (`Runtime/X64/OnceMoves.lean`).
- `drain_pinned`: so `DrainSpec` holds there, if the library's `drain` is at the label of the pinned one.

**This `drain` is a stand-in.** It makes one claim of all tasks on the caller's thread. The pinned `drain` shares the
tasks with the pool's real threads, and a host of one thread cannot run that. So `drain_pinned` shows that the contract
is consistent with the pinned code around it. It proves nothing of the pinned `drain`.
-/

namespace ProverAsm.Runtime.LibcWitness

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Isa

public section

variable [Host] {k kc ks ko B : Nat}

/-- **What a claim's run needs of the host**, from the placed library and the pinned `Once::call`. -/
theorem lib_pinned {N : Names} (hp : NativeRustcX64.Placed (libcOf N) k) (hno : (libcOf N).all noZmmsDf = true)
    (hc : NativeRustcX64.Placed Common.Memcpy.code kc) (hs : NativeRustcX64.Placed Common.Memset.code ks)
    (ho : NativeRustcX64.Placed OnceCall.code ko) (hR : Host.refuses := by trivial) :
    LibOk (wrt B) (BitVec.ofNat 64 tlsBase) (OnceWalk.Opened ko (wrt B)) := by
  have C : ∀ S, CContracts (wrt B) S (BitVec.ofNat 64 tlsBase) := fun S ↦ cContracts hp hno hc hs
  exact {
    own := fun σ σ' d ⟨_, h⟩ ⟨_, h'⟩ q ↦ (h.own_iff h' q).1
    memcpy := fun S ↦ (C S).memcpy
    memmove := fun S ↦ (C S).memmove
    memset := fun S ↦ (C S).memset
    bcmp := fun _ ↦ bcmpDf_anyHost hp hno
    calloc := fun S ↦ (C S).calloc
    tls := fun S ↦ (C S).tls
    plt := (C 0).plt
    cxa := fun S ↦ (C S).cxaReturns
    memalign := fun S ↦ (C S).memalign
    malloc := fun S ↦ (C S).malloc
    free := fun S ↦ (C S).free
    realloc := fun S ↦ (C S).realloc
    futexWake := fun S ↦ (C S).futexWake
    onceBegin := fun S σ f m hpre h3 ↦ by
      refine (OnceWalk.begin_run ho (st := ⟨m, _⟩) (post := fun o st' ↦ st'.pc = f ∧
        OnceCallback (wrt B) S σ m st'.data ∧ o = ⟨S, m, st'.data⟩) (Rd := fun _ ↦ True) (Wr := fun _ ↦ True)
        ⟨S, σ, f, rfl, ⟨trivial, hpre⟩, h3, fun _ _ ↦ trivial, fun _ _ ↦ trivial,
          fun _ hcb _ ↦ ⟨rfl, hcb, rfl⟩⟩).mono ?_
      rintro ⟨m1, _⟩ ⟨_, h1, -, -, h4, rfl, h6, rfl⟩
      exact ⟨m1, rfl, h6, h4, h1⟩
    onceEnd := fun {_ _ o _ _} hop h hstk hsys hal ↦
      OnceWalk.end_run ho hop h hstk hsys ((C o.S).futexWake) (Nat.le_refl _) hal
    onceDone := fun S σ f m hpre h0 ↦ OnceWalk.done_run (rt := wrt B) ho (st := ⟨m, _⟩) (Rd := fun _ ↦ True)
      (Wr := fun _ ↦ True) ⟨S, σ, f, rfl, ⟨trivial, hpre⟩, h0, fun _ _ ↦ trivial, fun _ _ ↦ trivial, fun _ h ↦ h⟩ }

/-- **`DrainSpec` on each host with the pinned `Once::call` and the stand-in at the label of the pinned `drain`**, at
every stack, for every job, state and number of threads that the contract speaks of. -/
theorem drain_pinned {lt lo lp : Option String}
    (hp : NativeRustcX64.Placed (libcOf { topology := lt, once := lo, pool := lp }) k)
    (hno : (libcOf { topology := lt, once := lo, pool := lp }).all noZmmsDf = true)
    (hc : NativeRustcX64.Placed Common.Memcpy.code kc) (hs : NativeRustcX64.Placed Common.Memset.code ks)
    (ho : NativeRustcX64.Placed OnceCall.code ko) (hR : Host.refuses := by trivial) {S : Nat} {cell : BitVec 64} {off : Nat} :
    DrainSpec (wrt B) S cell off :=
  drain_spec hp hno (lib_pinned hp hno hc hs ho)

end

#guard_axioms lib_pinned
#guard_axioms drain_pinned

end ProverAsm.Runtime.LibcWitness
