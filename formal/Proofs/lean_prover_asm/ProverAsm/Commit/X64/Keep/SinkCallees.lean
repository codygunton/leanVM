module

public import ProverAsm.Commit.X64.Keep.RunSink
public import ProverAsm.Commit.X64.Keep.RunWin
public import ProverAsm.Commit.X64.Keep.SinkCall
public import ProverAsm.Commit.X64.Absorb.Placed
import ProverAsm.Heavy

/-!
# `commit_keeping`'s calls of `absorb`, the callees by their placed contracts

`commit_keeping`'s sink is the one place in the commitment that calls `MerkleBuilder::absorb`: the closure
`Closure0Closure0` loads the builder's address and jumps to `absorb`. The pool's threads run it at the same time on one
builder. `absorb`'s whole-call precondition does not hold there (`not_absorbPre_claimed`, `Keep/AbsorbSeq.lean`), so
`absorb_spec_stack` does not apply. The run is cut at its atomic accesses instead (`SinkCodeStepsOnce`).

- `SinkPlaced`: the placements of the eight functions that the sink runs, one field for each.
- `SinkSite`: what the call sites have: the commitment's entry (`CommitPre`), the sink's read-only memory (`ReadImage`),
  the pins and the context of the windows' loop, and the place of the model's flags in the hole.
- `sinkRealized_callees`, `winRealized_callees`: the sink's code realizes the claims' steps on each window for each
  number of threads. The contracts of `LeafHasher::hash` and `hash_many_from_state_uninit` come from the placed code:
  `leaf_hash_specIn_placed` and `hash_many_specIn`, the forms of `leaf_hash_correct` and `hash_many_spec_placed` with
  confined accesses. `complete` runs from its placed code, cut at each `lock xadd`. A call of `memcpy`, `memset`,
  `calloc` or `Once::call` is a step of the pool's machine here, so no contract of these four is a premise.
- `sinkSpec_callees`: the sink's contract (`SinkSpec`), which `transform`'s contract also takes. It is from
  `leaf_hash_correct`, `hash_many_spec_placed` and `complete_spec`, and the contracts of these four functions.

Both facts for each pin, context and window are `KeepSink` (`keepSink_placed`, `Keep/KeepPlaced.lean`).

One bound is left on the stack: `absorbStack S0` bytes for the sink, where each function of the C library has `S0`
bytes. It is the bound of `absorb_spec_stack`.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.MerkleInst ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Keccak
open ProverAsm.Contract.Commit (SinkStepsRealizedOnce dispatchRo)
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle

@[expose] public section

/-- **The placed code of the sink**: the closure at `kc`, `absorb` at `ka`, `OnceLock::initialize` at `ki`, the
initializer's closure at `kk`, `complete` at `kq`, `LeafHasher::hash` at `kl`, `hash_many_from_state_uninit` at `kh`,
`keccak_f` at `kf`. -/
structure SinkPlaced [Host] (kc ka ki kk kq kl kh kf : Nat) : Prop where
  closure : NativeRustcX64.Placed ProverX64V3Clmul.Whir.Closure0Closure0.code kc
  absorb : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka
  init : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressClosure0.code ki
  flags : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressClosure02.code kk
  complete : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderComplete.code kq
  leaf : NativeRustcX64.Placed ProverX64V3Clmul.Commit.LeafHasherHash.code kl
  hashMany : NativeRustcX64.Placed ProverX64V3Clmul.Keccak.LanesHashManyFromStateUninit.code kh
  keccak : NativeRustcX64.Placed ProverX64V3Clmul.Keccak.Keccak256KeccakF.code kf

/-- **Each callee of `absorb` fits below its frame**, in `absorbStack S0` bytes: `OnceLock::initialize`, `complete` with
its call of `hash_many_from_state_uninit`, and `LeafHasher::hash`. -/
theorem absorbStack_fits {S0 Ss : Nat} (h : Absorb.absorbStack S0 ≤ Ss) :
    OnceInit.initStack S0 + Absorb.fsz ≤ Ss ∧ Complete.fsz + hashManyStack S0 + Absorb.fsz ≤ Ss ∧
      leafHashStack S0 + Absorb.fsz ≤ Ss := by
  refine ⟨?_, ?_, h⟩
  · simp only [Absorb.absorbStack, OnceInit.initStack, Once.closureFrame, onceFrame, leafHashStack] at h ⊢
    omega
  · simp only [Absorb.absorbStack, Complete.fsz, leafHashStack] at h ⊢
    omega

section
variable [Host] {rt : Runtime} {S Ss S0 : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}
  {msg : List K} {m0 : MachineData} {pin : JPins} {cx : Ctx} {a : BitVec 64} {kc ka ki kk kq kl kh kf w : Nat}

/-- **What a call site of the sink has**: `commit_keeping`'s entry `m0`, the sink's read-only memory in place there, the
pins and the context of the windows' loop, and the model's flags at `a`, in the hole. `flags` is the gap of unmapped
bytes at the pins' entry that `keep_start` uses. -/
structure SinkSite (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches)
    (msg : List K) (m0 : MachineData) (pin : JPins) (cx : Ctx) (a : BitVec 64) : Prop where
  pre : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0
  stack : 8 ≤ S
  image : ReadImage m0
  flags : ∃ σp dp, PinStart rt σ0 T pool wp cell 4 sc m0 pin σp dp ∧ FlagsGap cx.G0 dp.dmem a
  ctx : KeepCtx cx T 4 m0 msg
  hole : ∀ q, InRange a cx.G0 q → InHole q

/-- The site in the form of the sink's segments. -/
theorem SinkSite.run (h : SinkSite rt S σ0 T pool wp cell sc msg m0 pin cx a) (hF : Absorb.fsz ≤ Ss) :
    RunSite rt S Ss σ0 T pool wp cell sc msg m0 4 pin cx a := by
  obtain ⟨σp, dp, hps, hg⟩ := h.flags
  exact ⟨h.pre, h.stack, hF, h.image, ⟨σp, dp, hps⟩, h.ctx, flags_of_pin hps hg⟩

/-- **The sink's code realizes the published claims' steps on the window `w`, its callees placed.** The calls run at the
same time on the pool's `T` threads. -/
theorem sinkRealized_callees (hk : SinkPlaced kc ka ki kk kq kl kh kf) (hb : rt.budget ≤ S0)
    (hSs : Absorb.absorbStack S0 ≤ Ss) (h : SinkSite rt S σ0 T pool wp cell sc msg m0 pin cx a) :
    SinkStepsRealizedOnce InHole (dispatchRo T) Host.exe rt Ss (keepSink m0) (readJobP cx σ0 T sc 4 m0 msg pin a)
      (readJ m0 4 pin) (readHeap 4 m0 pin) T (2 ^ (cx.sh.h - cx.sh.b - pin.b))
      (keepArgs m0 msg pin.b w pin.buf).firstRow cx.sh.b
      (blockRows (codeLogOf m0) (proveCommitLoc.rate m0) (rwOf m0) cx.sh.b (keepArgs m0 msg pin.b w pin.buf).lane)
      (sinkL m0 (ctrWords m0 pin)) (· = lockWord m0) (runLab cx σ0 T sc 4 m0 pin a w) runL0
      (readPReady cx σ0 T sc 4 m0 msg pin a w)
      (MerkleSame (frameAt m0 1344) (keepArena σ0 T sc 4 m0 pin) (keepFree T sc)) := by
  obtain ⟨h1, h2, h3⟩ := absorbStack_fits hSs
  exact sinkStepsRealizedOnce_read (h.run (Nat.le_trans (Nat.le_add_left _ _) h3)) h.hole
    ⟨hk.closure, hk.absorb, hk.init, hk.flags, hb, h1⟩ hk.complete h2 hb
    (LeafHash.leaf_hash_specIn_placed hk.leaf hk.hashMany hk.keccak) h3 hb
    (ProverAsm.Keccak.X64.HashMany.hash_many_specIn hk.hashMany hk.keccak) (Nat.le_refl _)

/-- **`sinkRealized_callees` in the form that `transform`'s call takes** (`WinRealizedOnce`). -/
theorem winRealized_callees (hk : SinkPlaced kc ka ki kk kq kl kh kf) (hb : rt.budget ≤ S0)
    (hSs : Absorb.absorbStack S0 ≤ Ss) (h : SinkSite rt S σ0 T pool wp cell sc msg m0 pin cx a) :
    WinRealizedOnce InHole rt Ss σ0 T sc 4 m0 msg cx pin a w := by
  obtain ⟨σp, dp, hps, -⟩ := h.flags
  exact ⟨sinkL m0 (ctrWords m0 pin), (· = lockWord m0), sinkL_ctr_aligned hps, sinkRealized_callees hk hb hSs h⟩

/-- **The sink's contract, its callees placed**, from the contracts of `Once::call`, `calloc`, `memset` and `memcpy`. -/
theorem sinkSpec_callees (hk : SinkPlaced kc ka ki kk kq kl kh kf) (hcall : OnceCallSpec rt (S0 + Once.closureFrame))
    (hcal : CallocSpec rt S0) (hms : MemsetSpec S0) (hmc : MemcpySpec S0) (hSs : Absorb.absorbStack S0 ≤ Ss)
    (h : SinkSite rt S σ0 T pool wp cell sc msg m0 pin cx a) :
    SinkSpec rt Ss (keepSink m0) (readJobP cx σ0 T sc 4 m0 msg pin a) (readJ m0 4 pin) (readHeap 4 m0 pin) := by
  obtain ⟨h1, h2, h3⟩ := absorbStack_fits hSs
  obtain ⟨σp, dp, hps, hg⟩ := h.flags
  have hhm := ProverAsm.Keccak.X64.HashMany.hash_many_spec_placed hk.hashMany hk.keccak hmc
  have h4 : S0 ≤ leafHashStack S0 := by unfold leafHashStack; omega
  exact sinkSpec_call hk.closure hk.absorb hk.init hk.flags hcall hcal
    (Complete.complete_spec hk.complete hhm (Nat.le_refl _)) (LeafHash.leaf_hash_correct hk.leaf ⟨hhm, hms, hmc⟩) hhm
    hmc h.pre h.stack h.image hps h.ctx (flags_of_pin hps hg) h1 h3 (by omega) (by omega) h2

end

end

#guard_axioms sinkRealized_callees
#guard_axioms winRealized_callees
#guard_axioms sinkSpec_callees

end ProverAsm.Commit.X64.Keep
