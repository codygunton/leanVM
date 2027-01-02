module

public import ProverAsm.Runtime.X64.DrainCause
public import ProverAsm.Commit.X64.Keep.RunSink
public import ProverAsm.Commit.X64.Keep.SinkGoal
public import ProverAsm.Commit.X64.Keep.SinkCall
public import ProverAsm.Commit.X64.Absorb.CodePlaced
import ProverAsm.Heavy

/-!
# `commit_keeping`'s calls of `absorb`, the callees by their placed contracts

`commit_keeping`'s sink is the one place in the commitment that calls `MerkleBuilder::absorb`: the closure
`Closure0Closure0` loads the builder's address and jumps to `absorb`. The pool's threads run it at the same time on one
builder. `absorb`'s whole-call precondition does not hold there (`not_absorbPre_claimed`, `Keep/AbsorbSeq.lean`), so
`absorb_spec_stack` does not apply. The run is cut at its atomic accesses instead (`SinkCodeStepsOnce`).

- The premise on the code is `Absorb.AbsorbCode` (`Absorb/CodePlaced.lean`): the sink, `absorb` and its callees are
  placed.
- `SinkSite`: what the call sites have: the commitment's entry (`CommitPre`), the sink's read-only memory (`ReadImage`),
  the pins and the context of the windows' loop, and the place of the model's flags in the hole.
- `sinkRealized_callees`, `winRealized_callees`: the sink's code realizes the claims' steps on each window for each
  number of threads. The contracts of `LeafHasher::hash` and `hash_many_from_state_uninit` come from the placed code:
  `leaf_hash_specIn_placed` and `hash_many_specIn`, the forms of `leaf_hash_correct` and `hash_many_spec_placed` with
  confined accesses. `complete` runs from its placed code, cut at each `lock xadd`. A call of `memcpy`, `memset`,
  `calloc` or `Once::call` is a step of the pool's machine here, so no contract of these four is used.
- `sinkSpec_callees`: the sink's contract (`SinkSpec`), which `transform`'s contract also takes. It is from
  `leaf_hash_correct`, `hash_many_spec_placed`, `complete_runs` and `Once::call`'s contract, all from the placed code,
  and the contracts of the other three. This is the run of one thread. `Once::call`'s contract is for that run only: a
  thread that waits for another thread's initializer is not in it.

Both facts for each pin, context and window are `KeepSink` (`keepSink_placed`).

One bound is left on the stack: `absorbStack S0` bytes for the sink, where each function of the C library has `S0`
bytes. It is the bound of `absorb_spec_stack`.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.MerkleInst ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Keccak
open ProverAsm.Contract.Commit (SinkStepsRealizedOnceTo SinkStepsRealizedAt dispatchRo)
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle

@[expose] public section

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
  {msg : List K} {m0 : MachineData} {pin : JPins} {cx : Ctx} {a : BitVec 64} {w : Nat}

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

/-- The site's facts do not name the cause of a refused request. -/
theorem SinkSite.because (h : SinkSite rt S σ0 T pool wp cell sc msg m0 pin cx a) (short : Prop) : @SinkSite (Host.because short) rt S σ0 T pool wp cell sc msg m0 pin cx a := by
  because_of h at short

theorem _root_.ProverAsm.Commit.X64.Absorb.AbsorbCode.because (h : Absorb.AbsorbCode) (short : Prop) : @Absorb.AbsorbCode (Host.because short) := by
  because_of h at short

/-- **The sink's code realizes the published claims' steps on the window `w`, its callees placed.** Under one host. The calls run at the
same time on the pool's `T` threads. The only stop is that of `calloc`'s call in the closure at `kf`. -/
theorem sinkRealized_at (hk : Absorb.AbsorbCode) {kf : Nat}
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressClosure02.code kf) (hb : rt.budget ≤ S0)
    (hSs : Absorb.absorbStack S0 ≤ Ss) (h : SinkSite rt S σ0 T pool wp cell sc msg m0 pin cx a) :
    SinkStepsRealizedAt (ClaimNull (Once.boxCalls kf)) InHole (dispatchRo T) Host.exe rt Ss (keepSink m0) (readJobP cx σ0 T sc 4 m0 msg pin a)
      (readJ m0 4 pin) (readHeap 4 m0 pin) T (2 ^ (cx.sh.h - cx.sh.b - pin.b))
      (keepArgs m0 msg pin.b w pin.buf).firstRow cx.sh.b
      (blockRows (codeLogOf m0) (proveCommitLoc.rate m0) (rwOf m0) cx.sh.b (keepArgs m0 msg pin.b w pin.buf).lane)
      (sinkL m0 (ctrWords m0 pin)) (· = lockWord m0) (runLab cx σ0 T sc 4 m0 pin a w) runL0
      (readPReady cx σ0 T sc 4 m0 msg pin a w)
      (MerkleSame (frameAt m0 1344) (keepArena σ0 T sc 4 m0 pin) (keepFree T sc)) := by
  obtain ⟨h1, h2, h3⟩ := absorbStack_fits hSs
  obtain ⟨_, hpc⟩ := hk.sink
  obtain ⟨_, hpa⟩ := hk.absorb
  obtain ⟨_, hpi⟩ := hk.onceInit
  obtain ⟨_, hpm⟩ := hk.complete
  exact sinkStepsRealizedOnce_read (h.run (Nat.le_trans (Nat.le_add_left _ _) h3)) h.hole
    ⟨hpc, hpa, hpi, hpf, hb, h1⟩ hpm h2 hb (hk.leafHashIn S0) h3 hb (hk.hashManyIn S0) (Nat.le_refl _) fun _ h ↦ h

/-- **The sink's code realizes the published claims' steps on the window `w`, its callees placed.** The calls run at the
same time on the pool's `T` threads. The only stop is that of `calloc`'s call in the closure at `kf`. -/
theorem sinkRealized_callees (hk : Absorb.AbsorbCode) {kf : Nat}
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressClosure02.code kf) (hb : rt.budget ≤ S0)
    (hSs : Absorb.absorbStack S0 ≤ Ss) (h : SinkSite rt S σ0 T pool wp cell sc msg m0 pin cx a) :
    SinkStepsRealizedOnceTo (ClaimNull (Once.boxCalls kf)) InHole (dispatchRo T) Host.exe rt Ss (keepSink m0) (readJobP cx σ0 T sc 4 m0 msg pin a)
      (readJ m0 4 pin) (readHeap 4 m0 pin) T (2 ^ (cx.sh.h - cx.sh.b - pin.b))
      (keepArgs m0 msg pin.b w pin.buf).firstRow cx.sh.b
      (blockRows (codeLogOf m0) (proveCommitLoc.rate m0) (rwOf m0) cx.sh.b (keepArgs m0 msg pin.b w pin.buf).lane)
      (sinkL m0 (ctrWords m0 pin)) (· = lockWord m0) (runLab cx σ0 T sc 4 m0 pin a w) runL0
      (readPReady cx σ0 T sc 4 m0 msg pin a w)
      (MerkleSame (frameAt m0 1344) (keepArena σ0 T sc 4 m0 pin) (keepFree T sc)) :=
  ⟨_, .null (calls := fun h ↦ @Once.boxCalls h kf) (fun h ↦ @Once.boxCalls_exits h kf) fun _ hs ↦ .cons ⟨rfl, fun _ h ↦ h, fun _ h ↦ ⟨h.1, h.2.1, hs h.2.2⟩⟩ .nil, fun short ↦ by
    have h' := @sinkRealized_at (Host.because short)
    exact h' (hk.because short) hpf hb hSs (h.because short)⟩

/-- **`sinkRealized_callees` in the form that `transform`'s call takes** (`WinRealizedOnceTo`). -/
theorem winRealized_callees (hk : Absorb.AbsorbCode) {kf : Nat}
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressClosure02.code kf) (hb : rt.budget ≤ S0)
    (hSs : Absorb.absorbStack S0 ≤ Ss) (h : SinkSite rt S σ0 T pool wp cell sc msg m0 pin cx a) :
    WinRealizedOnceTo (ClaimNull (Once.boxCalls kf)) InHole rt Ss σ0 T sc 4 m0 msg cx pin a w := by
  obtain ⟨σp, dp, hps, -⟩ := h.flags
  exact ⟨sinkL m0 (ctrWords m0 pin), (· = lockWord m0), sinkL_ctr_aligned hps, sinkRealized_callees hk hpf hb hSs h⟩

/-- **The sink's contract, its callees placed**, from the contracts of `calloc`, `memset` and `memcpy`. The only stop is
that of `calloc`'s call in the closure at `kf`. -/
theorem sinkSpec_callees (hk : Absorb.AbsorbCode) {kf : Nat}
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressClosure02.code kf) (hcal : CallocSpec rt S0) (hms : MemsetSpec rt S0)
    (hmc : MemcpySpec rt S0) (hSs : Absorb.absorbStack S0 ≤ Ss)
    (h : SinkSite rt S σ0 T pool wp cell sc msg m0 pin cx a) :
    Sink.SinkSpecTo (ClaimNull (Once.boxCalls kf)) rt Ss (keepSink m0) (readJobP cx σ0 T sc 4 m0 msg pin a) (readJ m0 4 pin)
      (readHeap 4 m0 pin) := by
  obtain ⟨h1, h2, h3⟩ := absorbStack_fits hSs
  obtain ⟨σp, dp, hps, hg⟩ := h.flags
  obtain ⟨_, hpc⟩ := hk.sink
  obtain ⟨_, hpa⟩ := hk.absorb
  obtain ⟨_, hpi⟩ := hk.onceInit
  have h4 : S0 ≤ leafHashStack S0 := by unfold leafHashStack; omega
  exact sinkSpec_call hpc hpa hpi hpf (hk.onceCall_spec _) hcal (hk.complete_runs hmc (Nat.le_refl _))
    (hk.leafHash_spec hms hmc) (hk.hashMany_spec hmc) hmc h.pre h.stack h.image hps h.ctx (flags_of_pin hps hg) h1 h3
    (by omega) (by omega) h2

/-- **The sink's code, its callees placed** (`KeepSinkTo`), from the contracts of `calloc`, `memset` and `memcpy`, for
each pin, context, place of the model's flags and window. The start `m0` has `CommitPre` and the sink's
tables and slots in its memory (`ReadImage`). The only stop is that of `calloc`'s call in the closure at `kf`. -/
theorem keepSink_named {kf : Nat} (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressClosure02.code kf) (hk : Absorb.CodePlaced Absorb.absorbCode)
    (hcal : CallocSpec rt S0) (hms : MemsetSpec rt S0) (hmc : MemcpySpec rt S0) (hb : rt.budget ≤ S0)
    (hSs : Absorb.absorbStack S0 ≤ Ss) (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    (hRI : ReadImage m0) : KeepSinkTo (ClaimNull (Once.boxCalls kf)) rt Ss 4 σ0 T pool wp cell sc msg m0 :=
  fun _ σ d hps _ hcx _ hg hah ↦
    have hc := Absorb.AbsorbCode.of_placed hk
    have hs := ⟨h, hS, hRI, ⟨σ, d, hps, hg⟩, hcx, hah⟩
    ⟨sinkSpec_callees hc hpf hcal hms hmc hSs hs, fun _ _ _ ↦ winRealized_callees hc hpf hb hSs hs⟩

/-- **The sink's code, its callees placed** (`KeepSink`): `keepSink_named` with each stop entry as a stop. -/
theorem keepSink_placed (hk : Absorb.CodePlaced Absorb.absorbCode)
    (hcal : CallocSpec rt S0) (hms : MemsetSpec rt S0) (hmc : MemcpySpec rt S0) (hb : rt.budget ≤ S0)
    (hSs : Absorb.absorbStack S0 ≤ Ss) (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    (hRI : ReadImage m0) : KeepSink rt Ss 4 σ0 T pool wp cell sc msg m0 :=
  have ⟨_, hpf⟩ := (Absorb.AbsorbCode.of_placed hk).onceClosure
  (keepSink_named hpf hk hcal hms hmc hb hSs h hS hRI).mono fun _ h ↦ (h.alloc Once.boxCalls_exits).atStop

end

end

#guard_axioms sinkRealized_callees
#guard_axioms winRealized_callees
#guard_axioms sinkSpec_callees
#guard_axioms keepSink_named
#guard_axioms keepSink_placed

end ProverAsm.Commit.X64.Keep
