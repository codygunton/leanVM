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
variable [Host] {rt : Runtime} {S Ss S0 : Nat} {P : Place} {cx : Ctx} {a : BitVec 64} {w : Nat}

/-- **What a call site of the sink has**: the place's facts, the sink's read-only data, the context, and the model's flags at `a`, in the arena and in the hole. -/
structure SinkSite (P : Place) (cx : Ctx) (a : BitVec 64) : Prop where
  pre : P.Ok
  image : P.Image
  flags : NoWrap a cx.G0 ∧ ∀ i < cx.G0, P.Arena (a + BitVec.ofNat 64 i)
  ctx : P.CtxOk cx 4
  hole : ∀ q, InRange a cx.G0 q → InHole q

/-- The site in the form of the sink's segments. -/
theorem SinkSite.run (h : SinkSite P cx a) (hF : Absorb.fsz ≤ Ss) : RunSite Ss P 4 cx a :=
  ⟨h.pre, hF, h.image, h.ctx, h.flags⟩

/-- The place's facts do not name the cause of a refused request. -/
theorem Place.Ok.because (h : P.Ok) (short : Prop) : @Place.Ok (Host.because short) P :=
  @Place.Ok.mk (Host.because short) P h.layout h.inv h.upsLen h.upsAligned h.T1 h.kb h.words h.rw8 h.small h.leaf h.rowBytes h.envWrap h.envHdr h.aligned h.ro

/-- The site's facts do not name the cause of a refused request. -/
theorem SinkSite.because (h : SinkSite P cx a) (short : Prop) : @SinkSite (Host.because short) P cx a :=
  @SinkSite.mk (Host.because short) P cx a (h.pre.because short)
    (@Place.Image.mk (Host.because short) P h.image.tab h.image.vt h.image.slot h.image.apart h.image.errno) h.flags h.ctx h.hole

theorem _root_.ProverAsm.Commit.X64.Absorb.AbsorbCode.because (h : Absorb.AbsorbCode) (short : Prop) : @Absorb.AbsorbCode (Host.because short) := by
  because_of h at short

/-- **The sink's code realizes the published claims' steps on the window `w`, its callees placed.** Under one host. The calls run at the
same time on the pool's `P.T` threads. The only stop is that of `calloc`'s call in the closure at `kf`. -/
theorem sinkRealized_at (hk : Absorb.AbsorbCode) {kf : Nat}
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressClosure02.code kf) (hb : rt.budget ≤ S0)
    (hSs : Absorb.absorbStack S0 ≤ Ss) (h : SinkSite P cx a) :
    SinkStepsRealizedAt (ClaimNull (Once.boxCalls kf)) InHole (dispatchRo P.T) Host.exe rt Ss P.sink (P.readJobP cx a)
      P.readJ P.readHeap P.T (2 ^ (cx.sh.h - cx.sh.b - P.b))
      (P.firstRow w) cx.sh.b
      (blockRows P.N P.rate P.rw cx.sh.b P.lane)
      (sinkL P (ctrWords P)) (· = lockWord P) (runLab cx P a w) runL0
      (P.readPReady cx a w)
      (MerkleSame P.hdr P.Arena P.Free) := by
  obtain ⟨h1, h2, h3⟩ := absorbStack_fits hSs
  obtain ⟨_, hpc⟩ := hk.sink
  obtain ⟨_, hpa⟩ := hk.absorb
  obtain ⟨_, hpi⟩ := hk.onceInit
  obtain ⟨_, hpm⟩ := hk.complete
  exact sinkStepsRealizedOnce_read (h.run (Nat.le_trans (Nat.le_add_left _ _) h3)) h.hole
    ⟨hpc, hpa, hpi, hpf, hb, h1⟩ hpm h2 hb (hk.leafHashIn S0) h3 hb (hk.hashManyIn S0) (Nat.le_refl _) fun _ h ↦ h

/-- **The sink's code realizes the published claims' steps on the window `w`, its callees placed.** The calls run at the
same time on the pool's `P.T` threads. The only stop is that of `calloc`'s call in the closure at `kf`. -/
theorem sinkRealized_callees (hk : Absorb.AbsorbCode) {kf : Nat}
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressClosure02.code kf) (hb : rt.budget ≤ S0)
    (hSs : Absorb.absorbStack S0 ≤ Ss) (h : SinkSite P cx a) :
    SinkStepsRealizedOnceTo (ClaimNull (Once.boxCalls kf)) InHole (dispatchRo P.T) Host.exe rt Ss P.sink (P.readJobP cx a)
      P.readJ P.readHeap P.T (2 ^ (cx.sh.h - cx.sh.b - P.b))
      (P.firstRow w) cx.sh.b
      (blockRows P.N P.rate P.rw cx.sh.b P.lane)
      (sinkL P (ctrWords P)) (· = lockWord P) (runLab cx P a w) runL0
      (P.readPReady cx a w)
      (MerkleSame P.hdr P.Arena P.Free) :=
  ⟨_, .null (calls := fun h ↦ @Once.boxCalls h kf) (fun h ↦ @Once.boxCalls_exits h kf) fun _ hs ↦ .cons ⟨rfl, fun _ h ↦ h, fun _ h ↦ ⟨h.1, h.2.1, hs h.2.2⟩⟩ .nil, fun short ↦ by
    have h' := @sinkRealized_at (Host.because short)
    exact h' (hk.because short) hpf hb hSs (h.because short)⟩

/-- **`sinkRealized_callees` in the form that `transform`'s call takes** (`WinRealizedOnceTo`). -/
theorem winRealized_callees (hk : Absorb.AbsorbCode) {kf : Nat}
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressClosure02.code kf) (hb : rt.budget ≤ S0)
    (hSs : Absorb.absorbStack S0 ≤ Ss) (h : SinkSite P cx a) :
    WinRealizedOnceTo (ClaimNull (Once.boxCalls kf)) InHole rt Ss P cx a w := by
  exact ⟨sinkL P (ctrWords P), (· = lockWord P), sinkL_ctr_aligned h.pre, sinkRealized_callees hk hpf hb hSs h⟩

/-- **The sink's contract, its callees placed**, from the contracts of `calloc`, `memset` and `memcpy`. The only stop is
that of `calloc`'s call in the closure at `kf`. -/
theorem sinkSpec_callees (hk : Absorb.AbsorbCode) {kf : Nat}
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressClosure02.code kf) (hcal : CallocSpec rt S0) (hms : MemsetSpec rt S0)
    (hmc : MemcpySpec rt S0) (hSs : Absorb.absorbStack S0 ≤ Ss)
    (h : SinkSite P cx a) :
    Sink.SinkSpecTo (ClaimNull (Once.boxCalls kf)) rt Ss P.sink (P.readJobP cx a) P.readJ
      P.readHeap := by
  obtain ⟨h1, h2, h3⟩ := absorbStack_fits hSs
  obtain ⟨_, hpc⟩ := hk.sink
  obtain ⟨_, hpa⟩ := hk.absorb
  obtain ⟨_, hpi⟩ := hk.onceInit
  have h4 : S0 ≤ leafHashStack S0 := by unfold leafHashStack; omega
  exact sinkSpec_call hpc hpa hpi hpf (hk.onceCall_spec _) hcal (hk.complete_runs hmc (Nat.le_refl _))
    (hk.leafHash_spec hms hmc) (hk.hashMany_spec hmc) hmc h.pre h.image h.ctx h.flags h1 h3
    (by omega) (by omega) h2

end

end

#guard_axioms sinkRealized_callees
#guard_axioms winRealized_callees
#guard_axioms sinkSpec_callees

end ProverAsm.Commit.X64.Keep
