module

public import ProverAsm.Commit.X64.Absorb.Placed
public import ProverAsm.Commit.X64.Complete.Cuts
public import ProverAsm.Commit.X64.Merkle.Frame
public import ProverAsm.Transcript.X64Tier.SampleVec.Exec
public import ProverX64V3Clmul.Field.Inv.Contract
public import ProverX64V3Clmul.Mle.EvalPar.Closed
public import ProverX64V3Clmul.Ntt.Replicate.Contract
public import ProverX64V3Clmul.Ntt.Transpose.Contract
public import ProverX64V3Clmul.Ntt.Transform.Cuts

/-!
# The commitment's stack

The commitment's proofs ask for many bounds between stacks. `S0` is the stack of the runtime's callees. From it:

- `sinkStack S0`: the sink's;
- `jobStack S0`: a claim's on the pool. The deepest job is the deep pass's closure, whose frame is 160 bytes with the
  return address, over the sink;
- `transformStack S0`: `transform`'s. The deepest path is `transform` (624), the gathered pass that runs its job with no
  worker (760), the job; a dispatch takes less (`drainFrame`);
- `commitStack S0`: `prove_execution`'s below its frame, from 3267 to 3748: `transform`'s with its return address.

`commit_fits` gives every bound from three: the runtime's budget is at most `S0`, `jobStack S0` at most the workers'
`Sw`, and `commitStack S0` at most the entry's `S`. No two of the bounds are in conflict. `stack_eqs` has the numbers.
`source::replicate` has 176 bytes below its caller. It dispatches at `replStack S0`.
-/

namespace ProverAsm.Commit.X64.Keep

open ProverAsm.Runtime (drainFrame)
open ProverAsm.Statement.Keccak (keccakFStack hashManyStack leafHashStack)
open ProverAsm.Statement.TranscriptTier (duplexStack)
open ProverAsm.Transcript.X64Tier.SampleVec (frameSize)
open ProverX64V3Clmul.Field.Inv (invStack)
open ProverX64V3Clmul.Mle.EvalPar (claimStack closedStack closed_budget)
open ProverX64V3Clmul.Ntt.Replicate (replStack)
open ProverX64V3Clmul.Ntt.Transpose (tlmStack)

@[expose] public section

/-- The sink's stack, over the runtime's `S0`. -/
def sinkStack (S0 : Nat) : Nat := Absorb.absorbStack S0

/-- A claim's stack on the pool: the sink's under the deep pass's closure. -/
def jobStack (S0 : Nat) : Nat := sinkStack S0 + 160

/-- `transform`'s stack. -/
def transformStack (S0 : Nat) : Nat := jobStack S0 + 760 + ProverX64V3Clmul.Ntt.Transform.fsz

/-- **The commitment's stack** below `prove_execution`'s frame. -/
def commitStack (S0 : Nat) : Nat := transformStack S0 + 8

/-- The numbers. -/
theorem stack_eqs (S0 : Nat) : sinkStack S0 = max 280 S0 + 36392 ∧ jobStack S0 = max 280 S0 + 36552 ∧
    transformStack S0 = max 280 S0 + 37936 ∧ commitStack S0 = max 280 S0 + 37944 := by
  have h1 : sinkStack S0 = leafHashStack S0 + 16528 := rfl
  have h2 : leafHashStack S0 = 48 + 16584 + 8 + max (hashManyStack S0) S0 := rfl
  have h3 : hashManyStack S0 = 48 + 32 + 3136 + 8 + max keccakFStack S0 := rfl
  have h4 : keccakFStack = 48 + 104 + 128 := rfl
  have h5 : jobStack S0 = sinkStack S0 + 160 := rfl
  have h6 : transformStack S0 = jobStack S0 + 760 + 624 := rfl
  have h7 : commitStack S0 = transformStack S0 + 8 := rfl
  omega

/-- The sink's bounds: `absorb`, the initializer of its flags, the leaf hasher, and `complete` over `hash_many`. -/
structure SinkFits (S0 Ss : Nat) : Prop where
  absorb : Absorb.absorbStack S0 ≤ Ss
  once : OnceInit.initStack S0 + Absorb.fsz ≤ Ss
  leaf : leafHashStack S0 + Absorb.fsz ≤ Ss
  hashMany : hashManyStack S0 + Absorb.fsz ≤ Ss
  complete : Complete.fsz + hashManyStack S0 + Absorb.fsz ≤ Ss

/-- A claim's bounds, with `b` the runtime's budget: the jobs that call no sink, the two that call it, and the
budgets at which `drain`'s contract is asked. -/
structure JobFits (b S0 Ss Sj Sw : Nat) : Prop where
  runtime : S0 ≤ Sj
  gathered : b + 2384 ≤ Sj
  window : b + 640 ≤ Sj
  transpose : b + 568 ≤ Sj
  transposeRoom : b + 304 ≤ Sj
  handOver : Ss + 32 ≤ Sj
  deep : Ss + 160 ≤ Sj
  replicate : S0 ≤ replStack S0
  replicateWorkers : replStack S0 ≤ Sw
  workers : Sj ≤ Sw
  evalRuntime : S0 ≤ claimStack S0
  evalWorkers : claimStack S0 ≤ Sw

/-- `transform`'s bounds: its dispatches, its inline calls, and the dispatch of `replicate`. -/
structure TransformFits (S0 Ss Sj St : Nat) : Prop where
  runtime : S0 + 624 ≤ St
  dispatch : Sj + drainFrame + 624 ≤ St
  replicate : replStack S0 + drainFrame + 176 + 624 ≤ St
  gathered : 2384 + 624 ≤ St
  transpose : tlmStack S0 + 624 ≤ St
  transposeCall : S0 + 856 ≤ St
  handOver : Ss + 624 ≤ St
  deep : Ss + 160 + 624 ≤ St
  claim : Sj + 1384 ≤ St
  replicateCall : S0 + 176 + 624 ≤ St

/-- `prove_execution`'s bounds, each callee with its return address: `transform`, the runtime, `new`, `standard`,
`finish`, and `ood_sample`'s callees at `Sr`. -/
structure EntryFits (S0 St Sr S : Nat) : Prop where
  transform : St + 8 ≤ S
  runtime : S0 + 8 ≤ S
  new : 608 + Merkle.Sc S0 + 8 ≤ S
  standard : max S0 invStack + 6656 ≤ S
  finish : S0 + 72 ≤ S
  ood : Sr + 8 ≤ S
  eval : closedStack S0 ≤ Sr
  sample : duplexStack + frameSize ≤ Sr

/-- **Every stack bound of the commitment, from three.** -/
theorem commit_fits {b S0 Sw S : Nat} (hb : b ≤ S0) (hw : jobStack S0 ≤ Sw) (hS : commitStack S0 ≤ S) :
    SinkFits S0 (sinkStack S0) ∧ JobFits b S0 (sinkStack S0) (jobStack S0) Sw ∧
      TransformFits S0 (sinkStack S0) (jobStack S0) (transformStack S0) ∧
      EntryFits S0 (transformStack S0) (transformStack S0) S := by
  have h1 := (closed_budget S0).2.2.2.2.2.2.2
  have h2 : leafHashStack S0 = 48 + 16584 + 8 + max (hashManyStack S0) S0 := rfl
  have h3 : hashManyStack S0 = 48 + 32 + 3136 + 8 + max keccakFStack S0 := rfl
  have h4 : keccakFStack = 48 + 104 + 128 := rfl
  have h7 : claimStack S0 = max S0 24 + 152 := rfl
  have h9 : Merkle.Sc S0 = max S0 keccakFStack := rfl
  have h10 : invStack = 88 + 8 + 88 := rfl
  have h14 : drainFrame = 128 := rfl
  obtain ⟨hs, hj, ht, hc⟩ := stack_eqs S0
  refine ⟨⟨(?_ : leafHashStack S0 + 16528 ≤ _), (?_ : S0 + 32 + 112 + 48 + 16528 ≤ _),
      (?_ : leafHashStack S0 + 16528 ≤ _), (?_ : hashManyStack S0 + 16528 ≤ _),
      (?_ : 112 + hashManyStack S0 + 16528 ≤ _)⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, (?_ : S0 ≤ 64 + S0), (?_ : 64 + S0 ≤ _), hw, ?_, ?_⟩,
    ⟨?_, ?_, (?_ : 64 + S0 + 128 + 176 + 624 ≤ _), ?_, (?_ : 176 + 56 + S0 + 624 ≤ _), ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, (?_ : 296 + 112 ≤ _)⟩⟩
  all_goals omega

end

#guard_axioms stack_eqs
#guard_axioms commit_fits

end ProverAsm.Commit.X64.Keep
