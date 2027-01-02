import ProverX64V3Clmul.Shim.ProveJoin.Rows.Tables
import ProverAsm.Contract.Whir.PcsEntry
import ProverAsm.Contract.KeccakGkr.FromCommitted
import ProverAsm.Model.KeccakGkr.Stage.ProveRet
import ProverAsm.Model.Orch.Phases
import ProverAsm.Model.Orch.Equiv
import Bridge.ProverX64V3Clmul.Code.KeccakGkr.WitnessProve
import Bridge.ProverX64V3Clmul.Code.KeccakGkr.WitnessFromCommitted
import Bridge.ProverX64V3Clmul.Code.KeccakGkr.WitnessWitnessClosure0
import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverPartClosure1
import Bridge.ProverX64V3Clmul.Code.KeccakGkr.SkipClmulSkipBlockClosure1
import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverSumsClosure1
import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverSumsClosure12
import Bridge.ProverX64V3Clmul.Code.KeccakGkr.OpenStepSumsClosure0
import Bridge.ProverX64V3Clmul.Code.KeccakGkr.OpenStepSumsClosure02
import Bridge.ProverX64V3Clmul.Code.KeccakGkr.SlotSlicesClosure0Closure1
import Bridge.ProverX64V3Clmul.Code.Field.BitFoldNew
import Bridge.ProverX64V3Clmul.Code.Std.RawVecInnerFinishGrow2
import ProverAsm.Heavy

/-!
# What `prove_execution` holds from the table sumcheck to the opening

One record, `LateHeld`, for each cut of `prove_execution` from 5290 to its call of `pcs::open`: the specification's start, the process, the transcript so far, and the commitment that the opening takes. A row at a later
cut adds what is new there: the claims, the output claim, the opening of `q_keccak`.

The specification's run so far is a fact of its own, without the machine: `TablesRun`, then `DrawsRun`, then `KeccakRun`. Each has the values that the stage gives, the sponge after it, and the bytes sent since the bus began.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.Rows

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Balance ProverAsm.Model.Bus.Stages ProverAsm.Bus.X64.Stages ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove
open ProverAsm.Statement.Whir (DataBufs StackClaimsAt pointOf)
open ProverAsm.Model.End (HeapBlock)
open ProverAsm.Model.KeccakGkr.Stage (stageWitness stageLayer toGkrOutputClaim toGkrShape)
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover
open ProverAsm.Contract.Bus.Rows Deployment.C2.Target

/-! ## The record -/

/-- **What `prove_execution` holds from the table sumcheck to the opening**, for the call entered at `mx`: in the state `m`, RSP `δ` below the body's, with the heap blocks `own`, the runtime at `σ'` and the pool `T'`,
`pool'`, `wp'`, `sc'`.

- `kept`: the frame, the runtime, the pool, and what may have changed since the entry (`ExecKept`);
- `transcript`: the `ProverState` at 960 with the sponge `sp` and the proof `bytes` longer than where the bus started;
- `commitment`: the stack at 1824, and the commitment with its out-of-domain claim at 2192, for the opening, with the plan that it was made with (`CommitmentKept`).

The blocks that the opening and the drops at the end free are in `own`. -/
structure LateHeld [Kraken.Labels] (x : ProverAsm.Statement.Input) (rt : Runtime) (S : Nat) (σ : RtState) (cold : Option Nat) (T : Nat) (pool wp tb cell : BitVec 64) (off : Nat) (sc : Scratches)
    (ebl kbl : List HeapBlock) (mx : MachineData) (v : LateVals) (σ' : RtState) (T' : Nat) (pool' wp' : BitVec 64) (sc' : Scratches) (own : List (BitVec 64 × Nat)) (q : BitVec 64) (stack : List K)
    (bufs : DataBufs) (zb : BitVec 64) (sp : Sponge) (bytes : List UInt8) (δ : Nat) (m : MachineData) : Prop where
  kept : ExecKept rt S σ cold T pool wp tb cell off sc ebl kbl mx σ' T' pool' wp' sc' own δ m
  transcript : ∃ h, TranscriptNow own σ' m.dmem (xf mx 960) ⟨v.sp0, v.ps.proof, [], h⟩ sp bytes
  commitment : CommitmentKept own T' x v.W v.z mx q stack bufs zb m

/-- **The opening's claims at `p`**: a `Vec` of them, its buffer `b` and the claims' points held. -/
def SlotsHeld (own : List (BitVec 64 × Nat)) (d : DataMem) (p b : BitVec 64) (ptrs : List (BitVec 64)) (μ : Nat) (cs : List ClaimDesc) : Prop :=
  VecAt d p b cs.length ∧ Held own b (56 * cs.length) ∧ StackClaimsAt d b ptrs (cs.map (pointOf μ)) ∧ ∀ i < cs.length, Held own (ptrs.getD i 0) (24 * (pointOf μ (cs.getD i default)).lowPoint.length)

/-- **The output claim at `p`**, its three vectors held. -/
def OutputHeld (own : List (BitVec 64 × Nat)) (d : DataMem) (p : BitVec 64) (o : ProverAsm.Model.Orch.OutputClaim) : Prop :=
  VecHeld own d p o.inst ∧ VecHeld own d (ProverAsm.Statement.Commit.off p 24) o.weights ∧ VecHeld own d (ProverAsm.Statement.Commit.off p 48) o.blockWeights.toList ∧ BytesAt d (ProverAsm.Statement.Commit.off p 72) o.value.toBytes

/-! ## What the code drops from the Keccak reduction to its return -/

open ProverX64V3Clmul.DropGlue (vecFree vecVecFree optVecFree arrayFree ptrOf VecOk)
open ProverAsm.Model.End (fieldOf)

/-- The buffer `p` of a `Vec` with the capacity `cap`, whose two words the frame has in two places. -/
def bufFree (cap : Nat) (p : BitVec 64) : List (BitVec 64) := if cap = 0 then [] else [p]

/-- What the drop of a `RingSwitchOpen` at `a` frees: each claim's point and, if it is there, its slices, then the array. -/
def ringFree (d : DataMem) (a : BitVec 64) : List (BitVec 64) :=
  arrayFree 48 (ptrOf d a 1) (fieldOf d a 2) (fun p ↦ vecFree d p ++ optVecFree d (ProverAsm.Statement.Commit.off p 24)) ++ vecFree d a

/-- **The addresses that `prove_execution` frees before its return**, but for the `Layout`'s, in the order of the code, for the call entered at `mx`; `cap` is RBP: the opening's claims at 296; the output claim's three buffers, whose capacities are RBP and the words
88 and 472, and whose addresses the words 136, 232 and 464; the tables' claims at 816; the bus's point at 344 and the three sides' forms at 368; the tables' spans at 96; the three owners' `Vec`s at 1264; the two `Vec`s of columns at 1848. -/
def lateFree (d : DataMem) (mx : MachineData) (cap : BitVec 64) : List (BitVec 64) :=
  vecsFree 56 [0] d (xf mx 296) ++ (bufFree cap.toNat (ptrOf d (xf mx 136) 0) ++ bufFree (fieldOf d (xf mx 88) 0) (ptrOf d (xf mx 232) 0) ++ bufFree (fieldOf d (xf mx 472) 0) (ptrOf d (xf mx 464) 0)) ++
    claimsFree d (xf mx 816) ++ vecFree d (xf mx 344) ++ ((List.range 3).flatMap fun l ↦ vecsFree 72 [0, 24] d (xf mx (368 + 24 * l))) ++ [ptrOf d (xf mx 96) 0] ++
    ((List.range 3).flatMap fun s ↦ vecFree d (xf mx (1264 + 24 * s))) ++ (vecVecFree d (xf mx 1848) ++ vecVecFree d (xf mx 1872))

/-- The `Vec`s whose elements these drops read: the word of the frame and the element's size. -/
def lateRows : List (Nat × Nat) := [(296, 56), (816, 48), (368, 72), (392, 72), (416, 72), (1848, 24), (1872, 24)]

/-- **What `prove_execution` holds to drop before its return**, for the call entered at `mx`, in the state `m`: the blocks `bl` in the order of their drops, then the `Layout`'s `ls`. `first` and `firstRows`: the addresses that the code frees before those of `lateFree`,
and the `Vec`s whose elements it reads for them.

- `frees`, `rows`: the blocks are at those addresses, and the elements that a drop reads are in one of them, no more than the capacity;
- `layout`: the `Layout` at 1896, with coordinates of height 2 at most;
- `held`: all are held, each is named once, and none is in `others`, the blocks that another function takes, which are held and named once too;
- `result`: the result's address. -/
structure LateOwn [Kraken.Labels] (own others : List (BitVec 64 × Nat)) (first : List (BitVec 64)) (firstRows : List (Nat × Nat)) (mx : MachineData) (cap : BitVec 64) (bl ls : List (BitVec 64 × Nat)) (L : ProverAsm.Model.Layout.LayoutRs)
    (m : MachineData) : Prop where
  frees : bl.map (·.1) = first ++ lateFree m.dmem mx cap
  rows : ∀ r ∈ firstRows ++ lateRows, VecOk m.dmem (xf mx r.1) ∧ (fieldOf m.dmem (xf mx r.1) 2 ≠ 0 → ∃ c ∈ bl, Shim.Drop.Within (ptrOf m.dmem (xf mx r.1) 1) (r.2 * fieldOf m.dmem (xf mx r.1) 2) c.1 c.2)
  layout : ProverAsm.Contract.Bus.Callees.LayoutIn m.dmem (xf mx 1896) ls L ∧ ProverAsm.Contract.Bus.LayoutDrop.layoutHeight L ≤ 2
  held : (∀ c ∈ bl ++ ls, c ∈ own) ∧ (bl ++ ls).Nodup ∧ others.Nodup ∧ ∀ c ∈ others, c ∈ own ∧ c ∉ bl ++ ls
  result : WordAt m.dmem (xf mx 1816) 8 (reg mx .rdi).toNat

/-! ## The ends -/

open ProverX64V3Clmul.KeccakGkr in
/-- **The functions that allocate in a job of the Keccak reduction**, by a count over all code that its jobs reach: the witness's rebuild; the folds' tables of the two claims at the instance point; the four of a layer; the
opening's, with `BitFold::new` and the `finish_grow` that it calls. The pool's own setup is not here: `ExecRefused` has it apart. -/
def keccakJobCodes : List (List Directive) :=
  [WitnessWitnessClosure0.code, OpenStepSumsClosure02.code, ProverPartClosure1.code, SkipClmulSkipBlockClosure1.code, ProverSumsClosure1.code, ProverSumsClosure12.code, OpenStepSumsClosure0.code,
    ProverX64V3Clmul.Field.BitFoldNew.code, ProverX64V3Clmul.Std.RawVecInnerFinishGrow2.code, SlotSlicesClosure0Closure1.code]

/-- Their allocations, each code at its place: those that it calls by name and those that it calls through a register. -/
def keccakJobAllocs [Host] (calls : List LibSite) : Prop := ∃ ks : List Nat, List.Forall₂ (fun F k ↦ Placed F k) keccakJobCodes ks ∧
  calls = (List.zip keccakJobCodes ks).flatMap fun (F, k) ↦ allocsOf F k 0 F.length ++ regAllocsOf F k

/-- The jobs of `prove_execution` up to the call of `pcs::open`. -/
def execJobAllocsKeccak [Host] (calls : List LibSite) : Prop := ∃ c1 c2, execJobAllocsAfter c1 ∧ keccakJobAllocs c2 ∧ calls = c1 ++ c2

/-- Only the rebuild calls an allocation through a register: `calloc`, three times. -/
theorem keccakJobs_regs : keccakJobCodes.map regCalls = [[(48, "calloc@GOTPCREL"), (140, "calloc@GOTPCREL"), (146, "calloc@GOTPCREL")]] ++ List.replicate 9 [] := by decide +kernel

end ProverX64V3Clmul.Shim.ProveJoin.Rows
