module

public import ProverAsm.Commit.X64.Keep.SinkCallees
public import ProverAsm.Commit.X64.Keep.PubStart
public import ProverAsm.Commit.X64.Keep.ImagePlaced
import ProverAsm.Heavy

/-!
# `commit_keeping`'s contract with the sink's code placed

- `keepOpen_image`: `keepSink_placed` (`Keep/SinkCallees.lean`) with the sink's read-only memory from the loaded
  image: all that `keep_start` leaves open (`KeepOpen`).
- `keep_spec_placed`: `keep_spec_image` with `keepSink_placed`. No premise on the sink's code is left open.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle ProverAsm.Contract.Commit.Room
open ProverAsm.Contract.Commit (TransformSpecOnce)

@[expose] public section

section
variable [Host] {S0 : Nat} {rt : Runtime} {S Ss : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell : BitVec 64} {sc : Scratches} {msg : List K} {m0 : MachineData}

/-- `keepOpen_image` with the stop of the sink named: that of `calloc`'s call in the closure at `kf`. -/
theorem keepOpen_named {kf : Nat} (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressClosure02.code kf)
    (hk : Absorb.CodePlaced Absorb.absorbCode)
    (hcal : CallocSpec rt S0) (hms : MemsetSpec rt S0) (hmc : MemcpySpec rt S0) (hb : rt.budget ≤ S0)
    (hSs : Absorb.absorbStack S0 ≤ Ss) (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    (hI : ImageSource S σ0 T cell sc m0) :
    KeepOpenTo (ClaimNull (Once.boxCalls kf)) rt S Ss 4 σ0 T pool wp cell sc msg m0 :=
  ⟨hI, keepSink_named hpf hk hcal hms hmc hb hSs h hS (hI.readImage h)⟩

/-- **What `commit_keeping`'s proof leaves open** (`KeepOpen`), from the same premises, with the sink's read-only memory
from the loaded image (`ImageSource`). `CommitPre` does not give it. -/
theorem keepOpen_image (hk : Absorb.CodePlaced Absorb.absorbCode)
    (hcal : CallocSpec rt S0) (hms : MemsetSpec rt S0) (hmc : MemcpySpec rt S0) (hb : rt.budget ≤ S0)
    (hSs : Absorb.absorbStack S0 ≤ Ss) (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    (hI : ImageSource S σ0 T cell sc m0) :
    KeepOpen rt S Ss 4 σ0 T pool wp cell sc msg m0 :=
  ⟨hI, keepSink_placed hk hcal hms hmc hb hSs h hS (hI.readImage h)⟩

end

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat}

/-- **`commit_keeping`'s contract from the starts that hold the sink's read-only memory, with the sink's code placed.**
The batch width is `4`. The premises that are left:

- the placed code: `commit_keeping`'s, and the sink's with that of its callees (`CodePlaced absorbCode`);
- the contracts of `commit_keeping`'s callees: `NewSpecAt`, `StandardSpecAt`, `MallocSpec`, `FreeSpec`, `MemcpySpec`,
  `FinishSpecH`, and `TransformSpecOnce InHole` (`transform_code` proves it);
- the contracts of the sink's callees in the C library: `CallocSpec`, `MemsetSpec`, `MemcpySpec`. `Once::call`'s comes
  from its placed code, for the run of one thread;
- the bounds between the stacks;
- at the start: `CommitPre`, and what it does not give: `IN_TASK`'s facts and the message's address (`KeepTls`), and the
  loaded image (`ImageSource`). -/
theorem keep_spec_placed (hk : Absorb.CodePlaced Absorb.absorbCode)
    (hp : NativeRustcX64.Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k) {cell tb : BitVec 64} {off : Nat}
    {Sn Sd Sa Sf Sm Sx Sr Ss S0 : Nat} {E : Bool → Prop}
    (hSn : Sn + 8 ≤ S) (hnew : ∀ nl, NewSpecAt rt rt True Sn 4 nl) (hSd : Sd + 8 ≤ S)
    (hstd : ∀ dim, StandardSpecAt rt rt True Sd dim)
    (hSa : Sa + 8 ≤ S) (hmal : MallocSpec rt Sa) (hSf : Sf + 8 ≤ S) (hfree : FreeSpec rt Sf)
    (hSm : Sm + 8 ≤ S) (hmc : MemcpySpec rt Sm) (hSx : Sx + 8 ≤ S) (hfn : FinishSpecH rt Sx 4 E)
    (hSr : Sr + 8 ≤ S) (htr : TransformSpecOnce InHole rt Sr Ss cell tb off)
    (hcal : CallocSpec rt S0) (hms : MemsetSpec rt S0) (hmc0 : MemcpySpec rt S0) (hb : rt.budget ≤ S0)
    (hSs : Absorb.absorbStack S0 ≤ Ss) :
    ∀ σ0 T pool wp (sc : Scratches) msg, sc.tbs 0 = tb → sc.off = off →
      FragmentOrStop (Host.addrOf (k + 3267)) (Host.addrOf (k + 3673))
        (fun m0 => CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0 ∧
          KeepTls S σ0 T pool wp cell sc msg m0 ∧ ImageSource S σ0 T cell sc m0)
        (CommitPost rt S σ0 T pool wp cell sc proveCommitLoc msg) :=
  keep_spec_image hp hSn hnew hSd hstd hSa hmal hSf hfree hSm hmc hSx hfn hSr htr (by decide) (by decide)
    fun _ _ _ _ _ _ _ h hI ↦
      keepSink_placed hk hcal hms hmc0 hb hSs h (Nat.le_trans (Nat.le_add_left _ _) hSn) (hI.readImage h)

end

end

#guard_axioms keepOpen_image
#guard_axioms keep_spec_placed

end ProverAsm.Commit.X64.Keep
