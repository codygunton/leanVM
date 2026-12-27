module

public import ProverAsm.Commit.X64.Keep.SinkCallees
public import ProverAsm.Commit.X64.Keep.PubStart
public import ProverAsm.Commit.X64.Keep.ImagePlaced
import ProverAsm.Heavy

/-!
# `commit_keeping`'s contract with the sink's code placed

- `keepSink_placed`: `KeepSink`, what `keep_spec` leaves open of the sink's code, from the placed code and the contracts
  of `Once::call`, `calloc`, `memset` and `memcpy`.
- `keepOpen_image`: with the sink's read-only memory from the loaded image, all that `keep_start` leaves open
  (`KeepOpen`).
- `keep_spec_placed`: `keep_spec` with the first. No premise on the sink's code is left open.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle
open ProverAsm.Contract.Commit (TransformSpecOnce)

@[expose] public section

section
variable [Host] {S0 : Nat} {rt : Runtime} {S Ss : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell : BitVec 64} {sc : Scratches} {msg : List K} {m0 : MachineData}

/-- **The sink's code, its callees placed** (`KeepSink`), from the contracts of `Once::call`, `calloc`, `memset` and
`memcpy`, for each pin, context, place of the model's flags and window. The start `m0` has `CommitPre` and the sink's
tables and slots in its memory (`ReadImage`). -/
theorem keepSink_placed (hk : Absorb.CodePlaced Absorb.absorbCode) (hcall : OnceCallSpec rt (S0 + Once.closureFrame))
    (hcal : CallocSpec rt S0) (hms : MemsetSpec S0) (hmc : MemcpySpec S0) (hb : rt.budget ≤ S0)
    (hSs : Absorb.absorbStack S0 ≤ Ss) (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    (hRI : ReadImage m0) : KeepSink rt Ss 4 σ0 T pool wp cell sc msg m0 :=
  fun _ σ d hps _ hcx _ hg hah ↦
    have hc := Absorb.AbsorbCode.of_placed hk
    have hs := ⟨h, hS, hRI, ⟨σ, d, hps, hg⟩, hcx, hah⟩
    ⟨sinkSpec_callees hc hcall hcal hms hmc hSs hs, fun _ _ _ ↦ winRealized_callees hc hb hSs hs⟩

/-- **What `commit_keeping`'s proof leaves open** (`KeepOpen`), from the same premises, with the sink's read-only memory
from the loaded image (`ImageSource`). `CommitPre` does not give it. -/
theorem keepOpen_image (hk : Absorb.CodePlaced Absorb.absorbCode) (hcall : OnceCallSpec rt (S0 + Once.closureFrame))
    (hcal : CallocSpec rt S0) (hms : MemsetSpec S0) (hmc : MemcpySpec S0) (hb : rt.budget ≤ S0)
    (hSs : Absorb.absorbStack S0 ≤ Ss) (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    (hI : ImageSource S σ0 T cell sc m0) (hmsg : proveCommitLoc.msg m0 ≠ 0) :
    KeepOpen rt S Ss 4 σ0 T pool wp cell sc msg m0 :=
  ⟨hI, hmsg, keepSink_placed hk hcall hcal hms hmc hb hSs h hS (hI.readImage h)⟩

end

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat}

/-- **`commit_keeping`'s contract from the starts that hold the sink's read-only memory, with the sink's code placed.**
The batch width is `4`. The premises that are left:

- the placed code: `commit_keeping`'s, and the sink's with that of its callees (`CodePlaced absorbCode`);
- the contracts of `commit_keeping`'s callees: `NewSpec`, `StandardSpec`, `MallocSpec`, `FreeSpec`, `MemcpySpec`,
  `FinishSpec`, and `TransformSpecOnce InHole`, which has no proof yet;
- the contracts of the sink's callees in the C library: `OnceCallSpec`, `CallocSpec`, `MemsetSpec`, `MemcpySpec`;
- the bounds between the stacks;
- at the start: `CommitPre`, and what it does not give: `ood_sample`'s premises (`OodEntry`, for `IN_TASK`), and the
  loaded image (`ImageSource`), and that the message is not at the null address. -/
theorem keep_spec_placed (hk : Absorb.CodePlaced Absorb.absorbCode)
    (hp : NativeRustcX64.Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k) {cell tb : BitVec 64} {off : Nat}
    {Sn Sd Sa Sf Sm Sx Sr Ss S0 : Nat}
    (hSn : Sn + 8 ≤ S) (hnew : NewSpec rt Sn 4) (hSd : Sd + 8 ≤ S) (hstd : StandardSpec rt Sd)
    (hSa : Sa + 8 ≤ S) (hmal : MallocSpec rt Sa) (hSf : Sf + 8 ≤ S) (hfree : FreeSpec rt Sf)
    (hSm : Sm + 8 ≤ S) (hmc : MemcpySpec Sm) (hSx : Sx + 8 ≤ S) (hfn : FinishSpec rt Sx 4)
    (hSr : Sr + 8 ≤ S) (htr : TransformSpecOnce InHole rt Sr Ss cell tb off)
    (hcall : OnceCallSpec rt (S0 + Once.closureFrame)) (hcal : CallocSpec rt S0) (hms : MemsetSpec S0)
    (hmc0 : MemcpySpec S0) (hb : rt.budget ≤ S0) (hSs : Absorb.absorbStack S0 ≤ Ss) :
    ∀ σ0 T pool wp (sc : Scratches) msg, sc.tbs 0 = tb → sc.off = off →
      FragmentOrStop (Host.addrOf (k + 3267)) (Host.addrOf (k + 3673))
        (fun m0 => CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0 ∧
          (∃ sponge proof pv p, Ood.Entry.OodEntry S σ0 T pool wp cell sc msg sponge proof pv p m0) ∧
          ImageSource S σ0 T cell sc m0 ∧ proveCommitLoc.msg m0 ≠ 0)
        (CommitPost rt S σ0 T pool wp cell sc proveCommitLoc msg) :=
  keep_spec hp hSn hnew hSd hstd hSa hmal hSf hfree hSm hmc hSx hfn hSr htr (by decide) (by decide)
    fun _ _ _ _ _ _ _ h hI ↦
      keepSink_placed hk hcall hcal hms hmc0 hb hSs h (Nat.le_trans (Nat.le_add_left _ _) hSn) (hI.readImage h)

end

end

#guard_axioms keepSink_placed
#guard_axioms keepOpen_image
#guard_axioms keep_spec_placed

end ProverAsm.Commit.X64.Keep
