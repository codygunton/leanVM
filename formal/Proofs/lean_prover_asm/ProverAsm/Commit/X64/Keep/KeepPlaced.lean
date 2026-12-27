module

public import ProverAsm.Commit.X64.Keep.LoneRun
public import ProverAsm.Commit.X64.Keep.RunSink
import ProverAsm.Heavy

/-!
# `commit_keeping`'s contract with the sink's code placed

- `winRealizedOnce_read`: the sink's code realizes the published claims' steps on each window, from the placed code
  (`sinkStepsRealizedOnce_read`).
- `keepSink_placed`: `KeepSink`, what `keep_spec` leaves open of the sink's code, from the placed code and the contracts
  of its callees.
- `keep_spec_placed`: `keep_spec` with it. No premise on the sink is left open.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.MerkleInst ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle
open ProverAsm.Contract.Commit (TransformSpecOnce)
open ProverAsm.Statement.Keccak
open ProverAsm.Keccak.X64 (HashManySpecIn)

@[expose] public section

section
variable [Host] {rt : Runtime} {S Ss Sc Sy S0 : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {msg : List K} {m0 : MachineData}

/-- **The sink's code realizes the published claims' steps on the window `w`**, for the calls whose stacks are off the
hole, from the placed code. -/
theorem winRealizedOnce_read {pin : JPins} {cx : Ctx} {a : BitVec 64} {kc ka ki kk kq w : Nat}
    (hs : RunSite rt S Ss σ0 T pool wp cell sc msg m0 4 pin cx a) (ha : ∀ q, InRange a cx.G0 q → InHole q)
    (hK : RunCode rt Ss Sc kc ka ki kk)
    (hpq : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderComplete.code kq)
    (hSy : Sy + Absorb.fsz ≤ Ss) {Sl : Nat} (hbl : rt.budget ≤ Sl) (hleaf : LeafHash.LeafHashSpecIn Sl)
    (hSl : leafHashStack Sl + Absorb.fsz ≤ Ss) (hb0 : rt.budget ≤ S0) (hHM : HashManySpecIn S0)
    (hS0 : Complete.fsz + hashManyStack S0 ≤ Sy) :
    WinRealizedOnce InHole rt Ss σ0 T sc 4 m0 msg cx pin a w := by
  obtain ⟨σp, dp, hps⟩ := hs.pins
  exact ⟨sinkL m0 (ctrWords m0 pin), (· = lockWord m0), sinkL_ctr_aligned hps,
    sinkStepsRealizedOnce_read hs ha hK hpq hSy hbl hleaf hSl hb0 hHM hS0⟩

/-- **The sink's code, from the placed code and the contracts of its callees.** `Sc`, `Sl`, `S0` are the stacks of
`calloc`, of the leaf hasher's callees and of `hash_many`'s, `Sy` that of `complete`, `Ss` the sink's. -/
theorem keepSink_placed {kc ka ki kf kq : Nat}
    (hpc : NativeRustcX64.Placed ProverX64V3Clmul.Whir.Closure0Closure0.code kc)
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hpq : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderComplete.code kq)
    (hpi : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressClosure0.code ki)
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressClosure02.code kf)
    (honce : OnceCallSpec rt (Sc + Once.closureFrame)) (hcal : CallocSpec rt Sc) (hM : MemSpecs rt.budget)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) (hRI : ReadImage m0)
    (hbc : rt.budget ≤ Sc) (hSs : OnceInit.initStack Sc + Absorb.fsz ≤ Ss) (hSy : Sy + Absorb.fsz ≤ Ss) {Sl : Nat}
    (hbl : rt.budget ≤ Sl) (hleaf : LeafHash.LeafHashSpecIn Sl) (hSl : leafHashStack Sl + Absorb.fsz ≤ Ss)
    (hb0 : rt.budget ≤ S0) (hHM : HashManySpecIn S0) (hS0 : Complete.fsz + hashManyStack S0 ≤ Sy) :
    KeepSink rt Ss 4 σ0 T pool wp cell sc msg m0 :=
  keepSink_of_lone hpc hpa hpq hpi hpf honce hcal hM h hS hRI hSs hSy hbl hleaf hSl hb0 hHM hS0
    fun _ σ d hps _ hcx _ hg hah w _ _ ↦
      winRealizedOnce_read (w := w)
        ⟨h, hS, Nat.le_trans (Nat.le_add_left _ _) hSy, hRI, ⟨σ, d, hps⟩, hcx, flags_of_pin hps hg⟩ hah
        ⟨hpc, hpa, hpi, hpf, hbc, hSs⟩ hpq hSy hbl hleaf hSl hb0 hHM hS0

end

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat}

/-- **`commit_keeping`'s contract from the starts that hold the sink's read-only memory, with the sink's code placed.**
The batch width is `4`. The premises that are left:

- the placed code: `commit_keeping`'s, and the sink's five functions (`Closure0Closure0`, `MerkleBuilderAbsorb`,
  `MerkleBuilderComplete`, `MerkleProgressClosure0`, `MerkleProgressClosure02`);
- the contracts of `commit_keeping`'s callees: `NewSpec`, `StandardSpec`, `MallocSpec`, `FreeSpec`, `MemcpySpec`,
  `FinishSpec`, and `TransformSpecOnce InHole`, which has no proof yet;
- the contracts of the sink's callees: `OnceCallSpec`, `CallocSpec`, `MemSpecs`, `LeafHashSpecIn`, `HashManySpecIn`;
- the bounds between the stacks;
- at the start: `CommitPre`, and what it does not give: `ood_sample`'s premises (`OodEntry`, for `IN_TASK`), and the
  read-only memory in place (`ReadPlaced`, `ReadImage`). -/
theorem keep_spec_placed {kc ka ki kf kq : Nat}
    (hpc : NativeRustcX64.Placed ProverX64V3Clmul.Whir.Closure0Closure0.code kc)
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hpq : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderComplete.code kq)
    (hpi : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressClosure0.code ki)
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressClosure02.code kf)
    (hp : NativeRustcX64.Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k) {cell tb : BitVec 64} {off : Nat}
    {Sn Sd Sa Sf Sm Sx Sr Ss Sc Sy S0 : Nat}
    (hSn : Sn + 8 ≤ S) (hnew : NewSpec rt Sn 4) (hSd : Sd + 8 ≤ S) (hstd : StandardSpec rt Sd)
    (hSa : Sa + 8 ≤ S) (hmal : MallocSpec rt Sa) (hSf : Sf + 8 ≤ S) (hfree : FreeSpec rt Sf)
    (hSm : Sm + 8 ≤ S) (hmc : MemcpySpec Sm) (hSx : Sx + 8 ≤ S) (hfn : FinishSpec rt Sx 4)
    (hSr : Sr + 8 ≤ S) (htr : TransformSpecOnce InHole rt Sr Ss cell tb off)
    (honce : OnceCallSpec rt (Sc + Once.closureFrame)) (hcal : CallocSpec rt Sc) (hM : MemSpecs rt.budget)
    (hbc : rt.budget ≤ Sc) (hSs : OnceInit.initStack Sc + Absorb.fsz ≤ Ss) (hSy : Sy + Absorb.fsz ≤ Ss) {Sl : Nat}
    (hbl : rt.budget ≤ Sl) (hleaf : LeafHash.LeafHashSpecIn Sl) (hSl : leafHashStack Sl + Absorb.fsz ≤ Ss)
    (hb0 : rt.budget ≤ S0) (hHM : HashManySpecIn S0) (hS0 : Complete.fsz + hashManyStack S0 ≤ Sy) :
    ∀ σ0 T pool wp (sc : Scratches) msg, sc.tbs 0 = tb → sc.off = off →
      FragmentOrStop (Host.addrOf (k + 3267)) (Host.addrOf (k + 3673))
        (fun m0 => CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0 ∧
          (∃ sponge proof pv p, Ood.Entry.OodEntry S σ0 T pool wp cell sc msg sponge proof pv p m0) ∧
          ReadPlaced S σ0 T pool wp cell sc m0 ∧ ReadImage m0)
        (CommitPost rt S σ0 T pool wp cell sc proveCommitLoc msg) :=
  keep_spec hp hSn hnew hSd hstd hSa hmal hSf hfree hSm hmc hSx hfn hSr htr (by decide) (by decide)
    fun _ _ _ _ _ _ _ h _ hRI ↦
      keepSink_placed hpc hpa hpq hpi hpf honce hcal hM h (Nat.le_trans (Nat.le_add_left _ _) hSn) hRI hbc hSs hSy hbl
        hleaf hSl hb0 hHM hS0

end

end

#guard_axioms winRealizedOnce_read
#guard_axioms keepSink_placed
#guard_axioms keep_spec_placed

end ProverAsm.Commit.X64.Keep
