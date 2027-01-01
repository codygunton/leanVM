module

public import ProverAsm.Commit.X64.Keep.PubStart
public import ProverX64V3Clmul.Ntt.Transform.Whole
public import ProverAsm.Witness.CommitHost
public import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution
import ProverAsm.Commit.X64.Keep.TransformCode
import ProverAsm.Runtime.LibcWitness.SetupRun
import ProverAsm.Heavy

/-!
# C4.07: the commitment's call of `transform`

`KeepWindowReturn` is the run from the entry of `transform`, called at 3567, to its return at 3568, for a window and the
Merkle sink of `commit_keeping`. `KeepWindowReturn_holds` proves it from `transform_exact`.

`KeepWindowPremises` has all premises of the row on one state, and `keep_window_premises_two` shows a state that has them:
it is on the run of the commitment's example state `mC` (`Witness/CommitHost.lean`), with two threads.
-/

namespace Deployment.C4.Target

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open LeanVM.Parameters ProverX64V3Clmul.Ntt.Transform ProverAsm.Commit.X64.Keep

@[expose] public section

/-- C4.07 — `CpuProveExecution` 3567/3568, `commit_keeping`'s real transform call.
The call premises are the concrete window witnesses of `TransformCall` (`Keep/PubStart.lean`)
supplied by C5.04, including the actual concurrent sink;
`WholeParts` supplies placed transform/jobs and named external contracts. The return consumes the
same window/sink instance and returns its updated builder, scratch and backing to the caller, with the exact plan
(`ExactPlanAt`) and no write to the hole (`HoleKept`).
`TransformPost` does not identify which threads ran the blocks.

Open: the ends of the claims. `AtStop` is the place where a run can end, not the cause. It has the failed allocations,
which are ends of the program, and also each panic of a claim: a layout or capacity overflow, an index or a borrow check,
a division by zero, and the `resume_unwind` of a dispatch. This row does not prove that those panics do not occur. -/
def KeepWindowReturn [Host] : Prop :=
  ∀ (rt : Runtime) (Sr Ss lanes : Nat) (σ0 : RtState) (T : Nat) (pool wp cell tb : BitVec 64)
      (sc : Scratches) (msg : List K) (m0 m : MachineData) (k kt Sc St Sg Sm : Nat),
    NativeRustcX64.Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k →
    sc.tbs 0 = tb → WholeParts rt Sr Ss cell tb sc.off kt Sc St Sg Sm →
    retOf m = Host.addrOf (k + 3568) →
    ∀ b w buf σ lines cx pin a,
      b ≤ 1 → 0 < w → w ≤ 2 ^ b →
      DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 m →
      (∃ σp mp, PinStart rt σ0 T pool wp cell lanes sc m0 pin σp mp) →
      let args := keepArgs m0 msg b w buf
      let j := readJobP cx σ0 T sc lanes m0 msg pin a
      ProverAsm.Contract.Commit.TransformPreOnce InHole Host.exe rt Sr Ss σ T pool wp cell
        { sc with lines := lines } args j (readJ m0 lanes pin) (readHeap lanes m0 pin) m →
      SinkSpec rt Ss (keepSink m0) j (readJ m0 lanes pin) (readHeap lanes m0 pin) → j.Steps →
      j.Composes (readJ m0 lanes pin) (readHeap lanes m0 pin) →
      (∀ q, InRange buf (8 * winWords m0 b) q → ¬ j.Fresh q) →
      Eventually (step1 Host.exe) (fun st => AtStop st ∨
        st.pc = Host.addrOf (k + 3568) ∧ rspOf st.data = rspOf m + 8#64 ∧
        TransformPost rt Sr σ T pool wp cell { sc with lines := lines } args j (readHeap lanes m0 pin) m st.data ∧
        HoleKept m st.data ∧ ExactPlanAt T args (reg m .rdi) st.data.dmem) ⟨m, Kraken.label! transformLabel⟩

/-- **All premises of `KeepWindowReturn` on one state `m`**, for some window, runtime and blocks. -/
def KeepWindowPremises [Host] (rt : Runtime) (Sr Ss lanes : Nat) (σ0 : RtState) (T : Nat) (pool wp cell tb : BitVec 64)
    (sc : Scratches) (msg : List K) (m0 m : MachineData) : Prop :=
  ∃ k kt Sc St Sg Sm, NativeRustcX64.Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k ∧ sc.tbs 0 = tb ∧
    WholeParts rt Sr Ss cell tb sc.off kt Sc St Sg Sm ∧ retOf m = Host.addrOf (k + 3568) ∧
    TransformCall rt Sr Ss lanes σ0 T pool wp cell sc msg m0 m

end

public section

theorem KeepWindowReturn_holds [Host] : KeepWindowReturn := by
  intro rt Sr Ss lanes σ0 T pool wp cell tb sc msg m0 m k kt Sc St Sg Sm _ htb H hret b w buf σ lines cx pin a _ _ _ _ _
    args j hP hsink hst hC hfr
  refine (transform_exact (Bad := InHole) (fun _ h => h) H σ T pool wp { sc with lines := lines } args j _ _ htb rfl hsink
    hst hC hfr m hP).mono fun st h => h.symm.imp_right fun ⟨h1, h2, h3⟩ => ⟨h1.trans hret, h2, h3⟩

end

public section

open ProverAsm.Runtime.LibcWitness (wrt wrtR CContracts)
open ProverAsm.Runtime.LibcWitness.Two (End tbE pE wE)
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.ImageWindows ProverAsm.Witness.EntryProve
open ProverAsm.Witness.WarmProve ProverAsm.Witness.TwoState
open ProverAsm.Witness.Commit (zs)
open ProverAsm.Commit.X64.Absorb (CodePlaced)
open ProverAsm.Contract.Commit.Room (Rooms)

-- The labels are the host's, not those of the model states that this file imports.
attribute [local instance high] instLabelsOfHost

/-- The runtime's contracts hold those of the C library. -/
theorem libc_of [Host] {rt : Runtime} {S : Nat} {tb cell : BitVec 64} {off : Nat} (h : Contracts rt S tb cell off) :
    CContracts rt S tb := by
  obtain ⟨-, -, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, -⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩

/-- **All premises of the row hold together in a state**, with two threads and the real Merkle sink: the state at the
commitment's first call of `transform`, on the run from the example state `mC`. The premises here are the host's: the
pinned code, the contracts of the C library and the runtime, and room in the heap of its `malloc`. -/
theorem keep_window_premises_two [Host] [End] {G C : Label → Nat} (hF : HostFacts G C) (hT : ThreadFacts C)
    (hP : CodePlaced commitCode) (hR : RuntimeContracts (wrt 64) 64 (jobStack 64) tbP cellW (C scratchDtpoffLabel))
    (hbc : BcmpSpecDf 64) (hroom : Rooms (wrtR 64) False 64 ∧ ∀ r, FreeSpec (wrtR 64 r) 64) :
    ∃ m, KeepWindowPremises (wrt 64) (transformStack 64) (sinkStack 64) 4 sT 2 pE wE cellW tbP (scW C) (zs 1024)
      (mC G C) m := by
  have hC := CommitCode.of_placed hP
  obtain ⟨kt, hkt⟩ := hC.transform
  obtain ⟨k, hp, hrun⟩ := commit_call_two hF hT hP hR.1.1 (libc_of hR.1) hroom
  obtain ⟨st, -, hret, hcall, -⟩ := ProverAsm.Runtime.LibcWitness.SetupRun.reached hrun
  exact ⟨st.data, k, kt, _, _, _, _, hp, tb_eq.symm,
    transform_parts hC hkt hR rfl hbc (Nat.le_refl _), hret, hcall⟩

end

#guard_axioms KeepWindowReturn
#guard_axioms KeepWindowReturn_holds
#guard_axioms keep_window_premises_two

end Deployment.C4.Target
