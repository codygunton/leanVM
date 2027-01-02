import ProverAsm.Commit.X64.Keep.CommitNamed
import ProverAsm.Heavy

/-!
# C5.05: the commitment's windows and its finish

`KeepWindowsAndFinish` is the run of `commit_keeping`, inlined in `cpu::prove_execution`, from 3267 to 3673, with each call of `transform` on the way.
It is `commit_visits` with the sizes of the build. That the ways to finish give the same result is `FinishRoutesAgree`.
-/

namespace Deployment.C5.Target

open NativeRustcX64 LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Commit.X64.Keep

/-- **The windows' calls in their order** (C5.05): `Call w` at the call for the window `w`, from which the run comes to the call for the window `w - 1`, and after
the window `1` to `End`; or it stops (`Stp`). -/
def WindowVisits [Host] (Call : Nat → MachineState → Prop) (Stp End : MachineState → Prop) : Nat → MachineState → Prop
  | 0, st => End st
  | w + 1, st => Call (w + 1) st ∧ Eventually (step1 Host.exe) (fun st' => WindowVisits Call Stp End w st' ∨ Stp st') st

/-- C5.05 — `commit_keeping`'s windows and its finish, 3267 to 3673. The cuts:

- the call of `transform` (3567, return 3568) for the LAST of the `2 ^ pin.b` windows of the domain (`pin.b` is `1` when the plan works by halves, else `0`);
- from each call to the call for the window before it, down to the window `1`. Each window gets the same buffer `pin.buf` and the same builder, and at each call
  all premises of `transform` hold (`TransformCallAtTo`): the rows from `2 ^ (N - b) * (w - 1)` on (`keepArgs`), the sink's job on the builder as the
  windows before left it, and the pool ready. So the next window's state comes from the actual return;
- after the window `1` the finish, at 3673 with `CommitEnd`: the root, the cut tree, the codeword's record and the table, as functions of the message and the sizes,
  for each way to finish (the whole codeword kept, the part before its deep layers kept, nothing kept).

Or the run is at a stop of the commitment (`commitStage`): a refused allocation with its cause. Inside a call of `transform` it is one of the two allocations
of its claims (`transformCalls`), at `kg` a claim's scratch and at `kc` a level's counters in the sink. Or the C library ended the process (`ClaimStop`). No panic is an end. Of an allocation in a claim the
text names the call and its return, not that this dispatch's run made it (`ClaimNull`).

**Release.** The run calls `free` only within its contract (a live block, off the stack), and each block of the result is live at 3673 and apart from the others.
**Not said**: that the window's buffer is no longer live when the codeword keeps nothing, and which worker runs which claim. -/
def KeepWindowsAndFinish [Host] : Prop :=
  ∀ (rt : Runtime) (S S0 Sw : Nat) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches) (msg : List K)
      (m : MachineData) (k kn ks kf kg kc : Nat) (entry : MachineState),
    Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k →
    ProverAsm.Commit.X64.Absorb.CodePlaced commitCode →
    Placed ProverX64V3Clmul.Commit.MerkleBuilderNew.code kn →
    Placed ProverX64V3Clmul.Ntt.AdditiveNttF64Standard.code ks →
    Placed ProverX64V3Clmul.Commit.MerkleBuilderFinish.code kf →
    Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kg →
    Placed ProverX64V3Clmul.Commit.MerkleProgressClosure02.code kc →
    RuntimeContracts rt S0 Sw (sc.tbs 0) cell sc.off → rt.budget = S0 → BcmpSpecDf S0 →
    jobStack S0 ≤ Sw → commitStack S0 ≤ S →
    CommitPre rt S σ T pool wp cell sc proveCommitLoc msg m →
    KeepTls S σ T pool wp cell sc msg m → ImageSource S σ T cell sc m →
    ProverAsm.Contract.Prove.CommitSizes msg m → proveCommitLoc.rate m ≤ 4 →
    Reaches entry ⟨m, Host.addrOf (k + 3267)⟩ →
    let stop := StageStop (commitStage (transformCalls kg kc) k kn ks kf) entry
    Eventually (step1 Host.exe) (fun first => (∃ cx pin,
        (KeepCtx cx T 4 m msg ∧ ∃ σ' d, PinStart rt σ T pool wp cell 4 sc m pin σ' d) ∧
        WindowVisits (fun w st => st.pc = Kraken.label! transformLabel ∧ retOf st.data = Host.addrOf (k + 3568) ∧
            ∃ σ' lines a, TransformCallAtTo (ClaimNull (ProverAsm.Commit.X64.Once.boxCalls kc)) rt (transformStack S0) (sinkStack S0) 4 σ T pool wp cell sc msg m
              pin.b w pin.buf σ' lines cx pin a st.data)
          stop
          (fun st => st.pc = Host.addrOf (k + 3673) ∧ CommitEnd rt S σ T pool wp cell sc msg m st.data ∧ st.data.df = false)
          (2 ^ pin.b) first) ∨ stop first)
      ⟨m, Host.addrOf (k + 3267)⟩

section
variable [Host]

/-- The two ways to write the visits are the same. -/
theorem windowVisits_of {C : Nat → MachineState → Prop} {Stp E : MachineState → Prop} : ∀ {n : Nat} {s : MachineState}, Visits C Stp E n s →
    WindowVisits C Stp E n s
  | 0, _, h => h
  | _ + 1, _, h => ⟨h.1, h.2.mono fun _ hs => hs.imp_left windowVisits_of⟩

/-- The visits end in `End` or at a stop. -/
theorem WindowVisits.run {C : Nat → MachineState → Prop} {Stp E : MachineState → Prop} : ∀ {n : Nat} {s : MachineState}, WindowVisits C Stp E n s →
    Eventually (step1 Host.exe) (fun s => E s ∨ Stp s) s
  | 0, _, h => .done _ (.inl h)
  | _ + 1, _, h => h.2.bind fun _ hs => hs.elim WindowVisits.run fun hs => .done _ (.inr hs)

theorem KeepWindowsAndFinish_holds : KeepWindowsAndFinish := by
  intro rt S S0 Sw σ T pool wp cell sc msg m k kn ks kf kg kc entry hp hP hkn hks hkf hkg hkc hR hb hbc hSw hS h ho hI hz h4 h0
  exact (commit_visits hP hp hkn hks hkf hkg hkc hR hb hbc hSw hS rfl rfl h ho hI (sized_of_sizes hz h4) h0).mono fun _ hs =>
    hs.imp_left fun ⟨cx, pin, hx, hv⟩ => ⟨cx, pin, hx, windowVisits_of hv⟩

end

#guard_axioms windowVisits_of
#guard_axioms KeepWindowsAndFinish_holds

end Deployment.C5.Target
