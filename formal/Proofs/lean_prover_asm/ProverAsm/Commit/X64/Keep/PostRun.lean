module

public import ProverAsm.Commit.X64.Keep.Post
public import ProverAsm.Commit.X64.Keep.Finish
import ProverAsm.Heavy

/-!
# `commit_keeping` after its windows

`post_run`: from the windows' two exits
  (`cFr`, the plan keeps nothing; `cC`, the window copied) to 3673. The callees are
`free`, `memcpy` and `MerkleBuilder::finish`. Only `finish` allocates, so the runtime changes once, from `rt` to
  `rt'`, and
the run stops only where `finish`'s contract does (`Stp`). With `FinishSpecHIn` at a failed allocation
  (`finishSpecHIn_of`)
the run stops only if there is no room for the nodes `finish` keeps (`finBytes`).
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle ProverAsm.Contract.Commit.Room LeanVM.Parameters
open ProverX64V3Clmul.Prove.CpuProveExecution

@[expose] public section

section
variable [Host] {k : Nat} {rt rt' : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {msg : List K} {m0 : MachineData} {J : JRel}

/-- **From the windows' exits to 3673**: `CommitEnd` at the runtime `rt'`, with `E` of the direction flag, or `finish`'s
stop (`Stp`). -/
theorem post_run {E : Bool → Prop} {Stp : MachineState → Prop} (hw : Weaker rt rt') (hp : Placed code k)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) {lanes Sf Sm Sx : Nat}
    (hSf : Sf + 8 ≤ S) (hfree : FreeSpec rt Sf) (hSm : Sm + 8 ≤ S) (hmc : MemcpySpec rt Sm) (hSx : Sx + 8 ≤ S)
    (hfin : FinishSpecHIn Stp rt rt' Sx lanes (finBytes m0) E) (hJF : JFrame σ0 T sc m0 J)
    (hJE : JFree rt Sf σ0 T sc m0 J) (hJX : JFinish σ0 T sc lanes m0 msg J)
    (hJH : ∀ os i σ lines d, J os i σ lines d → HoleKept m0 d) {st : MachineState}
    (hs : (∃ g, At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) cFr (PFr rt σ0 T pool wp cell sc m0 J) g st
        (relK σ0 T sc m0)) ∨
      ∃ g, At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) cC (PC rt σ0 T pool wp cell sc m0 msg J) g st
        (relK σ0 T sc m0)) :
    Eventually (step1 Host.exe) (fun s => (s.pc = Host.addrOf (k + 3673) ∧
      CommitEnd rt' S σ0 T pool wp cell sc msg m0 s.data ∧ E s.data.df) ∨ Stp s) st := by
  have hS : 8 ≤ S := by omega
  have h' := commitPre_weak hw h
  rcases hs with ⟨_, hFr⟩ | ⟨_, hC⟩
  · refine (cFr_step hp h hSf hfree hJF hJE hFr).bind fun s ⟨_, hF⟩ => ?_
    refine (cF_step hp h hSm hmc hJF hF).bind fun s ⟨_, hC2⟩ => ?_
    refine (cC2_stepF hw hp h hSx hfin hJF hJX hJH hC2).bind fun s hs => hs.elim (fun ⟨_, hX⟩ => ?_)
      fun hs => .done _ (.inr hs)
    exact (cX2_step hp h' hS hX).bind fun s ⟨_, hY⟩ => (cY2_step hp h' hS hY).mono fun _ => .inl
  · refine (cC_stepF hw hp h hSx hfin hJF hJX hJH hC).bind fun s hs => hs.elim (fun ⟨_, hX⟩ => ?_)
      fun hs => .done _ (.inr hs)
    exact (cX_step hp h' hS hX).bind fun s ⟨_, hY⟩ => (cY_step hp h' hS hY).mono fun _ => .inl

end

#guard_axioms post_run

end

end ProverAsm.Commit.X64.Keep
