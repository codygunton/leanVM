module

public import ProverAsm.Commit.X64.Ood.Entry.FromDrop
import ProverAsm.Heavy

/-!
# From the return of the trace's drop (2658) to the commitment

`drop_commit` starts at 2656, before the call that drops the trace. **`return_commit`** starts after it, where the runtime has the trace's blocks already, and goes to 3267, where
`commit_keeping` starts, with the preconditions `CommitPre … proveCommitLoc` and `OodEntry`.

The premises on the state are those of `drop_commit` without the trace: `CommitPre … startLoc`, `OodStart` and `LateIn`.
-/

namespace ProverAsm.Commit.X64.Ood.Entry

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Transcript
open ProverAsm.Layout.X64.Committed (size_spec)
open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol LeanVM.Protocol.Compile

set_option Elab.async false

public section

variable [Host] {rt : Runtime} {S Sr : Nat} {σ : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches} {msg : List K} {m : MachineData} {k : Nat} {iv pi : Digest256}
  {p w : BitVec 64} {len : Nat} {bs : List (BitVec 64 × Nat)}

/-- **From 2658 to the commitment**: `Witness::committed_size` and the start of the transcript, or the stop of a failed allocation. The announced sizes are the frame's words at 2658.
`Still`: what the code between the two states leaves alone. The last clause with it: where the proof's block comes from. -/
theorem return_commit (hp : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k) {kd kr kf : Nat} (hd : Placed ProverX64V3Clmul.Transcript.FiatShamirStateDuplex.code kd)
    (hr : Placed ProverX64V3Clmul.Runtime.ReserveFiatShamir.code kr) (hf : Placed ProverX64V3Clmul.Runtime.FinishGrowFiatShamir.code kf) (hmal : MallocSpec rt Sr)
    (hre : ReallocSpec rt Sr) (hSx : ProverAsm.Statement.TranscriptTier.duplexStack + 16 ≤ S) (hSr : Sr + 96 ≤ S)
    (h : CommitPre rt S σ T pool wp cell sc startLoc msg m) (e : OodStart S σ T pool wp cell sc msg m) (hl : LateIn S σ bs iv pi p len w m) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = Host.addrOf (k + 3267) ∧ ∃ σ' pv,
      rspOf st.data = rspOf m ∧ proveCommitLoc.msg st.data = proveCommitLoc.msg m ∧
      (Still S σ m [] σ' st.data ∧ ∀ q, InRegions (pv.block 1) q → Lent σ m [] q) ∧
      CommitPre rt S σ' T pool wp cell sc proveCommitLoc msg st.data ∧
      OodEntry S σ' T pool wp cell sc msg (announced (ProverAsm.Statement.Transcript.seeded iv pi) (sizesOf m)) (announcedBytes (sizesOf m)) pv 8 st.data) ∨ AllocStop st)
      ⟨m, Host.addrOf (k + 2658)⟩ := by
  have hS : 8 ≤ S := by omega
  have hRt := h.2.2.2.1
  have hstk := hRt.1
  refine Eventually.bind (size_spec hp hl.size) ?_
  rintro ⟨m2, pc2⟩ ⟨hpc2, hK, h9⟩
  obtain rfl : pc2 = _ := hpc2
  dsimp only at hK h9
  have a := quiet_of_size hRt hS e.frame hK
  have hso : SlotsOk [(192, 32)] := by constructor <;> decide
  have h2 : CommitPre rt S σ T pool wp cell sc startLoc msg m2 :=
    commitPre_quiet a hso hS (L' := frameLive) h e (hK.df.trans h.1) (frameLive_quiet a hso hstk hS e.frame h.2.2.2.2.2.1)
  have e2 := oodStart_quiet a hso hS h e
  have hsz := sizesOf_quiet a hso.1 hstk hS e.frame (by decide)
  have hrsp : rspOf m2 = rspOf m := hK.rsp
  have hbp : reg m2 .rbp = reg m .rbp := hK.saved.1 .rbp rfl
  have hiv : ivAddr m2 = ivAddr m := by show reg m2 .rbp + _ = reg m .rbp + _; rw [hbp]
  have hfar : ∀ {x : BitVec 64} {b : List UInt8}, NoWrap x b.length → Apart x b.length (rspOf m - BitVec.ofNat 64 S) (S + 2888) → BytesAt m.dmem x b → BytesAt m2.dmem x b :=
    fun hn ha hb i hi ↦ by
      refine (hK.far hl.size hn ?_ hi).trans (hb i hi)
      have h3 := Fragment.sub_toNat hstk.1
      have h4 := hstk.1
      unfold Apart at ha ⊢
      omega
  have hPF := proveFrame_of h2 e2
  have hi : InitPre S iv pi m2 := by
    refine ⟨h2.1, h2.2.1, h2.2.2.2.1.1, hPF.noWrap, hPF.frame, hPF.rc, ?_, ?_, fun r hr ↦ ?_, fun r hr ↦ ?_⟩
    · rw [hiv]
      refine hfar ?_ ?_ hl.iv
      · rw [ProverAsm.Commit.X64.Finish.length_digestBytes]
        exact hl.noWrap _ List.mem_cons_self
      · rw [ProverAsm.Commit.X64.Finish.length_digestBytes]
        exact hl.apart _ List.mem_cons_self
    · rw [h9]
      refine hfar ?_ ?_ hl.pi
      · rw [piBytes_len]
        exact hl.noWrap _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · rw [piBytes_len]
        exact hl.apart _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact hPF.rcNoWrap
      · rw [hiv, h9] at hr
        exact hl.noWrap r hr
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact hPF.rcApart
      · rw [hiv, h9] at hr
        rw [hrsp]
        exact hl.apart r hr
  refine (start_commit hp hd hr hf hmal hre hSx hSr hi h2 e2).mono fun st hs ↦ hs.imp_left ?_
  rintro ⟨hpc, σ', pv, hq, hc, ho⟩
  rw [hsz] at ho
  have hw : frameWord st.data 1832 = frameWord m 1832 :=
    ((quiet_of_start hq).words start_slots h2.2.2.2.1.1 hS e2.frame 1832 (by decide)).trans (a.words hso hstk hS e.frame 1832 (by decide))
  have hst1 := a.still hso.1 e.frame.2.1 e.frame.1
  have hst := hst1.trans hrsp ((quiet_of_start hq).still start_slots.1 e2.frame.2.1 e2.frame.1)
  exact ⟨hpc, σ', pv, hq.post.rsp.trans hrsp, congrArg (BitVec.ofNat 64) hw,
    ⟨hst, fun q ⟨b, hb, hin⟩ ↦ ((quiet_of_start hq).block b hb q hin).elim (hst1.own q) (hst1.gone q)⟩, hc, ho⟩

end

#guard_axioms return_commit

end ProverAsm.Commit.X64.Ood.Entry
