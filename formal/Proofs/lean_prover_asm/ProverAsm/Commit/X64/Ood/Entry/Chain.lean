module

public import ProverAsm.Commit.X64.Ood.Entry.CommitCode
public import ProverAsm.Commit.X64.Ood.Entry.FromDrop
import ProverAsm.Heavy

/-!
# From the end of `layout::build` to the end of `ood_sample`

`commit_chain`: from 2656 to 3748, `drop_commit` and then `commit_ood_code`. The premises on the state are all at 2656:

- `CommitPre … startLoc` and `OodStart`, which are also what `ood_sample` needs;
- the trace at `536(%rsp)`, its blocks live and apart, and `LendOff`: no block of the trace has a byte that the
  commitment speaks of;
- `LateIn`: what the code reads until 3267;
- `ImageSource`: the loaded image;
- the message is not at the null address (`witness_msgNe` gives it from the build's `Witness`).

So `KeepTls`, the narrow premise of `commit_keeping` at 3267, is proved from the state at 2656: `drop_commit` gives
`OodEntry` there, and `KeepTls.of_ood` takes it.

`ImageSource.still` carries the image: the code from 2656 to 3267 writes no byte of it, and no new block has one.
-/

namespace ProverAsm.Commit.X64.Ood.Entry

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime hiding digestBytes
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle (absorbTables)
open ProverAsm.Contract.Layout (TraceAt traceBlocks DropTraceSpec)
open ProverAsm.Contract.Transcript
open ProverAsm.Commit.X64.Absorb (CodePlaced)
open ProverAsm.Commit.X64.Keep (ImageAt ImageKept ImageSource RunOff commitCode CommitCode jobStack transformStack
  commitStack commit_fits stack_eqs)
open ProverAsm.Statement.TranscriptTier (VecHdr rootObserved duplexStack)
open ProverAsm.Transcript.X64Tier.SampleVec (frameSize)
open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile

set_option Elab.async false

public section

/-! ## The image across a quiet piece -/

section
variable [Kraken.Labels] {S : Nat} {σ σ' : RtState} {T : Nat} {cell : BitVec 64} {sc : Scratches}
  {m m' : MachineData} {bs : List (BitVec 64 × Nat)} {r : BitVec 64 × Nat}

/-- **A mapped region of the image is left alone**: it is off the stack, the frame, the runtime's memory and the live
blocks. -/
theorem _root_.ProverAsm.Commit.X64.Keep.RunOff.quieted (h : RunOff S σ T sc m r)
    (hstk : StackOk m S) (h8 : 8 ≤ (rspOf m).toNat) (hnw : NoWrap (rspOf m) 2888) (hb : ∀ b ∈ bs, b ∈ σ.live)
    (hm : Mapped m.dmem r.1 r.2) {q : BitVec 64} (hq : InRange r.1 r.2 q) : Quieted S σ m bs q := by
  obtain ⟨h1, h2⟩ := h.stack q hq
  refine ⟨⟨BarFix.mapped hm hq, (h.heap q hq).1⟩, fun ⟨b, hbs, hin⟩ => (h.heap q hq).2 b (hb b hbs) hin, fun hx => ?_,
    h2⟩
  have hS := hstk.1
  have e1 := Fragment.sub_toNat (x := rspOf m) (n := S) hS
  have e2 := Fragment.fragBase_toNat (m := m) h8
  unfold NoWrap at hnw
  unfold scratchRet at hx
  rw [inRange_iff (by omega)] at hx
  unfold scratch at h1
  rw [inRange_iff (by omega)] at h1
  unfold Fragment.InFrag at h2
  rw [inRange_iff (by omega)] at h2
  omega

/-- The separations of a region after the piece. -/
theorem _root_.ProverAsm.Commit.X64.Keep.RunOff.still (h : RunOff S σ T sc m r)
    (hs : Still S σ m bs σ' m') (hr : rspOf m' = rspOf m)
    (hq : ∀ q, InRange r.1 r.2 q → Quieted S σ m bs q) : RunOff S σ' T sc m' r where
  stack q hin := by
    have := h.stack q hin
    unfold scratch Fragment.InFrag Fragment.fragBase at this ⊢
    rwa [hr]
  heap q hin := ⟨(hs.safe q (hq q hin)).2, fun b hb hx => (h.heap q hin).2 b (hs.live q (hq q hin) b hb hx) hx⟩
  tls := h.tls

/-- **The loaded image across a quiet piece.** The blocks `bs`, which the piece may free, are live at its start. -/
theorem _root_.ProverAsm.Commit.X64.Keep.ImageSource.still (h : ImageSource S σ T cell sc m)
    (hs : Still S σ m bs σ' m') (hstk : StackOk m S)
    (h8 : 8 ≤ (rspOf m).toNat) (hnw : NoWrap (rspOf m) 2888) (hb : ∀ b ∈ bs, b ∈ σ.live)
    (hslot : ClaimOnceVtableAt m.dmem) (hr : rspOf m' = rspOf m) : ImageSource S σ' T cell sc m' := by
  have hq : ∀ {r : BitVec 64 × Nat}, RunOff S σ T sc m r → Mapped m.dmem r.1 r.2 → ∀ q, InRange r.1 r.2 q →
      Quieted S σ m bs q := fun h hm _ hin => h.quieted hstk h8 hnw hb hm hin
  have htab : ∀ t ∈ absorbTables, t.1 ≠ ProverAsm.Statement.Keccak.rcLabel →
      Mapped m.dmem (Kraken.label! t.1).toBitVec t.2.length := fun t ht hl i hi => by
    rw [(h.link.tab t ht hl).1.1 i hi]
    rfl
  have hjt : Mapped m.dmem (addrOf ".LJTI627_0") 16 := fun i hi => by
    obtain ⟨v, ⟨hm, -⟩, -⟩ := h.link.runJt.2 (i / 4) (show i / 4 < 4 by omega)
    have := hm (i % 4) (Nat.mod_lt _ (by decide))
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.div_add_mod] at this
  exact ⟨h.link.of_kept (fun t ht hl q hin => hs.get q (hq (h.run.tab t ht hl) (htab t ht hl) q hin))
      (fun hT q hin => hs.get q (hq (h.run.errnoOne hT) (h.link.errnoOne hT).1 q hin))
      (fun q hin => hs.get q (hq h.run.index h.link.index.1 q hin))
      (fun q hin => hs.get q (hq h.run.runJt hjt q hin)),
    { h.run with
      tab := fun t ht hl => (h.run.tab t ht hl).still hs hr (hq (h.run.tab t ht hl) (htab t ht hl))
      slot := h.run.slot.still hs hr (hq h.run.slot hslot.1.1)
      errnoOne := fun hT => (h.run.errnoOne hT).still hs hr (hq (h.run.errnoOne hT) (h.link.errnoOne hT).1)
      index := h.run.index.still hs hr (hq h.run.index h.link.index.1)
      runJt := h.run.runJt.still hs hr (hq h.run.runJt hjt) }⟩

end

/-! ## The chain -/

section
variable [Host] {rt : Runtime} {S0 Sw Sd S : Nat} {σ : RtState} {T : Nat} {pool wp cell tb : BitVec 64} {off : Nat}
  {sc : Scratches} {msg : List K} {m : MachineData} {k : Nat} {iv pi : Digest256} {p w : BitVec 64} {len : Nat}

/-- **From 2656 to 3748**: the drop of the trace, the start of the transcript, `commit_keeping` and `ood_sample`, or a
stop. `m3` is the state at 3267, where the commitment starts, with the runtime at `σ3`; the sizes that the transcript
announces are the frame's words at 2656. -/
theorem commit_chain (hP : CodePlaced commitCode)
    (hp : NativeRustcX64.Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k)
    (hR : RuntimeContracts rt S0 Sw tb cell off) (hbc : BcmpSpecDf S0) (hdrop : DropTraceSpec rt Sd)
    (hSw : jobStack S0 ≤ Sw) (hS : commitStack S0 ≤ S) (hSd : Sd + 8 ≤ S) (htb : sc.tbs 0 = tb) (hoff : sc.off = off)
    (h : CommitPre rt S σ T pool wp cell sc startLoc msg m) (e : OodStart S σ T pool wp cell sc msg m)
    (htr : ∃ tr bc n, TraceAt m.dmem (frameAt m 536) tr bc n)
    (hreg : Regions σ m S ((frameAt m 536, 224) :: traceBlocks m.dmem (frameAt m 536)))
    (hb : LendOff σ S T pool wp cell sc msg (traceBlocks m.dmem (frameAt m 536)) m)
    (hl : LateIn S σ (traceBlocks m.dmem (frameAt m 536)) iv pi p len w m) (hI : ImageSource S σ T cell sc m)
    (hmsg : proveCommitLoc.msg m ≠ 0) :
    let sponge := announced (ProverAsm.Statement.Transcript.seeded iv pi) (sizesOf m)
    let proof := announcedBytes (sizesOf m)
    Eventually (step1 Host.exe) (fun s => (s.pc = Host.addrOf (k + 3748) ∧ ∃ σ3 m3 pv,
      Still S σ m (traceBlocks m.dmem (frameAt m 536)) σ3 m3 ∧ rspOf m3 = rspOf m ∧
      proveCommitLoc.msg m3 = proveCommitLoc.msg m ∧ CommitPre rt S σ3 T pool wp cell sc proveCommitLoc msg m3 ∧
      OodEntry S σ3 T pool wp cell sc msg sponge proof pv 8 m3 ∧ ∃ σ' lines buf cap m4,
        OodPre rt S σ' T pool wp cell { sc with lines := lines } proveOodLoc (rootObserved sponge (commitRoot m3 msg))
          (proof ++ digestBytes (commitRoot m3 msg)) buf cap msg m4 ∧
        OodPost rt S σ' T pool wp cell { sc with lines := lines } proveOodLoc (rootObserved sponge (commitRoot m3 msg))
          (proof ++ digestBytes (commitRoot m3 msg)) buf cap msg m4 s.data) ∨ AtStop s)
      ⟨m, Host.addrOf (k + 2656)⟩ := by
  have hC := CommitCode.of_placed hP
  obtain ⟨_, hpx⟩ := hC.duplex
  obtain ⟨_, hpg⟩ := hC.reserveBytes
  obtain ⟨_, hph⟩ := hC.finishGrowBytes
  have hRC := hR
  obtain ⟨⟨⟨hbud, -⟩, -, -, -, -, -, hmal, -, hrea, -⟩, -⟩ := hRC
  obtain ⟨-, -, -, he⟩ := commit_fits hbud hSw hS
  have hd1 := he.sample
  have hd2 := he.ood
  have hf : frameSize = 112 := rfl
  obtain ⟨-, -, -, hn⟩ := stack_eqs S0
  refine (drop_commit hp hpx hpg hph hmal hrea hdrop hSd (by omega) (by omega) h e htr hreg hb hl).bind fun s hs => ?_
  rcases hs with ⟨hpc, σ1, m1, σ3, pv, hrsp, -, hmsg3, hst, hq, hc, ho⟩ | hs
  swap
  · exact .done _ (.inr hs)
  obtain ⟨m3, pc⟩ := s
  obtain rfl : pc = _ := hpc
  dsimp only at hmsg3 hst hq hc ho
  have hr : rspOf m3 = rspOf m := hq.post.rsp.trans hrsp
  have hI3 := hI.still hst h.2.2.2.1.1 e.frame.1 e.frame.2.1 hb.live h.2.2.2.2.2.2.2.2.1 hr
  exact (commit_ood_code hP hp hR hSw hS htb hoff hc ho hI3 (hmsg3 ▸ hmsg) hbc).mono fun _ hs =>
    hs.imp_left fun ⟨hpc, hq⟩ => ⟨hpc, σ3, m3, pv, hst, hr, hmsg3, hc, ho, hq⟩

end

end

#guard_axioms ProverAsm.Commit.X64.Keep.ImageSource.still
#guard_axioms commit_chain

end ProverAsm.Commit.X64.Ood.Entry
