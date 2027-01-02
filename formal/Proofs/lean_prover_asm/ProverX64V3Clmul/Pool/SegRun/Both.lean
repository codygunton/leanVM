module

public import ProverX64V3Clmul.Pool.SegRun.InlineOnce
import ProverAsm.Heavy

/-!
# The segments' site for each number of threads (x86-64)

`seg_both`: from the site's start (`2006`) with the pool set up, or with one thread, to a stop entry or the site's end (`2131`). With two threads or more it is
the dispatch (`seg_dispatch`, `cell_runs`), with one thread the segment worker's call (`seg_inline`, `cell_inline`). Both ends are the same (`SegOut`, `CellOut`),
and the claims' part is one premise for each: the confined walk of a claim and what the job shows of its bytes.
-/

namespace ProverX64V3Clmul.Pool.SegRun

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Execute.SegmentsRun (code)
open ProverX64V3Clmul.Pool.FinishCall

@[expose] public section

/-- **What the caller shows for the worker's call with one thread**: the C library's contracts, `Once::call`'s code, the slot of `__errno_location`, and the
worker's number none of the job's bytes. -/
structure AloneOk [Host] (F : SiteG) (rt : Runtime) (ko : Nat) (ids : Prop) (J : BitVec 64 → Prop) (O : OnceCell) : Prop where
  lib : LoneLib rt (F.tbs 0)
  once : NativeRustcX64.Placed ProverX64V3Clmul.Isa.OnceCall.code ko
  errno : ∀ q, InRange (gotAddr "__errno_location") 8 q → (F.d.get? q).isSome ∧ ¬ F.σ.own q ∧ ¬ stk F.R F.S q ∧ ¬ InRange F.it 1 q ∧ ¬ InRange O.a 4 q
  cell : F.cell = F.tbs 0 + addrOf workerIdDtpoffLabel
  num : ids → ∀ q, Num (F.tbs 0) q → ¬ J q

end

public section

variable [Host] {F : SiteG} {rt : Runtime} {k ko n : Nat} {J Rd Wr : BitVec 64 → Prop} {W : Claim → BitVec 64 → Prop} {O : OnceCell}
  {Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop} {N : Claim → Nat} {ids : Prop}

/-- **The segments' site.** `alone`: for one thread; `hrun`: the claims' confined walks and the job's bytes, at each memory with the job published;
`hrun1`: the same at the entry of the one claim. -/
theorem seg_both (hp : NativeRustcX64.Placed code k) (hbud : rt.budget ≤ F.Sd) (hd : DrainSpecMachine rt F.Sd F.cell F.off) (h : F.PassCtx rt)
    (hit : WordAt F.d F.it 1 0) (hwit : WordAt F.d (F.R + BitVec.ofNat 64 64) 8 F.it.toNat) (hn : WordAt F.d (F.R + BitVec.ofNat 64 72) 8 n)
    (hj : F.JobPreWide (cellJob n J Rd Wr W O)) (hn0 : 0 < n) (hhu : HoleUnmapped F.d) (hew : NoWrap (gotAddr "__errno_location") 8)
    (hnw : ids → ∀ w < F.T, NoWrap (F.tbs w + addrOf workerIdDtpoffLabel) 8) (alone : F.T = 1 → AloneOk F rt ko ids J O)
    {stop : MachineState → Prop} (hst : StopsOk stop) {own : Prop → MachineState → Prop} (hC : CauseStops own stop) (hrun : 2 ≤ F.T → ∀ e, Kept F.d e → SameOutside F.d e (InRange F.it 1) → ∀ m : MachineData, F.Pub (cellJob n J Rd Wr W O) 16 e m.dmem →
      rspOf m = F.R - 8#64 → reg m .rdi = F.p →
        (∀ short : Prop, ∃ N, @ClaimRunOnce (Host.because short) O rt F.Sd F.T F.tbs ids (F.jobOf (cellJob n J Rd Wr W O)) F.cell J (fun _ ↦ Rd) W Q N (fun st ↦ own short st ∨ stop st) m.dmem) ∧
          OnceUse F.T n J O (fun _ ↦ Rd) W Q m.dmem)
    (hrun1 : F.T = 1 → ∀ m, InlIn F k n m → ClaimRunOnce O rt F.Sd F.T F.tbs ids (F.jobOf (cellJob n J Rd Wr W O)) F.cell J (fun _ ↦ Rd) W Q N stop m.dmem ∧
      OnceUse F.T n J O (fun _ ↦ Rd) W Q m.dmem)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + 2006)) (hrsp : reg st.data .rsp = F.R) (hdf : st.data.df = false) (hmem : st.data.dmem = F.d) :
    Eventually (step1 Host.exe) (fun st' ↦ stop st' ∨ (st'.pc = Host.addrOf (k + 2131) ∧
      SegOut F rt (cellJob n J Rd Wr W O) (CellOut F n O Q) (reg st.data .rbx) st'.data)) st := by
  refine (seg_dispatch_in hp hbud h hit hwit hn hj hst (fun hT e h1 h2 ↦ cell_runs hd h hj hn0 hT hhu hew hnw hC (hrun hT e h1 h2)) hpc hrsp hdf hmem).bind fun st1 h1 ↦ ?_
  rcases h1 with h1 | ⟨hpc1, hT, hrsp1, hdf1, hbx1, hk1, hs1⟩ | ⟨h1, -, h2⟩
  · exact .done _ (.inl h1)
  swap
  · exact .done _ (.inr ⟨h1, h2⟩)
  have hT1 : F.T = 1 := by
    obtain ⟨_, _, -, -, -, -, h1⟩ := h.topo
    omega
  have A := alone hT1
  refine (seg_inline hp h hT hwit hn hj (fun m I ↦ cell_inline A.lib A.once h hT1 hj hn0 hhu hew A.errno (fun hi ↦ hnw hi 0 (by omega)) A.cell A.num (hrun1 hT1) I)
    hpc1 hrsp1 hdf1 hk1 hs1).mono fun _ h2 ↦ h2.imp_right fun h2 ↦ ⟨h2.1, hbx1 ▸ h2.2⟩

end

end ProverX64V3Clmul.Pool.SegRun

#guard_axioms ProverX64V3Clmul.Pool.SegRun.seg_both
