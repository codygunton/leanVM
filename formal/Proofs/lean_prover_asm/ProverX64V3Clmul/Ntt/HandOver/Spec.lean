module

public import ProverX64V3Clmul.Ntt.HandOver.Loop
public import ProverX64V3Clmul.Ntt.HandOver.Claim
public import ProverX64V3Clmul.Ntt.HandOver.Ends
public import ProverAsm.Heavy

/-!
# `hand_over`'s task closure on x86-64

**`handOver_spec`**: the closure (`TwiddlesAdditiveNttF64Closure0.code`, `handOverVtableLabel`'s
trampoline), placed anywhere in the program, meets its contract (`HandOverSpec`), the sink's contract
read as `SinkSpecR` (`sinkSpecR_of_sinkSpec`). From the entry: the pushes (`wEntry`, `entry_step`) to
the head of the claim's first task, the task loop (`loop`, at the closure's site `site`) to its exit,
the pops and the return (`wExit`, `exit_step`), and from the closure's return (`Final`) the
trampoline's postcondition (`post_of_final`): memory the sink's calls' effects up to `Same` but for
the claim's frame (`ClaimPost`), the runtime's step (`RtStep`, the workers' scratches kept), the
job's heap in place (`JobHeap`) and gaining only blocks the claim allocated (`HeapOld`), each block it
leaves newly live in the heap or a line and the heap dropping none (`LiveInHeap`).
-/

namespace ProverX64V3Clmul.Ntt.HandOver

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.TransformJobs LeanVM.Parameters
open ProverX64V3Clmul.Ntt.TwiddlesAdditiveNttF64Closure0 (code)

@[expose] public section

namespace CCtx

variable (x : CCtx)

/-- The pushed registers in the frame: RBX, R14, R15 at `F + 8` to `F + 24`. -/
def Pushed (d : DataMem) : Prop := PushedAt x.F (reg x.m0) d

end CCtx

/-- **After the closure's return**: the calls' effects up to `Same` but for the claim's frame, the
callee-saved registers and the mapped memory but the runtime's (`RtMem`) kept, the direction flag clear, the kept bytes the
entry's. -/
structure Final [Kraken.Labels] (x : CCtx) (m : MachineData) : Prop where
  acc : ∃ G σ, Acc x.rt (scratch x.m0 x.S) x.σ0 x.T x.lines x.lines x.m0 x.j x.J x.H G σ m.dmem (x.y.E x.c.stop)
  saved : SavedOff (RtMem x.σ0 x.T x.lines x.m0.dmem) x.m0 m
  df : m.df = false
  keep : ∀ p, x.y.Keep p → m.dmem.get? p = x.m0.dmem.get? p

end

public section

section
variable [Host] {Stp : MachineState → Prop} {x : CCtx} {k : Nat}

namespace CCtx.Ok
variable (h : x.Ok)
include h

omit [Host] h in
theorem F_add32 : rspOf x.m0 = x.F + 32#64 := by
  show _ = rspOf x.m0 - 32#64 + 32#64
  rw [BitVec.sub_add_cancel]

end CCtx.Ok

/-- **The exit**: the pops and the closure's return. -/
theorem exit_step (h : x.Ok) (hp : Placed code k) {mf : DataMem} (hpush : x.Pushed mf)
    (hret : ∀ j < 8, mf.get? (rspOf x.m0 + BitVec.ofNat 64 j) = x.m0.dmem.get? (rspOf x.m0 + BitVec.ofNat 64 j))
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + 64)) (he : Exit (x.loopCtx mf) st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ Stp st' ∨
      (st'.pc = retOf x.m0 ∧ rspOf st'.data = rspOf x.m0 + 8#64 ∧ Final x st'.data)) st := by
  have hl := h.loop mf
  have hFn := hl.frNw
  have hrsp := h.rsp_lt; have hS := h.S_le; have hFt := h.F_toNat; have hss := h.ss
  obtain ⟨⟨G, σ, acc⟩, ersp, hsv, hfr, hkeep, hwr, hdf⟩ := he
  have hfr : ∀ i, 8 ≤ i → i < 40 → st.data.dmem.get? (x.F + BitVec.ofNat 64 i) = mf.get? (x.F + BitVec.ofNat 64 i) :=
    hfr
  have hj : ∀ j, rspOf x.m0 + BitVec.ofNat 64 j = x.F + BitVec.ofNat 64 (32 + j) := fun j ↦ by
    rw [CCtx.Ok.F_add32]; exact Sym.addr_add x.F 32 j
  refine (exit_walk (Rd := fun _ ↦ True) (Wr := fun _ ↦ True) (fun _ _ h ↦ Kraken.Effects.AllAcc.step1 h) hp
    CCtx.Ok.F_add32 hFn (fun i hi ↦ acc.kept _ (hl.frSafe i hi).not_rtMem (hl.frSafe i hi).2.2.1) hpc ersp hsv
    (hpush.of_agree fun i h1 h2 ↦ hfr i h1 (by omega))
    (fun j h8 ↦ by rw [hj, hfr (32 + j) (by omega) (by omega), ← hj]; exact hret j h8)
    (fun _ _ ↦ trivial) fun _ _ ↦ trivial).mono fun st4 ⟨h1, h2, h3, h4, h5⟩ ↦ .inr ⟨h1, h2, ⟨⟨G, σ, ?_⟩,
      ⟨h3, ?_⟩, h5.trans hdf, fun p hp' ↦ ?_⟩⟩
  · rw [h4]; exact acc
  · rw [h4]; exact acc.kept
  · rw [h4]; exact hkeep p hp'

/-- **The entry**: the pushes, then the claim's tasks, then the exit. -/
theorem entry_step (h : x.Ok) (hsink : SinkSpecR Stp x.rt x.Ss x.s x.j x.J x.H)
    (hz : x.chunk = 0 → ∀ st, AtStop st → Stp st) (hp : Placed code k) :
    Eventually (step1 Host.exe) (fun st' ↦ Stp st' ∨
      (st'.pc = retOf x.m0 ∧ rspOf st'.data = rspOf x.m0 + 8#64 ∧ Final x st'.data)) ⟨x.m0, Host.addrOf (k + 0)⟩ := by
  have hs : (reg x.m0 .rsi).toNat = x.c.start := h.pre.2.1
  have he : (reg x.m0 .rdx).toNat = x.c.stop := h.pre.2.2.1
  have hlt := h.claim.1
  have hF := (h.loop x.m0.dmem).frNw
  have hmem : (x.env, 8) ∈ x.rs := List.mem_cons_self
  refine (entry_walk (Rd := fun _ ↦ True) (Wr := fun _ ↦ True) (fun _ _ h ↦ Kraken.Effects.AllAcc.step1 h) hp
    (env := x.env) (e := x.e) CCtx.Ok.F_add32 hF (fun i hi ↦ (h.stack_safe (h.frame_stack hi)).2.2.1)
    ((h.loop x.m0.dmem).rs_mapped_at (fun _ _ hp ↦ hp) hmem) (h.nw _ hmem)
    (fun i hi hin ↦ h.stackJ _ (h.frame_stack hi) (.inl ⟨(x.env, 8), hmem, hin⟩)) h.pre.1 h.inv.1.1 (by omega)
    (fun _ _ ↦ trivial) (fun _ _ ↦ trivial) fun _ _ ↦ trivial).bind
    fun st1 ⟨hpc1, hrsp1, hr14, hrbx, hr15, hregs, hpush, hsame1, hk1, hdf1⟩ ↦ ?_
  · -- The first task's head.
    have hl := h.loop st1.data.dmem
    have hFt := h.F_toNat; have := h.S_le; have := h.ss; have := h.rsp_lt
    have hsame : SameOutside x.m0.dmem st1.data.dmem (scratch x.m0 x.S) := fun p hp' ↦
      hsame1 p fun ⟨h1, h2⟩ ↦ hp' (by rw [h.scratch_iff]; omega)
    obtain ⟨acc, -⟩ := acc_stack (Stk := scratch x.m0 x.S) (T := x.T) (lines := x.lines) (J := x.J)
      (acc_start h.seq.refl h.rtAt hl.heapLive fun i hi hpos ↦ (hl.tls i hi).2.1 hpos) h.heapReads hl.stkSafe hl.stkGot hsame hk1
    have hE : (x.loopCtx st1.data.dmem).E x.c.start = x.m0.dmem := by simp [Ctx.E, CCtx.loopCtx]
    have hret : ∀ j < 8, st1.data.dmem.get? (rspOf x.m0 + BitVec.ofNat 64 j) =
        x.m0.dmem.get? (rspOf x.m0 + BitVec.ofNat 64 j) := fun j hj ↦ hsame _ fun hsc ↦ by
      rw [h.scratch_iff, toNat_add_ofNat _ _ (by omega)] at hsc
      omega
    have hd : Head (x.loopCtx st1.data.dmem) (fun p ↦ False ∨ scratch x.m0 x.S p) x.σ0 x.c.start
        st1.data := by
      refine ⟨Nat.le_refl _, hlt, ?_, ?_, hr15, hrsp1, hregs, fun _ _ _ ↦ rfl,
        fun p hp' ↦ hsame p (hl.keep_not_stk hp'), fun p hp' ↦ hsame p fun hs' ↦ hp' (.inl hs'),
        by rw [hE]; exact acc, hdf1.trans h.df⟩
      · refine hr14.trans ?_; rw [← hs, ofNat_toNat']
      · refine hrbx.trans ?_; show reg x.m0 .rdx = BitVec.ofNat 64 x.c.stop; rw [← he, ofNat_toNat']
    refine (loop hl hsink hz hoCode hp _ x.c.start _ _ st1 (Nat.le_refl _) hd hpc1 hl.readyE_start).bind
      fun st2 h2 ↦ ?_
    rcases h2 with hs2 | ⟨hpc2, hx⟩
    · exact .done _ (.inl hs2)
    · exact exit_step h hp hpush hret hpc2 hx

/-- **The closure's return**: the trampoline's postcondition. -/
theorem post_of_final (h : x.Ok) {m' : MachineData} (hf : Final x m') :
    ∃ σ' lines', ClaimPost x.S (loopEff x.body) x.j.Same x.σ0 σ' x.T x.lines lines' x.c x.m0 m' ∧
      RtStep x.rt x.T x.tbs x.off x.σ0 x.lines σ' lines' x.m0 m' ∧
      JobHeap σ' x.T x.tbs x.off lines' x.H m'.dmem ∧ HeapOld x.H x.σ0 x.T x.lines lines' x.m0 m' ∧
      LiveInHeap x.T x.H x.σ0 x.lines σ' lines' x.m0 m' := by
  obtain ⟨⟨G, σ', acc⟩, hsaved, hdf, hkeep⟩ := hf
  obtain ⟨hrel, hst, hheap, hold, hnl, hmono⟩ := (h.loop x.m0.dmem).exit_post (mm := m') acc hkeep
  exact ⟨σ', x.lines, ⟨hrel, hsaved, hdf, acc.hole⟩, hst, hheap, fun b hb ↦ (hold b hb).imp_right .inl, hnl,
    hmono⟩

end

/-- The trampoline `handOverVtableLabel`'s vtable holds: the closure. -/
theorem vtEntry_eq [Kraken.Labels] : vtEntry handOverVtableLabel = Kraken.label!
    "_RNCINvCsbEINLP2WzYj_8parallel8for_eachNCINvB4_19for_each_chunks_mutNtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field6gf2_643F64Kj1_NCINvB4_10chunks_mutB13_NCNvMs_NtNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul3ntt6encodeNtNtB2C_8twiddles14AdditiveNttF649hand_over0E0E0E0B2E_" := by
  unfold vtEntry
  congr 1

variable [Host] {k : Nat}

/-- **`hand_over`'s task closure meets its contract.** -/
theorem handOver_spec (hp : Placed code k) {rt : Runtime} {S Ss : Nat} {cell : BitVec 64}
    {tbs : Nat → BitVec 64} {off : Nat} :
    HandOverSpec rt S Ss cell tbs off := by
  intro T numNtts firstRow held lr env e clp hs view w pf pl s j J H _ hlr hdh hdf hfh hss hnw hrsJ hsink hsteps
    hcomp hA hHR _ _ c hc σ lines m hpre
  let x : CCtx := { toHoArgs := ⟨rt, Ss, T, tbs, off, numNtts, firstRow, held, lr, env, e, clp, hs, view, w, pf,
    pl, s, j, J, H⟩, S := S, cell := cell, c := c, σ0 := σ, lines := lines, m0 := m }
  have hrsJ' : ∀ p, InRegions x.rs p → ¬ J p := hrsJ
  have hseq : SinkSeq j J H (InRange w (8 * (held * numNtts))) :=
    SinkSeq.of_composes hcomp hHR (fun p hp ↦ hrsJ' p ⟨winRegion x.w x.numNtts x.held, by simp [HoArgs.rs], hp⟩)
      fun p hp ha ↦ hA p ha hp
  have h : CCtx.Ok x := CCtx.Ok.mk hlr hdh hdf hfh hss hnw hrsJ hsteps hseq hHR hc
    hpre.1.1 hpre.1.2.1 hpre.1.2.2.1 hpre.1.2.2.2.1 hpre.1.2.2.2.2 hpre.2
  show Eventually (step1 Host.exe) _ { data := m, pc := vtEntry handOverVtableLabel }
  rw [vtEntry_eq, hp.label code_0]
  refine (entry_step h (sinkSpecR_of_sinkSpec hsink) (fun _ _ hs ↦ hs) hp).mono fun _ h' ↦ ?_
  rcases h' with hs | ⟨hpc, hrsp, hf⟩
  · exact .inr hs
  · obtain ⟨σ', lines', h1, h2, h3, h4, -⟩ := post_of_final h hf
    exact .inl ⟨hpc, hrsp, σ', lines', h1, h2, h3, h4⟩

end

#guard_axioms handOver_spec

end ProverX64V3Clmul.Ntt.HandOver
