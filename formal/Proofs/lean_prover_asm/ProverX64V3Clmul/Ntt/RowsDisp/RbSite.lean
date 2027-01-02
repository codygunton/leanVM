module

public import ProverX64V3Clmul.Ntt.RowsDisp.JobBytes
public import ProverX64V3Clmul.Ntt.RowsDisp.LoneRec
public import ProverX64V3Clmul.Ntt.RowsDisp.RbWords
public import ProverX64V3Clmul.Ntt.RowsDisp.Quiet
public import ProverX64V3Clmul.Ntt.RowsDisp.BrSite
public import ProverX64V3Clmul.Ntt.Rebuild.Job
import ProverAsm.Heavy

/-!
# A dispatch of `rows`: `Rebuild::run`'s job

`RbJob` states the job at the base: its words, its shape, where its bytes are, the places of its code. `DrainEntry.rbAt`
gives the closure's site (`Rebuild.RbAt`) at each legal place of the claims' stacks, and `RbJob.lone` the site at the
closure's entry in this thread.
-/

namespace ProverX64V3Clmul.Ntt.RowsDisp

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Ntt.Rebuild (RbArgs RbAt)

set_option Elab.async false

@[expose] public section

/-- The output of the job: the rows built. -/
def _root_.ProverX64V3Clmul.Ntt.Rebuild.RbArgs.Out (x : RbArgs) (q : BitVec 64) : Prop :=
  InRange x.out (8 * (x.outRows * x.n)) q

/-- **`Rebuild::run`'s job at the base**, `kb`, `ka`, `kf`, `kr`, `kl` the places of the closure, of
`do_reserve_and_handle`, of `finish_grow`, of `register` and of `Stage::fill`, `N0` the stack of `run_layers`. -/
structure RbJob [Host] (X : PubSite) (c : Call) (x : RbArgs) (kb ka kf kr kl N0 : Nat) : Prop where
  code : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure02.code kb
  reserve : NativeRustcX64.Placed ProverX64V3Clmul.Std.AllocGlobal2.code ka
  grow : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf
  register : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.Register.code kr
  fill : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.StageFill.code kl
  layers : ProverAsm.Commit.X64.RunLayers.Wide.RunLayersLive N0
  entry : Kraken.label! X.tramp = Host.addrOf (kb + 0)
  data : x.env = c.fr X.env
  cnt : 2 ^ x.ls / 8 = c.n
  shape : x.Shape
  nw : ∀ r ∈ x.rs, NoWrap r.1 r.2
  aligned : ∀ t ∈ runLayersTables, (addrOf t.1).toNat % tableAlign t.1 = 0
  words : x.Words c.m0.dmem
  reads : ∀ q, InRegions x.rs q → c.Reads X x.Out q
  outNw : NoWrap x.out (8 * (x.outRows * x.n))
  outAl : x.out.toNat % 8 = 0
  tls : TlsIndexAt c.m0.dmem (addrOf scratchTlsIndexLabel)
  dtp : ScratchDtpoff c.sc.off
  cxa : (Kraken.label! "__cxa_thread_atexit_impl").toBitVec ≠ 0
  small : x.need < 2 ^ 55

end

public section

section
variable [Host] {k S kb ka kf kr kl N0 : Nat} {X : PubSite} {c : Call} {x : RbArgs} {σ : RtState}
  {ls : Nat → BitVec 64 × Nat} {m0 m e : MachineData} {o : MachineState}

/-- **The closure's site at `drain`'s entry**, at each legal place of the claims' stacks. -/
theorem DrainEntry.rbAt (E : DrainEntry X c k S ls σ m0 o m) (h : PoolSite X c ls σ m0) (hX : X.Ok) (hp : Pre X c)
    (hS : S + drainFrame + 608 ≤ c.S) (J : RbJob X c x kb ka kf kr kl N0) (hO : OutOk c x.Out) (hr : OutRo c X x.Out)
    (hb : ∀ q, c.Reads X x.Out q → m0.dmem.get? q = c.m0.dmem.get? q) (hrt : c.rt.budget + 448 ≤ S)
    (hN0 : c.rt.budget + N0 + 368 ≤ S) (hF : 504 ≤ S) {slot : BitVec 64 → Prop} (hsl : ∀ q,
    slot q → scratchRet c.m0 c.S q)
    {stk : Nat → BitVec 64} {mem : DataMem} {D : Disp} {Stp : MachineState → Prop} (hD : D = c.disp X S σ ls m slot stk mem
      Stp) (hStp : ∀ st, ClaimStop (ProverX64V3Clmul.Runtime.ReservePcsSeg.growCalls kf) st → Stp st) (EA : EntryAt D)
    (hB : BarFix D) (P : ProverAsm.Runtime.Placed D.S D.T D.stk D.σ D.m D.mem) : RbAt D x kb ka kf kr kl N0 := by
  have use := fun q hq => E.bytes (q := q) h hX hp hS hO hr hD EA P hq
  have same : ∀ q, InRegions x.rs q → D.mem.get? q = c.m0.dmem.get? q := fun q hq =>
    (use q (.inl (J.reads q hq))).2.trans (hb q (J.reads q hq))
  have hidx : (addrOf scratchTlsIndexLabel, 16) ∈ x.rs := List.mem_append_left _ (by simp)
  exact {
    entryOk := EA.ok P
    stop := fun st hs => by rw [hD]; exact hStp st hs
    code := J.code
    reserve := J.reserve
    grow := J.grow
    register := J.register
    fill := J.fill
    layers := J.layers
    entry := by rw [hD]; exact J.entry
    data := by rw [hD]; exact J.data.symm
    tasks := by rw [hD]; exact J.cnt.symm
    roomRt := by rw [hD]; exact hrt
    roomLay := by rw [hD]; exact hN0
    roomFill := by rw [hD]; exact hF
    shape := J.shape
    nw := J.nw
    aligned := J.aligned
    words := J.words.of_agree same
    bytes := fun q hq => by
      rcases hq with (hq | ⟨l, hl, hq⟩) | hq
      · exact (use q (.inl (J.reads q hq))).1
      · have hsym : l ∈ runtimeSyms ∧ l ≠ "__tls_get_addr" := by
          simp only [ProverX64V3Clmul.Ntt.GatheredRun.GJob.gotSyms, List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp [runtimeSyms], by decide⟩
        exact E.got hD EA hB P hsym.1 hsym.2 hq
      · exact (use q (.inr hq)).1
    outNw := J.outNw
    outAl := J.outAl
    outOff := fun q hq => by
      have hq : x.Out q := hq
      refine ⟨?_, by rw [hD]; exact E.fixed hp h.two hO hr hsl hq⟩
      rintro (hx | ⟨l, hl, hx⟩)
      · exact (J.reads q hx).out hp hO hq
      · refine hr.got q hq l ?_ (q - gotAddr l).toNat hx ?_
        · simp only [ProverX64V3Clmul.Ntt.GatheredRun.GJob.gotSyms, List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl | rfl | rfl | rfl <;> simp [runtimeSyms]
        · rw [BarFix.at_off]
          exact BarFix.self q
    cells := by rw [hD]; exact E.cells
    tls := tlsIndex_agree J.tls fun q hq => same q ⟨_, hidx, hq⟩
    dtp := by rw [hD]; exact J.dtp
    cxa := J.cxa
    small := J.small }

/-- **The closure's site at its entry**, for the claim of all tasks in this thread. -/
theorem RbJob.lone (J : RbJob X c x kb ka kf kr kl N0) (L : c.Rec x.Out σ ls e.dmem) (hp : Pre X c) (hO : OutOk c x.Out)
    (hr : OutRo c X x.Out) (hS : S + 1368 ≤ c.S) (hsp : rspOf e = c.fbase)
    (hb : ∀ q, c.Reads X x.Out q → e.dmem.get? q = c.m0.dmem.get? q) (hrt : c.rt.budget + 448 ≤ S)
    (hN0 : c.rt.budget + N0 + 368 ≤ S) (hF : 504 ≤ S) :
    RbAt (loneDisp c.rt S c.sc.tbs c.sc.off (X.job c) c.cell σ ls e
      (ClaimStop (ProverX64V3Clmul.Runtime.ReservePcsSeg.growCalls kf))) x kb ka kf kr kl N0 := by
  have R0 := L.toCore.loneRoom hp hS hsp
  have hstk : ∀ q, ¬ scratchRet c.m0 c.S q → ¬ LoneStk S e q := fun q hq hx => hq (hp.lone_stk hS hsp hx)
  have same : ∀ q, InRegions x.rs q → e.dmem.get? q = c.m0.dmem.get? q := fun q hq => hb q (J.reads q hq)
  have hidx : (addrOf scratchTlsIndexLabel, 16) ∈ x.rs := List.mem_append_left _ (by simp)
  have use : ∀ q, c.Reads X x.Out q ∨ x.Out q → _ := fun q hq => by
    refine L.toCore.lone_byte (q := q) (job := X.job c)
      (stop := ClaimStop (ProverX64V3Clmul.Runtime.ReservePcsSeg.growCalls kf)) hp hS hsp ?_ ?_ ?_ ?_ ?_
    · rcases hq with (hq | hq) | hq
      · right
        rw [hsp]
        have := hq.2.1
        omega
      · exact .inl (hstk q hq.stack)
      · exact .inl (hstk q (hO.stack q hq))
    · rcases hq with (hq | hq) | hq
      · exact fun hx => (hp.pool_off hx).1 (hp.fr_stk hq.1)
      · exact hq.pool
      · exact hO.pool q hq
    · rcases hq with (hq | hq) | hq
      · exact hp.stk_got (hp.fr_stk hq.1)
      · exact hq.got
      · exact hr.got q hq
    · rcases hq with (hq | hq) | hq
      · exact hp.stk_gone (hp.fr_stk hq.1)
      · exact not_gone hq.own hq.some hq.scr
      · exact hO.gone hq
    · rcases hq with (hq | hq) | hq
      · exact fun hx => hp.entry.scr q hx (hp.fr_stk hq.1)
      · exact hq.scr
      · exact hO.scr q hq
  exact {
    entryOk := R0.entryOk
    stop := fun st hs => hs
    code := J.code
    reserve := J.reserve
    grow := J.grow
    register := J.register
    fill := J.fill
    layers := J.layers
    entry := J.entry
    data := J.data.symm
    tasks := J.cnt.symm
    roomRt := hrt
    roomLay := hN0
    roomFill := hF
    shape := J.shape
    nw := J.nw
    aligned := J.aligned
    words := J.words.of_agree same
    bytes := fun q hq => by
      rcases hq with (hq | ⟨l, hl, hq⟩) | hq
      · exact use q (.inl (J.reads q hq))
      · have hsym : l ∈ runtimeSyms ∧ l ≠ "__tls_get_addr" := by
          simp only [ProverX64V3Clmul.Ntt.GatheredRun.GJob.gotSyms, List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp [runtimeSyms], by decide⟩
        exact R0.got_free hsym.1 hsym.2 hq
      · exact use q (.inr hq)
    outNw := J.outNw
    outAl := J.outAl
    outOff := fun q hq => by
      have hq : x.Out q := hq
      refine ⟨?_, R0.unfixed (hstk q (hO.stack q hq)) (fun hx => hO.pool q hq (.inl (fixed_reads (c := c)
        (hx.imp_right .inl)))) (hr.got q hq)⟩
      rintro (hx | ⟨l, hl, hx⟩)
      · exact (J.reads q hx).out hp hO hq
      · refine hr.got q hq l ?_ (q - gotAddr l).toNat hx ?_
        · simp only [ProverX64V3Clmul.Ntt.GatheredRun.GJob.gotSyms, List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl | rfl | rfl | rfl <;> simp [runtimeSyms]
        · rw [BarFix.at_off]
          exact BarFix.self q
    cells := R0.got
    tls := tlsIndex_agree J.tls fun q hq => same q ⟨_, hidx, hq⟩
    dtp := J.dtp
    cxa := J.cxa
    small := J.small }

end

end

#guard_axioms DrainEntry.rbAt
#guard_axioms RbJob.lone

end ProverX64V3Clmul.Ntt.RowsDisp
