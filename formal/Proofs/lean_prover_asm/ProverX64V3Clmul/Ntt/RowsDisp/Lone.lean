module

public import ProverX64V3Clmul.Ntt.RowsDisp.BrSite
public import ProverX64V3Clmul.Ntt.RowsDisp.LoneRec
import ProverAsm.Heavy

/-!
# The dispatches of `rows`: `built_rows`' job in this thread

`BrJob.lone` is the closure's site (`BuiltRows.BrAt`) at its entry, for the claim of all tasks.
-/

namespace ProverX64V3Clmul.Ntt.RowsDisp

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Ntt.BuiltRows (BrArgs BrAt)

set_option Elab.async false

public section

section
variable [Host] {S kb ka kf kr N0 : Nat} {X : PubSite} {c : Call} {x : BrArgs} {σ : RtState}
  {ls : Nat → BitVec 64 × Nat} {e : MachineData}

/-- **The closure's site at its entry**, for the claim of all tasks in this thread. -/
theorem BrJob.lone (J : BrJob X c x kb ka kf kr N0) (L : c.Rec x.Out σ ls e.dmem) (hp : Pre X c) (hO : OutOk c x.Out)
    (hr : OutRo c X x.Out) (hS : S + 1368 ≤ c.S) (hsp : rspOf e = c.fbase)
    (hb : ∀ q, c.Reads X x.Out q → e.dmem.get? q = c.m0.dmem.get? q) (hrt : c.rt.budget + 288 ≤ S)
    (hN0 : c.rt.budget + N0 + 208 ≤ S) :
    BrAt (loneDisp c.rt S c.sc.tbs c.sc.off (X.job c) c.cell σ ls e
      (ClaimStop (ProverX64V3Clmul.Runtime.ReservePcsSeg.growCalls kf))) x kb ka kf kr N0 := by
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
    layers := J.layers
    entry := J.entry
    data := J.data.symm
    tasks := J.cnt.symm
    roomRt := hrt
    roomLay := hN0
    shape := J.shape
    nw := J.nw
    aligned := J.aligned
    words := J.words.of_agree (fun i hi => (J.shape.task i hi).ys) same
    bytes := fun q hq => by
      rcases hq with (hq | ⟨l, hl, hq⟩) | hq
      · exact use q (.inl (J.reads q hq))
      · have hsym : l ∈ runtimeSyms ∧ l ≠ "__tls_get_addr" := by
          simp only [ProverX64V3Clmul.Ntt.GatheredRun.GJob.gotSyms, List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp [runtimeSyms], by decide⟩
        exact R0.got_free hsym.1 hsym.2 hq
      · exact use q (.inr hq)
    rsGot := fun q hq => (J.reads q hq).elim (fun hf => hp.stk_got (hp.fr_stk hf.1)) (·.got)
    outNw := J.outNw
    outOff := fun i hi q hq => by
      have hq : x.Out q := ⟨i, hi, hq⟩
      refine ⟨?_, R0.unfixed (hstk q (hO.stack q hq)) (fun hx => hO.pool q hq (.inl (fixed_reads (c := c)
        (hx.imp_right .inl)))) (hr.got q hq)⟩
      rintro (hx | ⟨l, hl, hx⟩)
      · exact (J.reads q hx).out hp hO hq
      · refine hr.got q hq l ?_ (q - gotAddr l).toNat hx ?_
        · simp only [ProverX64V3Clmul.Ntt.GatheredRun.GJob.gotSyms, List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl | rfl | rfl | rfl <;> simp [runtimeSyms]
        · rw [BarFix.at_off]
          exact BarFix.self q
    outApart := J.outApart
    cells := R0.got
    tls := tlsIndex_agree J.tls fun q hq => same q ⟨_, hidx, hq⟩
    dtp := J.dtp
    cxa := J.cxa
    small := J.small }

end

end

#guard_axioms BrJob.lone

end ProverX64V3Clmul.Ntt.RowsDisp
