module

public import ProverX64V3Clmul.Ntt.RowsDisp.JobBytes
public import ProverX64V3Clmul.Ntt.RowsDisp.BrWords
public import ProverX64V3Clmul.Ntt.RowsDisp.Quiet
public import ProverX64V3Clmul.Ntt.BuiltRows.Job
import ProverAsm.Heavy

/-!
# A dispatch of `rows`: `built_rows`' job at `drain`'s entry

`BrJob` states the job at the base: its words, its shape, where its bytes are, the places of its code. `DrainEntry.brAt`
gives the closure's site (`BuiltRows.BrAt`) at each legal place of the claims' stacks.
-/

namespace ProverX64V3Clmul.Ntt.RowsDisp

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Ntt.BuiltRows (BrArgs BrAt)

set_option Elab.async false

@[expose] public section

/-- The output of `built_rows`' job. -/
def _root_.ProverX64V3Clmul.Ntt.BuiltRows.BrArgs.Out (x : BrArgs) (q : BitVec 64) : Prop :=
  ∃ i < x.cnt, InRange (x.part i).dst (x.outLen i) q

/-- **`built_rows`' job at the base**, `kb`, `ka`, `kf`, `kr` the places of the closure, of `do_reserve_and_handle`, of
`finish_grow` and of `register`, `N0` the stack of `run_layers`. -/
structure BrJob [Host] (X : PubSite) (c : Call) (x : BrArgs) (kb ka kf kr N0 : Nat) : Prop where
  code : NativeRustcX64.Placed x.v.code kb
  reserve : NativeRustcX64.Placed ProverX64V3Clmul.Std.AllocGlobal2.code ka
  grow : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf
  register : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.Register.code kr
  layers : ProverAsm.Commit.X64.RunLayers.Wide.RunLayersLive N0
  entry : Kraken.label! X.tramp = Host.addrOf (kb + 0)
  data : x.env = c.fr X.env
  cnt : x.cnt = c.n
  shape : x.Shape
  nw : ∀ r ∈ x.rs, NoWrap r.1 r.2
  aligned : ∀ t ∈ runLayersTables, (addrOf t.1).toNat % tableAlign t.1 = 0
  words : x.Words c.m0.dmem
  reads : ∀ q, InRegions x.rs q → c.Reads X x.Out q
  outNw : ∀ i < x.cnt, NoWrap (x.part i).dst (x.outLen i)
  outApart : ∀ i < x.cnt, ∀ j < x.cnt, i ≠ j → ∀ q, InRange (x.part i).dst (x.outLen i) q →
    ¬ InRange (x.part j).dst (x.outLen j) q
  tls : TlsIndexAt c.m0.dmem (addrOf scratchTlsIndexLabel)
  dtp : ScratchDtpoff c.sc.off
  cxa : (Kraken.label! "__cxa_thread_atexit_impl").toBitVec ≠ 0
  small : x.need < 2 ^ 55

end

public section

section
variable [Host] {k S kb ka kf kr N0 : Nat} {X : PubSite} {c : Call} {x : BrArgs} {σ : RtState}
  {ls : Nat → BitVec 64 × Nat} {m0 m : MachineData} {o : MachineState}

/-- A byte that the claims may read is none of the output's. -/
theorem Call.Reads.out {O : BitVec 64 → Prop} (hp : Pre X c) (hO : OutOk c O) {q : BitVec 64} (h : c.Reads X O q) :
    ¬ O q := fun hq => h.elim (fun h => hO.stack q hq (hp.fr_stk h.1)) fun h => h.out hq

omit [Host] in
/-- `SCRATCH`'s `tls_index` in a memory that agrees on it. -/
theorem tlsIndex_agree [Host] {a : BitVec 64} {d d' : DataMem} (h : TlsIndexAt d a)
    (hag : ∀ q, InRange a 16 q → d'.get? q = d.get? q) : TlsIndexAt d' a :=
  ⟨fun i hi => by rw [hag _ (ProverAsm.Runtime.inRange_ofLt hi)]; exact h.1 i hi, h.2.1,
    h.2.2.of_agree fun i hi => hag _ (LocalJob.inRange_add (k := 8) (n := 16) (by omega) (by decide))⟩

/-- **The closure's site at `drain`'s entry**, at each legal place of the claims' stacks. -/
theorem DrainEntry.brAt (E : DrainEntry X c k S ls σ m0 o m) (h : PoolSite X c ls σ m0) (hX : X.Ok) (hp : Pre X c)
    (hS : S + drainFrame + 608 ≤ c.S) (J : BrJob X c x kb ka kf kr N0) (hO : OutOk c x.Out) (hr : OutRo c X x.Out)
    (hb : ∀ q, c.Reads X x.Out q → m0.dmem.get? q = c.m0.dmem.get? q) (hrt : c.rt.budget + 288 ≤ S)
    (hN0 : c.rt.budget + N0 + 208 ≤ S) {slot : BitVec 64 → Prop} (hsl : ∀ q, slot q → scratchRet c.m0 c.S q)
    {stk : Nat → BitVec 64} {mem : DataMem} {D : Disp} {Stp : MachineState → Prop} (hD : D = c.disp X S σ ls m slot stk mem
      Stp) (hStp : ∀ st, ClaimStop (ProverX64V3Clmul.Runtime.ReservePcsSeg.growCalls kf) st → Stp st) (EA : EntryAt D)
    (hB : BarFix D) (P : ProverAsm.Runtime.Placed D.S D.T D.stk D.σ D.m D.mem) : BrAt D x kb ka kf kr N0 := by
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
    layers := J.layers
    entry := by rw [hD]; exact J.entry
    data := by rw [hD]; exact J.data.symm
    tasks := by rw [hD]; exact J.cnt.symm
    roomRt := by rw [hD]; exact hrt
    roomLay := by rw [hD]; exact hN0
    shape := J.shape
    nw := J.nw
    aligned := J.aligned
    words := J.words.of_agree (fun i hi => (J.shape.task i hi).ys) same
    bytes := fun q hq => by
      rcases hq with (hq | ⟨l, hl, hq⟩) | hq
      · exact (use q (.inl (J.reads q hq))).1
      · have hsym : l ∈ runtimeSyms ∧ l ≠ "__tls_get_addr" := by
          simp only [ProverX64V3Clmul.Ntt.GatheredRun.GJob.gotSyms, List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp [runtimeSyms], by decide⟩
        exact E.got hD EA hB P hsym.1 hsym.2 hq
      · exact (use q (.inr hq)).1
    rsGot := fun q hq => (J.reads q hq).elim (fun hf => (h.stack_off hp (hp.fr_stk hf.1)).2.2.1) (·.got)
    outNw := J.outNw
    outOff := fun i hi q hq => by
      have hq : x.Out q := ⟨i, hi, hq⟩
      refine ⟨?_, by rw [hD]; exact E.fixed hp h.two hO hr hsl hq⟩
      rintro (hx | ⟨l, hl, hx⟩)
      · exact (J.reads q hx).out hp hO hq
      · refine hr.got q hq l ?_ (q - gotAddr l).toNat hx ?_
        · simp only [ProverX64V3Clmul.Ntt.GatheredRun.GJob.gotSyms, List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl | rfl | rfl | rfl <;> simp [runtimeSyms]
        · rw [BarFix.at_off]
          exact BarFix.self q
    outApart := J.outApart
    cells := by rw [hD]; exact E.cells
    tls := tlsIndex_agree J.tls fun q hq => same q ⟨_, hidx, hq⟩
    dtp := by rw [hD]; exact J.dtp
    cxa := J.cxa
    small := J.small }

end

end

#guard_axioms DrainEntry.brAt

end ProverX64V3Clmul.Ntt.RowsDisp
