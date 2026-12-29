module

public import ProverX64V3Clmul.Pool.FinishCall.Finish

/-!
# `finish` at `RowSet::append`'s call, with `steps`' buffer aligned in the loop's memory (x86-64)

`SMemAligned` is `SMem` with one more field: `steps`' buffer is the start's or a block aligned to 8. `PMemAligned`, `CallMemAligned`, `FinG.HereAligned` and
`FinG.CalledAligned` are `PMem`, `CallMem`, `FinG.Here` and `FinG.Called` over it. `FinG.CalledAl.aligned` gives them from `CalledAl`, for the same header.
`finish_to_append_aligned` is `finish_to_append` with this `Called`: the same premises and the same stop.
-/

namespace ProverX64V3Clmul.Pool.FinishCall

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverX64V3Clmul.Trace.Append (AppendCallPre AppendCallSite InLive rowSetAppendSym)

@[expose] public section

section
variable [Kraken.Labels]

/-- **`SMem`, and `steps`' buffer aligned**: the start's, or an aligned one. -/
structure SMemAligned (rt : Runtime) (C : SCtx) (len : Nat) (B : List UInt8) (σ : RtState) (h : VecHdr)
    (d : DataMem) : Prop where
  rt : RtAt rt σ d
  own : ∀ q, σ.own q → C.Born q
  live : ∀ b ∈ C.σ0.live, b ∉ C.h0.block 200 → b ∈ σ.live
  hdr : VecHdrAt d C.sv h len
  blk : BlocksLive σ d (h.block 200)
  cap63 : 200 * h.cap.toNat < 2 ^ 63
  born : ∀ q, InRegions (h.block 200) q → C.Born q
  bytes : BytesAt d h.ptr B
  blen : B.length ≤ 200 * h.cap.toNat
  kept : KeptOff C.Born C.d0 d
  same : SameOutside C.d0 d C.Chg
  liveIn : ∀ b ∈ σ.live, b ∈ C.σ0.live ∨ ∀ i < b.2, C.Born (b.1 + BitVec.ofNat 64 i)
  threads : SameThreads C.σ0 σ
  al : h = C.h0 ∨ (h.ptr ≠ 0 ∧ h.ptr.toNat % 8 = 0)

/-- `PMem` over `SMemAligned`. -/
structure PMemAligned (rt : Runtime) (C : SCtx) (σ : RtState) (hh : VecHdr) (pp : BitVec 64) (c : Nat)
    (d : DataMem) : Prop where
  sm : SMemAligned rt C C.lenE C.BE σ hh d
  live : (pp, 24 * C.L) ∈ σ.live
  nw : NoWrap pp (24 * C.L)
  born : ∀ i < 24 * C.L, C.Born (pp + BitVec.ofNat 64 i)
  own : ∀ i < 24 * C.L, ¬ σ.own (pp + BitVec.ofNat 64 i)
  notSteps : ∀ i < 24 * C.L, ¬ InRegions (hh.block 200) (pp + BitVec.ofNat 64 i)
  ok : PartsOk d C.d0 pp C.base c
  nw8 : NoWrap pp (24 * C.L + 8)

/-- `CallMem` over `SMemAligned`. -/
structure CallMemAligned (rt : Runtime) (C : SCtx) (rows pp : BitVec 64) (d1 : DataMem) (σ : RtState) (hh : VecHdr)
    (d : DataMem) (m1 : MachineData) : Prop where
  rsp : reg m1 .rsp = C.R - 8#64
  rdi : reg m1 .rdi = rows
  rsi : reg m1 .rsi = pp
  rdx : reg m1 .rdx = BitVec.ofNat 64 C.L
  rbx : reg m1 .rbx = pp
  df : m1.df = false
  sm : SMemAligned rt (C.at d1) (C.at d1).lenE (C.at d1).BE σ hh d
  parts : C.L ≠ 0 → PMemAligned rt (C.at d1) σ hh pp C.L d
  none : C.L = 0 → pp = BitVec.ofNat 64 8
  live : ∀ q, stk C.R C.S q → ¬ InLive σ q
  kept : Kept d m1.dmem
  same : SameOutside d m1.dmem (InRange (C.R - 8#64) 8)

/-- `FinG.Here` over `SMemAligned`. -/
structure FinG.HereAligned (F : FinG) (rt : Runtime) (σ2 : RtState) (l2 : Nat → BitVec 64 × Nat) (m2 d1 dS : DataMem) (σ' : RtState)
    (hh : VecHdr) (pp : BitVec 64) (m1 : MachineData) : Prop where
  after : F.After rt σ2 l2 m2
  k1 : Kept m2 d1
  s1 : SameOutside m2 d1 (InRange F.it 1)
  z1 : WordAt d1 F.it 1 0
  cm : CallMemAligned rt (F.C σ2 m2) F.rows pp d1 σ' hh dS m1

end

/-- `FinG.Called` over `SMemAligned`. -/
structure FinG.CalledAligned [Host] (F : FinG) (k : Nat) (rt : Runtime) (σ2 : RtState) (l2 : Nat → BitVec 64 × Nat) (m2 : DataMem)
    (σ' : RtState) (pp : BitVec 64) (m : MachineData) : Prop where
  ret : retOf m = Host.addrOf (k + 4669)
  here : ∃ (d1 dS : DataMem) (hh : VecHdr), F.HereAligned rt σ2 l2 m2 d1 dS σ' hh pp m

end

public section

section
variable [Kraken.Labels] {rt : Runtime} {C : SCtx} {σ : RtState} {hh : VecHdr} {d : DataMem}

theorem SMem.aligned {len : Nat} {B : List UInt8} (h : SMem rt C len B σ hh d) (a : StepsAl C hh) : SMemAligned rt C len B σ hh d :=
  { h with al := a }

theorem PMem.aligned {pp : BitVec 64} {c : Nat} (h : PMem rt C σ hh pp c d) (a : StepsAl C hh) : PMemAligned rt C σ hh pp c d :=
  { h with sm := h.sm.aligned a }

/-- `SCtx.at` keeps the start's header. -/
theorem CallMem.aligned {rows pp : BitVec 64} {d1 : DataMem} {m1 : MachineData} (h : CallMem rt C rows pp d1 σ hh d m1) (a : StepsAl C hh) :
    CallMemAligned rt C rows pp d1 σ hh d m1 :=
  { h with sm := h.sm.aligned a, parts := fun h0 ↦ (h.parts h0).aligned a }

end

theorem FinG.CalledAl.aligned [Host] {F : FinG} {k : Nat} {rt : Runtime} {σ2 σ' : RtState} {l2 : Nat → BitVec 64 × Nat} {m2 : DataMem}
    {pp : BitVec 64} {m : MachineData} (h : F.CalledAl k rt σ2 l2 m2 σ' pp m) : F.CalledAligned k rt σ2 l2 m2 σ' pp m :=
  let ⟨d1, dS, hh, H, a⟩ := h.here
  ⟨h.ret, d1, dS, hh, { H with cm := H.cm.aligned a }⟩

/-- **`finish_to_append` with `steps`' buffer aligned at the call** (`CalledAligned`). The premises are `finish_to_append`'s; its docstring names who
supplies each. -/
theorem finish_to_append_aligned [Host] {k kt kc : Nat} {rt : Runtime} {F : FinG} {sb : BitVec 64 → Prop} {rs : BitVec 64}
    (hp : NativeRustcX64.Placed Execute.SegmentsRun.code k) (hpT : NativeRustcX64.Placed Execute.ExecuteRunClosure02.code kt)
    (hpC : NativeRustcX64.Placed Execute.FinishClosure2Closure0.code kc) (hdk : DfKept) (hd : ClaimDrains rt F.Sd F.cell F.off) (h208 : 208 ≤ F.Sd)
    (hbud : rt.budget ≤ F.Sd) (hres : ReserveSpecFor coreReserveSym 200 8 true rt F.Sr) (hcpy : MemcpySpec F.Sm) (halloc : RustAllocSpec rt F.Sa)
    (h : F.FinPre rt) (hx : F.FixPre sb) (hc : F.CntPre rs) (hpcs : F.SrcPcs) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 3625))
    (hrsp : reg st.data .rsp = F.R) (hdf : st.data.df = false) (hmem : st.data.dmem = F.d) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨ (st'.pc = Kraken.label! rowSetAppendSym ∧
      ∃ (σ1 : RtState) (l1 : Nat → BitVec 64 × Nat) (m1 : DataMem) (σ2 : RtState) (l2 : Nat → BitVec 64 × Nat) (m2 : DataMem) (b : BitVec 64)
        (σ' : RtState) (pp : BitVec 64), F.FixOut rt σ1 l1 m1 ∧ F.CntOut rt σ1 l1 m1 σ2 l2 m2 b ∧ F.CalledAligned k rt σ2 l2 m2 σ' pp st'.data ∧
        AppendCallPre rt F.Sap F.Sw F.Sd (F.callG m2 l2 σ' pp) st'.data ∧ AppendCallSite rt F.Sap F.Sw F.Sd (F.callG m2 l2 σ' pp) st'.data)) st := by
  exact (finish_to_append_lines hp hpT hpC hdk hd h208 hbud hres hcpy halloc h hx hc hpcs hpc hrsp hdf hmem).mono fun st3 h3 ↦ h3.imp_right
    fun ⟨g1, σ1, l1, m1, σ2, l2, m2, b, σ', pp, hF, hC, g2, g3, g4⟩ ↦ ⟨g1, σ1, l1, m1, σ2, l2, m2, b, σ', pp, hF, hC.1, g2.aligned, g3, g4⟩

#guard_axioms finish_to_append_aligned

end

end ProverX64V3Clmul.Pool.FinishCall
