module

public import Bridge.ProverAsm.Statement.Prove
public import ProverX64V3Clmul.Runtime.GrowthAlloc
public import ProverX64V3Clmul.Pool.FinishCall.ToRet
public import ProverX64V3Clmul.Pool.FinishCall.PartsRead
public import ProverX64V3Clmul.DropGlue.RunVec2

/-!
# `finish`, from its first block through the outputs' drops (x86-64)

`finish_to_drops` joins `finish_to_ret` (`L567` of the pinned `segments::run` to `RowSet::append`'s return) with `outs_end` (the
return to `L755`), the outputs' drop glue proved (`runVec2DropH_placed`).
-/

namespace ProverX64V3Clmul.Pool.FinishCall

open ProverX64V3Clmul.Runtime (AllocEnds ReserveStopFew ReserveStopFor GrowOneStopFor)
open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverAsm.Model.Trace (RowSet)

public section

/-- **`finish`, from its first block to the end of the outputs' drops** (x86-64). From `L567` (directive `3625`) the code reaches a
stop entry (`Stp`), or `L755` (`4690`), where:
- every output's blocks are given back, with the two that `finish` had taken, and the rest is as `RowSet::append` left it (`LeftOff`);
- the run's six tables hold the rows of the model's `r.append ps`, for its rows `r` at `L567` and the outputs' rows and offsets `ps`
  that memory holds after both passes (`readParts`; `PassWords` says what they are from `L567`'s memory);
- `steps`' block is live and holds the states.

The premises are `finish_to_ret`'s, the drop glues placed, and the two INPUT parts of the entry's cut: `e` (`FinEntry`) and `o`
(`OutsHeap`). NOTHING ON THIS BASE SUPPLIES `hpcs`, `e` AND `o`. -/
theorem finish_to_drops [Host] {Stp : MachineState → Prop} [AllocEnds Stp] {few : Nat → Prop} {k kt kc ka kd ks kk ko kr kg : Nat} {rt : Runtime} {F : FinG} {sb : BitVec 64 → Prop}
    {rs : BitVec 64} {obl : Nat → List (BitVec 64 × Nat)}
    (hp : NativeRustcX64.Placed Execute.SegmentsRun.code k) (hpT : NativeRustcX64.Placed Execute.ExecuteRunClosure02.code kt)
    (hpC : NativeRustcX64.Placed Execute.FinishClosure2Closure0.code kc)
    (hpA : NativeRustcX64.Placed Execute.RowSetAppend.code ka)
    (hpD : NativeRustcX64.Placed Execute.TraceRowsClosure0.code kd)
    (hpS : NativeRustcX64.Placed Execute.TraceRowsClosure03.code ks)
    (hpK : NativeRustcX64.Placed Execute.TraceRowsClosure02.code kk)
    (hpO : NativeRustcX64.Placed DropGlue.RunVec2.oCode ko) (hpR : NativeRustcX64.Placed DropGlue.RowSet.rsCode kr)
    (hpG : NativeRustcX64.Placed DropGlue.Seg.sCode kg)
    (hdk : DfKept) (hd : ClaimDrains rt F.Sd F.cell F.off) (h208 : 208 ≤ F.Sd) (hbud : rt.budget ≤ F.Sd)
    (hres : ReserveStopFew Stp few coreReserveSym 200 8 rt F.Sr) (hfew : ∀ j < F.L, few (F.len0 + lanesLen F.nl (j + 1)))
    (hcpy : MemcpySpec F.Sm) (halloc : RustAllocSpec rt F.Sa)
    (hgrow : GrowOneStopFor Stp eventGrowOneSym 32 8 rt F.Sap) (hmal : MallocSpec rt F.Sap)
    (hres24 : ReserveStopFor Stp coreReserveSym 24 8 rt F.Sap) (htls : TlsGetAddrSpec rt F.Sap (F.tbs 0))
    (hplt : PltJmp "__tls_get_addr") (hfree : FreeSpec rt F.Sap) {Sf : Nat} (hfreeO : FreeSpec rt Sf) (hSf : Sf + 80 ≤ F.Sap)
    (h : F.FinPre rt) (hx : F.FixPre sb) (hc : F.CntPre rs) (hpcs : F.SrcPcs) (e : F.FinEntry) (o : F.OutsHeap obl)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + 3625))
    (hrsp : reg st.data .rsp = F.R) (hdf : st.data.df = false) (hmem : st.data.dmem = F.d) :
    Eventually (step1 Host.exe) (fun st' ↦ Stp st' ∨
      ∃ (σ1 : RtState) (l1 : Nat → BitVec 64 × Nat) (m1 : DataMem) (σ2 : RtState) (l2 : Nat → BitVec 64 × Nat)
        (m2 : DataMem) (b : BitVec 64) (σ' : RtState) (pp : BitVec 64) (m : MachineData) (σE : RtState)
        (l : Nat → BitVec 64 × Nat), F.FixOut rt σ1 l1 m1 ∧ (F.CntOut rt σ1 l1 m1 σ2 l2 m2 b ∧ F.SameLines l2) ∧ AtR k 4690 F.R st' ∧
        F.LeftOff rt l2 m2 σ' pp m (F.dropped obl pp b F.L) F.cntW σE l st'.data.dmem ∧
        (∀ r : RowSet, r.WF → RowSetIn F.d F.rows r.toTables →
          RowSetIn st'.data.dmem F.rows (r.append (F.readParts m2)).toTables) ∧
        ∃ (d1 dS : DataMem) (hh : VecHdr), F.Here rt σ2 l2 m2 d1 dS σ' hh pp m ∧ (∀ b0 ∈ hh.block 200, b0 ∈ σE.live) ∧
          BytesAt st'.data.dmem hh.ptr ((F.C σ2 m2).at d1).BE ∧ (F.C σ2 m2).StepsAl hh) st := by
  refine (finish_to_ret (Stp := Stp) hp hpT hpC hpA hpD hpS hpK hdk hd h208 hbud hres hfew hcpy halloc hgrow hmal hres24 htls hplt hfree h hx hc hpcs
    hpc hrsp hdf hmem).bind fun st1 h1 ↦ ?_
  rcases h1 with h1 | ⟨σ1, l1, m1, σ2, l2, m2, b, σ', pp, m, hF, hC, cl, hS, σE, l, hr⟩
  · exact .done _ (.inl h1)
  exact (FinG.outs_end hp hfree (DropGlue.RunVec2.runVec2DropH_placed hpO hpR hpG hdk hfreeO hSf) hF hC.1 cl hS o e hx hc hr).mono
    fun st2 ⟨a, σ3, w, r, d1, dS, hh, H, s⟩ ↦ .inr ⟨σ1, l1, m1, σ2, l2, m2, b, σ', pp, m, σ3, l, hF, hC, a, w,
      fun r0 hwf hold ↦ r r0 _ hwf hold (H.partsRows hpcs), d1, dS, hh, H, s⟩

end

end ProverX64V3Clmul.Pool.FinishCall

#guard_axioms ProverX64V3Clmul.Pool.FinishCall.finish_to_drops
