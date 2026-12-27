module

public import ProverX64V3Clmul.Pool.FinishCall.ToResize
public import ProverAsm.Runtime.X64.GrowOneCopies
public import ProverAsm.Runtime.X64.Reserve
public import ProverAsm.Runtime.Mono

/-!
# `finish_to_resize` from the placements of the pinned copies (x86-64)

`finish_to_resize_placed` is `finish_to_resize` with its contracts of `grow_one` (`Event`), `malloc` and `do_reserve_and_handle`
(24-byte elements) on `append`'s stack derived from their suppliers.
-/

namespace ProverX64V3Clmul.Pool.FinishCall

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverX64V3Clmul.Trace.Append (AppendCallSite)
open ProverX64V3Clmul.Trace.Append.Body (AtResized PoolWay)

public section

/-- **`finish`, from its first block to the end of the `XOR` table's resize in `RowSet::append`** (x86-64), with the conclusion of
`finish_to_resize`. Its premises `hgrow`, `hmal` and `hres24` are derived here; in their place are their true open premises: the
placements of the three pinned copies (`hpE`, `RawVec<segments::Event>`'s `grow_one`; `hpR`, `lean_vm_core`'s
`do_reserve_and_handle`; `hpF`, the `finish_grow` that both call), and the C library's `malloc` and `realloc` at `F.Sd` (`hmalSd`,
`hreSd`). The stack they need, `F.Sd + 128 ≤ F.Sap`, is `drain`'s frame (`FinStack.sd`). Every other premise is as
`finish_to_resize`'s docstring says. -/
theorem finish_to_resize_placed [Host] {k kt kc ka kE kR kF : Nat} {rt : Runtime} {F : FinG} {sb : BitVec 64 → Prop}
    {rs : BitVec 64}
    (hp : NativeRustcX64.Placed Execute.SegmentsRun.code k) (hpT : NativeRustcX64.Placed Execute.ExecuteRunClosure02.code kt)
    (hpC : NativeRustcX64.Placed Execute.FinishClosure2Closure0.code kc) (hpA : NativeRustcX64.Placed Execute.RowSetAppend.code ka)
    (hpE : NativeRustcX64.Placed Execute.SegmentsEventGrowOne.code kE)
    (hpR : NativeRustcX64.Placed ReserveCore.code kR) (hpF : NativeRustcX64.Placed FinishGrowCore.code kF)
    (hdk : DfKept) (hd : DrainSpecMachine rt F.Sd F.cell F.off) (h208 : 208 ≤ F.Sd) (hbud : rt.budget ≤ F.Sd)
    (hres : ReserveSpecFor coreReserveSym 200 8 true rt F.Sr) (hcpy : MemcpySpec F.Sm) (halloc : RustAllocSpec rt F.Sa)
    (hmalSd : MallocSpec rt F.Sd) (hreSd : ReallocSpec rt F.Sd)
    (h : F.FinPre rt) (hx : F.FixPre sb) (hc : F.CntPre rs) (hpcs : F.SrcPcs) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 3625))
    (hrsp : reg st.data .rsp = F.R) (hdf : st.data.df = false) (hmem : st.data.dmem = F.d) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
      ∃ (σ1 : RtState) (l1 : Nat → BitVec 64 × Nat) (m1 : DataMem) (σ2 : RtState) (l2 : Nat → BitVec 64 × Nat) (m2 : DataMem) (b : BitVec 64)
        (σ' : RtState) (pp : BitVec 64) (m : MachineData), F.FixOut rt σ1 l1 m1 ∧ F.CntOut rt σ1 l1 m1 σ2 l2 m2 b ∧
        retOf m = Host.addrOf (k + 4669) ∧ AppendCallSite rt F.Sap F.Sw F.Sd (F.callG m2 l2 σ' pp) m ∧
        AtResized ka rt F.Sap (F.callG m2 l2 σ' pp) m st' ∧
        (2 ≤ F.T → ∃ σ, PoolWay rt (F.callG m2 l2 σ' pp) m σ l2 st'.data.dmem)) st := by
  have hsd : F.Sd + 128 ≤ F.Sap := h.stack.sd
  have hgrow : GrowOneSpecFor eventGrowOneSym 32 8 rt F.Sap :=
    X64.GrowOneCopies.event_spec hpE (X64.FinishGrow.fg_spec hpF hmalSd hreSd (S := F.Sd + 80) (Nat.le_refl _)) (by omega)
  have hres24 : ReserveSpecFor coreReserveSym 24 8 true rt F.Sap :=
    X64.Reserve.reserve_core_spec hpR hpF hmalSd hreSd hsd (by decide) (by decide) (by decide)
  have hmal : MallocSpec rt F.Sap := hmalSd.up (by omega)
  exact finish_to_resize hp hpT hpC hpA hdk hd h208 hbud hres hcpy halloc hgrow hmal hres24 h hx hc hpcs hpc hrsp hdf hmem

#guard_axioms finish_to_resize_placed

end

end ProverX64V3Clmul.Pool.FinishCall
