module

public import ProverX64V3Clmul.Runtime.StopIn
public import ProverX64V3Clmul.Runtime.FailStop
public import Bridge.ProverAsm.Statement.Prove
public import ProverX64V3Clmul.Pool.FinishCall.CountPass
public import ProverX64V3Clmul.Pool.FinishCall.AppendCall

/-!
# `finish` in the pinned `segments::run`, from its first block to `RowSet::append`'s entry (x86-64)

`finish_to_append` joins the two passes and the way to the call: `FinG.first_pass` (`L567` to `L608`), `FinG.count_pass` (to `L731`) and
`append_call_of_passes` (to `RowSet::append`'s entry). The state after the passes is the machine's own; what is assumed is about `L567`'s memory, the
host and the callees.
-/

namespace ProverX64V3Clmul.Pool.FinishCall

open ProverX64V3Clmul.Runtime (AllocEnds ReserveStopFew)
open ProverAsm.Statement (AtAllocFailure)
open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverX64V3Clmul.Trace.Append (AppendCallPre AppendCallSite rowSetAppendSym)

public section

/-- `CntOut` speaks only of the parts of the context that a later memory keeps. -/
theorem FinG.CntOut.of_move [Kraken.Labels] {F : FinG} {rt : Runtime} {σ1 σ2 : RtState} {l1 l2 : Nat → BitVec 64 × Nat} {m1 m2 : DataMem} {b : BitVec 64}
    (h : (F.move σ1 l1 m1).CntOut rt σ1 l1 m1 σ2 l2 m2 b) : F.CntOut rt σ1 l1 m1 σ2 l2 m2 b :=
  ⟨h.reach, h.rt, h.tls, h.frame, h.same, h.counts, h.bufCap, h.buf, h.bufLive⟩

/-- **`finish`, from its first block to `RowSet::append`'s call** (x86-64), CONDITIONAL on the input facts about `L567`'s memory (`FinPre`, `FixPre`,
`CntPre`) and on `FinG.SrcPcs`. From `L567` (directive `3625`) in the pinned `segments::run`, with RSP the frame's address and the direction flag clear,
the code reaches an allocation failure's entry (`Stp`), or `RowSet::append`'s entry, where `AppendCallPre` holds for the caller's values
`F.callG m2 l2 σ' pp`, and with it, for two threads or more, `EntryOk` for each table's dispatch (`AppendCallSite`). `m1` and `m2` are the memories that
the passes really left at `L608` and `L731`, with `FixOut` and `CntOut`.

Premises, and who supplies each:
- `hp`, `hpT`, `hpC`: hypotheses on the host: it places the pinned `segments::run` and the two trampolines;
- `hd`: the pool's one contract on the machine, for both dispatches; `h208`, `hbud`: its stack holds a trampoline's bytes and a call of the runtime;
- `hres`, `halloc`: the contracts of `do_reserve_and_handle` and `__rust_alloc`, proved from the C library's; `hcpy`: `memcpy`'s, assumed of it. Only the
  way from `L731` to the call takes `hres` and `hcpy`;
- `h`, `hx`, `hc`: INPUT facts about `L567`'s memory, not a proved real entry; their docstrings name the suppliers, or say that there is none on this base;
- `hpcs`: each source row's pc is below its output's offsets' count. NOTHING ON THIS BASE SUPPLIES IT.

The witness for the premises has one pc, so it goes through the count pass's scan in place. THE COUNT PASS'S DISPATCH, for `4097` pcs and two threads or
more, HAS NO WITNESS. -/
theorem finish_to_append_in [Host] {Stp : MachineState → Prop} [AllocEnds Stp] {few : Nat → Prop} {k kt kc : Nat} {rt : Runtime} {F : FinG} {sb : BitVec 64 → Prop} {rs : BitVec 64}
    (hp : NativeRustcX64.Placed Execute.SegmentsRun.code k) (hpT : NativeRustcX64.Placed Execute.ExecuteRunClosure02.code kt)
    (hpC : NativeRustcX64.Placed Execute.FinishClosure2Closure0.code kc) (hd : ClaimDrains rt F.Sd F.cell F.off) (h208 : 208 ≤ F.Sd)
    (hbud : rt.budget ≤ F.Sd) (hres : ReserveStopFew Stp few coreReserveSym 200 8 rt F.Sr) (hfew : ∀ j < F.L, few (F.len0 + lanesLen F.nl (j + 1))) (hcpy : MemcpySpec rt F.Sm) (halloc : RustAllocSpec rt F.Sa)
    (h : F.FinPre rt) (hx : F.FixPre sb) (hc : F.CntPre rs) (hpcs : F.SrcPcs) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 3625))
    (hrsp : reg st.data .rsp = F.R) (hdf : st.data.df = false) (hmem : st.data.dmem = F.d) :
    Eventually (step1 Host.exe) (fun st' ↦ Stp st' ∨ (st'.pc = Kraken.label! rowSetAppendSym ∧
      ∃ (σ1 : RtState) (l1 : Nat → BitVec 64 × Nat) (m1 : DataMem) (σ2 : RtState) (l2 : Nat → BitVec 64 × Nat) (m2 : DataMem) (b : BitVec 64)
        (σ' : RtState) (pp : BitVec 64), F.FixOut rt σ1 l1 m1 ∧ (F.CntOut rt σ1 l1 m1 σ2 l2 m2 b ∧ F.SameLines l2) ∧ F.CalledAl k rt σ2 l2 m2 σ' pp st'.data ∧
        AppendCallPre rt F.Sap F.Sw F.Sd (F.callG m2 l2 σ' pp) st'.data ∧ AppendCallSite rt F.Sap F.Sw F.Sd (F.callG m2 l2 σ' pp) st'.data)) st := by
  refine (FinG.first_pass (Stp := Stp) hp hpT hd h208 hbud h hx hpc hrsp hdf hmem).bind fun st1 h1 ↦ ?_
  rcases h1 with h1 | ⟨hpc1, hrsp1, hdf1, σ1, l1, hF, hL1⟩
  · exact .done _ (.inl h1)
  refine (FinG.count_pass (Stp := Stp) (F := F.move σ1 l1 st1.data.dmem) hp hpC halloc hd (Nat.le_trans (by decide) h208) hbud (hF.ctx h) (hc.at h hF hx.wIt)
    hpc1 hrsp1 hdf1 rfl).bind fun st2 h2 ↦ ?_
  rcases h2 with h2 | ⟨hpc2, hrsp2, hrax2, hdf2, σ2, l2, b, hC, hL2⟩
  · exact .done _ (.inl h2)
  have hC := hC.of_move
  exact (append_call_of_passes (Stp := Stp) hp hres hfew hcpy halloc h hpcs hF hC hpc2 hrsp2 hrax2 hdf2 rfl).mono fun st3 h3 ↦ h3.imp_right
    fun ⟨g1, σ', pp, g2, g3, g4⟩ ↦ ⟨g1, σ1, l1, _, σ2, l2, _, b, σ', pp, hF, ⟨hC, fun i hi ↦ (hL2 i hi).trans (hL1 i hi)⟩, g2, g3, g4⟩

/-- **The lanes' list fits**: with the lanes of each part joined, `do_reserve_and_handle`'s copy for them has fewer than `2 ^ 52` elements to hold. Each run from the program's start has it. -/
@[expose] def FinG.LanesFit (F : FinG) : Prop := ∀ j < F.L, F.len0 + lanesLen F.nl (j + 1) < 2 ^ 52

/-- **`finish_to_append_in` with its stops named**: a failed allocation, and only where the lanes' list does not fit an allocation failure's entry (`FailStop`), which includes a capacity overflow. `reserve_core_if` proves `hres`. -/
theorem finish_to_append_abort [Host] {k kt kc : Nat} {rt : Runtime} {F : FinG} {sb : BitVec 64 → Prop} {rs : BitVec 64}
    (hp : NativeRustcX64.Placed Execute.SegmentsRun.code k) (hpT : NativeRustcX64.Placed Execute.ExecuteRunClosure02.code kt)
    (hpC : NativeRustcX64.Placed Execute.FinishClosure2Closure0.code kc) (hd : ClaimDrains rt F.Sd F.cell F.off) (h208 : 208 ≤ F.Sd)
    (hbud : rt.budget ≤ F.Sd) (hres : ReserveStopFew (ProverX64V3Clmul.Runtime.FailStop (¬ F.LanesFit)) (fun n ↦ F.LanesFit → n < 2 ^ 52) coreReserveSym 200 8 rt F.Sr) (hcpy : MemcpySpec rt F.Sm) (halloc : RustAllocSpec rt F.Sa)
    (h : F.FinPre rt) (hx : F.FixPre sb) (hc : F.CntPre rs) (hpcs : F.SrcPcs) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 3625))
    (hrsp : reg st.data .rsp = F.R) (hdf : st.data.df = false) (hmem : st.data.dmem = F.d) :
    Eventually (step1 Host.exe) (fun st' ↦ ProverX64V3Clmul.Runtime.FailStop (¬ F.LanesFit) st' ∨ (st'.pc = Kraken.label! rowSetAppendSym ∧
      ∃ (σ1 : RtState) (l1 : Nat → BitVec 64 × Nat) (m1 : DataMem) (σ2 : RtState) (l2 : Nat → BitVec 64 × Nat) (m2 : DataMem) (b : BitVec 64)
        (σ' : RtState) (pp : BitVec 64), F.FixOut rt σ1 l1 m1 ∧ (F.CntOut rt σ1 l1 m1 σ2 l2 m2 b ∧ F.SameLines l2) ∧ F.CalledAl k rt σ2 l2 m2 σ' pp st'.data ∧
        AppendCallPre rt F.Sap F.Sw F.Sd (F.callG m2 l2 σ' pp) st'.data ∧ AppendCallSite rt F.Sap F.Sw F.Sd (F.callG m2 l2 σ' pp) st'.data)) st :=
  let _ : AllocEnds (ProverX64V3Clmul.Runtime.FailStop (¬ F.LanesFit)) := ⟨.inl⟩
  finish_to_append_in hp hpT hpC hd h208 hbud hres (fun j hj h ↦ h j hj) hcpy halloc h hx hc hpcs hpc hrsp hdf hmem

/-- **`finish_to_append` with two more facts at the call**: the lines of the workers' scratches are those at `L567` (`SameLines`), and `steps`' buffer is
the one of `L731` or a block aligned to 8 (`CalledAl`). The premises are `finish_to_append`'s; its docstring names who supplies each. -/
theorem finish_to_append_lines [Host] {k kt kc : Nat} {rt : Runtime} {F : FinG} {sb : BitVec 64 → Prop} {rs : BitVec 64}
    (hp : NativeRustcX64.Placed Execute.SegmentsRun.code k) (hpT : NativeRustcX64.Placed Execute.ExecuteRunClosure02.code kt)
    (hpC : NativeRustcX64.Placed Execute.FinishClosure2Closure0.code kc) (hd : ClaimDrains rt F.Sd F.cell F.off) (h208 : 208 ≤ F.Sd)
    (hbud : rt.budget ≤ F.Sd) (hres : ReserveSpecFor coreReserveSym 200 8 true rt F.Sr) (hcpy : MemcpySpec rt F.Sm) (halloc : RustAllocSpec rt F.Sa)
    (h : F.FinPre rt) (hx : F.FixPre sb) (hc : F.CntPre rs) (hpcs : F.SrcPcs) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 3625))
    (hrsp : reg st.data .rsp = F.R) (hdf : st.data.df = false) (hmem : st.data.dmem = F.d) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨ (st'.pc = Kraken.label! rowSetAppendSym ∧
      ∃ (σ1 : RtState) (l1 : Nat → BitVec 64 × Nat) (m1 : DataMem) (σ2 : RtState) (l2 : Nat → BitVec 64 × Nat) (m2 : DataMem) (b : BitVec 64)
        (σ' : RtState) (pp : BitVec 64), F.FixOut rt σ1 l1 m1 ∧ (F.CntOut rt σ1 l1 m1 σ2 l2 m2 b ∧ F.SameLines l2) ∧ F.CalledAl k rt σ2 l2 m2 σ' pp st'.data ∧
        AppendCallPre rt F.Sap F.Sw F.Sd (F.callG m2 l2 σ' pp) st'.data ∧ AppendCallSite rt F.Sap F.Sw F.Sd (F.callG m2 l2 σ' pp) st'.data)) st :=
  finish_to_append_in (Stp := AtStop) (few := fun _ ↦ True) hp hpT hpC hd h208 hbud hres.stopFew (fun _ _ ↦ trivial) hcpy halloc h hx hc hpcs hpc hrsp hdf hmem

/-- **`finish_to_append` without its premise `DfKept`**, which no step of the proof needs. -/
theorem finish_to_append_noDf [Host] {k kt kc : Nat} {rt : Runtime} {F : FinG} {sb : BitVec 64 → Prop} {rs : BitVec 64}
    (hp : NativeRustcX64.Placed Execute.SegmentsRun.code k) (hpT : NativeRustcX64.Placed Execute.ExecuteRunClosure02.code kt)
    (hpC : NativeRustcX64.Placed Execute.FinishClosure2Closure0.code kc) (hd : ClaimDrains rt F.Sd F.cell F.off) (h208 : 208 ≤ F.Sd)
    (hbud : rt.budget ≤ F.Sd) (hres : ReserveSpecFor coreReserveSym 200 8 true rt F.Sr) (hcpy : MemcpySpec rt F.Sm) (halloc : RustAllocSpec rt F.Sa)
    (h : F.FinPre rt) (hx : F.FixPre sb) (hc : F.CntPre rs) (hpcs : F.SrcPcs) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 3625))
    (hrsp : reg st.data .rsp = F.R) (hdf : st.data.df = false) (hmem : st.data.dmem = F.d) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨ (st'.pc = Kraken.label! rowSetAppendSym ∧
      ∃ (σ1 : RtState) (l1 : Nat → BitVec 64 × Nat) (m1 : DataMem) (σ2 : RtState) (l2 : Nat → BitVec 64 × Nat) (m2 : DataMem) (b : BitVec 64)
        (σ' : RtState) (pp : BitVec 64), F.FixOut rt σ1 l1 m1 ∧ F.CntOut rt σ1 l1 m1 σ2 l2 m2 b ∧ F.Called k rt σ2 l2 m2 σ' pp st'.data ∧
        AppendCallPre rt F.Sap F.Sw F.Sd (F.callG m2 l2 σ' pp) st'.data ∧ AppendCallSite rt F.Sap F.Sw F.Sd (F.callG m2 l2 σ' pp) st'.data)) st :=
  (finish_to_append_lines hp hpT hpC hd h208 hbud hres hcpy halloc h hx hc hpcs hpc hrsp hdf hmem).mono fun _ h' ↦ h'.imp_right
    fun ⟨g1, σ1, l1, m1, σ2, l2, m2, b, σ', pp, hF, hC, g⟩ ↦ ⟨g1, σ1, l1, m1, σ2, l2, m2, b, σ', pp, hF, hC.1, g.imp_left FinG.CalledAl.toCalled⟩

/-- **`finish`, from its first block to `RowSet::append`'s call** (x86-64), CONDITIONAL on the input facts about `L567`'s memory (`FinPre`, `FixPre`,
`CntPre`) and on `FinG.SrcPcs`. From `L567` (directive `3625`) in the pinned `segments::run`, with RSP the frame's address and the direction flag clear,
the code reaches a stop entry (`AtStop`; nothing is said of why), or `RowSet::append`'s entry, where `AppendCallPre` holds for the caller's values
`F.callG m2 l2 σ' pp`, and with it, for two threads or more, `EntryOk` for each table's dispatch (`AppendCallSite`). `m1` and `m2` are the memories that
the passes really left at `L608` and `L731`, with `FixOut` and `CntOut`.

Premises, and who supplies each:
- `hp`, `hpT`, `hpC`: hypotheses on the host: it places the pinned `segments::run` and the two trampolines;
- `_hdk`: not used. The premise stays, as `P05SegmentFinishProgress` is defined from this type;
- `hd`: the pool's one contract on the machine, for both dispatches; `h208`, `hbud`: its stack holds a trampoline's bytes and a call of the runtime;
- `hres`, `halloc`: the contracts of `do_reserve_and_handle` and `__rust_alloc`, proved from the C library's; `hcpy`: `memcpy`'s, assumed of it. Only the
  way from `L731` to the call takes `hres` and `hcpy`;
- `h`, `hx`, `hc`: INPUT facts about `L567`'s memory, not a proved real entry; their docstrings name the suppliers, or say that there is none on this base;
- `hpcs`: each source row's pc is below its output's offsets' count. NOTHING ON THIS BASE SUPPLIES IT.

The witness for the premises has one pc, so it goes through the count pass's scan in place. THE COUNT PASS'S DISPATCH, for `4097` pcs and two threads or
more, HAS NO WITNESS. -/
theorem finish_to_append [Host] {k kt kc : Nat} {rt : Runtime} {F : FinG} {sb : BitVec 64 → Prop} {rs : BitVec 64}
    (hp : NativeRustcX64.Placed Execute.SegmentsRun.code k) (hpT : NativeRustcX64.Placed Execute.ExecuteRunClosure02.code kt)
    (hpC : NativeRustcX64.Placed Execute.FinishClosure2Closure0.code kc) (_hdk : NativeRustcX64.DfKept) (hd : ClaimDrains rt F.Sd F.cell F.off) (h208 : 208 ≤ F.Sd)
    (hbud : rt.budget ≤ F.Sd) (hres : ReserveSpecFor coreReserveSym 200 8 true rt F.Sr) (hcpy : MemcpySpec rt F.Sm) (halloc : RustAllocSpec rt F.Sa)
    (h : F.FinPre rt) (hx : F.FixPre sb) (hc : F.CntPre rs) (hpcs : F.SrcPcs) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 3625))
    (hrsp : reg st.data .rsp = F.R) (hdf : st.data.df = false) (hmem : st.data.dmem = F.d) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨ (st'.pc = Kraken.label! rowSetAppendSym ∧
      ∃ (σ1 : RtState) (l1 : Nat → BitVec 64 × Nat) (m1 : DataMem) (σ2 : RtState) (l2 : Nat → BitVec 64 × Nat) (m2 : DataMem) (b : BitVec 64)
        (σ' : RtState) (pp : BitVec 64), F.FixOut rt σ1 l1 m1 ∧ F.CntOut rt σ1 l1 m1 σ2 l2 m2 b ∧ F.Called k rt σ2 l2 m2 σ' pp st'.data ∧
        AppendCallPre rt F.Sap F.Sw F.Sd (F.callG m2 l2 σ' pp) st'.data ∧ AppendCallSite rt F.Sap F.Sw F.Sd (F.callG m2 l2 σ' pp) st'.data)) st :=
  finish_to_append_noDf hp hpT hpC hd h208 hbud hres hcpy halloc h hx hc hpcs hpc hrsp hdf hmem

#guard_axioms finish_to_append
#guard_axioms finish_to_append_noDf
#guard_axioms finish_to_append_in
#guard_axioms finish_to_append_abort
#guard_axioms finish_to_append_lines

end

end ProverX64V3Clmul.Pool.FinishCall
