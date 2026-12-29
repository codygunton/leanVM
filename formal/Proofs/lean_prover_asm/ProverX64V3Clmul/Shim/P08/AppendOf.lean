module

public import ProverX64V3Clmul.Shim.P08.Append
public import ProverX64V3Clmul.Shim.P08.RanJoinOf
public import ProverAsm.Runtime.X64.Reserve
public import ProverAsm.Runtime.X64.GrowOneCopies
public import ProverAsm.Runtime.X64.FinishGrow
import ProverAsm.Heavy

/-!
# `AppendCalls` from the runtime's contracts (x86-64)

`AppendCalls.of_contracts`: the bundle of what `finish` takes of the program and the runtime, from the end statements' `RuntimeContracts` and the placed code of the callees, with numeric stack bounds.
Nothing else is assumed: `DfKept` is not needed. `ran_drops_of_contracts'` and `p08AppendCountFixup_of_contracts`: `ran_drops` and `P08AppendCountFixup` without `AppendCalls`.

What each field takes:
- `drains` (`ClaimDrains`): `drain`'s contract (`DrainSpec`, the machine's) at `Sd`, from `RuntimeContracts` for `S0 ≤ Sd ≤ Sw` (`DrainSpecMachine.claims`);
- `budget`: `rt.budget ≤ S0 ≤ Sd`; `memcpy`, `malloc`, `tlsGet`, `plt`, `free`, `freeOut`: the library's contracts, at larger stacks;
- `alloc`: `__rust_alloc` placed, with `malloc` and `posix_memalign`;
- `reserve`, `reserve24`: `do_reserve_and_handle` placed (`reserve_core_spec`), with `finish_grow` placed, `malloc` and `realloc` at `S0`;
- `grow`: `RawVec<Event>::grow_one` placed (`event_spec`), over the same `finish_grow`.
-/

namespace ProverX64V3Clmul.Wave0

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Segments (Prediction Arg LinksBy)
open ProverAsm.Model.Trace (Emit RowSet)
open ProverX64V3Clmul.Hints (GPowHdr DlogTableAt)
open ProverX64V3Clmul.Execute.ExecOnce (SegRunPre)
open ProverX64V3Clmul.Execute.WalkMem (walkFrame)
open ProverX64V3Clmul.Execute.SegRun.Args (argsFrame)
open ProverX64V3Clmul.Execute.SegRun.Top
open ProverX64V3Clmul.Execute.SegRun.Top.Merge (AtRan MergeWrites)
open ProverX64V3Clmul.Execute.SegRun.Top.Leave (EntryPre DispatchCounts)
open ProverX64V3Clmul.Pool.FinishCall

public section

/-- **The placed code of `finish`'s callees**: the nine of `AppendCalls`, `__rust_alloc`, and what `reserve` and `grow` call. -/
structure AppendPlaced [Host] : Prop where
  t02 : ∃ k, Placed ProverX64V3Clmul.Execute.ExecuteRunClosure02.code k
  c20 : ∃ k, Placed ProverX64V3Clmul.Execute.FinishClosure2Closure0.code k
  append : ∃ k, Placed ProverX64V3Clmul.Execute.RowSetAppend.code k
  d0 : ∃ k, Placed ProverX64V3Clmul.Execute.TraceRowsClosure0.code k
  d03 : ∃ k, Placed ProverX64V3Clmul.Execute.TraceRowsClosure03.code k
  d02 : ∃ k, Placed ProverX64V3Clmul.Execute.TraceRowsClosure02.code k
  outDrop : ∃ k, Placed ProverX64V3Clmul.DropGlue.RunVec2.oCode k
  rowSet : ∃ k, Placed ProverX64V3Clmul.DropGlue.RowSet.rsCode k
  seg : ∃ k, Placed ProverX64V3Clmul.DropGlue.Seg.sCode k
  rustAlloc : ∃ k, Placed ProverX64V3Clmul.Isa.RustcRustAlloc.code k
  eventGrowOne : ∃ k, Placed ProverX64V3Clmul.Execute.SegmentsEventGrowOne.code k
  reserveCore : ∃ k, Placed ProverX64V3Clmul.Runtime.ReserveCore.code k
  finishGrow : ∃ k, Placed ProverX64V3Clmul.Runtime.FinishGrowCore.code k

section
variable [Host] {rt : Runtime} {S Sd off S0 Sw : Nat} {z : StackParts} {tb cell : BitVec 64}

/-- **`AppendCalls` from the runtime's contracts**, for the stack bounds `S0 ≤ Sd ≤ Sw`, `S0 + 128 ≤ z.Sr`, `S0 ≤ z.Sm`, `S0 + 16 ≤ z.Sa`, `208 ≤ Sd` and `z.Fit S Sd`. -/
theorem AppendCalls.of_contracts (hR : RuntimeContracts rt S0 Sw tb cell off) (hP : AppendPlaced) (hfit : z.Fit S Sd) (h208 : 208 ≤ Sd)
    (h1 : S0 ≤ Sd) (h2 : Sd ≤ Sw) (hr : S0 + 128 ≤ z.Sr) (hm : S0 ≤ z.Sm) (ha : S0 + 16 ≤ z.Sa) : AppendCalls rt S Sd tb off z := by
  have hd : Sd + 128 ≤ z.Sap := hfit.sd
  obtain ⟨⟨hb, -⟩, hcell, hcpy, -, -, -, hmal, -, hre, hpm, hfree, -, htls, hplt, -⟩ := hR.1
  obtain ⟨_, hra⟩ := hP.rustAlloc
  obtain ⟨_, hpE⟩ := hP.eventGrowOne
  obtain ⟨_, hpR⟩ := hP.reserveCore
  obtain ⟨_, hpF⟩ := hP.finishGrow
  have hdr : ClaimDrains rt Sd (tb + addrOf workerIdDtpoffLabel) off := hcell ▸ (hR.2.1 Sd h1 h2).claims
  exact
    { fit := hfit
      h208 := h208
      budget := by omega
      t02 := hP.t02
      c20 := hP.c20
      append := hP.append
      d0 := hP.d0
      d03 := hP.d03
      d02 := hP.d02
      outDrop := hP.outDrop
      rowSet := hP.rowSet
      seg := hP.seg
      drains := hdr
      reserve := ProverAsm.Runtime.X64.Reserve.reserve_core_spec hpR hpF hmal hre hr (by decide) (by decide) (by decide)
      memcpy := hcpy.up hm
      alloc := ProverAsm.Runtime.X64.RustAlloc.rust_alloc_spec hra (hmal.up (by omega)) hpm ha
      grow := ProverAsm.Runtime.X64.GrowOneCopies.event_spec hpE
        (ProverAsm.Runtime.X64.FinishGrow.fg_spec hpF hmal hre (S := S0 + 80) (Nat.le_refl _)) (by omega)
      malloc := hmal.up (by omega)
      reserve24 := ProverAsm.Runtime.X64.Reserve.reserve_core_spec hpR hpF hmal hre (by omega) (by decide) (by decide) (by decide)
      tlsGet := htls.up (by omega)
      plt := hplt
      free := hfree.up (by omega)
      freeOut := ⟨S0, hfree, by omega⟩ }

end


section
variable [Host]

/-- **`ran_drops` from the runtime's contracts, without `AppendCalls`**: `RuntimeContracts` at `S0` (for the calling thread's block `c.σ0.tls 0` and `SCRATCH` at `off`), the placed code
(`FinPlaced`, `AppendPlaced`), and the stack bounds of `AppendCalls.of_contracts` and `libs_of_contracts` (`S0 + 176 + argsFrame ≤ c.S + walkFrame`). -/
theorem ran_drops_of_contracts' {c : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n : Nat} {es' : List Emit} {bl own : List Region} {σ : RtState}
    {tb : Option GPowHdr} {st : MachineState} {Sd off : Nat} {z : StackParts} {S0 Sw : Nat} {cell : BitVec 64}
    (hp : Placed Execute.SegmentsRun.code c.k) (hL : Layout c) (hpre : EntryPre c) (hdc : DispatchCounts c)
    (hP : FinPlaced) (hPa : AppendPlaced) (hR : RuntimeContracts c.rt S0 Sw (c.σ0.tls 0) cell off) (hdk : DfKept)
    (hS : S0 + 176 + argsFrame ≤ c.S + walkFrame)
    (hfit : z.Fit (c.S + walkFrame) Sd) (h208 : 208 ≤ Sd) (h1 : S0 ≤ Sd) (h2 : Sd ≤ Sw) (hr : S0 + 128 ≤ z.Sr) (hm : S0 ≤ z.Sm) (ha : S0 + 16 ≤ z.Sa)
    (hks : ∀ q, c.KSreads q → c.K.reads q) (hW : ∀ [ObPin], MergeWrites c)
    (h0 : SegRunPre c.K c.E c.rt c.S c.σ0 c.plan c.prog c.threads c.x0 c.es0 c.bl0 c.tb0 c.m0)
    (hro : ReadsOff c) (hoff : ScratchDtpoff off)
    (h : AtRan c s t yp p n es' bl own σ tb st) (hlk : LinksBy s) (hsi : SiteIn c σ tb (bl ++ own) st.data.dmem)
    (hls : Execute.ExecOnce.LinksStatic st.data.dmem c.ma) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨ RetFalse c p n yp st' ∨
      ∃ (bl' own' : List Region) (σ' : RtState) (tb' : Option GPowHdr) (fin : MachineState) (P : PoolPlace) (l : Nat → BitVec 64 × Nat)
        (obl : Nat → List Region) (fx : Nat → List (BitVec 64 × Nat)),
        own' ⊆ own ∧ AtFin c s t yp p n es' bl' own' σ' tb' fin ∧ AtSite c P σ' l tb' (bl' ++ own') fin.data.dmem ∧
          (finG c P σ' l fin.data.dmem obl fx z).RowSetForm fin.data.dmem ∧ DropsEnd c (finG c P σ' l fin.data.dmem obl fx z) obl st') st :=
  ran_drops_of_contracts hp hL hpre hdc hP hR hdk hS hks hW h0 (AppendCalls.of_contracts hR hPa hfit h208 h1 h2 hr hm ha) hro hoff h hlk hsi hls

/-- **`P08AppendCountFixup` from the runtime's contracts**: its premises on the callees (`ClaimDrains` to `Sf + 80 ≤ z.Sap`) are replaced by `RuntimeContracts` for the pool's block and cell
(`P.tbs 0`, `P.cell`, `P.off`), the placed code, and the stack bounds of `AppendCalls.of_contracts` (`P.Sd` for `Sd`). -/
theorem p08AppendCountFixup_of_contracts {c : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n : Nat} {es' : List Emit} {bl own : List Region} {σ : RtState}
    {tb : Option GPowHdr} {st : MachineState} {P : PoolPlace} {l0 : Nat → BitVec 64 × Nat} {z : StackParts} {S0 Sw : Nat}
    (h : AtFin c s t yp p n es' bl own σ tb st) (h0 : SegRunPre c.K c.E c.rt c.S c.σ0 c.plan c.prog c.threads c.x0 c.es0 c.bl0 c.tb0 c.m0)
    (hS : AtSite c P σ l0 tb (bl ++ own) st.data.dmem) (hz : z.Fit (c.S + walkFrame) P.Sd)
    (hp : Placed Execute.SegmentsRun.code c.k) (hPa : AppendPlaced) (hdk : DfKept)
    (hR : RuntimeContracts c.rt S0 Sw (P.tbs 0) P.cell P.off)
    (h208 : 208 ≤ P.Sd) (h1 : S0 ≤ P.Sd) (h2 : P.Sd ≤ Sw) (hr : S0 + 128 ≤ z.Sr) (hm : S0 ≤ z.Sm) (ha : S0 + 16 ≤ z.Sa) :
    ∃ (obl : Nat → List Region) (fx : Nat → List (BitVec 64 × Nat)) (F : FinG),
      F = finG c P σ l0 st.data.dmem obl fx z ∧ F.RowSetForm F.d ∧
      Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
        ∃ (σ1 : RtState) (l1 : Nat → BitVec 64 × Nat) (m1 : DataMem)
          (σ2 : RtState) (l2 : Nat → BitVec 64 × Nat) (m2 : DataMem) (b : BitVec 64)
          (σ' : RtState) (pp : BitVec 64) (m : MachineData) (σE : RtState) (l : Nat → BitVec 64 × Nat),
          F.FixOut c.rt σ1 l1 m1 ∧ F.CntOut c.rt σ1 l1 m1 σ2 l2 m2 b ∧ AtR c.k 4690 F.R st' ∧
          F.Left c.rt l2 m2 σ' pp m (F.dropped obl pp b F.L) F.cntW σE l st'.data.dmem ∧
          (∀ r : RowSet, r.WF → RowSetIn F.d F.rows r.toTables →
            RowSetIn st'.data.dmem F.rows (r.append (F.readParts m2)).toTables) ∧
          ∃ (d1 dS : DataMem) (hh : VecHdr), F.Here c.rt σ2 l2 m2 d1 dS σ' hh pp m ∧
            (∀ b0 ∈ hh.block 200, b0 ∈ σE.live) ∧ BytesAt st'.data.dmem hh.ptr ((F.C σ2 m2).at d1).BE) st := by
  have A := AppendCalls.of_contracts (S := c.S + walkFrame) hR hPa hz h208 h1 h2 hr hm ha
  obtain ⟨_, k1⟩ := A.t02
  obtain ⟨_, k2⟩ := A.c20
  obtain ⟨_, k3⟩ := A.append
  obtain ⟨_, k4⟩ := A.d0
  obtain ⟨_, k5⟩ := A.d03
  obtain ⟨_, k6⟩ := A.d02
  obtain ⟨_, k7⟩ := A.outDrop
  obtain ⟨_, k8⟩ := A.rowSet
  obtain ⟨_, k9⟩ := A.seg
  obtain ⟨Sf, hf, hSf⟩ := A.freeOut
  exact p08AppendCountFixup c s t yp p n es' bl own σ tb st P l0 z _ _ _ _ _ _ _ _ _ Sf h h0 hS hz hp k1 k2 k3 k4 k5 k6 k7 k8 k9 hdk
    (by simpa [hR.1.2.1] using A.drains) A.h208 A.budget A.reserve A.memcpy A.alloc A.grow A.malloc A.reserve24 A.tlsGet A.plt A.free hf hSf

#guard_axioms AppendCalls.of_contracts
#guard_axioms ran_drops_of_contracts'
#guard_axioms p08AppendCountFixup_of_contracts

end

end

end ProverX64V3Clmul.Wave0
