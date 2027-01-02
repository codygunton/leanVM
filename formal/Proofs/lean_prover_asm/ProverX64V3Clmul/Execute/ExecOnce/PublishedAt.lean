module

public import ProverAsm.Contract.Prove.LayoutStage
public import ProverX64V3Clmul.Execute.ExecOnce.PublishLegs
public import ProverX64V3Clmul.Execute.ExecOnce.PlaceStep
public import ProverX64V3Clmul.Shim.OwnLegs
import ProverX64V3Clmul.Runtime.BodyOff
meta import ProverX64V3Clmul.Runtime.BodyOff
meta import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution
meta import Bridge.ProverX64V3Clmul.Code.Witness.LayoutLayoutOf
import ProverAsm.Heavy

/-!
# The published run at the places of one given execution (x86-64)

- **`PublishedAt r … c p d z`**: the execution `r` calls `cpu::prove` at its place `c`, and the places `c ≤ p ≤ d ≤ z` are 23 with the published run, 69 of `prove_execution` with it, and 118 with the build's arguments or 112 with the range error; or at `z` the call of `layout_of` from there stops (`LayoutStop`). Three clauses say how `r` went from one to the next (`Own`);
- `LayoutStop`: a failed allocation inside this call of `layout_of`: `r` came from 69 to the call by `prove_execution`'s own code, and at the stop it has not returned from it;
- **`publish_places`**: from the callees' contracts by steps that `r` passes (`Passed`), `r` comes to `PublishedAt`, or to a stop of `execute_with`. `Y` holds of the address of each state on the way that is not in the functions' own code (`PassedWay`): for the machine's steps `Y` says nothing.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open ProverAsm.Model.End.Repr (CallShape callRepr)
open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement (Input ValidInput)
open ProverAsm.Model.End (HeapBlock EntryTypes)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Orch (Callees)
open ProverAsm.Model.Trace (Emit)
open ProverAsm.Contract.Prove
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced runCode)
open ProverAsm.Contract.Prove.Handoff (ProgramPowersAt LayoutOwn)
open ProverAsm.Contract.Layout (LayoutOfFragErr TablesBuilt proveLayoutOfLoc)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverX64V3Clmul.DispKit
open ProverAsm.Contract.Bus.Callees (layoutOfLabel)
open ProverX64V3Clmul.Shim (cpuProveLabel)


@[expose] public section

/-- **A named stop of `layout_of`'s stage** (`layoutStage`), for the run from its entry with the state `m`. -/
def LayoutNamedStop [Host] (m : MachineData) (q : MachineState) : Prop := ∃ k, Placed ProverX64V3Clmul.Witness.LayoutLayoutOf.code k ∧ StageStop (layoutStage k) ⟨m, Kraken.label! layoutOfLabel⟩ q

/-- **A failed allocation at the place `z` inside the call of `layout_of`** that `prove_execution` makes on the way from the state `m` at its directive 69, which is the place `d`. It is a named stop of `layout_of`'s stage, from the state of `r` at this call. -/
def LayoutStop [Host] (r : Nat → MachineState) (rt : Runtime) (S ke : Nat) (m : MachineData) (d z : Nat) : Prop :=
  ∃ u, d ≤ u ∧ Own r (OnTo118 ke) (Kraken.label! layoutOfLabel) (Host.addrOf (ke + 104)) d u ∧ StopInCall r AllocAbort (Kraken.label! layoutOfLabel) (LayoutEntry rt S ke m) (LayoutBack rt S m) u z ∧ LayoutNamedStop (r u).data (r z)

/-- **The published run of the call of `cpu::prove` at the place `c`, at the places `p`, `d` and `z` of `r`**: on the program `program` in the blocks `bl` with the runtime at `σ`; `m` is the state at the call. `own23`, `own69` and `end_` say how `r` went from one to the next. Or the call of `layout_of` ended in `Ly`. -/
inductive PublishedAt [CallShape] [Host] (r : Nat → MachineState) (Block : Type) (N : ProverAsm.Model.Orch.Execution (EntryTypes RunTrace Block) → Nat → Prop) (Ly : MachineData → Nat → Nat → Prop) (kp ke : Nat)
    (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off : Nat) (x : Input) (σ : RtState) (program : ProverAsm.Model.Shim.Program) (bl : List HeapBlock) (m : MachineData) (c p d z : Nat) : Prop
  | mk {σO σL : RtState} {HO HL : BitVec 64 → Prop} {ebl kbl : List HeapBlock} {y : WalkState GPow} {es : List Emit} {P : Nat} (order : c ≤ p ∧ p ≤ d ∧ d ≤ z)
      (powers : ProgramPowersAt σ m.dmem) (serial : ∃ m1, SerialRun x program m1 y es) (pages : N (serialExec (Block := Block) program y es) P)
      (at23 : AtPublished kp b.rt (publishVocab tb off σ m m.dmem) bl (withPages (serialExec (Block := Block) program y es) P) ⟨y.2.2.toList⟩ ebl kbl m σO HO (r p))
      (own23 : Own r (OnTo23 kp) (Kraken.label! ProverAsm.Contract.Prove.executeWithLabel) (Host.addrOf (kp + 23)) c p) (pc69 : (r d).pc = Host.addrOf (ke + 69))
      (at69 : AtLayoutCall b.rt (publishVocab tb off σ m m.dmem).topoed (execStack b) program bl (withPages (serialExec (Block := Block) program y es) P) ⟨y.2.2.toList⟩ ebl kbl m σL HL (r d).data)
      (own69 : Own r (OnTo69 kp ke) (Kraken.label! "memcpy") (Host.addrOf (kp + 31)) p d)
      (end_ : ((((r z).pc = Host.addrOf (ke + 118) ∧ ∃ σB a, EntryImage.AtBuildStart b.rt tb off (execStack b) program bl (withPages (serialExec (Block := Block) program y es) P) ⟨y.2.2.toList⟩ ebl kbl x.rho σ m σL (r d).data σB HL a (r z).data) ∨
          ((r z).pc = Host.addrOf (ke + 112) ∧ LayoutOfFragErr b.rt (execStack b + 8) σL proveLayoutOfLoc (r d).data (r z).data)) ∧ Own r (OnTo118 ke) (Kraken.label! ProverAsm.Contract.Bus.Callees.layoutOfLabel) (Host.addrOf (ke + 104)) d z) ∨ Ly (r d).data d z)

/-- **`Y` holds of the address of each state on the three stretches**, or the address is in the functions' own code there. -/
def PassedWay [Host] (r : Nat → MachineState) (kp ke : Nat) (Y : Int64 → Prop) (c p d z : Nat) : Prop :=
  Along r (fun q ↦ OnTo23 kp q ∨ Y q) c p ∧ Along r (fun q ↦ OnTo69 kp ke q ∨ Y q) p d ∧ Along r (fun q ↦ OnTo118 ke q ∨ Y q) d z

/-- **The callees' contracts, by steps of `tc`**, for the run of `y` and `es`: `execute_with` with the stops `Stp`, `memcpy`, and `layout_of` with a failed allocation as its stop. -/
structure CalleeRuns [CallShape] [Host] (tc : MachineState → (MachineState → Prop) → Prop) (Block : Type) (Stp : MachineState → Prop) (ke : Nat) (b : ProverX64V3Clmul.Shim.Ctx) (x : Input) (tb : BitVec 64) (off : Nat) (Hm : DataMem → BitVec 64 → Prop)
    (σ : RtState) (program : ProverAsm.Model.Shim.Program) (m : MachineData) (y : WalkState GPow) (es : List Emit) : Prop where
  executor : ∀ C : Callees (EntryTypes RunTrace Block), (∀ p, OnceRuns C (oneRun (serialExec program y es) ⟨y.2.2.toList⟩) x p) →
    ExecuteWithSharedBy tc Stp (publishVocab tb off σ m m.dmem) (callRepr.only (· = program)) C (pagedReprOf Block PagesOf) b.rt (b.S - 1024) x (fun q ↦ callMine b.S m q ∨ HeldMem σ (Hm m.dmem) q) σ m
  copy : ProverX64V3Clmul.Shim.CpuProve.MemcpyBy b.rt tc (b.S - 1024)
  layout : ∀ d g m, LayoutEntry b.rt (execStack b) ke d g m →
    Eventually tc (fun q ↦ (q.pc = retOf m ∧ rspOf q.data = rspOf m + 8#64 ∧ LayoutBack b.rt (execStack b) d g m q.data) ∨ LayoutNamedStop m q) ⟨m, Kraken.label! layoutOfLabel⟩

end

/-- The return address of the call of `layout_of` is beside `layout_of`. -/
private theorem layout_ret : offOk ProverX64V3Clmul.Prove.CpuProveExecution.code 112 ProverX64V3Clmul.Witness.LayoutLayoutOf.code 0 = true := by heavy_decide

private theorem site104 : siteOk ProverX64V3Clmul.Prove.CpuProveExecution.code 104 = true := by heavy_decide

private theorem layout_first : ProverX64V3Clmul.Witness.LayoutLayoutOf.code[0]? = some (.label layoutOfLabel) := by heavy_decide

public section

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : Input} {tb : BitVec 64} {off kp ke : Nat} {Block : Type} {ex : LeanVM.Semantics.Execution x.prog}

private theorem ret_ne (hke : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code ke) (hlc : ∃ k, Placed ProverX64V3Clmul.Witness.LayoutLayoutOf.code k) : Host.addrOf (ke + 104) ≠ Kraken.label! layoutOfLabel := fun e ↦ by
  obtain ⟨k, hk⟩ := hlc
  obtain ⟨p, h1, h2, -, h3, h4⟩ := site_in site104 hke
  exact off_first layout_ret hke hk ⟨p, by omega, h3, (hk.label (j := 0) layout_first).symm.trans (e.symm.trans h4)⟩

/-- A named stop of `layout_of` is a failed allocation. -/
theorem LayoutNamedStop.abort {m : MachineData} {q : MachineState} (h : LayoutNamedStop m q) : AllocAbort q := let ⟨_, _, h⟩ := h; layoutStage_abort h

/-- **The three stretches between places of `r`.** -/
theorem legSteps_place {r : Nat → MachineState} (hr : Trace r) {c : Nat} {m : MachineData} (hkp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp) (hke : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code ke) (hlc : ∃ k, Placed ProverX64V3Clmul.Witness.LayoutLayoutOf.code k)
    (hρ : 1 ≤ (reg m .r9).toNat ∧ (reg m .r9).toNat ≤ 4) {tc : MachineState → (MachineState → Prop) → Prop} {Y : Int64 → Prop} (hp : Passed r c Y tc) {Stp : MachineState → Prop} {B : MachineData → Nat → Prop} :
    LegStepsBy tc (fun d ↦ CallEnds r c (Kraken.label! layoutOfLabel) Y (B d)) kp ke m
      (PlaceStep r c (Seg r (OnTo23 kp) (Kraken.label! ProverAsm.Contract.Prove.executeWithLabel) (Host.addrOf (kp + 23)) Y) fun u ↦ ∃ n, u ≤ n ∧ Stp (r n))
      (PlaceStep r c (Seg r (OnTo69 kp ke) (Kraken.label! "memcpy") (Host.addrOf (kp + 31)) Y) fun _ ↦ False)
      (fun d ↦ PlaceStep r c (Seg r (OnTo118 ke) (Kraken.label! layoutOfLabel) (Host.addrOf (ke + 104)) Y) (B d)) Stp fun _ _ ↦ False :=
  { entry := (entry_body hkp hρ).imp fun _ _ ↦ stepOn_place hr
    executor := calls_place hp fun _ n h1 h2 ↦ ⟨n, h1, h2⟩
    afterExec := (afterExec_body hkp).imp fun _ _ ↦ stepOn_place hr
    afterCopy := (afterCopy_body hkp).imp fun _ _ ↦ stepOn_place hr
    okRun := (okRun_body hkp).imp fun _ _ ↦ stepOn_place hr
    copy := calls_place hp fun _ _ _ h ↦ h
    head := fun h hu ↦ (head_body hke h hu).of_imp fun _ _ ↦ stepOn_place hr
    layoutStart := fun _ h ↦ (c0_body hke h).imp fun _ _ ↦ stepOn_place hr
    layoutEnd := fun _ ↦ (cL_body hke).imp fun _ _ ↦ stepOn_place hr
    layout := fun _ ↦ callEnds_place (ret_ne hke hlc) }

/-- **From the call of `cpu::prove` at the place `c` of `r` to the published run at its places, or to a stop of `execute_with`** (see the module's docstring). -/
theorem publish_places [CallShape] (hke : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code ke) (hkp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp) (hlc : ∃ k, Placed ProverX64V3Clmul.Witness.LayoutLayoutOf.code k) (L : BuildRunLink) (hS0 : 3968 ≤ b.S)
    (hv : ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4)
    -- `r` is one execution, which passes the steps of `tc` from `c` on.
    {r : Nat → MachineState} (hr : Trace r) {c : Nat} {tc : MachineState → (MachineState → Prop) → Prop} {Y : Int64 → Prop} (hp : Passed r c Y tc)
    -- The statement's executor halts.
    (hex : LeanVM.Prover.Exec.execute x.prog x.input x.adv = .ok ex)
    -- The call of `cpu::prove`, and the callees' contracts for the serial run.
    {Hm : DataMem → BitVec 64 → Prop} {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData} (A : AtProve b tb (tb + addrOf workerIdDtpoffLabel) off Hm x σ program bl m) (hap : ProverX64V3Clmul.Shim.ProgramApart bl m) (htab : TablesBuilt m.dmem)
    (hc : r c = ⟨m, Kraken.label! cpuProveLabel⟩) {Stp : MachineState → Prop} (hcal : ∀ y es m1, SerialRun x program m1 y es → CalleeRuns tc Block Stp ke b x tb off Hm σ program m y es) :
    (∃ p d z, PublishedAt r Block PagesOf (LayoutStop r b.rt (execStack b) ke) kp ke b tb off x σ program bl m c p d z ∧ PassedWay r kp ke Y c p d z) ∨ ∃ n, c ≤ n ∧ Stp (r n) := by
  obtain ⟨y, es, hrate, hpow0, hser, hrun⟩ := publish_legs_by (Block := Block) (tc := tc) (Stp := Stp) (Ly := fun _ _ ↦ False)
    (tc₃ := fun d ↦ CallEnds r c (Kraken.label! layoutOfLabel) Y fun u ↦ ∃ n, (StopInCall r AllocAbort (Kraken.label! layoutOfLabel) (LayoutEntry b.rt (execStack b) ke d) (LayoutBack b.rt (execStack b) d) u n ∧ LayoutNamedStop (r u).data (r n)) ∧ Along r Y u n)
    hke hkp L hS0 hv hρ hex A hap htab fun y es m1 h ↦ ⟨(hcal y es m1 h).executor, (hcal y es m1 h).copy, fun d _ ↦ callEnds_named (E := AllocAbort) (G := LayoutNamedStop) (P := LayoutEntry b.rt (execStack b) ke d) (Q := LayoutBack b.rt (execStack b) d) hp (fun _ _ h ↦ h.abort) ((hcal y es m1 h).layout d _)⟩
  rcases along_seg (hrun (legSteps_place hr hkp hke hlc (hrate ▸ hρ) hp)) (Nat.le_refl c) hc with ⟨p, hcp, o23, h⟩ | ⟨u, h1, -, n, h2, h3⟩
  swap
  · exact .inr ⟨n, Nat.le_trans h1 h2, h3⟩
  rcases h with h | ⟨P, hP, ebl, kbl, σO, HO, h23, h⟩
  · exact .inr ⟨p, hcp, h⟩
  rcases along_seg h hcp rfl with ⟨d, hpd, o69, hpc69, σL, HL, h69, h⟩ | ⟨_, -, -, h⟩
  swap
  · exact h.elim
  have hcd := Nat.le_trans hcp hpd
  rcases along_seg h hcd rfl with ⟨z, hdz, o, h⟩ | ⟨u, hdu, o, z, h, hy⟩
  · refine .inl ⟨p, d, z, .mk ⟨hcp, hpd, hdz⟩ hpow0 hser hP h23 o23.1 hpc69 h69 o69.1 (.inl ⟨?_, o.1⟩), o23.2, o69.2, o.2⟩
    exact h.imp id fun h ↦ h.resolve_right id
  · exact .inl ⟨p, d, z, .mk ⟨hcp, hpd, Nat.le_trans hdu h.1.1⟩ hpow0 hser hP h23 o23.1 hpc69 h69 o69.1 (.inr ⟨u, hdu, o.1, h⟩), o23.2, o69.2, o.2.trans fun k h1 h2 ↦ .inr (hy k h1 h2)⟩

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.legSteps_place
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.publish_places
