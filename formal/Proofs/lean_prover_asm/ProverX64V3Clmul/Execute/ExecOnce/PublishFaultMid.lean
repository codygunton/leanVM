module

public import ProverAsm.Contract.Prove.Handoff.FaultPublish
public import ProverX64V3Clmul.Execute.ExecOnce.PublishThroughSecond
public import ProverX64V3Clmul.Shim.ExecuteWithSecondFact
import all ProverX64V3Clmul.Execute.ExecOnce.PublishThroughSecond
import ProverAsm.Heavy

/-!
# A run that fails, through directive 23 of `cpu::prove` (x86-64)

`publish_fault` goes from `cpu::prove`'s call to its return with the fault and names no state between. **`publish_fault_mid`**: from each return of a call of `execute_once` with the error the run comes to 23, `execute_with`'s
return, and from there to `cpu::prove`'s return with the fault (`FaultAt23`); after a first return with no result, first to the second call. It takes no contract of `execute_once`. A fact `Q` of the shared bytes that the call with the error leaves, as `TOPOLOGY` set, holds at `cpu::prove`'s return. **`publish_fault_at23`**: from the call to 23, by such a contract, for each run that fails.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Prove ProverAsm.Contract.Layout ProverAsm.Model.End ProverAsm.Statement
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Execute (ExecError)
open ProverX64V3Clmul.Shim
open LeanVM.Prover
open ProverX64V3Clmul.Shim.CpuProve (AtWith with_called)
open ProverX64V3Clmul.Shim.ExecuteWith (OnceLeft once_called second_called_fact)

/-- **Directive 23 at `p` for a run that fails with `e`**, in the call of `cpu::prove` at `m0`: `execute_with` returned with the error, and from there each run comes to `cpu::prove`'s return with it. -/
@[expose] public def FaultAt23 [Host] (Block : Type) (k : Nat) (V : ExecVocab) (rt : Runtime) (S : Nat) (σ0 : RtState) (H0 : BitVec 64 → Prop) (x : ProverAsm.Statement.Input) (program : ProverAsm.Model.Shim.Program) (e : ExecError)
    (m0 : MachineData) (p : MachineState) : Prop :=
  p.pc = Host.addrOf (k + 23) ∧ Eventually (step1 Host.exe) (Handoff.CpuFaultReturn Block V rt S σ0 H0 x program e m0) p

public section

/-- **From `cpu::prove`'s call to the first call of `execute_once` with its precondition, and from each return `r` of it, for a run that fails with `e`**: 23 with the error; or, where it gives no result, the second call with its
precondition, and 23 from each return of that. For `tp = true`, where `TOPOLOGY` is set at `cpu::prove`'s call, the calls of `execute_once` come with it set. `Q`: a fact of the shared bytes that each return with a result has; `Vr`: the shared memory
with it, which `cpu::prove`'s return has. -/
theorem publish_fault_mid [ProverAsm.Model.End.Repr.CallShape] [Host] {tp : Bool} {Block : Type} {rt : Runtime} {tb : BitVec 64} {off S Sc So : Nat} {σs σ0 : RtState} {ms m0 : MachineData} {H0 : BitVec 64 → Prop} {x : ProverAsm.Statement.Input}
    {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {k k' : Nat} {e : ExecError} {Vr : ExecVocab} {Q : DataMem → Prop}
    (hQ : (publishVocab tb off σ0 m0 m0.dmem).Keeps Q) (hV : ∀ {σ d H}, (publishVocab tb off σ0 m0 m0.dmem).Sh.At σ d H → Q d → Vr.Sh.At σ d H) (hp : Placed ProverX64V3Clmul.Prove.CpuProve.code k)
    (hpw : Placed ProverX64V3Clmul.Execute.ExecuteExecuteWith.code k') (h : PublishStart rt tb off S x program bl x.rho σ0 H0 m0)
    (hsh : SharedCall ProverAsm.Model.End.Repr.callRepr tb (tb + addrOf workerIdDtpoffLabel) off σs ms H0 S σ0 program bl m0) (hT : tp = true → ∃ T, TopologyAt T m0.dmem)
    -- A representation of the witness that the calls of `execute_once` get.
    {PR : ProgramRepr} (hpre0 : CpuProvePreGot PR rt S σ0 x program bl x.rho m0) (hin0 : InputsOff PR H0 (fun _ ↦ False) S σ0 program bl m0)
    (hmc : MemcpySpec rt Sc) (hfree : FreeSpec rt Sc) (hSo : So + 672 ≤ Sc) (hS : Sc + 1024 ≤ S) :
    Eventually (step1 Host.exe) (fun c ↦ (∃ w, ProverX64V3Clmul.Shim.CpuProve.AtWith k m0 w ∧ ProverX64V3Clmul.Shim.ExecuteWith.AtFirstOnce k' w.data c) ∧
      ExecuteOncePre ((publishVocab tb off σ0 m0 m0.dmem).topoIf tp) (fun p ↦ callMine S m0 p ∨ HeldMem σ0 H0 p) σ0 m0 (PR.only (· = program)) rt So σ0 H0 x program bl true c.data ∧
      ∀ r : MachineState, r.pc = retOf c.data → rspOf r.data = rspOf c.data + 8#64 →
        ∀ σ1 H1, OnceLeft ((publishVocab tb off σ0 m0 m0.dmem).topoIf tp) (faultRun e) (faultRepr Block) rt So σ0 H0 program true c.data r.data σ1 H1 → (fieldOf r.data.dmem (reg c.data .rdi) 0 ≠ 2 ^ 64 - 1 → Q r.data.dmem) →
        Eventually (step1 Host.exe) (fun c2 ↦
          (fieldOf r.data.dmem (reg c.data .rdi) 0 ≠ 2 ^ 64 - 1 ∧ FaultAt23 Block k Vr rt S σ0 H0 x program e m0 c2) ∨
          fieldOf r.data.dmem (reg c.data .rdi) 0 = 2 ^ 64 - 1 ∧ c2.pc = Kraken.label! executeOnceLabel ∧
            ExecuteOncePre ((publishVocab tb off σ0 m0 m0.dmem).topoIf tp) (fun p ↦ callMine S m0 p ∨ HeldMem σ0 H0 p) σ0 m0 (PR.only (· = program)) rt So σ1 H1 x program bl false c2.data ∧
            ∀ r2 : MachineState, r2.pc = retOf c2.data → rspOf r2.data = rspOf c2.data + 8#64 →
              ExecuteOncePost ((publishVocab tb off σ0 m0 m0.dmem).topoIf tp) (faultRun e) (faultRepr Block) rt So σ1 H1 program false c2.data r2.data → Q r2.data.dmem →
              Eventually (step1 Host.exe) (FaultAt23 Block k Vr rt S σ0 H0 x program e m0) r2) r)
      ⟨m0, Kraken.label! cpuProveLabel⟩ := by
  have hpre : CpuProvePreGot (PR.only (· = program)) rt S σ0 x program bl x.rho m0 := by
    obtain ⟨g1, g2, g3, g4⟩ := hpre0
    exact ⟨g1, g2, ProverAsm.Model.End.programAt_only.2 ⟨g3, rfl⟩, g4⟩
  have hin : InputsOff (PR.only (· = program)) H0 (fun _ ↦ False) S σ0 program bl m0 := by
    obtain ⟨g1, wbl, g2, g3⟩ := hin0
    exact ⟨g1, wbl, g2, g3⟩
  have hsh0 : SharedAt (publishVocab tb off σ0 m0 m0.dmem) S σ0 H0 [(reg m0 .rdi, 296), (reg m0 .rsi, 216), (reg m0 .r8, 48)] m0 := ⟨tabled_start h.shared.1, h.shared.2⟩
  have hrate := h.rate
  have hr9 : (reg m0 .r9).toNat = x.rho := hpre.2.2.2.2.2.2.2.2.2.1
  rw [← hr9] at hpre hrate
  have hl : ∀ q, scratchRet m0 S q → ∀ b ∈ σ0.live, ¬ InRange b.1 b.2 q := fun q hq ↦ hsh.live q (.inl hq)
  have hZ : ∀ q, scratchRet m0 S q → callMine S m0 q := fun _ ↦ .inl
  have hO : ∀ q, (∃ o ∈ [(reg m0 .rdi, 296), (reg m0 .rsi, 216), (reg m0 .r8, 48)], InRange o.1 o.2 q) → callMine S m0 q := fun _ ↦ .inr
  obtain ⟨-, -, hpre'⟩ := seg_pre (Z := callMine S m0) (V := publishVocab tb off σ0 m0 m0.dmem) hpre hsh0 hin hsh.hole hl hZ hO
  rw [show Kraken.label! cpuProveLabel = Host.addrOf k from hp.label (j := 0) rfl]
  refine (with_called hp (show 1024 ≤ S by omega) hrate hpre').bind fun w hw ↦ ?_
  obtain ⟨-, hback, -⟩ := with_in_post (Sc := Sc) (Z := callMine S m0) (V := publishVocab tb off σ0 m0 m0.dmem) hw hrate hpre hsh0 hin hsh.hole hl hZ hO hS
  have hI := (with_in_post (Sc := Sc) (Z := callMine S m0) (V := (publishVocab tb off σ0 m0 m0.dmem).topoIf tp) hw hrate hpre ⟨ExecVocab.topoIf_entry hsh0.1 hT, hsh0.2⟩ hin hsh.hole hl hZ hO hS).1
  obtain ⟨w, pc⟩ := w
  obtain rfl : pc = Host.addrOf k' := hw.pc.trans (hpw.label (j := 0) rfl)
  have hrun := faultCallees_runs (Block := Block) e x program
  have hQ' : ((publishVocab tb off σ0 m0 m0.dmem).topoIf tp).Keeps Q := fun _ _ _ _ h ↦ hQ (ExecVocab.topoIf_base h)
  have hx0 : Fixed (outKept σ0 m0 H0) (SrcByte σ0 m0) σ0 m0.dmem :=
    ⟨fun p hp ↦ ⟨((publishVocab tb off σ0 m0 m0.dmem).Sh.off hsh0.1 p hp.1).1, ((publishVocab tb off σ0 m0 m0.dmem).Sh.off hsh0.1 p hp.1).2.1, ((publishVocab tb off σ0 m0 m0.dmem).Sh.off hsh0.1 p hp.1).2.2, hp.2⟩,
      fun b hb _ hin ↦ .inr (.inr ⟨b, hb, hin⟩)⟩
  have hv := rtPre_view hpre.1 hsh0.1 hx0 fun p hp ↦ (hsh0.2 p (hp.elim id fun hp ↦ .inl hp.1)).1
  -- 23, and from there `cpu::prove`'s return, with the fact that `execute_with` left
  have fin : ∀ {st : MachineState}, ExecuteWith.Done ((publishVocab tb off σ0 m0 m0.dmem).topoIf tp) (faultCallees (Block := Block) e) (faultRepr Block) rt Sc σ0 H0 x program w st → Q st.data.dmem →
      FaultAt23 Block k Vr rt S σ0 H0 x program e m0 st := fun {st} ⟨d1, d2, d3⟩ q ↦ by
    obtain ⟨s, p1, p2, p3, p4, ebl, kbl, -, p5⟩ := hback st d3.base
    obtain ⟨k1, k2⟩ := hw.rest_err (e := e) (Ex := fun _ _ d _ _ ↦ Q d.dmem) (rt' := segRt (sharedRt rt Vr.Sh (outKept σ0 m0 H0) (SrcByte σ0 m0)) (callMine S m0) (view σ0 H0 (outKept σ0 m0 H0)) m0)
      hp hrate hpre' rfl (fun hI hE ↦ inv_fact hQ hV hI hE) (memcpyBy_run (tc := step1 Host.exe) hmc _ _ _ _ _ _) (freeSpec_seg (hfree.shared Vr.Sh _ _)) hS d1 d2 ⟨s, p1, p2, p3, p4, ebl, kbl, q, p5⟩
    refine ⟨k1, k2.mono fun f ⟨a, b, s1, hr, d1, d2, bl', d3, d4⟩ ↦ ?_⟩
    obtain ⟨r1, rfl, hr, hs⟩ := rtPostW_unseg_at hv hsh.hole hZ hr
    have d4 := owned_unseg hsh.hole d4 hs
    have hd2 : KeepsLivePos _ _ := fun b hb h0 ↦ mem_seg.mp (d2 b (mem_seg.mpr hb) h0)
    obtain ⟨r', H', rfl, hc, hs', hx'⟩ := rtPostRel_unview hr.1
    have ee : ∀ G : BitVec 64 → Prop, (fun p ↦ G p ∨ HeldMem σ0 H0 p ∨ outKept σ0 m0 H0 p) = fun p ↦ G p ∨ HeldMem σ0 H0 p :=
      fun G ↦ funext fun p ↦ propext ⟨Or.imp_right (·.elim id fun h ↦ .inl h.1), Or.imp_right .inl⟩
    rw [ee, ee] at hc
    have hf : CpuSharedRet Vr (faultCallees (Block := Block) e) rt S (callMine S m0) x program (reg m0 .r9).toNat σ0 H0 m0 f.data :=
      ⟨r', H', hc, d1, fun b hb hm ↦ mem_view.mp (mem_seg.mp (d2 b (mem_seg.mpr (mem_view.mpr ⟨hb, hm⟩)) (hpre.1.2.2.1.2.2 b hb).2.2.2.2.1)), hs', hs.unview hx', hr, d1, hd2, bl', d3, d4⟩
    rw [hr9] at hf
    exact ⟨a, b, hf⟩
  refine (once_called hpw (show 672 ≤ Sc by omega) hI).mono fun c hc ↦ ⟨⟨_, hw, hc⟩, hc.pre hSo hI, fun r k1 k2 σ1 H1 k3 kq ↦ ?_⟩
  obtain ⟨g, hA⟩ := hc.back_left hSo hI k1 k2 k3
  rw [hc.slot] at kq ⊢
  refine (second_called_fact hpw hrun hSo hI hA hQ' kq).mono fun c2 h ↦ h.imp (.imp_right fun h ↦ fin h.1 h.2) (.imp_right fun h2 ↦ ?_)
  obtain ⟨_, -, g2, g3⟩ := h2.rest_fact hpw hrun (show 672 ≤ Sc by omega) hI hQ'
  exact ⟨h2.pc, g2, fun r2 a1 a2 a3 a4 ↦ (g3 r2 a1 a2 a3 a4).mono fun _ h ↦ fin h.1 h.2⟩

/-- A call without segments that fails gives the error, not `None`. -/
theorem faultRun_some {Block : Type} {e : ExecError} {program : ProverAsm.Model.Shim.Program} (ks : ProverAsm.Model.Orch.Blocks) : ¬ faultRun (Block := Block) e program false (.ok none) ks :=
  fun ⟨h, _⟩ ↦ h.elim (fun h ↦ Bool.false_ne_true h.1) fun h ↦ by cases h

/-- **From `cpu::prove`'s call to 23 with the error, or a stop of `execute_once`'s contract** (`hone`), for each run that fails: also where the main frame alone is too large, so that `segments::run` is never called. A fact `Q` of the shared bytes that `execute_once` leaves with the error holds at `cpu::prove`'s return (`Vr`). -/
theorem publish_fault_at23 [ProverAsm.Model.End.Repr.CallShape] [Host] {tp : Bool} {Block : Type} {rt : Runtime} {tb : BitVec 64} {off S Sc So : Nat} {σs σ0 : RtState} {ms m0 : MachineData} {H0 : BitVec 64 → Prop} {x : ProverAsm.Statement.Input}
    {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {k k' : Nat} {e : ExecError} {Stp : MachineState → Prop} {Vr : ExecVocab} {Q : DataMem → Prop}
    (hQ : (publishVocab tb off σ0 m0 m0.dmem).Keeps Q) (hV : ∀ {σ d H}, (publishVocab tb off σ0 m0 m0.dmem).Sh.At σ d H → Q d → Vr.Sh.At σ d H) (hp : Placed ProverX64V3Clmul.Prove.CpuProve.code k)
    (hpw : Placed ProverX64V3Clmul.Execute.ExecuteExecuteWith.code k') (h : PublishStart rt tb off S x program bl x.rho σ0 H0 m0)
    (hsh : SharedCall ProverAsm.Model.End.Repr.callRepr tb (tb + addrOf workerIdDtpoffLabel) off σs ms H0 S σ0 program bl m0) (hT : tp = true → ∃ T, TopologyAt T m0.dmem) (hmc : MemcpySpec rt Sc) (hfree : FreeSpec rt Sc) (hSo : So + 672 ≤ Sc) (hS : Sc + 1024 ≤ S)
    (hone : ExecuteOnceFact Stp ((publishVocab tb off σ0 m0 m0.dmem).topoIf tp) Q (ProverAsm.Model.End.Repr.callRepr.only (· = program)) (faultRun e) (faultRepr Block) rt So x (fun p ↦ callMine S m0 p ∨ HeldMem σ0 H0 p) σ0 m0) :
    Eventually (step1 Host.exe) (fun p ↦ FaultAt23 Block k Vr rt S σ0 H0 x program e m0 p ∨ Stp p) ⟨m0, Kraken.label! cpuProveLabel⟩ := by
  refine (publish_fault_mid (tp := tp) (Block := Block) (e := e) hQ hV hp hpw h hsh hT h.pre h.inputs hmc hfree hSo hS).bind fun c ⟨⟨_, _, c1⟩, c2, hgo⟩ ↦ ?_
  obtain ⟨m, pc⟩ := c
  obtain rfl : pc = Kraken.label! executeOnceLabel := c1.pc
  refine (hone _ _ _ _ _ m c2).bind fun r hr ↦ ?_
  rcases hr with ⟨k1, k2, hr⟩ | hr
  swap
  · exact .done _ (.inr hr)
  obtain ⟨σ1, H1, k3, kq⟩ := hr.left
  refine (hgo r k1 k2 σ1 H1 k3 kq).bind fun c h2 ↦ ?_
  rcases h2 with ⟨-, h23⟩ | ⟨-, e1, g2, g3⟩
  · exact .done _ (.inl h23)
  obtain ⟨m2, pc⟩ := c
  obtain rfl : pc = Kraken.label! executeOnceLabel := e1
  refine (hone _ _ _ _ _ m2 g2).bind fun r2 hr2 ↦ ?_
  rcases hr2 with ⟨a1, a2, a3⟩ | hr2
  · exact (g3 r2 a1 a2 a3.post (a3.fact faultRun_some)).mono fun _ ↦ .inl
  · exact .done _ (.inr hr2)

end

end ProverAsm.Contract.Prove.EntryImage

#guard_axioms ProverAsm.Contract.Prove.EntryImage.publish_fault_mid
#guard_axioms ProverAsm.Contract.Prove.EntryImage.publish_fault_at23
