module

public import ProverX64V3Clmul.Execute.ExecOnce.PublishThroughSecond
public import ProverAsm.Contract.Prove.PoolOf
import all ProverX64V3Clmul.Execute.ExecOnce.PublishThroughSecond
import ProverX64V3Clmul.Execute.ExecOnce.TopoBase
import ProverAsm.Heavy

/-!
# From the calls of `execute_once` to `prove_execution`'s entry, with the pool named (x86-64)

**`to_second_once_pool`**: `to_second_once_back` with two states of the shared memory. Up to the return of `execute_with` its state is `V` with `PoolOf W`, and at `prove_execution`'s entry the pool, if there is one, is in `W`. The walk from that return on is with the
state `V` alone. So at a return of `prove_execution` nothing is asked of the pool: the build can set one up that is not in `W`.

- `post_unpooled`: `execute_with`'s postcondition without the fact, for that walk.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Prove ProverAsm.Contract.Layout ProverAsm.Model.End ProverAsm.Statement
open ProverAsm.Statement.Build.X64 (gPowTablesLabel)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverX64V3Clmul.Shim
open LeanVM LeanVM.Prover ProverAsm.Model.Orch
open ProverX64V3Clmul.Shim.CpuProve (AtWith with_called)
open ProverX64V3Clmul.Shim.ExecuteWith (AtFirstOnce OnceLeft once_called second_called)

public section

theorem SharedReturn.unpooled [Kraken.Labels] {Trace Block : Type} {V : ExecVocab} {hV : HasPool V} {W : BitVec 64 → Prop} {XR : ExecRepr Trace Block} {rt : Runtime} {S : Nat} {Z : BitVec 64 → Prop} {σ0 σ σ' : RtState}
    {m0 m m' : MachineData} {e : Execution (EntryTypes Trace Block)} {ks : Blocks} {bl ebl kbl : List HeapBlock} {H H' : BitVec 64 → Prop} (h : SharedReturn (V.pooled hV W) XR rt S Z σ0 m0 e ks bl σ H σ' H' m m' ebl kbl) :
    SharedReturn V XR rt S Z σ0 m0 e ks bl σ H σ' H' m m' ebl kbl ∧ PoolOf W m'.dmem :=
  ⟨⟨h.pre, ⟨h.shared.1.1, h.shared.2⟩, h.objs, h.live, h.run, h.step.unpooled.1, h.vec, h.out, h.tag, h.exec, h.topo⟩, h.step.unpooled.2⟩

/-- What the runtime of `cpu::prove`'s walk keeps with the fact, it keeps without it. -/
theorem inv_unpooled [Kraken.Labels] {V : ExecVocab} {hV : HasPool V} {W : BitVec 64 → Prop} {rt : Runtime} {Z K P : BitVec 64 → Prop} {σv σ : RtState} {m0 : MachineData} {d : DataMem}
    (h : (segRt (sharedRt rt (V.pooled hV W).Sh K P) Z σv m0).Inv σ d) : (segRt (sharedRt rt V.Sh K P) Z σv m0).Inv σ d := by
  obtain ⟨⟨s, hs, ⟨r, H, d₁, h1, h2, h3, ⟨h4, h4'⟩, h5⟩, hr⟩, hw⟩ := h
  exact ⟨⟨s, hs, ⟨r, H, d₁, h1, h2, h3, ⟨h4.1, h4'⟩, h5⟩, hr⟩, hw⟩

/-- **`execute_with`'s postcondition without the fact.** -/
theorem post_unpooled [Kraken.Labels] {Trace Block : Type} {V : ExecVocab} {hV : HasPool V} {W : BitVec 64 → Prop} {B : List HeapBlock → List HeapBlock → Prop} {C : Callees (EntryTypes Trace Block)} {XR : ExecRepr Trace Block}
    {rt : Runtime} {Z K P : BitVec 64 → Prop} {σv σ : RtState} {m0 m m' : MachineData} {S : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program}
    (h : CpuProve.ExecuteWithPostB B C XR (segRt (sharedRt rt (V.pooled hV W).Sh K P) Z σv m0) S σ x program m m') : CpuProve.ExecuteWithPostB B C XR (segRt (sharedRt rt V.Sh K P) Z σv m0) S σ x program m m' := by
  obtain ⟨σ', ⟨⟨h1, h2, h3⟩, h4⟩, h5⟩ := h
  exact ⟨σ', ⟨⟨h1, inv_unpooled h2, h3⟩, h4⟩, h5⟩

section
variable [Host] {Trace Block : Type} {V : ExecVocab} {PR : ProgramRepr} {C : Callees (EntryTypes Trace Block)}
  {XR : ExecRepr Trace Block} {rt : Runtime} {Z : BitVec 64 → Prop} {σ0 : RtState} {H0 : BitVec 64 → Prop}
  {m0 : MachineData} {S Sc So kp kw : Nat} {x : Input} {e : Execution (EntryTypes Trace Block)} {ks : Blocks} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {w c : MachineState}

/-- **`to_second_once_back` with the pool named** (`hWm`: at `cpu::prove`'s call), up to `prove_execution`'s entry, and with nothing asked of it at a return of `prove_execution`. -/
theorem to_second_once_pool {hV : HasPool V} {W : BitVec 64 → Prop} (hWm : PoolOf W m0.dmem) {tp : Bool} {ι : Type} {R : OnceRel Trace Block} (hp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp) (hpw : Placed ProverX64V3Clmul.Execute.ExecuteExecuteWith.code kw) {ρ : Nat}
    (hρ : 1 ≤ ρ ∧ ρ ≤ 4) (hpre : CpuProvePreGot PR rt S σ0 x program bl ρ m0)
    (hsh : SharedAt V S σ0 H0 [(reg m0 .rdi, 296), (reg m0 .rsi, 216), (reg m0 .r8, 48)] m0) (hT : tp = true → ∃ T, TopologyAt T m0.dmem)
    (hin : InputsOff PR H0 (fun _ ↦ False) S σ0 program bl m0) (hu : HoleUnmapped m0.dmem) (hl : ∀ q, scratchRet m0 S q → ∀ b ∈ σ0.live, ¬ InRange b.1 b.2 q)
    (hZ : ∀ q, scratchRet m0 S q → Z q)
    (hO : ∀ q, (∃ o ∈ [(reg m0 .rdi, 296), (reg m0 .rsi, 216), (reg m0 .r8, 48)], InRange o.1 o.2 q) → Z q)
    (hC : C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks)) (hrun : OnceRuns C R x program)
    {Stp' : ι → List HeapBlock → List HeapBlock → MachineState → Prop} {XR' : ι → ExecRepr Trace Block}
    (hX : ∀ {d a e bl}, XR.execAt d a e bl → ∃ i, (XR' i).execAt d a e bl) (hLn : ∀ i {d p n ks}, XR.lanesAt d p n ks → (XR' i).lanesAt d p n ks)
    (hpe : ∀ i r H ebl kbl m, ProveExecutionFreedPre PR (XR' i) rt Sc r x program bl e ks ebl kbl ρ m →
      SharedAt V.topoed Sc r H [(reg m .rdi, 296), (reg m .rsi, 216), (reg m .rdx, 296), (reg m .rcx, 24), (reg m .r8, 48)] m →
      (∀ b ∈ bl ++ ebl ++ kbl, ¬ Meets H b) → RunSeg (fun p ↦ Z p ∨ HeldMem σ0 H0 p) σ0 m0 r m → HeldIn (fun p ↦ Z p ∨ HeldMem σ0 H0 p) σ0 m0 r H → ExecutionArgs m0 m →
      BlocksAt (OwnBlocks σ0 H0) m0 Sc r H (ebl ++ kbl) m → PoolOf W m.dmem →
      (∀ u : MachineState, u.pc = retOf m → rspOf u.data = rspOf m + 8#64 → ExecutionSharedRet V.topoed C rt Sc x program e ks ebl kbl ρ r H m u.data →
        Eventually (step1 Host.exe) (fun st ↦ st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ CpuSharedRet V.topoed C rt S Z x program ρ σ0 H0 m0 st.data) u) →
      Eventually (step1 Host.exe) (Stp' i ebl kbl) ⟨m, Kraken.label! proveExecutionLabel⟩)
    (hmc : MemcpySpec rt Sc) (hSo : So + 672 ≤ Sc) (hS : Sc + 1024 ≤ S) :
    Eventually (step1 Host.exe) (fun c ↦ ∃ w, AtWith kp m0 w ∧ AtFirstOnce kw w.data c ∧
      ExecuteOncePre ((V.pooled hV W).topoIf tp) (fun p ↦ Z p ∨ HeldMem σ0 H0 p) σ0 m0 PR rt So σ0 H0 x program bl true c.data ∧
      ∀ r : MachineState, r.pc = retOf c.data → rspOf r.data = rspOf c.data + 8#64 → ∀ σ1 H1, OnceLeft ((V.pooled hV W).topoIf tp) R XR rt So σ0 H0 program true c.data r.data σ1 H1 →
        Eventually (step1 Host.exe) (fun c2 ↦ (fieldOf r.data.dmem (reg c.data .rdi) 0 ≠ 2 ^ 64 - 1 ∧ (∃ i ebl kbl, CpuProve.AtReturn kp S m0
          (fun m m' ebl kbl ↦ ∃ σ H σ' H', SharedReturn (V.pooled hV W) XR rt Sc (fun p ↦ Z p ∨ HeldMem σ0 H0 p) σ0 m0 e ks bl σ H σ' H' m m' ebl kbl) ebl kbl c2 ∧
          (XR' i).execAt c2.data.dmem (CpuProve.base m0 + BitVec.ofNat 64 384) e ebl ∧ Eventually (step1 Host.exe) (Stp' i ebl kbl) c2)) ∨
          fieldOf r.data.dmem (reg c.data .rdi) 0 = 2 ^ 64 - 1 ∧ c2.pc = Kraken.label! executeOnceLabel ∧
            ExecuteOncePre ((V.pooled hV W).topoIf tp) (fun p ↦ Z p ∨ HeldMem σ0 H0 p) σ0 m0 PR rt So σ1 H1 x program bl false c2.data ∧
            ∀ r2 : MachineState, r2.pc = retOf c2.data → rspOf r2.data = rspOf c2.data + 8#64 → ExecuteOncePost ((V.pooled hV W).topoIf tp) R XR rt So σ1 H1 program false c2.data r2.data →
              Eventually (step1 Host.exe) (fun st ↦ ∃ i ebl kbl, CpuProve.AtReturn kp S m0
          (fun m m' ebl kbl ↦ ∃ σ H σ' H', SharedReturn (V.pooled hV W) XR rt Sc (fun p ↦ Z p ∨ HeldMem σ0 H0 p) σ0 m0 e ks bl σ H σ' H' m m' ebl kbl) ebl kbl st ∧
          (XR' i).execAt st.data.dmem (CpuProve.base m0 + BitVec.ofNat 64 384) e ebl ∧ Eventually (step1 Host.exe) (Stp' i ebl kbl) st) r2) r)
      ⟨m0, Kraken.label! cpuProveLabel⟩ := by
  obtain rfl : (reg m0 .r9).toNat = ρ := hpre.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hg, hobj', hpre'⟩ := seg_pre hpre hsh hin hu hl hZ hO
  have h1 := hpre.1
  have hx0 : Fixed (outKept σ0 m0 H0) (SrcByte σ0 m0) σ0 m0.dmem :=
    ⟨fun p hp ↦ ⟨(V.Sh.off hsh.1 p hp.1).1, (V.Sh.off hsh.1 p hp.1).2.1, (V.Sh.off hsh.1 p hp.1).2.2, hp.2⟩,
      fun b hb _ hin ↦ .inr (.inr ⟨b, hb, hin⟩)⟩
  have hv := rtPre_view h1 hsh.1 hx0 fun p hp ↦ (hsh.2 p (hp.elim id fun hp ↦ .inl hp.1)).1
  rw [show Kraken.label! cpuProveLabel = Host.addrOf kp from hp.label (j := 0) rfl]
  refine (with_called hp (show 1024 ≤ S by omega) hρ hpre').bind fun w hw ↦ ?_
  have hshp : SharedAt (V.pooled hV W) S σ0 H0 [(reg m0 .rdi, 296), (reg m0 .rsi, 216), (reg m0 .r8, 48)] m0 := ⟨⟨hsh.1, hWm⟩, hsh.2⟩
  obtain ⟨hI, hback⟩ := with_in hw hρ hpre hshp hin hu hl hZ hO hS
  have hI' := (with_in (V := (V.pooled hV W).topoIf tp) hw hρ hpre ⟨ExecVocab.topoIf_entry hshp.1 hT, hsh.2⟩ hin hu hl hZ hO hS).1
  obtain ⟨w, pc⟩ := w
  obtain rfl : pc = Host.addrOf kw := hw.pc.trans (hpw.label (j := 0) rfl)
  have fin : ∀ st, ExecuteWith.Done ((V.pooled hV W).topoIf tp) C XR rt Sc σ0 H0 x program w st → (fun st ↦ ∃ i ebl kbl, CpuProve.AtReturn kp S m0
          (fun m m' ebl kbl ↦ ∃ σ H σ' H', SharedReturn (V.pooled hV W) XR rt Sc (fun p ↦ Z p ∨ HeldMem σ0 H0 p) σ0 m0 e ks bl σ H σ' H' m m' ebl kbl) ebl kbl st ∧
          (XR' i).execAt st.data.dmem (CpuProve.base m0 + BitVec.ofNat 64 384) e ebl ∧ Eventually (step1 Host.exe) (Stp' i ebl kbl) st) st := by
    rintro st ⟨d1, d2, d3⟩
    obtain ⟨i, ebl, kbl, e1, e2, e3⟩ := hw.rest_back_known (Ex := fun bl m m' ebl kbl ↦ ∃ σ H σ' H', SharedReturn (V.pooled hV W) XR rt Sc (fun p ↦ Z p ∨ HeldMem σ0 H0 p) σ0 m0 e ks bl σ H σ' H' m m' ebl kbl) hp hρ hpre' hC hX hLn (K := PoolOf W)
      (fun _ _ hd hp ↦ hp.step fun q hq ↦ hd q (.inl (.inl (.inr (.inl (.inl (hV hsh.1 q hq))))))) (fun _ _ _ _ ⟨_, _, _, _, hE⟩ ↦ hE.unpooled.2) (rt' := segRt (sharedRt rt V.topoed.Sh (outKept σ0 m0 H0) (SrcByte σ0 m0)) Z (view σ0 H0 (outKept σ0 m0 H0)) m0)
      (fun hI ⟨_, _, _, _, hE⟩ ↦ inv_topoed hI hE.topo) (memcpyBy_run (tc := step1 Host.exe) hmc _ _ _ _ _ _) hS d1 d2 (post_unpooled (hback st hC d3.base))
    clear hback hI hI'
    refine ⟨i, ebl, kbl, e1, e2, e3.bind fun q ⟨σ, m, hq, ⟨hm, hk, hc, hKm⟩, hafter⟩ ↦ ?_⟩
    subst hq
    obtain ⟨r, H, hr1, hr2, hr3, hr4, hr5, hr6, hr7⟩ := execution_unseg_back hu hg hm hk
    have after : ∀ u : MachineState, u.pc = retOf m → rspOf u.data = rspOf m + 8#64 → ExecutionSharedRet V.topoed C rt Sc x program e ks ebl kbl (reg m0 .r9).toNat r H m u.data →
        Eventually (step1 Host.exe) (fun st ↦ st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ CpuSharedRet V.topoed C rt S Z x program (reg m0 .r9).toNat σ0 H0 m0 st.data) u := by
      refine fun u u1 u2 u3 ↦ (hafter u u1 u2 (hr7 C _ u3)).mono fun f ⟨a, b, s1, hr, d1, d2, bl', d3, d4⟩ ↦ ?_
      obtain ⟨r1, rfl, hr, hs⟩ := rtPostW_unseg_at hv hu hZ hr
      have d4 := owned_unseg hu d4 hs
      have hd2 : KeepsLivePos _ _ := fun b hb h0 ↦ mem_seg.mp (d2 b (mem_seg.mpr hb) h0)
      obtain ⟨r', H', rfl, hc, hs', hx'⟩ := rtPostRel_unview hr.1
      have ee : ∀ G : BitVec 64 → Prop, (fun p ↦ G p ∨ HeldMem σ0 H0 p ∨ outKept σ0 m0 H0 p) = fun p ↦ G p ∨ HeldMem σ0 H0 p :=
        fun G ↦ funext fun p ↦ propext ⟨Or.imp_right (·.elim id fun h ↦ .inl h.1), Or.imp_right .inl⟩
      rw [ee, ee] at hc
      exact ⟨a, b, ⟨r', H', hc, d1, fun b hb hm ↦ mem_view.mp (mem_seg.mp (d2 b (mem_seg.mpr (mem_view.mpr ⟨hb, hm⟩)) (h1.2.2.1.2.2 b hb).2.2.2.2.1)), hs', hs.unview hx',
        hr, d1, hd2, bl', d3, d4⟩⟩
    refine hpe i r H ebl kbl m hr1 hr2 hr3 hr4 hr5 ⟨hc.rsp, hc.rdi, hc.rdx, hc.rcx, hc.rsi, hc.r8, hc.r9, fun q hq ↦ ?_⟩ (fun c ⟨hcl, hcm⟩ ↦ ?_) hKm after
    swap
    · have hc0 := mem_seg (Z := Z) (σ0 := view σ0 H0 (outKept σ0 m0 H0)) (m0 := m0).mpr (mem_view (K := outKept σ0 m0 H0).mpr ⟨hcl, hcm⟩)
      obtain ⟨k1, k2⟩ := hr6 c (hc.live c hc0)
      refine ⟨k1, k2, hc.fresh c hc0, fun q hq ↦ ?_⟩
      have hst : ¬ scratchRet m0 S q := fun h ↦ hl q h c hcl hq
      obtain ⟨j, hj, rfl⟩ := range_offset hq
      have hsome := (h1.2.2.1.2.2 c hcl).1 j hj
      refine ⟨fun h ↦ hst (CpuProve.scratchRet_callee h1 hS hc.rsp h), hc.same _ hsome ?_ hst⟩
      rintro ((h | h | h) | h | h)
      · exact h1.2.2.1.1 c hcl j hj h
      · exact free_off h1.2.2.1 hcl hcm hq h
      · exact hcm ⟨_, h.1, hq⟩
      · exact h.2.1 (.inr (.inr (.inl ⟨c, mem_view.mpr ⟨hcl, hcm⟩, hq⟩)))
      · exact isNone_absurd hsome (hu _ h)
    have key : ∀ o ∈ [(reg m0 .rdi, 296), (reg m0 .rsi, 216), (reg m0 .r8, 48)], InRange o.1 o.2 q → m.dmem.get? q = m0.dmem.get? q := fun o ho hin ↦ by
      obtain ⟨i, hi, rfl⟩ := range_offset hin
      exact hc.same _ ((hobj' o ho).1 i hi) ((hobj' o ho).2.2 i hi).1 ((hobj' o ho).2.2 i hi).2
    rcases hq with hq | hq
    · exact key (reg m0 .rsi, 216) (by simp) hq
    · exact key (reg m0 .r8, 48) (by simp) hq
  refine (once_called hpw (show 672 ≤ Sc by omega) hI').mono fun c hc ↦ ⟨_, hw, hc, hc.pre hSo hI', fun r1 k1 k2 σ1 H1 k3 ↦ ?_⟩
  obtain ⟨g, hA⟩ := hc.back_left hSo hI' k1 k2 k3
  rw [hc.slot]
  refine (second_called hpw hrun hSo hI' hA).mono fun c2 h ↦ h.imp (.imp_right (fin _)) (.imp_right fun h2 ↦ ?_)
  obtain ⟨_, -, g2, g3⟩ := h2.rest hpw hrun (show 672 ≤ Sc by omega) hI'
  exact ⟨h2.pc, g2, fun r2 a1 a2 a3 ↦ (g3 r2 a1 a2 a3).mono fin⟩

end

end

end ProverAsm.Contract.Prove.EntryImage

#guard_axioms ProverAsm.Contract.Prove.EntryImage.to_second_once_pool
