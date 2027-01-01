module

public import ProverAsm.Contract.Prove.PublishShared
import ProverX64V3Clmul.Shim.CpuProveMidBack
import ProverAsm.Heavy

/-!
# `cpu::prove` with the shared memory, and on from each return of `prove_execution` (x86-64)

**`cpu_prove_shared_mid_back`**: `cpu_prove_shared_mid_leg`, where the premise on `prove_execution`'s call also gets that each return of `prove_execution` (`ExecutionSharedRet`) goes on to `cpu::prove`'s return (`CpuSharedRet`).
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Prove ProverAsm.Model.End ProverAsm.Statement
open ProverX64V3Clmul.Shim
open LeanVM LeanVM.Prover ProverAsm.Model.Orch

public section

variable [Host] {Trace Block : Type} {V : ExecVocab} {PR : ProgramRepr} {C : Callees (EntryTypes Trace Block)}
  {XR : ExecRepr Trace Block} {rt : Runtime} {Z : BitVec 64 → Prop} {σ0 : RtState} {H0 : BitVec 64 → Prop}
  {m0 : MachineData} {S Sc : Nat} {x : Input} {e : Execution (EntryTypes Trace Block)} {ks : Blocks}

/-- **`cpu::prove` to directive 23 with `SharedReturn`, and from there to `Stp'`**, which starts at `prove_execution`'s entry (`hpe`). There it is known that from each return `u` of `prove_execution` the machine comes to
`cpu::prove`'s return. `tr`, `tr'`: the step relations before 23 and after it. -/
theorem cpu_prove_shared_mid_back {tr tr' : MachineState → (MachineState → Prop) → Prop} {ι : Type} {k : Nat} (hp : Placed ProverX64V3Clmul.Prove.CpuProve.code k) {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {ρ : Nat}
    (hρ : 1 ≤ ρ ∧ ρ ≤ 4) (hpre : CpuProvePreGot PR rt S σ0 x program bl ρ m0)
    (hsh : SharedAt V S σ0 H0 [(reg m0 .rdi, 296), (reg m0 .rsi, 216), (reg m0 .r8, 48)] m0)
    (hin : InputsOff PR H0 (fun _ ↦ False) S σ0 program bl m0) (hu : HoleUnmapped m0.dmem) (hl : ∀ q, scratchRet m0 S q → ∀ b ∈ σ0.live, ¬ InRange b.1 b.2 q)
    (hZ : ∀ q, scratchRet m0 S q → Z q)
    (hO : ∀ q, (∃ o ∈ [(reg m0 .rdi, 296), (reg m0 .rsi, 216), (reg m0 .r8, 48)], InRange o.1 o.2 q) → Z q)
    (hC : ∀ program : ProverAsm.Model.Shim.Program, C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks))
    {Stp : MachineState → Prop} {Stp' : ι → List HeapBlock → List HeapBlock → MachineState → Prop} {XR' : ι → ExecRepr Trace Block}
    (hX : ∀ {d a e bl}, XR.execAt d a e bl → ∃ i, (XR' i).execAt d a e bl) (hLn : ∀ i {d p n ks}, XR.lanesAt d p n ks → (XR' i).lanesAt d p n ks)
    (hW0 : WalksAt tr (fun env ↦ env.vars 9 = reg m0 .r9) ProverX64V3Clmul.Prove.CpuProve.code k (Sym.jumpTable ProverX64V3Clmul.Prove.CpuProve.code) CpuProve.cuts CpuProve.entry) (hcall : CallsIn tr (Kraken.label! ProverAsm.Contract.Prove.executeWithLabel) (Host.addrOf (k + 23)) Stp)
    (hW1 : Walks tr' ProverX64V3Clmul.Prove.CpuProve.code k (Sym.jumpTable ProverX64V3Clmul.Prove.CpuProve.code) CpuProve.cuts CpuProve.afterExec) (hW2 : Walks tr' ProverX64V3Clmul.Prove.CpuProve.code k (Sym.jumpTable ProverX64V3Clmul.Prove.CpuProve.code) CpuProve.cuts CpuProve.afterCopy)
    (hW3 : Walks tr' ProverX64V3Clmul.Prove.CpuProve.code k (Sym.jumpTable ProverX64V3Clmul.Prove.CpuProve.code) CpuProve.cuts CpuProve.okRun)
    (hcall' : CallsIn tr' (Kraken.label! "memcpy") (Host.addrOf (k + 31)) fun _ ↦ False)
    (hex : ExecuteWithShared Stp V PR C XR rt Sc x (fun p ↦ Z p ∨ HeldMem σ0 H0 p) σ0 m0)
    (hpe : ∀ i r H ebl kbl m, ProveExecutionFreedPre PR (XR' i) rt Sc r x program bl e ks ebl kbl ρ m →
      SharedAt V.topoed Sc r H [(reg m .rdi, 296), (reg m .rsi, 216), (reg m .rdx, 296), (reg m .rcx, 24), (reg m .r8, 48)] m →
      (∀ b ∈ bl ++ ebl ++ kbl, ¬ Meets H b) → RunSeg (fun p ↦ Z p ∨ HeldMem σ0 H0 p) σ0 m0 r m → HeldIn (fun p ↦ Z p ∨ HeldMem σ0 H0 p) σ0 m0 r H → ExecutionArgs m0 m →
      BlocksAt (OwnBlocks σ0 H0) m0 Sc r H (ebl ++ kbl) m →
      (∀ u : MachineState, u.pc = retOf m → rspOf u.data = rspOf m + 8#64 → ExecutionSharedRet V.topoed C rt Sc x program e ks ebl kbl ρ r H m u.data →
        Eventually (step1 Host.exe) (fun st ↦ st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ CpuSharedRet V C rt S Z x program ρ σ0 H0 m0 st.data) u) →
      Eventually tr' (Stp' i ebl kbl) ⟨m, Kraken.label! proveExecutionLabel⟩)
    (hmc : MemcpySpec rt Sc) (hS : Sc + 1024 ≤ S) :
    Eventually tr (fun st ↦ Stp st ∨ ∃ i ebl kbl, CpuProve.AtReturn k S m0
        (fun m m' ebl kbl ↦ ∃ σ H σ' H', SharedReturn V XR rt Sc (fun p ↦ Z p ∨ HeldMem σ0 H0 p) σ0 m0 e ks bl σ H σ' H' m m' ebl kbl) ebl kbl st ∧
        (XR' i).execAt st.data.dmem (CpuProve.base m0 + BitVec.ofNat 64 384) e ebl ∧
        Eventually tr' (Stp' i ebl kbl) st)
      ⟨m0, Kraken.label! cpuProveLabel⟩ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, -, h8, h9, h10, h11, h12⟩ := hpre
  obtain ⟨hbl, wbl, hw, hw'⟩ := hin
  have hx0 : Fixed (outKept σ0 m0 H0) (SrcByte σ0 m0) σ0 m0.dmem :=
    ⟨fun p hp ↦ ⟨(V.Sh.off hsh.1 p hp.1).1, (V.Sh.off hsh.1 p hp.1).2.1, (V.Sh.off hsh.1 p hp.1).2.2, hp.2⟩,
      fun b hb _ hin ↦ .inr (.inr ⟨b, hb, hin⟩)⟩
  have hv := rtPre_view h1 hsh.1 hx0 fun p hp ↦ (hsh.2 p (hp.elim id fun hp ↦ .inl hp.1)).1
  have hg := hv.2.2.2.2.1
  have hobj : CallerObjs (view σ0 H0 (outKept σ0 m0 H0)) m0 S [(reg m0 .rdi, 296), (reg m0 .rsi, 216), (reg m0 .r8, 48)] :=
    callerObjs_view h11 fun p hp ↦ (hsh.2 p (hp.elim id fun hp ↦ .inl hp.1)).2
  have hobj' := callerObjs_seg hobj hu hO
  have hpre' : CpuProvePreGot PR (segRt (sharedRt rt V.Sh (outKept σ0 m0 H0) (SrcByte σ0 m0)) Z (view σ0 H0 (outKept σ0 m0 H0)) m0) S
      (segSt Z (view σ0 H0 (outKept σ0 m0 H0)) m0 (view σ0 H0 (outKept σ0 m0 H0))) x program bl ρ m0 :=
    ⟨rtPre_seg hv hu hZ, h2, h3, fun b hb ↦ mem_seg.mpr (mem_view.mpr ⟨h4 b hb, hbl b hb⟩), h5, h6,
      ⟨wbl, hw, fun b hb ↦ ⟨mem_seg.mpr (mem_view.mpr ⟨(hw' b hb).1, (hw' b hb).2.1⟩), fun i hi ↦ ((hw' b hb).2.2 i hi).1⟩⟩, h8, h9, h10, hobj', h12⟩
  refine CpuProve.cpu_prove_mid_back hp hρ hpre' (hC program) hX hLn (rt' := segRt (sharedRt rt V.topoed.Sh (outKept σ0 m0 H0) (SrcByte σ0 m0)) Z (view σ0 H0 (outKept σ0 m0 H0)) m0)
    (fun hI ⟨_, _, _, _, hE⟩ ↦ inv_topoed hI hE.topo) (fun h ↦ inv_untopoed h) hW0 hcall hW1 hW2 hW3 hcall' (hex.fromAnd (fun _ hc ↦ call_not_src h1 hS hc hl) hu hg hC) (fun i σ ebl kbl m ⟨hm, hk, hc⟩ hafter ↦ ?_) (memcpyBy_run (tc := step1 Host.exe) hmc _ _ _ _ _ _) hS
  obtain ⟨r, H, hr1, hr2, hr3, hr4, hr5, hr6, hback⟩ := execution_unseg_back hu hg hm hk
  refine hpe i r H ebl kbl m hr1 hr2 hr3 hr4 hr5 ⟨hc.rsp, hc.rdi, hc.rdx, hc.rcx, hc.rsi, hc.r8, hc.r9, fun q hq ↦ ?_⟩ (fun c ⟨hcl, hcm⟩ ↦ ?_) fun u u1 u2 u3 ↦ (hafter u u1 u2 (hback C _ u3)).mono fun f ⟨a, b, s1, hr, d1, d2, bl', d3, d4⟩ ↦ ?_
  rotate_left 2
  · obtain ⟨r1, rfl, hr, hs⟩ := rtPostW_unseg hv hu hZ hr
    have d4 := owned_unseg hu d4 hs
    have hd2 : KeepsLivePos _ _ := fun b hb h0 ↦ mem_seg.mp (d2 b (mem_seg.mpr hb) h0)
    obtain ⟨r', H', rfl, hc, hs', hx'⟩ := rtPostRel_unview hr.1
    have ee : ∀ G : BitVec 64 → Prop, (fun p ↦ G p ∨ HeldMem σ0 H0 p ∨ outKept σ0 m0 H0 p) = fun p ↦ G p ∨ HeldMem σ0 H0 p :=
      fun G ↦ funext fun p ↦ propext ⟨Or.imp_right (·.elim id fun h ↦ .inl h.1), Or.imp_right .inl⟩
    rw [ee, ee] at hc
    exact ⟨a, b, ⟨r', H', hc, d1, fun b hb hm ↦ mem_view.mp (mem_seg.mp (d2 b (mem_seg.mpr (mem_view.mpr ⟨hb, hm⟩)) (h1.2.2.1.2.2 b hb).2.2.2.2.1)), hs', hs.unview hx',
      hr, d1, hd2, bl', d3, d4⟩⟩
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

end

end ProverAsm.Contract.Prove.EntryImage

#guard_axioms ProverAsm.Contract.Prove.EntryImage.cpu_prove_shared_mid_back
