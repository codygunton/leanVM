module

public import ProverAsm.Contract.Prove.Handoff.LatePublish
import ProverAsm.Heavy

/-!
# The return with unconstrained reads, for each run (x86-64)

`execution_late_error` and `publish_late_error` ask that the run is one of the statement's program (`RunsProgAt`), which only an input on which the statement's executor halts gives. They use it for the
call of `layout_of`. The test of the unconstrained reads comes before that call, so for a run with one nothing of the kind is asked:

- **`execution_unwritten`**: from `prove_execution`'s entry in the call of `cpu::prove`, for a run with an unconstrained read, each run comes to `prove_execution`'s return with that error (`LateError`);
- **`publish_unwritten`**: from `cpu::prove`'s entry each run comes to its return with the error (`CpuLateReturn`), or to a stop of `execute_once`'s contract.
-/

namespace ProverAsm.Contract.Prove.Handoff

open NativeRustcX64 LeanVM LeanVM.Protocol.Verifier LeanVM.Semantics LeanVM.Extraction LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.PlacedCode (RunCode)
open ProverAsm.Model.End (HeapBlock fieldOf)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverX64V3Clmul.Shim.ProveExec (hF At69 headRepr_run headPre_of head_spec ErrPost all_sub)

public section

variable [Host] {Block : Type} {b : ProverX64V3Clmul.Shim.Ctx} {tb cell : BitVec 64} {off Sw Sp So cd k k' : Nat} {Hm : DataMem → BitVec 64 → Prop} {x : ProverAsm.Statement.Input}

/-- **From `prove_execution`'s entry `mx` in a call of Prove to its return with unconstrained reads**, for a run `e` that has one (`hu`). -/
theorem execution_unwritten {Bs : HeapBlock → Prop} (K : RunCode cd) (B : ProveLibrary b.rt b.S Sw So tb cell off) {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock}
    {m mx : MachineData} {σ1 : RtState} {H : BitVec 64 → Prop} {e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Block)} {ks : ProverAsm.Model.Orch.Blocks}
    {ebl kbl : List HeapBlock}
    (he : SharedEntry (runRepr Block) b.rt tb cell off b.σ₀ b.m0 (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m (b.S - 1024) σ1 H x program bl e ks ebl kbl x.rho mx)
    (hkb : BlocksAt Bs m (b.S - 1024) σ1 H (ebl ++ kbl) mx) (hu : e.unconstrainedReads ≠ []) :
    Eventually (step1 Host.exe) (LateError Bs m b.rt (b.S - 1024) σ1 H e ebl kbl mx) ⟨mx, Host.addrOf cd⟩ := by
  have h1 := B.build
  have hP : hF.P = 2936 := rfl
  have hS : b.S - 1024 = execStack b + hF.P + 8 := by
    show b.S - 1024 = b.S - 3968 + hF.P + 8
    omega
  have hS8 : execStack b = b.S - 3968 := rfl
  have hpre := he.1
  rw [hS] at hpre hkb
  have hlib := contracts_up B.contracts.1 (Nat.le_refl _)
  obtain ⟨_, hp2⟩ := K.dropTrace
  obtain ⟨a, Bf, hH, hlen, hin⟩ := headPre_of (headRepr_run Block) hpre
  have hF : ∀ c ∈ a.all Bf mx.dmem (reg mx .rdx), c ∈ ebl ++ kbl := fun c hc ↦ (hin c).mp ((all_sub a Bf mx.dmem _).subset hc)
  -- what the exit leaves
  have left : ∀ {st' : MachineState} {σ' : RtState} {rbl : List HeapBlock} {err : _}, st'.pc = retOf mx → rspOf st'.data = rspOf mx + 8#64 → IsLateError e mx err →
      ProverAsm.Model.End.ResultAt (fun e : (ProverAsm.Model.End.EntryTypes RunTrace Block).ExecError ↦ e.pc)
        (fun e : (ProverAsm.Model.End.EntryTypes RunTrace Block).ExecError ↦ e.fault) (fieldOf st'.data.dmem (reg mx .rdi)) st'.data.dmem (.error err) rbl →
      rbl.Nodup → (∀ c ∈ rbl, 0 < c.2 ∧ c ∈ σ'.live ∧ c ∈ ebl ++ kbl ∧ c ∉ a.all Bf mx.dmem (reg mx .rdx)) →
      (e.unconstrainedReads ≠ [] → ∀ c ∈ ebl ++ kbl, c ∈ a.all Bf mx.dmem (reg mx .rdx) ∨ c ∈ rbl) →
      ErrPost b.rt (execStack b + ProverX64V3Clmul.Shim.ProveExec.hF.P + 8) σ1 σ' (a.all Bf mx.dmem (reg mx .rdx)) mx st'.data →
      LateError Bs m b.rt (b.S - 1024) σ1 H e ebl kbl mx st' := fun {st' σ' rbl err} k1 k2 k3 k4 k5 k6 k7 hE ↦ by
    rw [hS]
    refine ⟨k1, k2, err, σ', _, rbl, ⟨k3, k4, hE, hF, k5, k6, k7⟩, fun c hc ↦ ?_⟩
    obtain ⟨j1, j2, j3, j4⟩ := hkb c hc
    have hnF : c ∉ a.all Bf mx.dmem (reg mx .rdx) := fun hx ↦ j3 (hF c hx)
    refine ⟨hE.keeps c j1 hnF, j2, fun q hq hnr ↦ (hE.post.2.2.2.1 q fun hx ↦ ?_).trans (j4 q hq).2⟩
    have hla := hpre.1.1.2.2.1
    rcases hx with hx | hx | (hx | ⟨f, hf, hx⟩) | hx
    · obtain ⟨i, hi, rfl⟩ := range_offset hq
      exact hla.1 c j1 i hi hx
    · exact (j4 _ hq).1 (Nat.lt_of_lt_of_le hx (Nat.le_add_right _ _))
    · exact hnr hx
    · exact hnF (liveApart_eq hla j1 (hpre.1.2.2.2.2.2.1 f (by
        rw [List.append_assoc]
        exact List.mem_append_right _ (hF f hf))) hq hx ▸ hf)
    · obtain ⟨i, hi, rfl⟩ := range_offset hq
      exact isNone_not_some hx ((hla.2.2 c j1).1 i hi)
  refine (head_spec K.main hp2 B.df (by omega) hlib.2.2.2.2.2.2.2.2.1 hH).bind fun s hs ↦ ?_
  rcases hs with ⟨h0, -, -⟩ | ⟨-, hpc, hrsp, σ', hE, g0, g1, g2, -, hur⟩
  · exact absurd (List.length_eq_zero_iff.mp (hlen.symm.trans h0)) hu
  have hne := hu
  have hug : ∀ c ∈ a.ur, c ∈ a.given Bf mx.dmem (reg mx .rdx) := fun c hc ↦ List.mem_append_left _ (List.mem_append_right _ hc)
  have hun : a.ur.Nodup := hH.run.nodup.sublist ((List.sublist_append_right _ _).trans (List.sublist_append_left _ _))
  have hup : ∀ c ∈ a.ur, 0 < c.2 := fun c hc ↦ by
    unfold ProverX64V3Clmul.Shim.ProveExec.RunMem.ur at hc
    split at hc
    · cases hc
    · obtain rfl := List.mem_singleton.mp hc
      dsimp only
      omega
  refine .done _ (left (rbl := a.ur) hpc hrsp (.inl ⟨hne, rfl⟩) ⟨g0, ?_⟩ hun
    (fun c hc ↦ ⟨hup c hc, (hur c hc).1, (hin c).mp (hug c hc), (hur c hc).2⟩) (fun _ c hc ↦ ?_) hE)
  · rw [g1, g2]
    unfold ProverX64V3Clmul.Shim.ProveExec.RunMem.ur ProverAsm.Model.End.vecBlock
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rcases List.mem_append.mp ((hin c).mpr hc) with hg | hg
    · rcases List.mem_append.mp hg with hg | hg
      · exact .inl (List.mem_append_left _ (List.mem_append_left _ hg))
      · exact .inr hg
    · exact .inl (List.mem_append_right _ hg)

/-- **`publish_unwritten` with `TOPOLOGY` detected at the return.** -/
theorem publish_unwritten_topoed (K : RunCode cd) (B : ProveLibrary b.rt b.S Sw So tb (tb + addrOf workerIdDtpoffLabel) off)
    (hp : Placed ProverX64V3Clmul.Prove.CpuProve.code k) (hpw : Placed ProverX64V3Clmul.Execute.ExecuteExecuteWith.code k')
    {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData} {Stp : MachineState → Prop}
    {e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Block)} {ks : ProverAsm.Model.Orch.Blocks}
    (A : AtProve b tb (tb + addrOf workerIdDtpoffLabel) off Hm x σ program bl m) (h : PublishStart b.rt tb off b.S x program bl x.rho σ (Hm m.dmem) m)
    (hone : ExecuteOnceSharedIn Stp (publishVocab tb off σ m m.dmem) (shimRepr.only (· = program)) (oneRun e ks) (pagedRepr Block) b.rt Sp x
      (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m)
    (hmc : MemcpySpec (b.S - 1024)) (hSo : Sp + 672 ≤ b.S - 1024) (hu : e.unconstrainedReads ≠ []) :
    Eventually (step1 Host.exe) (fun st ↦ CpuLateReturn (publishVocab tb off σ m m.dmem).topoed b.rt b.S σ (Hm m.dmem) x program e ks m st ∨ Stp st)
      ⟨m, Kraken.label! ProverX64V3Clmul.Shim.cpuProveLabel⟩ := by
  have hsh := A.shared
  have b1 := B.build
  have hS : b.S - 1024 + 1024 ≤ b.S := by omega
  have hthr : ThreadsStep b.σ₀ σ b.m0 m := by
    obtain ⟨_, _, hv, -⟩ := vocab_iff.1 hsh.shared.1
    exact hv.thr
  have hpre : ProverX64V3Clmul.Shim.CpuProvePreGot (shimRepr.only (· = program)) b.rt b.S σ x program bl x.rho m := by
    obtain ⟨g1, g2, g3, g4⟩ := h.pre
    exact ⟨g1, g2, ProverAsm.Model.End.programAt_only.2 ⟨g3, rfl⟩, g4⟩
  have hin : InputsOff (shimRepr.only (· = program)) (Hm m.dmem) (fun _ ↦ False) b.S σ program bl m := by
    obtain ⟨g1, wbl, g2, g3⟩ := h.inputs
    exact ⟨g1, wbl, g2, g3⟩
  have hblive : ∀ c ∈ bl, c ∈ σ.live := hpre.2.2.2.1
  refine Eventually.bind (cpu_prove_shared_mid_at (G := LateResult (lateCallees e ks) x program e ks) (Z := callMine b.S m) (Stp := Stp) (XR := pagedRepr Block) (XR' := pageRepr Block) (V := publishVocab tb off σ m m.dmem) (C := lateCallees e ks)
    (Stp' := fun _ _ _ _ ↦ False)
    hp h.rate hpre ⟨tabled_start h.shared.1, h.shared.2⟩ hin hsh.hole (fun q hq ↦ hsh.live q (.inl hq)) (fun _ ↦ .inl) (fun _ ↦ .inr) (fun _ ↦ rfl)
    (fun ⟨P, hP⟩ ↦ ⟨P, hP⟩) (fun _ _ _ _ _ hl ↦ hl) (ProverX64V3Clmul.Shim.ExecuteWith.execute_with_spec hpw (lateCallees_runs e ks x) hone hSo)
    (fun P σ1 H1 ebl kbl mx g1 g2 g3 g4 g5 g6 g7 ↦ ?_) hmc hS) fun st hst ↦ ?_
  · obtain ⟨⟨f1, f2, f3, ⟨-, f4⟩, f5⟩, f6⟩ := g1
    have hfr : ProverX64V3Clmul.Shim.CpuProve.frameSize = 1024 := rfl
    have hnew : ∀ c ∈ bl, c ∉ ebl ++ kbl := fun c hc ↦ (g7 c ⟨hblive c hc, hin.1 c hc⟩).2.2.1
    have hbyte : ∀ {q}, callMine b.S m q → HeapByte (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m q := fun hq ↦ .inr (.inr (.inr (.inl hq)))
    have hE : SharedEntry (runRepr Block) b.rt tb (tb + addrOf workerIdDtpoffLabel) off b.σ₀ b.m0 (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m (b.S - 1024) σ1 H1 x program bl
        (withPages e P) ks ebl kbl x.rho mx := by
      refine ⟨⟨⟨f1, f2, (ProverAsm.Model.End.programAt_only.1 f3).1, f4, f5⟩, f6⟩, ⟨ready_since g2.1.1.1 hthr, g2.2⟩, g3, ⟨g4, fun q hq ↦ hbyte ?_⟩, fun q ⟨o, ho, hq⟩ ↦ .inl (hbyte ?_), g5⟩
      · rcases hq with hq | ⟨o, ho, hq⟩
        · exact .inl (ProverX64V3Clmul.Shim.CpuProve.scratchRet_callee h.pre.1 (by omega) g6.rsp hq)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
          rcases ho with rfl | rfl | rfl
          · exact .inr ⟨(reg m .rdi, 296), by simp, by rwa [g6.rdi] at hq⟩
          · exact .inl ((h.slot (by omega) (o := 88) (n := 296) (by decide)).2 q (by rwa [g6.rdx] at hq))
          · exact .inl ((h.slot (by omega) (o := 384) (n := 24) (by decide)).2 q (by rwa [g6.rcx] at hq))
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with rfl | rfl
        · exact .inr ⟨(reg m .rsi, 216), by simp, by rwa [g6.rsi] at hq⟩
        · exact .inr ⟨(reg m .r8, 48), by simp, by rwa [g6.r8] at hq⟩
    rw [show Kraken.label! proveExecutionLabel = Host.addrOf cd from K.main.label (j := 0) rfl]
    refine (execution_unwritten (Bs := OwnBlocks σ (Hm m.dmem)) K B hE g7 hu).mono fun st ⟨k1, k2, err, σ', F, rbl, hL, _⟩ ↦ ?_
    have hfit : FitsLayout (lateCallees e ks) program (withPages e P) mx := by
      have hE1 := hE.1
      have e1 : b.S - 1024 = execStack b + hF.P + 8 := by
        have : hF.P = 2936 := rfl
        show b.S - 1024 = b.S - 3968 + hF.P + 8
        omega
      rw [e1] at hE1
      exact lateCallees_fits hE1
    exact .inl ⟨k1, k2, hL.shared g2 (fun c hc ↦ g3 c (by rw [List.append_assoc]; exact List.mem_append_right _ hc)) (fun h ↦ h) (hL.late.model hfit x.prog x.input ks x.rho), hL.late.result hfit x ks⟩
  · rcases hst with hst | ⟨_, _, _, -, -, hst⟩
    · exact .done _ (.inr hst)
    · exact hst.mono fun _ h ↦ .inl (h.resolve_right id)

/-- **From `cpu::prove`'s entry `m` to its return with unconstrained reads**, for the run `e` that `execute_once` gives (`hone`), if it has one. -/
theorem publish_unwritten (K : RunCode cd) (B : ProveLibrary b.rt b.S Sw So tb (tb + addrOf workerIdDtpoffLabel) off)
    (hp : Placed ProverX64V3Clmul.Prove.CpuProve.code k) (hpw : Placed ProverX64V3Clmul.Execute.ExecuteExecuteWith.code k')
    {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData} {Stp : MachineState → Prop}
    {e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Block)} {ks : ProverAsm.Model.Orch.Blocks}
    (A : AtProve b tb (tb + addrOf workerIdDtpoffLabel) off Hm x σ program bl m) (h : PublishStart b.rt tb off b.S x program bl x.rho σ (Hm m.dmem) m)
    (hone : ExecuteOnceSharedIn Stp (publishVocab tb off σ m m.dmem) (shimRepr.only (· = program)) (oneRun e ks) (pagedRepr Block) b.rt Sp x
      (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m)
    (hmc : MemcpySpec (b.S - 1024)) (hSo : Sp + 672 ≤ b.S - 1024) (hu : e.unconstrainedReads ≠ []) :
    Eventually (step1 Host.exe) (fun st ↦ CpuLateReturn (publishVocab tb off σ m m.dmem) b.rt b.S σ (Hm m.dmem) x program e ks m st ∨ Stp st)
      ⟨m, Kraken.label! ProverX64V3Clmul.Shim.cpuProveLabel⟩ :=
  (publish_unwritten_topoed K B hp hpw A h hone hmc hSo hu).mono fun _ ↦ Or.imp_left fun ⟨a, b, c, d⟩ ↦ ⟨a, b, c.weaken And.left, d⟩

end

#guard_axioms execution_unwritten
#guard_axioms publish_unwritten

end ProverAsm.Contract.Prove.Handoff
