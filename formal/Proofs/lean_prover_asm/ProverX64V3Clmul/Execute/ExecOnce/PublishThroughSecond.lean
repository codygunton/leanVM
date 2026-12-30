module

public import ProverX64V3Clmul.Execute.ExecOnce.PublishThroughOnce
public import ProverX64V3Clmul.Shim.ExecuteWithSecond
import all ProverX64V3Clmul.Execute.ExecOnce.PublishThroughOnce
import ProverAsm.Heavy

/-!
# The published run through the second call of `execute_once` (x86-64)

`publish_through_once` takes the second call of `execute_once` as a contract, and names no state of it. Here it is a cut: after a first result `None` the run comes to the second call, and from each
return of that call to `prove_execution`'s entry.

- `to_second_once`: `to_first_once` with this cut; **`publish_through_second`**: `publish_through_once` with it.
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

section
variable [Host] {Trace Block : Type} {V : ExecVocab} {PR : ProgramRepr} {C : Callees (EntryTypes Trace Block)}
  {XR : ExecRepr Trace Block} {rt : Runtime} {Z : BitVec 64 → Prop} {σ0 : RtState} {H0 : BitVec 64 → Prop}
  {m0 : MachineData} {S Sc So kp kw : Nat} {x : Input} {e : Execution (EntryTypes Trace Block)} {ks : Blocks} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {w c : MachineState}

/-- **`to_first_once`, cut also at the second call.** From each return `r` of the first call with its postcondition, for
the runtime `σ1` and the heap `H1` that it left: directive 23 with `SharedReturn`; or, where the result is `None`, the second call
`c2` with its precondition for the same `σ1` and `H1`, and directive 23 from each return of it with its postcondition. -/
theorem to_second_once {ι : Type} {R : OnceRel Trace Block} (hp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp) (hpw : Placed ProverX64V3Clmul.Execute.ExecuteExecuteWith.code kw) {ρ : Nat}
    (hρ : 1 ≤ ρ ∧ ρ ≤ 4) (hpre : CpuProvePreGot PR rt S σ0 x program bl ρ m0)
    (hsh : SharedAt V S σ0 H0 [(reg m0 .rdi, 296), (reg m0 .rsi, 216), (reg m0 .r8, 48)] m0)
    (hin : InputsOff PR H0 (fun _ ↦ False) S σ0 program bl m0) (hu : HoleUnmapped m0.dmem) (hl : ∀ q, scratchRet m0 S q → ∀ b ∈ σ0.live, ¬ InRange b.1 b.2 q)
    (hZ : ∀ q, scratchRet m0 S q → Z q)
    (hO : ∀ q, (∃ o ∈ [(reg m0 .rdi, 296), (reg m0 .rsi, 216), (reg m0 .r8, 48)], InRange o.1 o.2 q) → Z q)
    (hC : C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks)) (hrun : OnceRuns C R x program)
    {Stp' : ι → List HeapBlock → List HeapBlock → MachineState → Prop} {XR' : ι → ExecRepr Trace Block}
    (hX : ∀ {d a e bl}, XR.execAt d a e bl → ∃ i, (XR' i).execAt d a e bl) (hLn : ∀ i {d p n ks}, XR.lanesAt d p n ks → (XR' i).lanesAt d p n ks)
    (hpe : ∀ i r H ebl kbl m, ProveExecutionFreedPre PR (XR' i) rt Sc r x program bl e ks ebl kbl ρ m →
      SharedAt V.topoed Sc r H [(reg m .rdi, 296), (reg m .rsi, 216), (reg m .rdx, 296), (reg m .rcx, 24), (reg m .r8, 48)] m →
      (∀ b ∈ bl ++ ebl ++ kbl, ¬ Meets H b) → RunSeg (fun p ↦ Z p ∨ HeldMem σ0 H0 p) σ0 m0 r m → HeldIn (fun p ↦ Z p ∨ HeldMem σ0 H0 p) σ0 m0 r H → ExecutionArgs m0 m →
      BlocksAt (OwnBlocks σ0 H0) m0 Sc r H (ebl ++ kbl) m →
      Eventually (step1 Host.exe) (Stp' i ebl kbl) ⟨m, Kraken.label! proveExecutionLabel⟩)
    (hmc : MemcpySpec Sc) (hSo : So + 672 ≤ Sc) (hS : Sc + 1024 ≤ S) :
    Eventually (step1 Host.exe) (fun c ↦ ∃ w, AtWith kp m0 w ∧ AtFirstOnce kw w.data c ∧
      ExecuteOncePre V (fun p ↦ Z p ∨ HeldMem σ0 H0 p) σ0 m0 PR rt So σ0 H0 x program bl true c.data ∧
      ∀ r : MachineState, r.pc = retOf c.data → rspOf r.data = rspOf c.data + 8#64 → ∀ σ1 H1, OnceLeft V R XR rt So σ0 H0 program true c.data r.data σ1 H1 →
        Eventually (step1 Host.exe) (fun c2 ↦ (fieldOf r.data.dmem (reg c.data .rdi) 0 ≠ 2 ^ 64 - 1 ∧ (∃ i ebl kbl, CpuProve.AtReturn kp S m0
          (fun m m' ebl kbl ↦ ∃ σ H σ' H', SharedReturn V XR rt Sc (fun p ↦ Z p ∨ HeldMem σ0 H0 p) σ0 m0 e ks bl σ H σ' H' m m' ebl kbl) ebl kbl c2 ∧
          (XR' i).execAt c2.data.dmem (CpuProve.base m0 + BitVec.ofNat 64 384) e ebl ∧ Eventually (step1 Host.exe) (Stp' i ebl kbl) c2)) ∨
          fieldOf r.data.dmem (reg c.data .rdi) 0 = 2 ^ 64 - 1 ∧ c2.pc = Kraken.label! executeOnceLabel ∧
            ExecuteOncePre V (fun p ↦ Z p ∨ HeldMem σ0 H0 p) σ0 m0 PR rt So σ1 H1 x program bl false c2.data ∧
            ∀ r2 : MachineState, r2.pc = retOf c2.data → rspOf r2.data = rspOf c2.data + 8#64 → ExecuteOncePost V R XR rt So σ1 H1 program false c2.data r2.data →
              Eventually (step1 Host.exe) (fun st ↦ ∃ i ebl kbl, CpuProve.AtReturn kp S m0
          (fun m m' ebl kbl ↦ ∃ σ H σ' H', SharedReturn V XR rt Sc (fun p ↦ Z p ∨ HeldMem σ0 H0 p) σ0 m0 e ks bl σ H σ' H' m m' ebl kbl) ebl kbl st ∧
          (XR' i).execAt st.data.dmem (CpuProve.base m0 + BitVec.ofNat 64 384) e ebl ∧ Eventually (step1 Host.exe) (Stp' i ebl kbl) st) r2) r)
      ⟨m0, Kraken.label! cpuProveLabel⟩ := by
  obtain rfl : (reg m0 .r9).toNat = ρ := hpre.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hg, hobj', hpre'⟩ := seg_pre hpre hsh hin hu hl hZ hO
  have h1 := hpre.1
  rw [show Kraken.label! cpuProveLabel = Host.addrOf kp from hp.label (j := 0) rfl]
  refine (with_called hp (show 1024 ≤ S by omega) hρ hpre').bind fun w hw ↦ ?_
  obtain ⟨hI, hback⟩ := with_in hw hρ hpre hsh hin hu hl hZ hO hS
  obtain ⟨w, pc⟩ := w
  obtain rfl : pc = Host.addrOf kw := hw.pc.trans (hpw.label (j := 0) rfl)
  have fin : ∀ st, ExecuteWith.Done V C XR rt Sc σ0 H0 x program w st → (fun st ↦ ∃ i ebl kbl, CpuProve.AtReturn kp S m0
          (fun m m' ebl kbl ↦ ∃ σ H σ' H', SharedReturn V XR rt Sc (fun p ↦ Z p ∨ HeldMem σ0 H0 p) σ0 m0 e ks bl σ H σ' H' m m' ebl kbl) ebl kbl st ∧
          (XR' i).execAt st.data.dmem (CpuProve.base m0 + BitVec.ofNat 64 384) e ebl ∧ Eventually (step1 Host.exe) (Stp' i ebl kbl) st) st := by
    rintro st ⟨d1, d2, d3⟩
    refine hw.rest (Stp' := Stp') (Ex := fun bl m m' ebl kbl ↦ ∃ σ H σ' H', SharedReturn V XR rt Sc (fun p ↦ Z p ∨ HeldMem σ0 H0 p) σ0 m0 e ks bl σ H σ' H' m m' ebl kbl) hp hρ hpre' hC hX hLn (rt' := segRt (sharedRt rt V.topoed.Sh (outKept σ0 m0 H0) (SrcByte σ0 m0)) Z (view σ0 H0 (outKept σ0 m0 H0)) m0)
      (fun hI ⟨_, _, _, _, hE⟩ ↦ inv_topoed hI hE.topo) (fun i σ ebl kbl m ⟨hm, hk, hc⟩ ↦ ?_) hmc hS d1 d2 (hback st hC d3)
    clear hback hI
    obtain ⟨r, H, hr1, hr2, hr3, hr4, hr5, hr6⟩ := execution_unseg hu hg hm hk
    refine hpe i r H ebl kbl m hr1 hr2 hr3 hr4 hr5 ⟨hc.rsp, hc.rdi, hc.rdx, hc.rcx, hc.rsi, hc.r8, hc.r9, fun q hq ↦ ?_⟩ fun c ⟨hcl, hcm⟩ ↦ ?_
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
  refine (once_called hpw (show 672 ≤ Sc by omega) hI).mono fun c hc ↦ ⟨_, hw, hc, hc.pre hSo hI, fun r1 k1 k2 σ1 H1 k3 ↦ ?_⟩
  obtain ⟨g, hA⟩ := hc.back_left hSo hI k1 k2 k3
  rw [hc.slot]
  refine (second_called hpw hrun hSo hI hA).mono fun c2 h ↦ h.imp (.imp_right (fin _)) (.imp_right fun h2 ↦ ?_)
  obtain ⟨_, -, g2, g3⟩ := h2.rest hpw hrun (show 672 ≤ Sc by omega) hI
  exact ⟨h2.pc, g2, fun r2 a1 a2 a3 ↦ (g3 r2 a1 a2 a3).mono fin⟩

end

section
variable [Host] {Block : Type} {rt : Runtime} {tb : BitVec 64} {off S Sc So : Nat} {σs σ0 : RtState} {ms m0 : MachineData} {H0 : BitVec 64 → Prop} {x : ProverAsm.Statement.Input}
  {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {ρ : Nat} {e : Execution (EntryTypes RunTrace Block)} {ks : Blocks}

/-- **From `cpu::prove`'s call through one or two calls of `execute_once` to `prove_execution`'s entry.** The premises are those of `publish_through_once`, with no contract of `execute_once`. `c`: the
first call. From each return `r` of it with its postcondition, for the runtime `σ1` and the heap `H1` that it left: `prove_execution`'s entry for the published run; or, where the result is `None`, the second call `c2` with its precondition for the same `σ1` and `H1`, and from
each return of `c2` with its postcondition `prove_execution`'s entry. -/
theorem publish_through_second {k k' : Nat} (hp : Placed ProverX64V3Clmul.Prove.CpuProve.code k)
    (hpw : Placed ProverX64V3Clmul.Execute.ExecuteExecuteWith.code k') (h : PublishStart rt tb off S x program bl ρ σ0 H0 m0)
    (hsh : SharedCall shimRepr tb (tb + addrOf workerIdDtpoffLabel) off σs ms H0 S σ0 program bl m0) (hb : TablesBuilt m0.dmem)
    (hmc : MemcpySpec Sc) (hSo : So + 672 ≤ Sc) (hS : Sc + 1024 ≤ S) :
    Eventually (step1 Host.exe) (fun c ↦ ∃ w, AtWith k m0 w ∧ AtFirstOnce k' w.data c ∧
      ExecuteOncePre (publishVocab tb off σ0 m0 m0.dmem) (fun p ↦ callMine S m0 p ∨ HeldMem σ0 H0 p) σ0 m0 (shimRepr.only (· = program)) rt So σ0 H0 x program bl true c.data ∧
      ∀ r : MachineState, r.pc = retOf c.data → rspOf r.data = rspOf c.data + 8#64 →
        ∀ σ1 H1, OnceLeft (publishVocab tb off σ0 m0 m0.dmem) (oneRun e ks) (pagedRepr Block) rt So σ0 H0 program true c.data r.data σ1 H1 →
        Eventually (step1 Host.exe) (fun c2 ↦
          (fieldOf r.data.dmem (reg c.data .rdi) 0 ≠ 2 ^ 64 - 1 ∧ (∃ (C : Callees (EntryTypes RunTrace Block)) (P : Nat), e.mem.pages ≤ P ∧ (∀ p w i, C.executeWith p w i = (.ok (withPages e P), ks)) ∧
            AtExecutionWith (OwnBlocks σ0 H0) C (runRepr Block) rt tb (tb + addrOf workerIdDtpoffLabel) off σs ms H0 σ0 m0 S Sc x program bl ρ c2 ∧ TablesBuilt c2.data.dmem)) ∨
          fieldOf r.data.dmem (reg c.data .rdi) 0 = 2 ^ 64 - 1 ∧ c2.pc = Kraken.label! executeOnceLabel ∧
            ExecuteOncePre (publishVocab tb off σ0 m0 m0.dmem) (fun p ↦ callMine S m0 p ∨ HeldMem σ0 H0 p) σ0 m0 (shimRepr.only (· = program)) rt So σ1 H1 x program bl false c2.data ∧
            ∀ r2 : MachineState, r2.pc = retOf c2.data → rspOf r2.data = rspOf c2.data + 8#64 →
              ExecuteOncePost (publishVocab tb off σ0 m0 m0.dmem) (oneRun e ks) (pagedRepr Block) rt So σ1 H1 program false c2.data r2.data →
              Eventually (step1 Host.exe) (fun st ↦ (∃ (C : Callees (EntryTypes RunTrace Block)) (P : Nat), e.mem.pages ≤ P ∧ (∀ p w i, C.executeWith p w i = (.ok (withPages e P), ks)) ∧
            AtExecutionWith (OwnBlocks σ0 H0) C (runRepr Block) rt tb (tb + addrOf workerIdDtpoffLabel) off σs ms H0 σ0 m0 S Sc x program bl ρ st ∧ TablesBuilt st.data.dmem)) r2) r)
      ⟨m0, Kraken.label! cpuProveLabel⟩ := by
  obtain ⟨C0, hC0, hrun⟩ := callees_one e ks
  have hthr : ThreadsStep σs σ0 ms m0 := by
    obtain ⟨_, _, hv, -⟩ := vocab_iff.1 hsh.shared.1
    exact hv.thr
  have hpre : CpuProvePreGot (shimRepr.only (· = program)) rt S σ0 x program bl ρ m0 := by
    obtain ⟨g1, g2, g3, g4⟩ := h.pre
    exact ⟨g1, g2, ProverAsm.Model.End.programAt_only.2 ⟨g3, rfl⟩, g4⟩
  have hin : InputsOff (shimRepr.only (· = program)) H0 (fun _ ↦ False) S σ0 program bl m0 := by
    obtain ⟨g1, wbl, g2, g3⟩ := h.inputs
    exact ⟨g1, wbl, g2, g3⟩
  have fin : ∀ {st : MachineState}, (∃ P ebl kbl, CpuProve.AtReturn k S m0
      (fun m m' ebl kbl ↦ ∃ σ H σ' H', SharedReturn (publishVocab tb off σ0 m0 m0.dmem) (pagedRepr Block) rt Sc (fun p ↦ callMine S m0 p ∨ HeldMem σ0 H0 p) σ0 m0 e ks bl σ H σ' H' m m' ebl kbl) ebl kbl st ∧
      (pageRepr Block P).execAt st.data.dmem (CpuProve.base m0 + BitVec.ofNat 64 384) e ebl ∧ Eventually (step1 Host.exe) (fun st ↦ (∀ b ∈ bl, b ∉ ebl ++ kbl) →
        ∃ C : Callees (EntryTypes RunTrace Block), (∀ p w i, C.executeWith p w i = (.ok (withPages e P), ks)) ∧
          AtExecutionWith (OwnBlocks σ0 H0) C (runRepr Block) rt tb (tb + addrOf workerIdDtpoffLabel) off σs ms H0 σ0 m0 S Sc x program bl ρ st ∧ TablesBuilt st.data.dmem) st) →
      Eventually (step1 Host.exe) (fun st ↦ (∃ (C : Callees (EntryTypes RunTrace Block)) (P : Nat), e.mem.pages ≤ P ∧ (∀ p w i, C.executeWith p w i = (.ok (withPages e P), ks)) ∧
            AtExecutionWith (OwnBlocks σ0 H0) C (runRepr Block) rt tb (tb + addrOf workerIdDtpoffLabel) off σs ms H0 σ0 m0 S Sc x program bl ρ st ∧ TablesBuilt st.data.dmem)) st := fun ⟨P, ebl, kbl, g1, g2, g3⟩ ↦ by
    obtain ⟨-, hP, hnew⟩ := h.published hS g1 g2
    exact g3.mono fun _ hx ↦ let ⟨C, hx⟩ := hx hnew; ⟨C, P, hP, hx⟩
  refine (to_second_once (Z := callMine S m0) (XR := pagedRepr Block) (XR' := pageRepr Block) (V := publishVocab tb off σ0 m0 m0.dmem)
    (Stp' := fun P ebl kbl st ↦ (∀ b ∈ bl, b ∉ ebl ++ kbl) → ∃ C : Callees (EntryTypes RunTrace Block), (∀ p w i, C.executeWith p w i = (.ok (withPages e P), ks)) ∧
      AtExecutionWith (OwnBlocks σ0 H0) C (runRepr Block) rt tb (tb + addrOf workerIdDtpoffLabel) off σs ms H0 σ0 m0 S Sc x program bl ρ st ∧ TablesBuilt st.data.dmem)
    hp hpw h.rate hpre ⟨tabled_start h.shared.1, h.shared.2⟩ hin hsh.hole (fun q hq ↦ hsh.live q (.inl hq)) (fun _ ↦ .inl) (fun _ ↦ .inr) (hC0 program _ _) (hrun x program)
    (fun ⟨P, hP⟩ ↦ ⟨P, hP⟩) (fun _ _ _ _ _ hl ↦ hl)
    (fun P σ1 H1 ebl kbl mx g1 g2 g3 g4 g5 g6 g7 ↦ .done _ fun hnew ↦ ?_) hmc hSo hS).mono fun c ⟨w, a1, a2, a3, rest⟩ ↦
      ⟨w, a1, a2, a3, fun r1 k1 k2 σ1 H1 k3 ↦ (rest r1 k1 k2 σ1 H1 k3).bind fun st hst ↦ ?_⟩
  · obtain ⟨C, hC, -⟩ := callees_one (withPages e P) ks
    obtain ⟨⟨f1, f2, f3, ⟨-, f4⟩, f5⟩, f6⟩ := g1
    have hfr : ProverX64V3Clmul.Shim.CpuProve.frameSize = 1024 := rfl
    have hbyte : ∀ {q}, callMine S m0 q → HeapByte (fun p ↦ callMine S m0 p ∨ HeldMem σ0 H0 p) σ0 m0 q := fun hq ↦ .inr (.inr (.inr (.inl hq)))
    refine ⟨C, hC, ⟨rfl, σ1, H1, withPages e P, ks, ebl, kbl, hC _ _ _, ⟨⟨⟨f1, f2, (ProverAsm.Model.End.programAt_only.1 f3).1, f4, f5⟩, f6⟩,
      ⟨ready_since g2.1.1.1 hthr, g2.2⟩, g3, ⟨g4, fun q hq ↦ hbyte ?_⟩, fun q ⟨o, ho, hq⟩ ↦ .inl (hbyte ?_), g5⟩,
      ⟨g2.1.2, hnew, g6.rsp, g6.rdi, g6.rsi, g6.r8, g6.rdx, g6.rcx⟩, g7⟩, g2.1.1.2.built hb⟩
    · rcases hq with hq | ⟨o, ho, hq⟩
      · exact .inl (ProverX64V3Clmul.Shim.CpuProve.scratchRet_callee h.pre.1 (by omega) g6.rsp hq)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with rfl | rfl | rfl
        · exact .inr ⟨(reg m0 .rdi, 296), by simp, by rwa [g6.rdi] at hq⟩
        · exact .inl ((h.slot (by omega) (o := 88) (n := 296) (by decide)).2 q (by rwa [g6.rdx] at hq))
        · exact .inl ((h.slot (by omega) (o := 384) (n := 24) (by decide)).2 q (by rwa [g6.rcx] at hq))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl
      · exact .inr ⟨(reg m0 .rsi, 216), by simp, by rwa [g6.rsi] at hq⟩
      · exact .inr ⟨(reg m0 .r8, 48), by simp, by rwa [g6.r8] at hq⟩
  · rcases hst with ⟨hr, hst⟩ | ⟨hr, g1, g2, g3⟩
    · exact (fin hst).mono fun _ h ↦ .inl ⟨hr, h⟩
    · exact .done _ (.inr ⟨hr, g1, g2, fun r2 a1 a2 a3 ↦ (g3 r2 a1 a2 a3).bind fun _ h ↦ fin h⟩)

end

end

end ProverAsm.Contract.Prove.EntryImage

#guard_axioms ProverAsm.Contract.Prove.EntryImage.to_second_once
#guard_axioms ProverAsm.Contract.Prove.EntryImage.publish_through_second
