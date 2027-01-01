module

public import ProverAsm.Model.End.CallShape
public import ProverAsm.Contract.Prove.HoldShared
public import ProverAsm.Contract.Prove.TablesKept
public import ProverX64V3Clmul.Shim.CpuProveShared
import ProverAsm.Heavy

/-!
# From Prove's entry to `prove_execution`'s

`cpu_prove_to_execution`: the run of `cpu::prove` up to its call of `prove_execution`,
    or to its return if `execute_with`
gives an error. It is `cpu_prove_shared_or` with `prove_execution`'s entry (`AtExecution`) as an end of the run: no walk
is done again. The same from Prove's entry is `prove_to_execution_k` (`CallerPlaces.lean`).

`AtExecution` has what `prove_execution_to_ood_shared` asks of `cpu::prove`'s run: `SharedEntry`, and `SharedCall` at
`cpu::prove`'s entry, which gives the image, the bytes that the run may write (`SharedCall.writes`) and the hole.

**What a cold entry changes.** Nothing up to `prove_execution`: `ReadyState` at Prove's entry has a pool that is set up
or
not, and the contract of `execute_with` allows its set-up. From `prove_execution` on, `prove_execution_to_ood_shared` is
for each pool state: with no pool at its entry, the build sets one up.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open ProverAsm.Model.End.Repr (CallShape callRepr)
open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Prove ProverAsm.Model.End
open ProverAsm.Statement.Commit.X64 (InRegions)
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverAsm.Statement (AtAllocFailure)
open ProverX64V3Clmul.Shim
open ProverAsm.Contract.Layout (TablesBuilt)
open LeanVM LeanVM.Prover ProverAsm.Model.Orch

@[expose] public section

/-- **The bytes that a call of `cpu::prove` from `m` may write itself**: its stack and its three objects. -/
def callMine (S : Nat) (m : MachineData) (q : BitVec 64) : Prop :=
  scratchRet m S q ∨ ∃ o ∈ [(reg m .rdi, 296), (reg m .rsi, 216), (reg m .r8, 48)], InRange o.1 o.2 q

/-- **The state `st` is `prove_execution`'s entry** in `cpu::prove`'s run from `m0` on `program`: `execute_with` gave
    the
run `e` and the lanes `ks`, and `SharedEntry` holds. `TOPOLOGY` is detected, since `execute_with` gave a run, and the
arguments are where `cpu::prove`'s code puts them (`AtCall`). -/
def AtExecution [CallShape] [Host] {Trace Block : Type} (C : Callees (EntryTypes Trace Block)) (XR : ExecRepr Trace Block)
    (rt : Runtime) (tb cell : BitVec 64) (off : Nat) (σs : RtState) (ms : MachineData) (H0 : BitVec 64 → Prop)
    (σ0 : RtState) (m0 : MachineData) (S Sc : Nat) (x : ProverAsm.Statement.Input)
    (program : ProverAsm.Model.Shim.Program) (bl : List HeapBlock) (ρ : Nat) (st : MachineState) : Prop :=
  st.pc = Kraken.label! proveExecutionLabel ∧ ∃ σ H e ks ebl kbl,
    C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks) ∧
      SharedEntry XR rt tb cell off σs ms (fun p ↦ callMine S m0 p ∨ HeldMem σ0 H0 p) σ0 m0 Sc σ H x program bl e ks ebl
        kbl ρ st.data ∧ CpuProve.AtCall (fun d ↦ ∃ T, TopologyAt T d) m0 bl (ebl ++ kbl) st.data

section
variable [Host] {Trace Block : Type} {C : Callees (EntryTypes Trace Block)} {XR : ExecRepr Trace Block} {rt : Runtime}
  {tb cell : BitVec 64} {off S Sc : Nat} {σs σ0 : RtState} {ms m0 : MachineData} {H0 : BitVec 64 → Prop}
  {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {ρ : Nat}

/-- **`cpu::prove`'s call writes no byte that the image fixes.** -/
theorem SharedCall.writes {PR : ProgramRepr} (h : SharedCall PR tb cell off σs ms H0 S σ0 program bl m0) :
    ∀ q, callMine S m0 q ∨ HeldMem σ0 H0 q → ¬ InRegions proveImageAll.fixed q := h.off

/-- **`prove_execution`'s precondition at the runtime of `cpu::prove`'s walk gives `SharedEntry`.** -/
theorem sharedEntry_of_seg [CallShape] {V : ExecVocab}
    (hV : ∀ {σ d H}, V.Sh.At σ d H → (readyVocab tb cell off σs ms).Sh.At σ d H) {Z : BitVec 64 → Prop} {σ : RtState}
    {m : MachineData}
    {e : Execution (EntryTypes Trace Block)} {ks : Blocks} {ebl kbl : List HeapBlock} (hu : HoleUnmapped m0.dmem)
    (hg : GotSlots (view σ0 H0 (outKept σ0 m0 H0)) m0.dmem)
    (h : ProveExecutionFreedPre callRepr XR (segRt (sharedRt rt V.Sh (outKept σ0 m0 H0)
        (SrcByte σ0 m0)) Z (view σ0 H0 (outKept σ0 m0 H0)) m0) S σ x program bl e ks ebl kbl ρ m)
    (hk : CpuProve.FromEntry (segSt Z (view σ0 H0 (outKept σ0 m0 H0)) m0 (view σ0 H0 (outKept σ0 m0 H0))) m0 σ m) :
    ∃ r H, SharedEntry XR rt tb cell off σs ms (fun p ↦ Z p ∨ HeldMem σ0 H0 p) σ0 m0 S r H x program bl e ks ebl kbl ρ
      m ∧ V.Sh.At r m.dmem H := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩, h13⟩ := h
  obtain ⟨r1, rfl, hr1, hH, hs⟩ := rtPre_unseg hu hg h1 hk.1 hk.2
  obtain ⟨hc1, hL1⟩ := callerObjs_unseg h12
  obtain ⟨r, H, rfl, hr, hS, hx, hst⟩ := rtPre_unview hr1
  obtain ⟨hc, hL⟩ := callerObjs_unview hc1
  have hbl : ∀ b ∈ bl ++ ebl ++ kbl, b ∈ r.live ∧ ¬ Meets H b := fun b hb ↦ mem_view.mp (mem_seg.mp (h6 b hb))
  have hsc : SegCall Z (view σ0 H0 (outKept σ0 m0 H0)) m0 S [(reg m .rdi, 296), (reg m .rdx, 296), (reg m .rcx, 24)]
      (view r H (outKept σ0 m0 H0)) m := by
    refine ⟨hs, segCall_mine hr1 hH hL1 (fun o ho ↦ ?_) fun o ho ↦ h13.got o ?_⟩ <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho ⊢ <;> rcases ho with rfl | rfl | rfl <;> simp
  refine ⟨r, H, ⟨⟨⟨hr, h2, h3, h4, h5, fun b hb ↦ (hbl b hb).1, h7, h8, h9, h10, h11, hc⟩, h13⟩,
    ⟨hV hS, fun p hp ↦ ⟨hst p (.inl hp), hL p hp⟩⟩, fun b hb ↦ (hbl b hb).2, hsc.unview hx, fun q ⟨o, ho, hq⟩ ↦ ?_,
    fun q hq ↦ heapByte_unview (hs.own q (.inr (.inl hq))).heap⟩, hS⟩
  refine (byte_cases Z (view σ0 H0 (outKept σ0 m0 H0)) m0 q).imp heapByte_unview fun h ↦ h.resolve_right fun h ↦
    hL1.range (b := o) ?_ q h hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho ⊢
  rcases ho with rfl | rfl <;> simp

/-- **From `cpu::prove`'s entry `m0` to `prove_execution`'s**, for names `V` of the shared memory whose state gives the
pinned prover's (`hV`) and a fact `J` of the memory (`hJ`), which holds at the end. Else `cpu::prove` returns, or
the run ends in `Stp`, where `execute_once`'s contract may end. -/
theorem cpu_prove_to_execution_of [CallShape] {Stp : MachineState → Prop} {V : ExecVocab} {J : DataMem → Prop}
    (hV : ∀ {σ d H}, V.Sh.At σ d H → (readyVocab tb cell off σs ms).Sh.At σ d H) (hJ : ∀ {σ d H}, V.Sh.At σ d H → J d)
    (hshV : SharedAt V S σ0 H0 [(reg m0 .rdi, 296), (reg m0 .rsi, 216), (reg m0 .r8, 48)] m0) {k k' So : Nat}
    {R : OnceRel Trace Block}
    (hp : Placed ProverX64V3Clmul.Prove.CpuProve.code k)
    (hpw : Placed ProverX64V3Clmul.Execute.ExecuteExecuteWith.code k')
    (hpre : CpuProvePreGot callRepr rt S σ0 x program bl ρ m0)
    (hsh : SharedCall callRepr tb cell off σs ms H0 S σ0 program bl m0) (hrun : ∀ program, OnceRuns C R x program)
    (hone : ExecuteOnceSharedIn Stp V callRepr R XR rt So x
      (fun p ↦ callMine S m0 p ∨ HeldMem σ0 H0 p) σ0 m0)
    (hmc : MemcpySpec rt Sc) (hfree : FreeSpec rt Sc) (hSo : So + 672 ≤ Sc) (hS : Sc + 1024 ≤ S) :
    Eventually (step1 Host.exe) (fun st ↦
      (AtExecution C XR rt tb cell off σs ms H0 σ0 m0 S Sc x program bl ρ st ∧ J st.data.dmem) ∨
      (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ ∃ σ' H',
        CallPost rt S σ0 σ' (fun p ↦ InRange (reg m0 .rdi) 296 p ∨ HeldMem σ0 H0 p)
          (fun p ↦ False ∨ HeldMem σ0 H0 p) m0 st.data ∧ st.data.df = false ∧
        (∀ b ∈ σ0.live, ¬ Meets H0 b → b ∈ σ'.live ∧ ¬ Meets H' b) ∧
        (readyVocab tb cell off σs ms).Sh.At σ' st.data.dmem H' ∧
        RunSeg (fun p ↦ callMine S m0 p ∨ HeldMem σ0 H0 p) σ0 m0 σ' st.data ∧
        CpuProvePost C x program ρ (reg m0 .rdi) (view σ0 H0 (outKept σ0 m0 H0)) m0 (view σ' H' (outKept σ0 m0 H0))
          st.data.dmem) ∨ Stp st) ⟨m0, Kraken.label! cpuProveLabel⟩ := by
  refine (cpu_prove_shared_or (Z := callMine S m0) (Stp := fun st ↦
      (AtExecution C XR rt tb cell off σs ms H0 σ0 m0 S Sc x program bl ρ st ∧ J st.data.dmem) ∨ Stp st) hp hpre hshV
    hsh.inputs hsh.hole (fun q hq ↦ hsh.live q (.inl hq)) (fun _ ↦ .inl) (fun _ ↦ .inr)
    (fun σ H p b m h ↦ (ProverX64V3Clmul.Shim.ExecuteWith.execute_with_spec hpw hrun hone hSo σ H p b m h).mono
      fun _ h ↦ h.imp_right .inr)
    (fun hg σ e ks ebl kbl hr m h ↦ .done _ (.inr (.inl ?_))) hmc hfree hS).mono fun _ h ↦
      h.elim (fun ⟨a, b, σ', H', h1, h2, h3, h4, h5⟩ ↦ .inr (.inl ⟨a, b, σ', H', h1, h2, h3, hV h4, h5⟩))
        (Or.imp_right .inr)
  obtain ⟨r, H, h', hA⟩ := sharedEntry_of_seg hV hsh.hole hg h.1 h.2.1
  exact ⟨⟨rfl, r, H, e, ks, ebl, kbl, hr, h', h.2.2⟩, hJ hA⟩

/-- **From `cpu::prove`'s entry `m0` to `prove_execution`'s.** Else `cpu::prove` returns, or the run ends in `Stp`,
where `execute_once`'s contract may end. -/
theorem cpu_prove_to_execution [CallShape] {Stp : MachineState → Prop} {k k' So : Nat} {R : OnceRel Trace Block}
    (hp : Placed ProverX64V3Clmul.Prove.CpuProve.code k)
    (hpw : Placed ProverX64V3Clmul.Execute.ExecuteExecuteWith.code k')
    (hpre : CpuProvePreGot callRepr rt S σ0 x program bl ρ m0)
    (hsh : SharedCall callRepr tb cell off σs ms H0 S σ0 program bl m0) (hrun : ∀ program, OnceRuns C R x program)
    (hone : ExecuteOnceSharedIn Stp (readyVocab tb cell off σs ms) callRepr R XR rt So x
      (fun p ↦ callMine S m0 p ∨ HeldMem σ0 H0 p) σ0 m0)
    (hmc : MemcpySpec rt Sc) (hfree : FreeSpec rt Sc) (hSo : So + 672 ≤ Sc) (hS : Sc + 1024 ≤ S) :
    Eventually (step1 Host.exe) (fun st ↦
      AtExecution C XR rt tb cell off σs ms H0 σ0 m0 S Sc x program bl ρ st ∨
      (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ ∃ σ' H',
        CallPost rt S σ0 σ' (fun p ↦ InRange (reg m0 .rdi) 296 p ∨ HeldMem σ0 H0 p)
          (fun p ↦ False ∨ HeldMem σ0 H0 p) m0 st.data ∧ st.data.df = false ∧
        (∀ b ∈ σ0.live, ¬ Meets H0 b → b ∈ σ'.live ∧ ¬ Meets H' b) ∧
        (readyVocab tb cell off σs ms).Sh.At σ' st.data.dmem H' ∧
        RunSeg (fun p ↦ callMine S m0 p ∨ HeldMem σ0 H0 p) σ0 m0 σ' st.data ∧
        CpuProvePost C x program ρ (reg m0 .rdi) (view σ0 H0 (outKept σ0 m0 H0)) m0 (view σ' H' (outKept σ0 m0 H0))
          st.data.dmem) ∨ Stp st) ⟨m0, Kraken.label! cpuProveLabel⟩ :=
  (cpu_prove_to_execution_of (J := fun _ ↦ True) id (fun _ ↦ trivial) hsh.shared hp hpw hpre hsh hrun hone hmc hfree hSo
    hS).mono fun _ h ↦ h.imp_left And.left

/-- **`cpu_prove_to_execution` with `TABLES` built** at both ends. -/
theorem cpu_prove_to_execution_built [CallShape] {Stp : MachineState → Prop} {k k' So : Nat} {R : OnceRel Trace Block}
    (hp : Placed ProverX64V3Clmul.Prove.CpuProve.code k)
    (hpw : Placed ProverX64V3Clmul.Execute.ExecuteExecuteWith.code k')
    (hpre : CpuProvePreGot callRepr rt S σ0 x program bl ρ m0)
    (hsh : SharedCall callRepr tb cell off σs ms H0 S σ0 program bl m0) (hrun : ∀ program, OnceRuns C R x program)
    (hone : ExecuteOnceSharedIn Stp (readyVocab tb cell off σs ms) callRepr R XR rt So x
      (fun p ↦ callMine S m0 p ∨ HeldMem σ0 H0 p) σ0 m0)
    (hb : TablesBuilt m0.dmem) (hmc : MemcpySpec rt Sc) (hfree : FreeSpec rt Sc) (hSo : So + 672 ≤ Sc)
    (hS : Sc + 1024 ≤ S) :
    Eventually (step1 Host.exe) (fun st ↦
      (AtExecution C XR rt tb cell off σs ms H0 σ0 m0 S Sc x program bl ρ st ∧ TablesBuilt st.data.dmem) ∨
      (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ ∃ σ' H',
        CallPost rt S σ0 σ' (fun p ↦ InRange (reg m0 .rdi) 296 p ∨ HeldMem σ0 H0 p)
          (fun p ↦ False ∨ HeldMem σ0 H0 p) m0 st.data ∧ st.data.df = false ∧
        (∀ b ∈ σ0.live, ¬ Meets H0 b → b ∈ σ'.live ∧ ¬ Meets H' b) ∧
        (readyVocab tb cell off σs ms).Sh.At σ' st.data.dmem H' ∧
        RunSeg (fun p ↦ callMine S m0 p ∨ HeldMem σ0 H0 p) σ0 m0 σ' st.data ∧
        CpuProvePost C x program ρ (reg m0 .rdi) (view σ0 H0 (outKept σ0 m0 H0)) m0 (view σ' H' (outKept σ0 m0 H0))
          st.data.dmem) ∨ Stp st) ⟨m0, Kraken.label! cpuProveLabel⟩ :=
  cpu_prove_to_execution_of (V := builtVocab (readyVocab tb cell off σs ms)) And.left (fun h ↦ h.2.1)
    (hsh.shared.built hsh.image hb) hp hpw hpre hsh hrun (hone.built hsh.image) hmc hfree hSo hS

end

end

#guard_axioms cpu_prove_to_execution
#guard_axioms cpu_prove_to_execution_built

end ProverAsm.Contract.Prove.EntryImage
