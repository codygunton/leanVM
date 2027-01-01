module

public import ProverAsm.Contract.Prove.ExecuteShared
public import ProverX64V3Clmul.Shim.CpuProveMid
public import ProverAsm.Contract.Prove.ReturnFact
import ProverAsm.Heavy

/-!
# `cpu::prove` at the return of `execute_with`, with the shared memory

`cpu_prove_shared_mid`: in a call of `cpu::prove` from `m0`, `execute_with` gives a run. The call reaches directive 23 with `SharedReturn`: what `execute_with`'s contract
(`ExecuteWithShared`) says at the runtime itself, with its call. From that state the call goes on to `prove_execution`'s entry, with the same blocks, and to where the
premise on that call ends. `cpu_prove_shared_mid_or`: the same where `prove_execution` may return; then `cpu::prove` returns with the shared memory in its state (`CpuSharedRet`).
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Prove ProverAsm.Model.End ProverAsm.Statement
open ProverX64V3Clmul.Shim
open LeanVM LeanVM.Prover ProverAsm.Model.Orch

@[expose] public section

section
variable {Trace Block : Type}

/-- **A return of `execute_with` with the run `e` and the lanes `ks`**, called at `m` with the runtime at `σ` and the shared memory `H`, in the run from `m0`; the program's
blocks are `bl`, the run's and the lanes' `ebl` and `kbl`. -/
structure SharedReturn [Kraken.Labels] (V : ExecVocab) (XR : ExecRepr Trace Block) (rt : Runtime) (S : Nat) (Z : BitVec 64 → Prop) (σ0 : RtState) (m0 : MachineData)
    (e : Execution (EntryTypes Trace Block)) (ks : Blocks) (bl : List HeapBlock) (σ : RtState) (H : BitVec 64 → Prop) (σ' : RtState) (H' : BitVec 64 → Prop)
    (m m' : MachineData) (ebl kbl : List HeapBlock) : Prop where
  pre : RtPre rt S σ m
  shared : SharedAt V S σ H [(reg m .rdi, 296), (reg m .rsi, 216), (reg m .r8, 48), (reg m .r9, 24)] m
  objs : CallerObjs σ m S [(reg m .rdi, 296), (reg m .rsi, 216), (reg m .r8, 48), (reg m .r9, 24)]
  live : ∀ b ∈ bl, b ∈ σ.live ∧ ¬ Meets H b
  run : RunSeg Z σ0 m0 σ m
  step : SharedStep V rt S σ σ' H H' (fun p ↦ InRange (reg m .rdi) 296 p ∨ InRange (reg m .r9) 24 p) (V.frees σ m.dmem H) m m'
  vec : XR.vecAt m'.dmem (reg m .r9) ks kbl
  out : HandedOut σ m (V.frees σ m.dmem H) σ' H' (ebl ++ kbl)
  tag : fieldOf m'.dmem (reg m .rdi) 0 ≠ 2 ^ 64 - 1
  exec : XR.execAt m'.dmem (reg m .rdi) e ebl
  topo : ∃ T, TopologyAt T m'.dmem

/-- **The same shared memory, with `TOPOLOGY` detected.** -/
def ExecVocab.topoed [Kraken.Labels] (V : ExecVocab) : ExecVocab where
  Sh :=
    { At := fun σ d H ↦ V.Sh.At σ d H ∧ ∃ T, TopologyAt T d
      off := fun h ↦ V.Sh.off h.1
      step := fun h h1 h2 h3 h4 h5 h6 ↦ ⟨V.Sh.step h.1 h1 h2 h3 h4 h5 h6,
        h.2.imp fun _ ht ↦ ProverX64V3Clmul.Runtime.TopologyAt.of_agree ht fun i hi ↦
          h3 _ (V.topology h.1 _ (inRange_add (show i < 24 by unfold topoBytes at hi; omega)))⟩ }
  writes := V.writes
  frees := V.frees
  topology h := V.topology h.1
  writes_held h := V.writes_held h.1
  frees_held h := V.frees_held h.1
  congr h := V.congr h.1

/-- **What a return of `prove_execution` leaves with the shared memory**, from its call at `m` with the runtime at `σ` and the shared memory `H`: `ProveExecutionShared`'s postcondition, where the call
may change all of the shared memory. -/
def ExecutionSharedRet [Kraken.Labels] (V : ExecVocab) (C : Callees (EntryTypes Trace Block)) (rt : Runtime) (S : Nat) (x : Input) (program : ProverAsm.Model.Shim.Program)
    (e : Execution (EntryTypes Trace Block)) (ks : Blocks) (ebl kbl : List HeapBlock) (ρ : Nat) (σ : RtState) (H : BitVec 64 → Prop) (m m' : MachineData) : Prop :=
  ∃ (σ' : RtState) (H' : BitVec 64 → Prop) (F : List HeapBlock), SharedStep V.whole rt S σ σ' H H'
      (fun p ↦ InRange (reg m .rdi) 296 p ∨ InRange (reg m .rdx) 296 p ∨ InRange (reg m .rcx) 24 p ∨ ∃ b ∈ ebl ++ kbl, InRange b.1 b.2 p) (fun b ↦ b ∈ F ∨ V.whole.frees σ m.dmem H b) m m' ∧
    (∀ b ∈ F, b ∈ ebl ++ kbl) ∧
    ∃ rbl, ResultAt (fun e : (EntryTypes Trace Block).ExecError ↦ e.pc) (fun e : (EntryTypes Trace Block).ExecError ↦ e.fault) (fieldOf m'.dmem (reg m .rdi)) m'.dmem
        (proveExecBytes C x.prog x.input program e ks ρ) rbl ∧ rbl.Nodup ∧
      (∀ b ∈ rbl, 0 < b.2 ∧ b ∈ σ'.live ∧ ¬ Meets H' b ∧ (b ∈ ebl ++ kbl ∧ b ∉ F ∨ ∀ i < b.2, Source σ m (fun b ↦ b ∈ F ∨ V.whole.frees σ m.dmem H b) (b.1 + BitVec.ofNat 64 i))) ∧
      (e.unconstrainedReads ≠ [] → ∀ b ∈ ebl ++ kbl, b ∈ F ∨ b ∈ rbl)

/-- **`cpu::prove`'s return with the shared memory**, from its call at `m` with the runtime at `σ` and the shared memory `H`: the runtime and the shared memory at the return, the other live blocks live,
`RunSeg`, the result (`CpuProvePost`), and the same at the runtime that owns the shared memory (`CpuProveEnd`). -/
def CpuSharedRet [Host] (V : ExecVocab) (C : Callees (EntryTypes Trace Block)) (rt : Runtime) (S : Nat) (Z : BitVec 64 → Prop) (x : Input) (program : ProverAsm.Model.Shim.Program)
    (ρ : Nat) (σ : RtState) (H : BitVec 64 → Prop) (m m' : MachineData) : Prop :=
  ∃ σ' H', CallPost rt S σ σ' (fun p ↦ InRange (reg m .rdi) 296 p ∨ HeldMem σ H p) (fun p ↦ False ∨ HeldMem σ H p) m m' ∧ m'.df = false ∧
    (∀ b ∈ σ.live, ¬ Meets H b → b ∈ σ'.live ∧ ¬ Meets H' b) ∧ V.Sh.At σ' m'.dmem H' ∧ RunSeg (fun p ↦ Z p ∨ HeldMem σ H p) σ m σ' m' ∧
    CpuProveEnd C (sharedRt rt V.Sh (outKept σ m H) (SrcByte σ m)) S (view σ H (outKept σ m H)) (view σ' H' (outKept σ m H)) x program ρ m m'

/-- **The blocks that no call shares**: live at `m0`'s runtime `σ0`, with no byte of the shared memory `H0`. The caller's own are among them. -/
def OwnBlocks (σ0 : RtState) (H0 : BitVec 64 → Prop) (c : HeapBlock) : Prop := c ∈ σ0.live ∧ ¬ Meets H0 c

/-- **The blocks `Bs` at a call** from `m` with `S` bytes of stack, the runtime at `σ` and the shared memory `H`, in the run from `m0`: each is live, has no shared byte, is none of the
blocks `new` that were handed out since, is off the call's stack, and has the bytes of `m0`. -/
def BlocksAt (Bs : HeapBlock → Prop) (m0 : MachineData) (S : Nat) (σ : RtState) (H : BitVec 64 → Prop) (new : List HeapBlock) (m : MachineData) : Prop :=
  ∀ c, Bs c → c ∈ σ.live ∧ ¬ Meets H c ∧ c ∉ new ∧ ∀ q, InRange c.1 c.2 q → ¬ scratchRet m S q ∧ m.dmem.get? q = m0.dmem.get? q

/-- **The call of `prove_execution`** at `m` in the run of `cpu::prove` from `m0`: its stack, its arguments, and the program's and the public input's bytes, which are the
entry's. -/
structure ExecutionArgs (m0 m : MachineData) : Prop where
  rsp : rspOf m = ProverX64V3Clmul.Shim.CpuProve.base m0
  rdi : reg m .rdi = reg m0 .rdi
  rdx : reg m .rdx = ProverX64V3Clmul.Shim.CpuProve.base m0 + BitVec.ofNat 64 88
  rcx : reg m .rcx = ProverX64V3Clmul.Shim.CpuProve.base m0 + BitVec.ofNat 64 384
  rsi : reg m .rsi = reg m0 .rsi
  r8 : reg m .r8 = reg m0 .r8
  r9 : reg m .r9 = reg m0 .r9
  same : ∀ q, InRange (reg m0 .rsi) 216 q ∨ InRange (reg m0 .r8) 48 q → m.dmem.get? q = m0.dmem.get? q

end

end

public section

section
variable [Host] {Trace Block : Type} {V : ExecVocab} {PR : ProgramRepr} {C : Callees (EntryTypes Trace Block)}
  {XR : ExecRepr Trace Block} {rt : Runtime} {Z : BitVec 64 → Prop} {σ0 : RtState} {H0 : BitVec 64 → Prop}
  {m0 : MachineData} {S Sc : Nat} {x : Input} {e : Execution (EntryTypes Trace Block)} {ks : Blocks}

/-- `ExecuteWithShared` by steps of `tc`. -/
@[expose] def ExecuteWithSharedBy (tc : MachineState → (MachineState → Prop) → Prop) (Stp : MachineState → Prop) (V : ExecVocab) (PR : ProgramRepr) (C : Callees (EntryTypes Trace Block)) (XR : ExecRepr Trace Block) (rt : Runtime) (S : Nat) (x : Input)
    (Z : BitVec 64 → Prop) (σ0 : RtState) (m0 : MachineData) : Prop :=
  ∀ σ H program bl m, ExecuteWithPre PR rt S σ x program bl m ∧ SharedAt V S σ H [(reg m .rdi, 296), (reg m .rsi, 216), (reg m .r8, 48), (reg m .r9, 24)] m ∧ InputsOff PR H (InRange (reg m .r9) 24) S σ program bl m ∧
      SegCall Z σ0 m0 S [(reg m .rdi, 296), (reg m .r9, 24)] σ m ∧ SegReads Z σ0 m0 [(reg m .rsi, 216), (reg m .r8, 48)] ∧ HeldIn Z σ0 m0 σ H ∧ (∀ q, scratchRet m S q ∨ InRange (reg m .r9) 24 q → ¬ SrcByte σ0 m0 q) →
    Eventually tc (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ ExecuteWithSharedPost V C XR rt S σ H x program m st.data) ∨ Stp st) ⟨m, Kraken.label! executeWithLabel⟩

/-- `execute_with`'s contract has the true fact. -/
theorem ExecuteWithSharedBy.fact {tc : MachineState → (MachineState → Prop) → Prop} {Stp : MachineState → Prop} (h : ExecuteWithSharedBy tc Stp V PR C XR rt S x Z σ0 m0) : ExecuteWithFactBy tc Stp V (fun _ ↦ True) PR C XR rt S x Z σ0 m0 :=
  fun σ H program bl m hm ↦ (h σ H program bl m hm).monoR fun _ ↦ Or.imp_left fun ⟨a, b, c⟩ ↦ ⟨a, b, c, trivial⟩

/-- **The contract of `execute_with` with a fact `Q`, at the runtime of `cpu::prove`'s walk**, for a run or an error; for a run also `SharedReturn` of the runtime itself. -/
theorem ExecuteWithFactBy.fromAnd {tc : MachineState → (MachineState → Prop) → Prop} {Q : DataMem → Prop} {S0 : Nat} {Stp : MachineState → Prop} (hn : ∀ m, CpuProve.ExecuteCall S0 m0 m → ∀ q, scratchRet m S q ∨ InRange (reg m .r9) 24 q → ¬ SrcByte σ0 m0 q)
    (hu : HoleUnmapped m0.dmem) (hg0 : GotSlots (view σ0 H0 (outKept σ0 m0 H0)) m0.dmem)
    (h : ExecuteWithFactBy tc Stp V Q PR C XR rt S x (fun p ↦ Z p ∨ HeldMem σ0 H0 p) σ0 m0) :
    CpuProve.ExecuteWithFromAndBy tc S0 (fun bl m m' ebl kbl ↦ Q m'.dmem ∧ ∀ e ks, (∀ program : ProverAsm.Model.Shim.Program, C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks)) →
        ∃ σ H σ' H', SharedReturn V XR rt S (fun p ↦ Z p ∨ HeldMem σ0 H0 p) σ0 m0 e ks bl σ H σ' H' m m' ebl kbl) Stp
      (segSt Z (view σ0 H0 (outKept σ0 m0 H0)) m0 (view σ0 H0 (outKept σ0 m0 H0))) m0 PR C XR
      (segRt (sharedRt rt V.Sh (outKept σ0 m0 H0) (SrcByte σ0 m0)) Z (view σ0 H0 (outKept σ0 m0 H0)) m0) S x := by
  rintro σ program bl m ⟨⟨h1, h2, h3, h4, h5, h6, ⟨wbl, h7, h7'⟩, h8, h9, h10, h11, h12, h13⟩, hK, hcall⟩
  -- the call at `sharedRt`
  obtain ⟨r1, rfl, hr1, hH1, hs1⟩ := rtPre_unseg hu hg0 h1 hK.1 hK.2
  obtain ⟨hc1, hL1⟩ := callerObjs_unseg h12
  have hobj : ∀ {o : HeapBlock}, o ∈ _ → ∀ {q}, InRange o.1 o.2 q → (m.dmem.get? q).isSome ∧ ¬ SegKeep Z (view σ0 H0 (outKept σ0 m0 H0)) m0 q :=
    fun ho _ hx ↦ ⟨callerObjs_some hc1 ho hx, fun hq ↦ hL1.range ho _ hq hx⟩
  have sub : ∀ o ∈ [(reg m .rdi, 296), (reg m .r9, 24)], o ∈ [(reg m .rdi, 296), (reg m .rsi, 216), (reg m .r8, 48), (reg m .r9, 24)] := fun o ho ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho ⊢
    exact ho.imp id fun h ↦ .inr (.inr h)
  have h14 : SegCall Z (view σ0 H0 (outKept σ0 m0 H0)) m0 S [(reg m .rdi, 296), (reg m .r9, 24)] r1 m := ⟨hs1, segCall_mine hr1 hH1 hL1 sub h13.1.got⟩
  have hrd : SegReads Z (view σ0 H0 (outKept σ0 m0 H0)) m0 [(reg m .rsi, 216), (reg m .r8, 48)] := fun q ⟨o, ho, hq⟩ ↦ by
    refine (byte_cases Z (view σ0 H0 (outKept σ0 m0 H0)) m0 q).imp_right fun h ↦ h.resolve_right fun h ↦ hL1.range (b := o) ?_ q h hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho ⊢
    rcases ho with rfl | rfl <;> simp
  -- the call at the runtime itself
  obtain ⟨r, H, rfl, hr, hs, hx, hst⟩ := rtPre_unview hr1
  obtain ⟨hc, hL⟩ := callerObjs_unview hc1
  have hb : ∀ b ∈ bl, b ∈ r.live ∧ ¬ Meets H b := fun b hb ↦ mem_view.mp (mem_seg.mp (h4 b hb))
  have hw : ∀ b ∈ wbl, b ∈ r.live ∧ ¬ Meets H b := fun b hb ↦ mem_view.mp (mem_seg.mp (h7' b hb).1)
  have hsh : SharedAt V S r H [(reg m .rdi, 296), (reg m .rsi, 216), (reg m .r8, 48), (reg m .r9, 24)] m := ⟨hs, fun p hp ↦ ⟨hst p (.inl hp), hL p hp⟩⟩
  have hun := h14.unview hx
  refine (h r H program bl m ⟨⟨hr, h2, h3, fun b h ↦ (hb b h).1, h5, h6, ⟨wbl, h7, fun b hb ↦ ⟨(hw b hb).1, (h7' b hb).2⟩⟩, h8, h9, h10, h11, hc, h13⟩, hsh,
    ⟨fun b h ↦ (hb b h).2, wbl, h7, fun b hb ↦ ⟨(hw b hb).1, (hw b hb).2, (h7' b hb).2⟩⟩, hun, fun q hq ↦ (hrd q hq).imp_left heapByte_unview,
    fun q hq ↦ heapByte_unview (hs1.own q (.inr (.inl hq))).heap, hn m hcall⟩).monoR
      fun st ht ↦ ht.imp_left fun ⟨a, b, ⟨σ', H', hS, ebl, kbl, e4, ⟨e5, e6⟩, e7⟩, hset⟩ ↦ ?_
  have hS0 : SharedStep V rt S r σ' H H' (fun p ↦ InRange (reg m .rdi) 296 p ∨ InRange (reg m .r9) 24 p)
      (fun b ↦ b ∈ ([] : List HeapBlock) ∨ V.frees r m.dmem H b) m st.data := by
    simpa only [List.not_mem_nil, false_or] using hS
  have nof : ∀ {G : HeapBlock → Prop} (b : HeapBlock), b ∈ ([] : List HeapBlock) → G b := fun _ hb ↦ absurd hb List.not_mem_nil
  have hpost := hS0.toPost hs (hS0.fixed hs nof hun.1 hx) nof
  have eF : ProverX64V3Clmul.KeccakGkr.InBlocks ([] : List HeapBlock) = fun _ ↦ False := funext fun p ↦ propext ⟨fun ⟨_, hb, _⟩ ↦ absurd hb List.not_mem_nil, False.elim⟩
  rw [eF] at hpost
  have hO : Owned (view r H (outKept σ0 m0 H0)) m (view σ' H' (outKept σ0 m0 H0)) (ebl ++ kbl) :=
    ⟨e5, fun b hb ↦ ⟨(e6 b hb).1, mem_view.mpr ⟨(e6 b hb).2.1, (e6 b hb).2.2.1⟩, fun i hi ↦ source_nil
      (source_view (F := []) hs (by simpa only [List.not_mem_nil, false_or] using (e6 b hb).2.2.2 i hi))⟩⟩
  refine ⟨a, b, segSt Z (view σ0 H0 (outKept σ0 m0 H0)) m0 (view σ' H' (outKept σ0 m0 H0)),
    rtPostW_seg ⟨hpost, fun p hp ↦ source_nil (hS0.ownView hs hp)⟩ hH1 hs1 (fun q hx ↦ ?_) (hS0.newLive hs nof) hS.hole, hS.df,
    slotsKept_seg (hS0.slots hs hc1 nof sub) hc1 hL1 hH1 sub,
    fun b hb ↦ mem_seg.mpr (hS0.keepsView hs hr.2.2.1 (fun _ hc ↦ absurd hc List.not_mem_nil) (mem_seg.mp hb) List.not_mem_nil), ebl, kbl,
    ⟨hset, fun e ks hC ↦ ?_⟩, e4, owned_seg hO, ?_⟩
  rotate_left
  · rw [hC program] at e4 e7
    obtain ⟨e8, e9, e10⟩ := e7
    exact ⟨r, H, σ', H', hr, hsh, hc, hb, hun.1, hS, e4, ⟨e5, e6⟩, e8, e9, e10⟩
  · revert e7
    cases (C.executeWith program program.decoded.witness (x.input.word0, x.input.word1)).1 with
    | ok _ => exact fun e7 ↦ ⟨e7.1, e7.2.1⟩
    | error _ => exact id
  rcases hx with hx | hx
  · exact hobj (o := (reg m .rdi, 296)) (by simp) hx
  · exact hobj (o := (reg m .r9, 24)) (by simp) hx

/-- `ExecuteWithFactBy.fromAnd` by steps of the machine. -/
theorem ExecuteWithFact.fromAnd {Q : DataMem → Prop} {S0 : Nat} {Stp : MachineState → Prop} (hn : ∀ m, CpuProve.ExecuteCall S0 m0 m → ∀ q, scratchRet m S q ∨ InRange (reg m .r9) 24 q → ¬ SrcByte σ0 m0 q)
    (hu : HoleUnmapped m0.dmem) (hg0 : GotSlots (view σ0 H0 (outKept σ0 m0 H0)) m0.dmem)
    (h : ExecuteWithFact Stp V Q PR C XR rt S x (fun p ↦ Z p ∨ HeldMem σ0 H0 p) σ0 m0) :
    CpuProve.ExecuteWithFromAnd S0 (fun bl m m' ebl kbl ↦ Q m'.dmem ∧ ∀ e ks, (∀ program : ProverAsm.Model.Shim.Program, C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks)) →
        ∃ σ H σ' H', SharedReturn V XR rt S (fun p ↦ Z p ∨ HeldMem σ0 H0 p) σ0 m0 e ks bl σ H σ' H' m m' ebl kbl) Stp
      (segSt Z (view σ0 H0 (outKept σ0 m0 H0)) m0 (view σ0 H0 (outKept σ0 m0 H0))) m0 PR C XR
      (segRt (sharedRt rt V.Sh (outKept σ0 m0 H0) (SrcByte σ0 m0)) Z (view σ0 H0 (outKept σ0 m0 H0)) m0) S x :=
  ExecuteWithFactBy.fromAnd (tc := step1 Host.exe) hn hu hg0 h

/-- `ExecuteWithShared.fromAnd` by steps of `tc`: **`execute_with`'s contract at the runtime of `cpu::prove`'s walk, with `SharedReturn` of the runtime itself.** -/
theorem ExecuteWithSharedBy.fromAnd {tc : MachineState → (MachineState → Prop) → Prop} {S0 : Nat} {Stp : MachineState → Prop} (hn : ∀ m, CpuProve.ExecuteCall S0 m0 m → ∀ q, scratchRet m S q ∨ InRange (reg m .r9) 24 q → ¬ SrcByte σ0 m0 q)
    (hu : HoleUnmapped m0.dmem) (hg0 : GotSlots (view σ0 H0 (outKept σ0 m0 H0)) m0.dmem)
    (hC : ∀ program : ProverAsm.Model.Shim.Program, C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks))
    (h : ExecuteWithSharedBy tc Stp V PR C XR rt S x (fun p ↦ Z p ∨ HeldMem σ0 H0 p) σ0 m0) :
    CpuProve.ExecuteWithFromAndBy tc S0 (fun bl m m' ebl kbl ↦ ∃ σ H σ' H', SharedReturn V XR rt S (fun p ↦ Z p ∨ HeldMem σ0 H0 p) σ0 m0 e ks bl σ H σ' H' m m' ebl kbl) Stp
      (segSt Z (view σ0 H0 (outKept σ0 m0 H0)) m0 (view σ0 H0 (outKept σ0 m0 H0))) m0 PR C XR
      (segRt (sharedRt rt V.Sh (outKept σ0 m0 H0) (SrcByte σ0 m0)) Z (view σ0 H0 (outKept σ0 m0 H0)) m0) S x := fun σ program bl m hm ↦
  (h.fact.fromAnd hn hu hg0 σ program bl m hm).monoR fun _ ↦ Or.imp_left fun ⟨a, b, s, h1, h2, h3, h4, ebl, kbl, ⟨_, h5⟩, h6⟩ ↦ ⟨a, b, s, h1, h2, h3, h4, ebl, kbl, h5 _ _ hC, h6⟩

/-- **`execute_with`'s contract at the runtime of `cpu::prove`'s walk, with `SharedReturn` of the runtime itself.** -/
theorem ExecuteWithShared.fromAnd {S0 : Nat} {Stp : MachineState → Prop} (hn : ∀ m, CpuProve.ExecuteCall S0 m0 m → ∀ q, scratchRet m S q ∨ InRange (reg m .r9) 24 q → ¬ SrcByte σ0 m0 q)
    (hu : HoleUnmapped m0.dmem) (hg0 : GotSlots (view σ0 H0 (outKept σ0 m0 H0)) m0.dmem)
    (hC : ∀ program : ProverAsm.Model.Shim.Program, C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks))
    (h : ExecuteWithShared Stp V PR C XR rt S x (fun p ↦ Z p ∨ HeldMem σ0 H0 p) σ0 m0) :
    CpuProve.ExecuteWithFromAnd S0 (fun bl m m' ebl kbl ↦ ∃ σ H σ' H', SharedReturn V XR rt S (fun p ↦ Z p ∨ HeldMem σ0 H0 p) σ0 m0 e ks bl σ H σ' H' m m' ebl kbl) Stp
      (segSt Z (view σ0 H0 (outKept σ0 m0 H0)) m0 (view σ0 H0 (outKept σ0 m0 H0))) m0 PR C XR
      (segRt (sharedRt rt V.Sh (outKept σ0 m0 H0) (SrcByte σ0 m0)) Z (view σ0 H0 (outKept σ0 m0 H0)) m0) S x :=
  ExecuteWithSharedBy.fromAnd (tc := step1 Host.exe) hn hu hg0 hC h

/-- **`prove_execution`'s entry at the runtime itself**, in the run of `cpu::prove`'s walk, and **its return there gives the postcondition at the runtime of the walk**. -/
theorem execution_unseg_back {σ : RtState} {m : MachineData} {program : ProverAsm.Model.Shim.Program} {bl ebl kbl : List HeapBlock} {ρ : Nat} (hu : HoleUnmapped m0.dmem)
    (hg : GotSlots (view σ0 H0 (outKept σ0 m0 H0)) m0.dmem)
    (h : ProveExecutionFreedPre PR XR (segRt (sharedRt rt V.Sh (outKept σ0 m0 H0) (SrcByte σ0 m0)) Z (view σ0 H0 (outKept σ0 m0 H0)) m0) S σ x program bl e ks ebl kbl ρ m)
    (hk : CpuProve.FromEntry (segSt Z (view σ0 H0 (outKept σ0 m0 H0)) m0 (view σ0 H0 (outKept σ0 m0 H0))) m0 σ m) :
    ∃ r H, ProveExecutionFreedPre PR XR rt S r x program bl e ks ebl kbl ρ m ∧
      SharedAt V S r H [(reg m .rdi, 296), (reg m .rsi, 216), (reg m .rdx, 296), (reg m .rcx, 24), (reg m .r8, 48)] m ∧
      (∀ b ∈ bl ++ ebl ++ kbl, ¬ Meets H b) ∧ RunSeg (fun p ↦ Z p ∨ HeldMem σ0 H0 p) σ0 m0 r m ∧ HeldIn (fun p ↦ Z p ∨ HeldMem σ0 H0 p) σ0 m0 r H ∧
      (∀ c ∈ σ.live, c ∈ r.live ∧ ¬ Meets H c) ∧
      ∀ (C : Callees (EntryTypes Trace Block)) (m' : MachineData), ExecutionSharedRet V C rt S x program e ks ebl kbl ρ r H m m' →
        ProveExecutionFreedPost C (segRt (sharedRt rt V.Sh (outKept σ0 m0 H0) (SrcByte σ0 m0)) Z (view σ0 H0 (outKept σ0 m0 H0)) m0) S σ x program e ks ebl kbl ρ m m' := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩, h13⟩ := h
  obtain ⟨r1, rfl, hr1, hH, hs⟩ := rtPre_unseg hu hg h1 hk.1 hk.2
  obtain ⟨hc1, hL1⟩ := callerObjs_unseg h12
  obtain ⟨r, H, rfl, hr, hS, hx, hst⟩ := rtPre_unview hr1
  obtain ⟨hc, hL⟩ := callerObjs_unview hc1
  have hbl : ∀ b ∈ bl ++ ebl ++ kbl, b ∈ r.live ∧ ¬ Meets H b := fun b hb ↦ mem_view.mp (mem_seg.mp (h6 b hb))
  refine ⟨r, H, ⟨⟨hr, h2, h3, h4, h5, fun b hb ↦ (hbl b hb).1, h7, h8, h9, h10, h11, hc⟩, h13⟩, ⟨hS, fun p hp ↦ ⟨hst p (.inl hp), hL p hp⟩⟩,
    fun b hb ↦ (hbl b hb).2, hs.unview hx, fun q hq ↦ heapByte_unview (hs.own q (.inr (.inl hq))).heap,
    fun c hc ↦ mem_view.mp (mem_seg.mp hc), fun C m' ⟨σ', H', F, hSt, e1, rbl, hres, e7, e8, e9⟩ ↦ ?_⟩
  have hsub : ∀ b ∈ ebl ++ kbl, b ∈ bl ++ ebl ++ kbl := fun b hb ↦ by
    rw [List.append_assoc]; exact List.mem_append_right _ hb
  have hF : ∀ b ∈ F, b ∈ r.live ∧ ¬ Meets H b := fun b hb ↦ hbl b (hsub b (e1 b hb))
  have hobj : ∀ {o : HeapBlock}, o ∈ _ → ∀ {q}, InRange o.1 o.2 q → (m.dmem.get? q).isSome ∧ ¬ SegKeep Z (view σ0 H0 (outKept σ0 m0 H0)) m0 q :=
    fun ho _ hx ↦ ⟨callerObjs_some hc1 ho hx, fun hq ↦ hL1.range ho _ hq hx⟩
  have hl := hSt.newLive (K := outKept σ0 m0 H0) hS fun b hb ↦ mem_view.mpr (hF b hb)
  have hp := hSt.toPost (K := outKept σ0 m0 H0) (P := SrcByte σ0 m0) hS (hSt.fixed hS (fun b hb ↦ (hF b hb).1) (hs.unview hx) hx) fun b hb p hp ↦ .inr (.inr (.inr ⟨b, e1 b hb, hp⟩))
  have s3 : ∀ o ∈ [(reg m .rdi, 296), (reg m .rdx, 296), (reg m .rcx, 24)],
      o ∈ [(reg m .rdi, 296), (reg m .rsi, 216), (reg m .rdx, 296), (reg m .rcx, 24), (reg m .r8, 48)] := fun o ho ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho ⊢
    rcases ho with rfl | rfl | rfl <;> simp
  have hsl := hSt.slots (K := outKept σ0 m0 H0) hS hc1 (fun b hb p hp o ho hin ↦ by
    obtain ⟨i, hi, rfl⟩ := range_offset hp
    refine h13.blocks b (e1 b hb) i hi o ?_ hin
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho ⊢
    rcases ho with rfl | rfl | rfl <;> simp) s3
  refine ⟨segSt Z (view σ0 H0 (outKept σ0 m0 H0)) m0 (view σ' H' (outKept σ0 m0 H0)), F, rtPostRel_seg hp hH hs (fun q hx ↦ ?_) hl hSt.hole, e1,
    fun p hx ↦ ?_, hSt.df, slotsKept_seg hsl hc1 hL1 hH s3,
    fun b hb _ hn ↦ mem_seg.mpr (hSt.keepsView hS hr.2.2.1 (fun c hc ↦ (hF c hc).1) (mem_seg.mp hb) hn), rbl, hres, e7,
    fun b hb ↦ ⟨(e8 b hb).1, mem_seg.mpr (mem_view.mpr ⟨(e8 b hb).2.1, (e8 b hb).2.2.1⟩), (e8 b hb).2.2.2.imp_right fun hx i hi ↦ source_seg (source_view (V := V.whole) hS (hx i hi))⟩, e9⟩
  · rcases hx with hx | hx | hx | ⟨b, hb, hx⟩
    · exact hobj (o := (reg m .rdi, 296)) (by simp) hx
    · exact hobj (o := (reg m .rdx, 296)) (by simp) hx
    · exact hobj (o := (reg m .rcx, 24)) (by simp) hx
    · have hb' := mem_view (K := outKept σ0 m0 H0).mpr (hbl b (hsub b hb))
      refine ⟨?_, fun hq ↦ hH.not_live hb' List.not_mem_nil (.inl hq) hx⟩
      obtain ⟨i, hi, rfl⟩ := range_offset hx
      exact (hr.2.2.1.2.2 b (hbl b (hsub b hb)).1).1 i hi
  · exact hx.elim (fun hx ↦ source_seg (hSt.ownView hS hx)) fun hx ↦ .inl (.inr hx)

/-- **`prove_execution`'s entry at the runtime itself**, in the run of `cpu::prove`'s walk. -/
theorem execution_unseg {σ : RtState} {m : MachineData} {program : ProverAsm.Model.Shim.Program} {bl ebl kbl : List HeapBlock} {ρ : Nat} (hu : HoleUnmapped m0.dmem)
    (hg : GotSlots (view σ0 H0 (outKept σ0 m0 H0)) m0.dmem)
    (h : ProveExecutionFreedPre PR XR (segRt (sharedRt rt V.Sh (outKept σ0 m0 H0) (SrcByte σ0 m0)) Z (view σ0 H0 (outKept σ0 m0 H0)) m0) S σ x program bl e ks ebl kbl ρ m)
    (hk : CpuProve.FromEntry (segSt Z (view σ0 H0 (outKept σ0 m0 H0)) m0 (view σ0 H0 (outKept σ0 m0 H0))) m0 σ m) :
    ∃ r H, ProveExecutionFreedPre PR XR rt S r x program bl e ks ebl kbl ρ m ∧
      SharedAt V S r H [(reg m .rdi, 296), (reg m .rsi, 216), (reg m .rdx, 296), (reg m .rcx, 24), (reg m .r8, 48)] m ∧
      (∀ b ∈ bl ++ ebl ++ kbl, ¬ Meets H b) ∧ RunSeg (fun p ↦ Z p ∨ HeldMem σ0 H0 p) σ0 m0 r m ∧ HeldIn (fun p ↦ Z p ∨ HeldMem σ0 H0 p) σ0 m0 r H ∧
      ∀ c ∈ σ.live, c ∈ r.live ∧ ¬ Meets H c :=
  let ⟨r, H, h1, h2, h3, h4, h5, h6, _⟩ := execution_unseg_back hu hg h hk; ⟨r, H, h1, h2, h3, h4, h5, h6⟩

/-- The invariant of `cpu::prove`'s walk, where `TOPOLOGY` is detected. -/
theorem inv_topoed {K P : BitVec 64 → Prop} {σv σ : RtState} {d : DataMem} (h : (segRt (sharedRt rt V.Sh K P) Z σv m0).Inv σ d) (ht : ∃ T, TopologyAt T d) :
    (segRt (sharedRt rt V.topoed.Sh K P) Z σv m0).Inv σ d := by
  obtain ⟨T, ht⟩ := ht
  obtain ⟨⟨s, hs, ⟨r, H, d₁, h1, h2, h3, ⟨h4, h4'⟩, h5⟩, hr⟩, hw⟩ := h
  refine ⟨⟨s, hs, ⟨r, H, d₁, h1, h2, h3, ⟨⟨h4, T, ProverX64V3Clmul.Runtime.TopologyAt.of_agree ht fun i hi ↦ ?_⟩, h4'⟩, h5⟩, hr⟩, hw⟩
  refine (h5 _ ?_).symm
  rw [h1]
  exact .inr (.inl (.inl (V.topology h4 _ (inRange_add (show i < 24 by unfold topoBytes at hi; omega)))))

/-- The invariant without `TOPOLOGY`. -/
theorem inv_untopoed {K P : BitVec 64 → Prop} {σv σ : RtState} {d : DataMem} (h : (segRt (sharedRt rt V.topoed.Sh K P) Z σv m0).Inv σ d) : (segRt (sharedRt rt V.Sh K P) Z σv m0).Inv σ d := by
  obtain ⟨⟨s, hs, ⟨r, H, d₁, h1, h2, h3, ⟨h4, h4'⟩, h5⟩, hr⟩, hw⟩ := h
  exact ⟨⟨s, hs, ⟨r, H, d₁, h1, h2, h3, ⟨h4.1, h4'⟩, h5⟩, hr⟩, hw⟩

/-- A runtime that owns the shared memory `V'` is one that owns `V`, where the state of `V` follows. -/
theorem shared_weaken {V' : ExecVocab} {K P : BitVec 64 → Prop} {σ : RtState} {d : DataMem} (hV : ∀ {σ d H}, V'.Sh.At σ d H → V.Sh.At σ d H) (h : (sharedRt rt V'.Sh K P).Inv σ d) :
    (sharedRt rt V.Sh K P).Inv σ d := by
  obtain ⟨r, H, d₁, h1, h2, h3, ⟨h4, h4'⟩, h5⟩ := h
  exact ⟨r, H, d₁, h1, h2, h3, ⟨hV h4, h4'⟩, h5⟩

/-- **A return with the shared memory `V'` is one with `V`**, where the state of `V` follows. -/
theorem CpuSharedRet.weaken {V' : ExecVocab} {program : ProverAsm.Model.Shim.Program} {ρ : Nat} {σ : RtState} {H : BitVec 64 → Prop} {m m' : MachineData}
    (h : CpuSharedRet V' C rt S Z x program ρ σ H m m') (hV : ∀ {σ d H}, V'.Sh.At σ d H → V.Sh.At σ d H) : CpuSharedRet V C rt S Z x program ρ σ H m m' := by
  obtain ⟨σ', H', h1, h2, h3, h4, h5, ⟨⟨h6, h7, h8⟩, h9⟩, h10⟩ := h
  exact ⟨σ', H', h1, h2, h3, hV h4, h5, ⟨⟨h6, shared_weaken hV h7, h8⟩, h9⟩, h10⟩

/-- **The invariant of `cpu::prove`'s walk with a fact `Q`** of the shared bytes that holds now. -/
theorem inv_fact {V' : ExecVocab} {Q : DataMem → Prop} {K P : BitVec 64 → Prop} {σv σ : RtState} {d : DataMem} (hQ : V.Keeps Q) (hV : ∀ {σ d H}, V.Sh.At σ d H → Q d → V'.Sh.At σ d H)
    (h : (segRt (sharedRt rt V.Sh K P) Z σv m0).Inv σ d) (hq : Q d) : (segRt (sharedRt rt V'.Sh K P) Z σv m0).Inv σ d := by
  obtain ⟨⟨s, hs, ⟨r, H, d₁, h1, h2, h3, ⟨h4, h4'⟩, h5⟩, hr⟩, hw⟩ := h
  refine ⟨⟨s, hs, ⟨r, H, d₁, h1, h2, h3, ⟨hV h4 ((hQ h4 fun p hp ↦ h5 p ?_).2 hq), h4'⟩, h5⟩, hr⟩, hw⟩
  rw [h1]
  exact .inr (.inl (.inl hp))

/-- **`cpu_prove_shared_mid_leg` with `TOPOLOGY` detected at the return.** The entry is not asked for it. -/
theorem cpu_prove_shared_mid_leg_at {tc tr tr' : MachineState → (MachineState → Prop) → Prop} {ι : Type} {k : Nat} (hp : Placed ProverX64V3Clmul.Prove.CpuProve.code k) {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {ρ : Nat}
    (hρ : 1 ≤ ρ ∧ ρ ≤ 4) (hpre : CpuProvePreGot PR rt S σ0 x program bl ρ m0)
    (hsh : SharedAt V S σ0 H0 [(reg m0 .rdi, 296), (reg m0 .rsi, 216), (reg m0 .r8, 48)] m0)
    (hin : InputsOff PR H0 (fun _ ↦ False) S σ0 program bl m0) (hu : HoleUnmapped m0.dmem) (hl : ∀ q, scratchRet m0 S q → ∀ b ∈ σ0.live, ¬ InRange b.1 b.2 q)
    (hZ : ∀ q, scratchRet m0 S q → Z q)
    (hO : ∀ q, (∃ o ∈ [(reg m0 .rdi, 296), (reg m0 .rsi, 216), (reg m0 .r8, 48)], InRange o.1 o.2 q) → Z q)
    (hC : ∀ program : ProverAsm.Model.Shim.Program, C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks))
    {G : Prop} {Stp : MachineState → Prop} {Stp' : ι → List HeapBlock → List HeapBlock → MachineState → Prop} {XR' : ι → ExecRepr Trace Block}
    (hX : ∀ {d a e bl}, XR.execAt d a e bl → ∃ i, (XR' i).execAt d a e bl) (hLn : ∀ i {d p n ks}, XR.lanesAt d p n ks → (XR' i).lanesAt d p n ks)
    (hW0 : WalksAt tr (fun env ↦ env.vars 9 = reg m0 .r9) ProverX64V3Clmul.Prove.CpuProve.code k (Sym.jumpTable ProverX64V3Clmul.Prove.CpuProve.code) CpuProve.cuts CpuProve.entry) (hcall : CallsBy tc tr (Kraken.label! ProverAsm.Contract.Prove.executeWithLabel) (Host.addrOf (k + 23)) Stp)
    (hW1 : Walks tr' ProverX64V3Clmul.Prove.CpuProve.code k (Sym.jumpTable ProverX64V3Clmul.Prove.CpuProve.code) CpuProve.cuts CpuProve.afterExec) (hW2 : Walks tr' ProverX64V3Clmul.Prove.CpuProve.code k (Sym.jumpTable ProverX64V3Clmul.Prove.CpuProve.code) CpuProve.cuts CpuProve.afterCopy)
    (hW3 : Walks tr' ProverX64V3Clmul.Prove.CpuProve.code k (Sym.jumpTable ProverX64V3Clmul.Prove.CpuProve.code) CpuProve.cuts CpuProve.okRun) (hW4 : G → Walks tr' ProverX64V3Clmul.Prove.CpuProve.code k (Sym.jumpTable ProverX64V3Clmul.Prove.CpuProve.code) CpuProve.cuts (CpuProve.tail 67))
    (hcall' : CallsBy tc tr' (Kraken.label! "memcpy") (Host.addrOf (k + 31)) fun _ ↦ False)
    (hex : ExecuteWithSharedBy tc Stp V PR C XR rt Sc x (fun p ↦ Z p ∨ HeldMem σ0 H0 p) σ0 m0)
    (hpe : ∀ i r H ebl kbl m, ProveExecutionFreedPre PR (XR' i) rt Sc r x program bl e ks ebl kbl ρ m →
      SharedAt V.topoed Sc r H [(reg m .rdi, 296), (reg m .rsi, 216), (reg m .rdx, 296), (reg m .rcx, 24), (reg m .r8, 48)] m →
      (∀ b ∈ bl ++ ebl ++ kbl, ¬ Meets H b) → RunSeg (fun p ↦ Z p ∨ HeldMem σ0 H0 p) σ0 m0 r m → HeldIn (fun p ↦ Z p ∨ HeldMem σ0 H0 p) σ0 m0 r H → ExecutionArgs m0 m →
      BlocksAt (OwnBlocks σ0 H0) m0 Sc r H (ebl ++ kbl) m →
      Eventually tr' (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ ExecutionSharedRet V.topoed C rt Sc x program e ks ebl kbl ρ r H m st.data ∧ G) ∨
        Stp' i ebl kbl st) ⟨m, Kraken.label! proveExecutionLabel⟩)
    (hmc : CpuProve.MemcpyBy rt tc Sc) (hS : Sc + 1024 ≤ S) :
    Eventually tr (fun st ↦ Stp st ∨ ∃ i ebl kbl, CpuProve.AtReturn k S m0
        (fun m m' ebl kbl ↦ ∃ σ H σ' H', SharedReturn V XR rt Sc (fun p ↦ Z p ∨ HeldMem σ0 H0 p) σ0 m0 e ks bl σ H σ' H' m m' ebl kbl) ebl kbl st ∧
        (XR' i).execAt st.data.dmem (CpuProve.base m0 + BitVec.ofNat 64 384) e ebl ∧
        Eventually tr' (fun st ↦ (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ CpuSharedRet V.topoed C rt S Z x program ρ σ0 H0 m0 st.data ∧ G) ∨ Stp' i ebl kbl st) st)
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
  refine Eventually.monoR (CpuProve.cpu_prove_mid_at hp hρ hpre' (hC program) hX hLn (rt' := segRt (sharedRt rt V.topoed.Sh (outKept σ0 m0 H0) (SrcByte σ0 m0)) Z (view σ0 H0 (outKept σ0 m0 H0)) m0)
    (fun hI ⟨_, _, _, _, hE⟩ ↦ inv_topoed hI hE.topo) (G := G) hW0 hcall hW1 hW2 hW3 hW4 hcall' (hex.fromAnd (fun _ hc ↦ call_not_src h1 hS hc hl) hu hg hC) (fun i σ ebl kbl m ⟨hm, hk, hc⟩ ↦ ?_) (memcpyBy_run hmc _ _ _ _ _ _) hS) fun _ ↦ Or.imp_right fun ⟨i, ebl, kbl, j1, j2, j3⟩ ↦
      ⟨i, ebl, kbl, j1, j2, Eventually.monoR j3 fun _ ↦ Or.imp_left fun ⟨a, b, ⟨s1, hr, d1, d2, bl', d3, d4⟩, hG⟩ ↦ ?_⟩
  swap
  · obtain ⟨r1, rfl, hr, hs⟩ := rtPostW_unseg_at hv hu hZ hr
    have d4 := owned_unseg hu d4 hs
    have hd2 : KeepsLivePos _ _ := fun b hb h0 ↦ mem_seg.mp (d2 b (mem_seg.mpr hb) h0)
    obtain ⟨r', H', rfl, hc, hs', hx'⟩ := rtPostRel_unview hr.1
    have ee : ∀ G : BitVec 64 → Prop, (fun p ↦ G p ∨ HeldMem σ0 H0 p ∨ outKept σ0 m0 H0 p) = fun p ↦ G p ∨ HeldMem σ0 H0 p :=
      fun G ↦ funext fun p ↦ propext ⟨Or.imp_right (·.elim id fun h ↦ .inl h.1), Or.imp_right .inl⟩
    rw [ee, ee] at hc
    exact ⟨a, b, ⟨r', H', hc, d1, fun b hb hm ↦ mem_view.mp (mem_seg.mp (d2 b (mem_seg.mpr (mem_view.mpr ⟨hb, hm⟩)) (h1.2.2.1.2.2 b hb).2.2.2.2.1)), hs', hs.unview hx',
      hr, d1, hd2, bl', d3, d4⟩, hG⟩
  obtain ⟨r, H, hr1, hr2, hr3, hr4, hr5, hr6, hback⟩ := execution_unseg_back hu hg hm hk
  refine Eventually.monoR (hpe i r H ebl kbl m hr1 hr2 hr3 hr4 hr5 ⟨hc.rsp, hc.rdi, hc.rdx, hc.rcx, hc.rsi, hc.r8, hc.r9, fun q hq ↦ ?_⟩ fun c ⟨hcl, hcm⟩ ↦ ?_)
    fun _ ↦ Or.imp_left fun ⟨a, b, h, hG⟩ ↦ ⟨a, b, hback C _ h, hG⟩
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

/-- **`cpu_prove_shared_mid_or` for any step relations**: `tr` before 23 and `tr'` after it, with the function's walks and its calls. -/
theorem cpu_prove_shared_mid_leg {tc tr tr' : MachineState → (MachineState → Prop) → Prop} {ι : Type} {k : Nat} (hp : Placed ProverX64V3Clmul.Prove.CpuProve.code k) {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {ρ : Nat}
    (hρ : 1 ≤ ρ ∧ ρ ≤ 4) (hpre : CpuProvePreGot PR rt S σ0 x program bl ρ m0)
    (hsh : SharedAt V S σ0 H0 [(reg m0 .rdi, 296), (reg m0 .rsi, 216), (reg m0 .r8, 48)] m0)
    (hin : InputsOff PR H0 (fun _ ↦ False) S σ0 program bl m0) (hu : HoleUnmapped m0.dmem) (hl : ∀ q, scratchRet m0 S q → ∀ b ∈ σ0.live, ¬ InRange b.1 b.2 q)
    (hZ : ∀ q, scratchRet m0 S q → Z q)
    (hO : ∀ q, (∃ o ∈ [(reg m0 .rdi, 296), (reg m0 .rsi, 216), (reg m0 .r8, 48)], InRange o.1 o.2 q) → Z q)
    (hC : ∀ program : ProverAsm.Model.Shim.Program, C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks))
    {G : Prop} {Stp : MachineState → Prop} {Stp' : ι → List HeapBlock → List HeapBlock → MachineState → Prop} {XR' : ι → ExecRepr Trace Block}
    (hX : ∀ {d a e bl}, XR.execAt d a e bl → ∃ i, (XR' i).execAt d a e bl) (hLn : ∀ i {d p n ks}, XR.lanesAt d p n ks → (XR' i).lanesAt d p n ks)
    (hW0 : WalksAt tr (fun env ↦ env.vars 9 = reg m0 .r9) ProverX64V3Clmul.Prove.CpuProve.code k (Sym.jumpTable ProverX64V3Clmul.Prove.CpuProve.code) CpuProve.cuts CpuProve.entry) (hcall : CallsBy tc tr (Kraken.label! ProverAsm.Contract.Prove.executeWithLabel) (Host.addrOf (k + 23)) Stp)
    (hW1 : Walks tr' ProverX64V3Clmul.Prove.CpuProve.code k (Sym.jumpTable ProverX64V3Clmul.Prove.CpuProve.code) CpuProve.cuts CpuProve.afterExec) (hW2 : Walks tr' ProverX64V3Clmul.Prove.CpuProve.code k (Sym.jumpTable ProverX64V3Clmul.Prove.CpuProve.code) CpuProve.cuts CpuProve.afterCopy)
    (hW3 : Walks tr' ProverX64V3Clmul.Prove.CpuProve.code k (Sym.jumpTable ProverX64V3Clmul.Prove.CpuProve.code) CpuProve.cuts CpuProve.okRun) (hW4 : G → Walks tr' ProverX64V3Clmul.Prove.CpuProve.code k (Sym.jumpTable ProverX64V3Clmul.Prove.CpuProve.code) CpuProve.cuts (CpuProve.tail 67))
    (hcall' : CallsBy tc tr' (Kraken.label! "memcpy") (Host.addrOf (k + 31)) fun _ ↦ False)
    (hex : ExecuteWithSharedBy tc Stp V PR C XR rt Sc x (fun p ↦ Z p ∨ HeldMem σ0 H0 p) σ0 m0)
    (hpe : ∀ i r H ebl kbl m, ProveExecutionFreedPre PR (XR' i) rt Sc r x program bl e ks ebl kbl ρ m →
      SharedAt V.topoed Sc r H [(reg m .rdi, 296), (reg m .rsi, 216), (reg m .rdx, 296), (reg m .rcx, 24), (reg m .r8, 48)] m →
      (∀ b ∈ bl ++ ebl ++ kbl, ¬ Meets H b) → RunSeg (fun p ↦ Z p ∨ HeldMem σ0 H0 p) σ0 m0 r m → HeldIn (fun p ↦ Z p ∨ HeldMem σ0 H0 p) σ0 m0 r H → ExecutionArgs m0 m →
      BlocksAt (OwnBlocks σ0 H0) m0 Sc r H (ebl ++ kbl) m →
      Eventually tr' (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ ExecutionSharedRet V.topoed C rt Sc x program e ks ebl kbl ρ r H m st.data ∧ G) ∨
        Stp' i ebl kbl st) ⟨m, Kraken.label! proveExecutionLabel⟩)
    (hmc : CpuProve.MemcpyBy rt tc Sc) (hS : Sc + 1024 ≤ S) :
    Eventually tr (fun st ↦ Stp st ∨ ∃ i ebl kbl, CpuProve.AtReturn k S m0
        (fun m m' ebl kbl ↦ ∃ σ H σ' H', SharedReturn V XR rt Sc (fun p ↦ Z p ∨ HeldMem σ0 H0 p) σ0 m0 e ks bl σ H σ' H' m m' ebl kbl) ebl kbl st ∧
        (XR' i).execAt st.data.dmem (CpuProve.base m0 + BitVec.ofNat 64 384) e ebl ∧
        Eventually tr' (fun st ↦ (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ CpuSharedRet V C rt S Z x program ρ σ0 H0 m0 st.data ∧ G) ∨ Stp' i ebl kbl st) st)
      ⟨m0, Kraken.label! cpuProveLabel⟩ :=
  Eventually.monoR (cpu_prove_shared_mid_leg_at hp hρ hpre hsh hin hu hl hZ hO hC (G := G) hX hLn hW0 hcall hW1 hW2 hW3 hW4 hcall' hex hpe hmc hS) fun _ ↦ Or.imp_right fun ⟨i, ebl, kbl, h1, h2, h3⟩ ↦
    ⟨i, ebl, kbl, h1, h2, Eventually.monoR h3 fun _ ↦ Or.imp_left fun ⟨a, b, c, hG⟩ ↦ ⟨a, b, c.weaken And.left, hG⟩⟩

/-- **`cpu_prove_shared_mid_or` with `TOPOLOGY` detected at the return.** The entry is not asked for it. -/
theorem cpu_prove_shared_mid_at {ι : Type} {k : Nat} (hp : Placed ProverX64V3Clmul.Prove.CpuProve.code k) {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {ρ : Nat}
    (hρ : 1 ≤ ρ ∧ ρ ≤ 4) (hpre : CpuProvePreGot PR rt S σ0 x program bl ρ m0)
    (hsh : SharedAt V S σ0 H0 [(reg m0 .rdi, 296), (reg m0 .rsi, 216), (reg m0 .r8, 48)] m0)
    (hin : InputsOff PR H0 (fun _ ↦ False) S σ0 program bl m0) (hu : HoleUnmapped m0.dmem) (hl : ∀ q, scratchRet m0 S q → ∀ b ∈ σ0.live, ¬ InRange b.1 b.2 q)
    (hZ : ∀ q, scratchRet m0 S q → Z q)
    (hO : ∀ q, (∃ o ∈ [(reg m0 .rdi, 296), (reg m0 .rsi, 216), (reg m0 .r8, 48)], InRange o.1 o.2 q) → Z q)
    (hC : ∀ program : ProverAsm.Model.Shim.Program, C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks))
    {G : Prop} {Stp : MachineState → Prop} {Stp' : ι → List HeapBlock → List HeapBlock → MachineState → Prop} {XR' : ι → ExecRepr Trace Block}
    (hX : ∀ {d a e bl}, XR.execAt d a e bl → ∃ i, (XR' i).execAt d a e bl) (hLn : ∀ i {d p n ks}, XR.lanesAt d p n ks → (XR' i).lanesAt d p n ks)
    (hex : ExecuteWithShared Stp V PR C XR rt Sc x (fun p ↦ Z p ∨ HeldMem σ0 H0 p) σ0 m0)
    (hpe : ∀ i r H ebl kbl m, ProveExecutionFreedPre PR (XR' i) rt Sc r x program bl e ks ebl kbl ρ m →
      SharedAt V.topoed Sc r H [(reg m .rdi, 296), (reg m .rsi, 216), (reg m .rdx, 296), (reg m .rcx, 24), (reg m .r8, 48)] m →
      (∀ b ∈ bl ++ ebl ++ kbl, ¬ Meets H b) → RunSeg (fun p ↦ Z p ∨ HeldMem σ0 H0 p) σ0 m0 r m → HeldIn (fun p ↦ Z p ∨ HeldMem σ0 H0 p) σ0 m0 r H → ExecutionArgs m0 m →
      BlocksAt (OwnBlocks σ0 H0) m0 Sc r H (ebl ++ kbl) m →
      Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ ExecutionSharedRet V.topoed C rt Sc x program e ks ebl kbl ρ r H m st.data ∧ G) ∨
        Stp' i ebl kbl st) ⟨m, Kraken.label! proveExecutionLabel⟩)
    (hmc : MemcpySpec rt Sc) (hS : Sc + 1024 ≤ S) :
    Eventually (step1 Host.exe) (fun st ↦ Stp st ∨ ∃ i ebl kbl, CpuProve.AtReturn k S m0
        (fun m m' ebl kbl ↦ ∃ σ H σ' H', SharedReturn V XR rt Sc (fun p ↦ Z p ∨ HeldMem σ0 H0 p) σ0 m0 e ks bl σ H σ' H' m m' ebl kbl) ebl kbl st ∧
        (XR' i).execAt st.data.dmem (CpuProve.base m0 + BitVec.ofNat 64 384) e ebl ∧
        Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ CpuSharedRet V.topoed C rt S Z x program ρ σ0 H0 m0 st.data ∧ G) ∨ Stp' i ebl kbl st) st)
      ⟨m0, Kraken.label! cpuProveLabel⟩ :=
  cpu_prove_shared_mid_leg_at hp hρ hpre hsh hin hu hl hZ hO hC hX hLn (walks_exe hp) callsIn_exe (walks_exe hp) (walks_exe hp) (walks_exe hp) (fun _ ↦ walks_exe hp) callsIn_exe hex hpe hmc hS

/-- **`cpu::prove` to directive 23 with `SharedReturn`, and from there to its return, or to `Stp'`.** `hpe`: from `prove_execution`'s entry, at the runtime itself, the run returns
(`ExecutionSharedRet`), or reaches `Stp'`. `G`: one more fact of that return. -/
theorem cpu_prove_shared_mid_or {ι : Type} {k : Nat} (hp : Placed ProverX64V3Clmul.Prove.CpuProve.code k) {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {ρ : Nat}
    (hρ : 1 ≤ ρ ∧ ρ ≤ 4) (hpre : CpuProvePreGot PR rt S σ0 x program bl ρ m0)
    (hsh : SharedAt V S σ0 H0 [(reg m0 .rdi, 296), (reg m0 .rsi, 216), (reg m0 .r8, 48)] m0)
    (hin : InputsOff PR H0 (fun _ ↦ False) S σ0 program bl m0) (hu : HoleUnmapped m0.dmem) (hl : ∀ q, scratchRet m0 S q → ∀ b ∈ σ0.live, ¬ InRange b.1 b.2 q)
    (hZ : ∀ q, scratchRet m0 S q → Z q)
    (hO : ∀ q, (∃ o ∈ [(reg m0 .rdi, 296), (reg m0 .rsi, 216), (reg m0 .r8, 48)], InRange o.1 o.2 q) → Z q)
    (hC : ∀ program : ProverAsm.Model.Shim.Program, C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks))
    {G : Prop} {Stp : MachineState → Prop} {Stp' : ι → List HeapBlock → List HeapBlock → MachineState → Prop} {XR' : ι → ExecRepr Trace Block}
    (hX : ∀ {d a e bl}, XR.execAt d a e bl → ∃ i, (XR' i).execAt d a e bl) (hLn : ∀ i {d p n ks}, XR.lanesAt d p n ks → (XR' i).lanesAt d p n ks)
    (hex : ExecuteWithShared Stp V PR C XR rt Sc x (fun p ↦ Z p ∨ HeldMem σ0 H0 p) σ0 m0)
    (hpe : ∀ i r H ebl kbl m, ProveExecutionFreedPre PR (XR' i) rt Sc r x program bl e ks ebl kbl ρ m →
      SharedAt V.topoed Sc r H [(reg m .rdi, 296), (reg m .rsi, 216), (reg m .rdx, 296), (reg m .rcx, 24), (reg m .r8, 48)] m →
      (∀ b ∈ bl ++ ebl ++ kbl, ¬ Meets H b) → RunSeg (fun p ↦ Z p ∨ HeldMem σ0 H0 p) σ0 m0 r m → HeldIn (fun p ↦ Z p ∨ HeldMem σ0 H0 p) σ0 m0 r H → ExecutionArgs m0 m →
      BlocksAt (OwnBlocks σ0 H0) m0 Sc r H (ebl ++ kbl) m →
      Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ ExecutionSharedRet V.topoed C rt Sc x program e ks ebl kbl ρ r H m st.data ∧ G) ∨
        Stp' i ebl kbl st) ⟨m, Kraken.label! proveExecutionLabel⟩)
    (hmc : MemcpySpec rt Sc) (hS : Sc + 1024 ≤ S) :
    Eventually (step1 Host.exe) (fun st ↦ Stp st ∨ ∃ i ebl kbl, CpuProve.AtReturn k S m0
        (fun m m' ebl kbl ↦ ∃ σ H σ' H', SharedReturn V XR rt Sc (fun p ↦ Z p ∨ HeldMem σ0 H0 p) σ0 m0 e ks bl σ H σ' H' m m' ebl kbl) ebl kbl st ∧
        (XR' i).execAt st.data.dmem (CpuProve.base m0 + BitVec.ofNat 64 384) e ebl ∧
        Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ CpuSharedRet V C rt S Z x program ρ σ0 H0 m0 st.data ∧ G) ∨ Stp' i ebl kbl st) st)
      ⟨m0, Kraken.label! cpuProveLabel⟩ :=
  cpu_prove_shared_mid_leg hp hρ hpre hsh hin hu hl hZ hO hC hX hLn (walks_exe hp) callsIn_exe (walks_exe hp) (walks_exe hp) (walks_exe hp) (fun _ ↦ walks_exe hp) callsIn_exe hex hpe hmc hS

/-- **`cpu_prove_shared_mid` for any step relations**: `tr` before 23 and `tr'` after it, with the function's walks and its calls. -/
theorem cpu_prove_shared_mid_on {tc tr tr' : MachineState → (MachineState → Prop) → Prop} {ι : Type} {k : Nat} (hp : Placed ProverX64V3Clmul.Prove.CpuProve.code k) {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {ρ : Nat}
    (hρ : 1 ≤ ρ ∧ ρ ≤ 4) (hpre : CpuProvePreGot PR rt S σ0 x program bl ρ m0)
    (hsh : SharedAt V S σ0 H0 [(reg m0 .rdi, 296), (reg m0 .rsi, 216), (reg m0 .r8, 48)] m0)
    (hin : InputsOff PR H0 (fun _ ↦ False) S σ0 program bl m0) (hu : HoleUnmapped m0.dmem) (hl : ∀ q, scratchRet m0 S q → ∀ b ∈ σ0.live, ¬ InRange b.1 b.2 q)
    (hZ : ∀ q, scratchRet m0 S q → Z q)
    (hO : ∀ q, (∃ o ∈ [(reg m0 .rdi, 296), (reg m0 .rsi, 216), (reg m0 .r8, 48)], InRange o.1 o.2 q) → Z q)
    (hC : ∀ program : ProverAsm.Model.Shim.Program, C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks))
    {Stp : MachineState → Prop} {Stp' : ι → List HeapBlock → List HeapBlock → MachineState → Prop} {XR' : ι → ExecRepr Trace Block}
    (hX : ∀ {d a e bl}, XR.execAt d a e bl → ∃ i, (XR' i).execAt d a e bl) (hLn : ∀ i {d p n ks}, XR.lanesAt d p n ks → (XR' i).lanesAt d p n ks)
    (hW0 : WalksAt tr (fun env ↦ env.vars 9 = reg m0 .r9) ProverX64V3Clmul.Prove.CpuProve.code k (Sym.jumpTable ProverX64V3Clmul.Prove.CpuProve.code) CpuProve.cuts CpuProve.entry) (hcall : CallsBy tc tr (Kraken.label! ProverAsm.Contract.Prove.executeWithLabel) (Host.addrOf (k + 23)) Stp)
    (hW1 : Walks tr' ProverX64V3Clmul.Prove.CpuProve.code k (Sym.jumpTable ProverX64V3Clmul.Prove.CpuProve.code) CpuProve.cuts CpuProve.afterExec) (hW2 : Walks tr' ProverX64V3Clmul.Prove.CpuProve.code k (Sym.jumpTable ProverX64V3Clmul.Prove.CpuProve.code) CpuProve.cuts CpuProve.afterCopy)
    (hW3 : Walks tr' ProverX64V3Clmul.Prove.CpuProve.code k (Sym.jumpTable ProverX64V3Clmul.Prove.CpuProve.code) CpuProve.cuts CpuProve.okRun) (hcall' : CallsBy tc tr' (Kraken.label! "memcpy") (Host.addrOf (k + 31)) fun _ ↦ False)
    (hex : ExecuteWithSharedBy tc Stp V PR C XR rt Sc x (fun p ↦ Z p ∨ HeldMem σ0 H0 p) σ0 m0)
    (hpe : ∀ i r H ebl kbl m, ProveExecutionFreedPre PR (XR' i) rt Sc r x program bl e ks ebl kbl ρ m →
      SharedAt V.topoed Sc r H [(reg m .rdi, 296), (reg m .rsi, 216), (reg m .rdx, 296), (reg m .rcx, 24), (reg m .r8, 48)] m →
      (∀ b ∈ bl ++ ebl ++ kbl, ¬ Meets H b) → RunSeg (fun p ↦ Z p ∨ HeldMem σ0 H0 p) σ0 m0 r m → HeldIn (fun p ↦ Z p ∨ HeldMem σ0 H0 p) σ0 m0 r H → ExecutionArgs m0 m →
      BlocksAt (OwnBlocks σ0 H0) m0 Sc r H (ebl ++ kbl) m →
      Eventually tr' (Stp' i ebl kbl) ⟨m, Kraken.label! proveExecutionLabel⟩)
    (hmc : CpuProve.MemcpyBy rt tc Sc) (hS : Sc + 1024 ≤ S) :
    Eventually tr (fun st ↦ Stp st ∨ ∃ i ebl kbl, CpuProve.AtReturn k S m0
        (fun m m' ebl kbl ↦ ∃ σ H σ' H', SharedReturn V XR rt Sc (fun p ↦ Z p ∨ HeldMem σ0 H0 p) σ0 m0 e ks bl σ H σ' H' m m' ebl kbl) ebl kbl st ∧
        (XR' i).execAt st.data.dmem (CpuProve.base m0 + BitVec.ofNat 64 384) e ebl ∧ Eventually tr' (Stp' i ebl kbl) st)
      ⟨m0, Kraken.label! cpuProveLabel⟩ :=
  Eventually.monoR (cpu_prove_shared_mid_leg (G := False) hp hρ hpre hsh hin hu hl hZ hO hC hX hLn hW0 hcall hW1 hW2 hW3 (fun h ↦ h.elim) hcall' hex (fun i r H ebl kbl m h1 h2 h3 h4 h5 h6 h7 ↦ Eventually.monoR (hpe i r H ebl kbl m h1 h2 h3 h4 h5 h6 h7) fun _ ↦ .inr)
    hmc hS) fun _ ↦ Or.imp_right fun ⟨i, ebl, kbl, h1, h2, h3⟩ ↦ ⟨i, ebl, kbl, h1, h2, Eventually.monoR h3 fun _ h ↦ h.elim (fun h ↦ h.2.2.2.elim) id⟩

/-- **A call of `cpu::prove` whose run fails, with a fact `Q` of the shared bytes** that `execute_with` left: `V'` is the shared memory with it. -/
theorem cpu_prove_err_fact {V' : ExecVocab} {Q : DataMem → Prop} (hQ : V.Keeps Q) (hV : ∀ {σ d H}, V.Sh.At σ d H → Q d → V'.Sh.At σ d H) {C : Callees (EntryTypes Trace Block)} {err : (EntryTypes Trace Block).ExecError} {k : Nat} (hp : Placed ProverX64V3Clmul.Prove.CpuProve.code k) {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {ρ : Nat}
    (hρ : 1 ≤ ρ ∧ ρ ≤ 4) (hpre : CpuProvePreGot PR rt S σ0 x program bl ρ m0)
    (hsh : SharedAt V S σ0 H0 [(reg m0 .rdi, 296), (reg m0 .rsi, 216), (reg m0 .r8, 48)] m0)
    (hin : InputsOff PR H0 (fun _ ↦ False) S σ0 program bl m0) (hu : HoleUnmapped m0.dmem) (hl : ∀ q, scratchRet m0 S q → ∀ b ∈ σ0.live, ¬ InRange b.1 b.2 q)
    (hZ : ∀ q, scratchRet m0 S q → Z q)
    (hO : ∀ q, (∃ o ∈ [(reg m0 .rdi, 296), (reg m0 .rsi, 216), (reg m0 .r8, 48)], InRange o.1 o.2 q) → Z q)
    (hC : C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.error err, ks)) {Stp : MachineState → Prop}
    (hex : ExecuteWithFact Stp V Q PR C XR rt Sc x (fun p ↦ Z p ∨ HeldMem σ0 H0 p) σ0 m0) (hmc : MemcpySpec rt Sc) (hfree : FreeSpec rt Sc) (hS : Sc + 1024 ≤ S) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ CpuSharedRet V' C rt S Z x program ρ σ0 H0 m0 st.data) ∨ Stp st)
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
  refine (CpuProve.cpu_prove_err_at hp hρ hpre' hC (rt' := segRt (sharedRt rt V'.Sh (outKept σ0 m0 H0) (SrcByte σ0 m0)) Z (view σ0 H0 (outKept σ0 m0 H0)) m0)
    (fun hI ⟨hE, _⟩ ↦ inv_fact hQ hV hI hE) (hex.fromAnd (fun _ hc ↦ call_not_src h1 hS hc hl) hu hg) (memcpyBy_run (tc := step1 Host.exe) hmc _ _ _ _ _ _) (freeSpec_seg (hfree.shared V'.Sh _ _)) hS).mono fun _ ↦ Or.imp_left fun ⟨a, b, ⟨s1, hr, d1, d2, bl', d3, d4⟩⟩ ↦ ?_
  obtain ⟨r1, rfl, hr, hs⟩ := rtPostW_unseg_at hv hu hZ hr
  have d4 := owned_unseg hu d4 hs
  have hd2 : KeepsLivePos _ _ := fun b hb h0 ↦ mem_seg.mp (d2 b (mem_seg.mpr hb) h0)
  obtain ⟨r', H', rfl, hc, hs', hx'⟩ := rtPostRel_unview hr.1
  have ee : ∀ G : BitVec 64 → Prop, (fun p ↦ G p ∨ HeldMem σ0 H0 p ∨ outKept σ0 m0 H0 p) = fun p ↦ G p ∨ HeldMem σ0 H0 p :=
    fun G ↦ funext fun p ↦ propext ⟨Or.imp_right (·.elim id fun h ↦ .inl h.1), Or.imp_right .inl⟩
  rw [ee, ee] at hc
  exact ⟨a, b, ⟨r', H', hc, d1, fun b hb hm ↦ mem_view.mp (mem_seg.mp (d2 b (mem_seg.mpr (mem_view.mpr ⟨hb, hm⟩)) (h1.2.2.1.2.2 b hb).2.2.2.2.1)), hs', hs.unview hx',
    hr, d1, hd2, bl', d3, d4⟩⟩

/-- **`cpu::prove` to directive 23 with `SharedReturn`, and from there to `Stp'`.** `hpe`: from `prove_execution`'s entry, at the runtime itself, the run reaches `Stp'`. -/
theorem cpu_prove_shared_mid {ι : Type} {k : Nat} (hp : Placed ProverX64V3Clmul.Prove.CpuProve.code k) {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {ρ : Nat}
    (hρ : 1 ≤ ρ ∧ ρ ≤ 4) (hpre : CpuProvePreGot PR rt S σ0 x program bl ρ m0)
    (hsh : SharedAt V S σ0 H0 [(reg m0 .rdi, 296), (reg m0 .rsi, 216), (reg m0 .r8, 48)] m0)
    (hin : InputsOff PR H0 (fun _ ↦ False) S σ0 program bl m0) (hu : HoleUnmapped m0.dmem) (hl : ∀ q, scratchRet m0 S q → ∀ b ∈ σ0.live, ¬ InRange b.1 b.2 q)
    (hZ : ∀ q, scratchRet m0 S q → Z q)
    (hO : ∀ q, (∃ o ∈ [(reg m0 .rdi, 296), (reg m0 .rsi, 216), (reg m0 .r8, 48)], InRange o.1 o.2 q) → Z q)
    (hC : ∀ program : ProverAsm.Model.Shim.Program, C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks))
    {Stp : MachineState → Prop} {Stp' : ι → List HeapBlock → List HeapBlock → MachineState → Prop} {XR' : ι → ExecRepr Trace Block}
    (hX : ∀ {d a e bl}, XR.execAt d a e bl → ∃ i, (XR' i).execAt d a e bl) (hLn : ∀ i {d p n ks}, XR.lanesAt d p n ks → (XR' i).lanesAt d p n ks)
    (hex : ExecuteWithShared Stp V PR C XR rt Sc x (fun p ↦ Z p ∨ HeldMem σ0 H0 p) σ0 m0)
    (hpe : ∀ i r H ebl kbl m, ProveExecutionFreedPre PR (XR' i) rt Sc r x program bl e ks ebl kbl ρ m →
      SharedAt V.topoed Sc r H [(reg m .rdi, 296), (reg m .rsi, 216), (reg m .rdx, 296), (reg m .rcx, 24), (reg m .r8, 48)] m →
      (∀ b ∈ bl ++ ebl ++ kbl, ¬ Meets H b) → RunSeg (fun p ↦ Z p ∨ HeldMem σ0 H0 p) σ0 m0 r m → HeldIn (fun p ↦ Z p ∨ HeldMem σ0 H0 p) σ0 m0 r H → ExecutionArgs m0 m →
      BlocksAt (OwnBlocks σ0 H0) m0 Sc r H (ebl ++ kbl) m →
      Eventually (step1 Host.exe) (Stp' i ebl kbl) ⟨m, Kraken.label! proveExecutionLabel⟩)
    (hmc : MemcpySpec rt Sc) (hS : Sc + 1024 ≤ S) :
    Eventually (step1 Host.exe) (fun st ↦ Stp st ∨ ∃ i ebl kbl, CpuProve.AtReturn k S m0
        (fun m m' ebl kbl ↦ ∃ σ H σ' H', SharedReturn V XR rt Sc (fun p ↦ Z p ∨ HeldMem σ0 H0 p) σ0 m0 e ks bl σ H σ' H' m m' ebl kbl) ebl kbl st ∧
        (XR' i).execAt st.data.dmem (CpuProve.base m0 + BitVec.ofNat 64 384) e ebl ∧ Eventually (step1 Host.exe) (Stp' i ebl kbl) st)
      ⟨m0, Kraken.label! cpuProveLabel⟩ :=
  cpu_prove_shared_mid_on hp hρ hpre hsh hin hu hl hZ hO hC hX hLn (walks_exe hp) callsIn_exe (walks_exe hp) (walks_exe hp) (walks_exe hp) callsIn_exe hex hpe hmc hS

end

end

#guard_axioms ExecuteWithShared.fromAnd
#guard_axioms cpu_prove_shared_mid_at
#guard_axioms cpu_prove_err_fact
#guard_axioms cpu_prove_shared_mid_or
#guard_axioms cpu_prove_shared_mid

end ProverAsm.Contract.Prove.EntryImage
