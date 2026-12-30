module

public import ProverAsm.Contract.Prove.PublishEntry
public import ProverAsm.Contract.Prove.PagedRepr
public import ProverAsm.Contract.Prove.ToExecution
public import ProverX64V3Clmul.Shim.ExecuteWith
public import ProverAsm.Model.End.StartFacts
import ProverAsm.Heavy

/-!
# `cpu::prove` from its entry to `execute_with`'s return and to directive 69

**`publish_run`**: a call of `cpu::prove` on `start`'s program, on which `execute_once` gives the run `e` and the lanes `ks`, reaches directive 23 with them (`AtPublished`). If the
run has no unwritten reads, it goes on from that state to directive 69 of `prove_execution`, in the same call, with `ExecEntry` for the same blocks and pages. Else the run ends in
`Stp`, where `execute_once`'s contract may end.

`PublishStart`: what the call has at its entry. Three of its clauses are on the caller's memory, and `cpu::prove`'s own precondition does not say them: `fixed`, `prog`, `result`.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open ProverAsm.Model.End.Repr (CallShape callRepr)
open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Layout
open ProverAsm.Statement.Commit.X64 (InRegions)
open ProverAsm.Statement.Build.X64 (gPowBlocks GPowTablesAt)
open ProverAsm.Model.End (HeapBlock fieldOf EntryTypes ProgramRepr)
open ProverX64V3Clmul.Shim (CpuProvePreGot)
open ProverX64V3Clmul.Shim.ProveExec (hF At69 headRepr_run)
open ProverAsm.Model.Orch (Execution Blocks Callees)

@[expose] public section

/-- **The entry of `cpu::prove`** at `m0`, the runtime at `σ0`, the shared memory `H0`:

- `pre`, `shared`, `inputs`, `image`, `objs`, `stack`, `got`: its precondition, and the shared memory and the image, off its stack and objects;
- `fixed`: the shared memory has no byte that the image fixes (`SharedCall.off`);
- `prog`, `result`: the program's 216 bytes are in no live block and apart from the result's slot;
- `input`: the public input's 48 bytes are in no live block. -/
structure PublishStart [CallShape] [Kraken.Labels] (rt : Runtime) (tb : BitVec 64) (off S : Nat) (x : ProverAsm.Statement.Input) (program : ProverAsm.Model.Shim.Program)
    (bl : List HeapBlock) (ρ : Nat) (σ0 : RtState) (H0 : BitVec 64 → Prop) (m0 : MachineData) : Prop where
  pre : CpuProvePreGot callRepr rt S σ0 x program bl ρ m0
  rate : 1 ≤ ρ ∧ ρ ≤ 4
  shared : SharedAt (readyVocab tb (tb + addrOf workerIdDtpoffLabel) off σ0 m0) S σ0 H0 [(reg m0 .rdi, 296), (reg m0 .rsi, 216), (reg m0 .r8, 48)] m0
  inputs : InputsOff callRepr H0 (fun _ ↦ False) S σ0 program bl m0
  image : ImageHere proveImage S σ0 tb off m0
  objs : ∀ o ∈ [((reg m0 .rdi, 296) : HeapBlock), (reg m0 .rsi, 216), (reg m0 .r8, 48)], ∀ q, InRange o.1 o.2 q → ¬ InRegions (imageRegions proveImage tb) q
  stack : StackOffLive σ0 (rspOf m0 - BitVec.ofNat 64 S) (S + 8)
  got : GotApart (reg m0 .rsi) 216
  fixed : ∀ q, HeldMem σ0 H0 q → ¬ InRegions proveImage.fixed q
  prog : ∀ q, InRange (reg m0 .rsi) 216 q → ∀ b ∈ σ0.live, ¬ InRange b.1 b.2 q
  result : ∀ q, InRange (reg m0 .rsi) 216 q → ¬ InRange (reg m0 .rdi) 296 q
  input : ∀ q, InRange (reg m0 .r8) 48 q → ∀ b ∈ σ0.live, ¬ InRange b.1 b.2 q
  inputGot : GotApart (reg m0 .r8) 48
  inputOff : ∀ q, InRange (reg m0 .r8) 48 q → ¬ InRange (reg m0 .rsi) 216 q ∧ ¬ InRange (reg m0 .rdi) 296 q

/-- **Directive 23** of the call from `m0`: `execute_with` returned the run `e` and the lanes `ks`, in the blocks `ebl` and `kbl`, the runtime at `σ`. -/
structure AtPublished [Host] {Block : Type} (k : Nat) (rt : Runtime) (V : ExecVocab) (bl : List HeapBlock) (e : Execution (EntryTypes RunTrace Block)) (ks : Blocks)
    (ebl kbl : List HeapBlock) (m0 : MachineData) (σ : RtState) (H : BitVec 64 → Prop) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 23)
  rsp : rspOf st.data = rspOf m0 - 1016#64
  df : st.data.df = false
  r12 : reg st.data .r12 = reg m0 .rsi
  tag : fieldOf st.data.dmem (rspOf st.data + BitVec.ofNat 64 376) 0 ≠ 2 ^ 64 - 1
  bl : ∀ b ∈ bl, b ∈ σ.live
  same : ∀ q, InRange (reg m0 .rsi) 216 q ∨ InRange (reg m0 .r8) 48 q → st.data.dmem.get? q = m0.dmem.get? q
  exec : (runRepr Block).execAt st.data.dmem (rspOf st.data + BitVec.ofNat 64 376) e ebl
  lanes : (runRepr Block).vecAt st.data.dmem (rspOf st.data) ks kbl
  wrap : NoWrap (rspOf st.data + BitVec.ofNat 64 376) 296 ∧ NoWrap (rspOf st.data) 24
  run : RtAt rt σ st.data.dmem
  live : ∀ b ∈ ebl ++ kbl, b ∈ σ.live
  nodup : (ebl ++ kbl).Nodup
  state : V.Sh.At σ st.data.dmem H
  topo : ∃ T, TopologyAt T st.data.dmem

/-- **The results of `execute_once` for a run that ends in `e` with the lanes `ks`**: the call with segments gives it or `None`, the serial call gives it. -/
def oneRun {Block : Type} (e : Execution (EntryTypes RunTrace Block)) (ks : Blocks) : OnceRel RunTrace Block :=
  fun _ seg o ks' ↦ (seg = true ∧ o = .ok none) ∨ (o = .ok (some e) ∧ ks' = ks)

end

public section

/-- The orchestration's callees where `execute_with` gives one result. The run of `cpu::prove` up to `prove_execution` uses no other one. -/
theorem callees_one {Block : Type} (e : Execution (EntryTypes RunTrace Block)) (ks : Blocks) :
    ∃ C : Callees (EntryTypes RunTrace Block), (∀ p w i, C.executeWith p w i = (.ok e, ks)) ∧ ∀ x p, OnceRuns C (oneRun e ks) x p := by
  refine ⟨{
    logBytecode := fun _ ↦ 0
    logMemLen := fun _ ↦ 0
    rowCounts := fun _ ↦ []
    executeWith := fun _ _ _ ↦ (.ok e, ks)
    layoutOf := fun _ _ _ ↦ ⟨[], [], [], [], ⟨0, 0⟩, [], []⟩
    build := fun _ _ _ _ ↦ ⟨#[], ([], []), ⟨[], [], [], [], ⟨0, 0⟩, [], []⟩, 0, ⟨⟨0, 0⟩, 0⟩⟩
    committedSize := fun _ ↦ 0
    columns := fun _ ↦ []
    whirCommit := fun _ _ _ _ ↦ []
    oodSample := fun _ _ ↦ pure ⟨0, [], 0⟩
    proveBalance := fun _ _ _ _ _ _ _ ↦ pure ⟨[], [], []⟩
    tableSumcheck := fun _ _ ↦ pure []
    inputWeights := fun _ ↦ #[]
    fromCommitted := fun _ _ _ ↦ ⟨⟨0, 0⟩, [], 0, none⟩
    witnessProve := fun _ _ _ ↦ pure ⟨[], []⟩
    writeCommitted := fun _ _ ↦ #[]
    openBatch := fun _ _ _ _ _ ↦ pure ()
    errorString := fun _ ↦ "" }, fun _ _ _ ↦ rfl, fun x p ↦ ?_⟩
  exact {
    ok := by
      rintro e' ks' (⟨-, h⟩ | ⟨h, rfl⟩) <;> cases h
      rfl
    err := by rintro e' ks' (⟨-, h⟩ | ⟨h, -⟩) <;> cases h
    rerunOk := by
      rintro e' ks' ks0 - (⟨h, -⟩ | ⟨h, rfl⟩) <;> cases h
      rfl
    rerunErr := by rintro e' ks' ks0 - (⟨h, -⟩ | ⟨h, -⟩) <;> cases h
    serial := by rintro ks' (⟨h, -⟩ | ⟨h, -⟩) <;> cases h }

section

/-- **The live blocks are off the call's stack**, if they have no byte of it. -/
theorem stackOff_of_bytes [Kraken.Labels] {rt : Runtime} {n : Nat} {σ : RtState} {m : MachineData} (h : RtPre rt n σ m)
    (hl : ∀ q, scratchRet m n q → ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q) : StackOffLive σ (rspOf m - BitVec.ofNat 64 n) (n + 8) := fun b hb ↦ by
  obtain ⟨-, hn, -, -, h0, -⟩ := h.2.2.1.2.2 b hb
  refine Fragment.apart_of_disjoint h0 (Nat.succ_pos _) hn ?_ fun q hq hs ↦ hl q hs b hb hq
  have h1 := h.1.1
  have h2 := h.1.2.1
  have h3 := Fragment.sub_toNat (x := rspOf m) (n := n) h1
  unfold NoWrap
  omega

variable [Host] {Block : Type} {rt : Runtime} {tb : BitVec 64} {off S Sc P : Nat} {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program}
  {bl ebl kbl : List HeapBlock} {e : Execution (EntryTypes RunTrace Block)} {ks : Blocks} {ρ : Nat} {σ0 σ σ' : RtState} {H0 H H' : BitVec 64 → Prop} {m0 m mx : MachineData}

/-- A byte of the image is none that the runtime or a heap block can come to hold in the call. -/
theorem PublishStart.not_src [CallShape] (h : PublishStart rt tb off S x program bl ρ σ0 H0 m0) {q : BitVec 64} (hq : InRegions (imageRegions proveImage tb) q) : ¬ SrcByte σ0 m0 q := by
  obtain ⟨r, hr, hx⟩ := hq
  obtain ⟨h1, h2, -, -, h3⟩ := h.image.byte hr hx
  rintro (h | h | ⟨b, hb, h⟩)
  · exact h2 h
  · exact ProverAsm.Runtime.not_none_of_some h1 h
  · exact h3 b hb h

/-- A byte of the caller's program or public input, or of the call's stack. -/
theorem PublishStart.own [CallShape] (h : PublishStart rt tb off S x program bl ρ σ0 H0 m0) {q : BitVec 64} :
    (InRange (reg m0 .rsi) 216 q ∨ InRange (reg m0 .r8) 48 q → (m0.dmem.get? q).isSome ∧ ¬ σ0.own q ∧ ¬ scratchRet m0 S q) ∧
      (scratchRet m0 S q → ¬ SrcByte σ0 m0 q) := by
  obtain ⟨hrt, -, -, -, -, -, -, -, -, -, hobj, -⟩ := id h.pre
  constructor
  · intro hq
    have key : ∀ o ∈ [((reg m0 .rdi, 296) : HeapBlock), (reg m0 .rsi, 216), (reg m0 .r8, 48)], InRange o.1 o.2 q →
        (m0.dmem.get? q).isSome ∧ ¬ σ0.own q ∧ ¬ scratchRet m0 S q := fun o ho hin ↦ by
      obtain ⟨i, hi, rfl⟩ := range_offset hin
      exact ⟨(hobj o ho).1 i hi, (hobj o ho).2.2 i hi⟩
    exact hq.elim (key (reg m0 .rsi, 216) (by simp)) (key (reg m0 .r8, 48) (by simp))
  · rintro hq (hx | hx | ⟨b, hb, hx⟩)
    · exact hrt.2.2.2.1 q hq hx
    · obtain ⟨i, hi, rfl⟩ := range_offset hq
      exact ProverAsm.Runtime.not_none_of_some (hrt.1.2.2 i hi) hx
    · have h0 := hrt.1.1
      have h1 := hrt.1.2.1
      have hs := Fragment.sub_toNat (x := rspOf m0) (n := S) h0
      exact Fragment.not_apart (hrt.2.2.1.2.2 b hb).2.1 (by unfold NoWrap; omega) hx hq (h.stack b hb)

/-- The bytes at `rsp + o` of `cpu::prove`'s frame are on the call's stack. -/
theorem PublishStart.slot [CallShape] (h : PublishStart rt tb off S x program bl ρ σ0 H0 m0) (hS : 1024 ≤ S) {o n : Nat} (ho : o + n ≤ 1024) :
    NoWrap (ProverX64V3Clmul.Shim.CpuProve.base m0 + BitVec.ofNat 64 o) n ∧
      ∀ q, InRange (ProverX64V3Clmul.Shim.CpuProve.base m0 + BitVec.ofNat 64 o) n q → scratchRet m0 S q := by
  have h0 := h.pre.1.1.1
  have h1 := h.pre.1.1.2.1
  have hb : (ProverX64V3Clmul.Shim.CpuProve.base m0).toNat = (rspOf m0).toNat - 1024 := ProverX64V3Clmul.Shim.CpuProve.base_toNat (by show 1024 ≤ _; omega)
  constructor
  · unfold NoWrap
    rw [ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega)]
    omega
  · intro q hq
    obtain ⟨i, hi, rfl⟩ := range_offset hq
    rw [ProverAsm.Runtime.add_ofNat_add]
    exact ProverX64V3Clmul.Shim.CpuProve.scratchRet_frame h.pre.1 hS (by show o + i < 1024 + 8; omega)

/-- **`prove_execution`'s entry in that call.** `hnew`: the run's blocks are none of the program's. -/
theorem PublishStart.entry [CallShape] (h : PublishStart rt tb off S x program bl ρ σ0 H0 m0) (hS : Sc + 1024 ≤ S) {V : ExecVocab}
    (hpre : ProveExecutionFreedPre (callRepr.only (· = program)) (pageRepr Block P) rt Sc σ x program bl e ks ebl kbl ρ mx)
    (hsh : SharedAt V Sc σ H [(reg mx .rdi, 296), (reg mx .rsi, 216), (reg mx .rdx, 296), (reg mx .rcx, 24), (reg mx .r8, 48)] mx)
    (hap : ∀ b ∈ bl ++ ebl ++ kbl, ¬ Meets H b) (hseg : RunSeg (fun p ↦ callMine S m0 p ∨ HeldMem σ0 H0 p) σ0 m0 σ mx) (ha : ExecutionArgs m0 mx)
    (hnew : ∀ b ∈ bl, b ∉ ebl ++ kbl) (hpl : program.decoded.prog.length.log2 ≤ 31) (hml : e.mem.len.log2 ≤ 32) (hrl : ∀ n ∈ ProverX64V3Clmul.Shim.ProveExec.rowCounts e.trace, n ≤ 2 ^ 30) :
    ExecEntry rt V tb off Sc x program bl (withPages e P) ks ebl kbl ρ σ H mx := by
  obtain ⟨⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12⟩, g13⟩ := hpre
  rw [List.append_assoc] at hap
  have cp := h.pre
  obtain ⟨hrt, -, -, -, hbo, -, -, -, -, -, hobj, -⟩ := id cp
  have hal : (rspOf m0).toNat % 16 = 8 := cp.2.2.2.2.2.2.2.2.2.2.2.2
  have h0 := hrt.1.1
  have hfr : ProverX64V3Clmul.Shim.CpuProve.frameSize = 1024 := rfl
  have hb : (ProverX64V3Clmul.Shim.CpuProve.base m0).toNat = (rspOf m0).toNat - 1024 := ProverX64V3Clmul.Shim.CpuProve.base_toNat (by omega)
  have callee : ∀ {q}, scratchRet mx Sc q → scratchRet m0 S q := fun hq ↦ ProverX64V3Clmul.Shim.CpuProve.scratchRet_callee hrt (by omega) ha.rsp hq
  have sX := h.slot (by omega) (o := 88) (n := 296) (by decide)
  have sV := h.slot (by omega) (o := 384) (n := 24) (by decide)
  rw [← ha.rdx] at sX
  rw [← ha.rcx] at sV
  have hrsi : ∀ {q}, InRange (reg mx .rsi) 216 q → InRange (reg m0 .rsi) 216 q := fun hq ↦ by rwa [ha.rsi] at hq
  -- a byte that the image fixes is as at the entry
  have hfix : ∀ r ∈ proveImage.fixed, ∀ q, InRange r.1 r.2 q → mx.dmem.get? q = m0.dmem.get? q := fun r hr q hq ↦ by
    have hreg : InRegions (imageRegions proveImage tb) q := ⟨r, fixed_region hr, hq⟩
    refine hseg.same q ?_
    rintro (hx | hx | hx | hx)
    · exact h.not_src hreg (.inl hx)
    · exact h.not_src hreg (.inr (.inl hx))
    · exact h.not_src hreg (.inr (.inr hx))
    · rcases hx with (hx | ⟨o, ho, hx⟩) | hx
      · exact h.image.stk q hx hreg
      · exact h.objs o ho q hx hreg
      · exact h.fixed q hx ⟨r, hr, hq⟩
  -- a live block has no byte of the call's stack and of the caller's program
  have hlive : ∀ b ∈ σ.live, ∀ q, InRange b.1 b.2 q → ¬ scratchRet m0 S q ∧ ¬ (InRange (reg m0 .rsi) 216 q ∨ InRange (reg m0 .r8) 48 q) := fun b hb' q hq ↦ by
    have hs := hseg.live b hb' q hq
    refine ⟨fun hx ↦ (h.own.2 hx) hs, fun hx ↦ ?_⟩
    obtain ⟨o1, o2, -⟩ := h.own.1 hx
    rcases hs with hs | hs | ⟨b', hb'', hs⟩
    · exact o2 hs
    · exact ProverAsm.Runtime.not_none_of_some o1 hs
    · exact hx.elim (fun hx ↦ h.prog q hx b' hb'' hs) fun hx ↦ h.input q hx b' hb'' hs
  exact {
    pre := ⟨⟨g1, g2, (ProverAsm.Model.End.programAt_only.1 g3).1, g4.2, g5, g6, g7, g8, g9, g10, g11, g12⟩, g13⟩
    shared := hsh
    apart := hap
    image := {
      sub := h.image.sub
      link := h.image.link
      file := h.image.file.of_same hfix
      loader := h.image.loader.of_same hfix
      image := fun r hr ↦ ⟨fun i hi ↦ (hseg.offHeap (h.not_src ⟨r, hr, inRange_offset hi⟩)).1, fun q hq ↦ (hseg.offHeap (h.not_src ⟨r, hr, hq⟩)).2⟩
      hole := hseg.holeUnmapped h.image.hole
      stk := fun q hq ↦ h.image.stk q (callee hq) }
    objs := fun o ho q hq ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl | rfl | rfl
      · exact h.objs (reg m0 .rdi, 296) (by simp) q (by rwa [ha.rdi] at hq)
      · exact h.objs (reg m0 .rsi, 216) (by simp) q (hrsi hq)
      · exact h.image.stk q (sX.2 q hq)
      · exact h.image.stk q (sV.2 q hq)
      · exact h.objs (reg m0 .r8, 48) (by simp) q (by rwa [ha.r8] at hq)
    stack := fun b hb' q hq hx ↦ (hlive b hb' q hq).1 (callee hx)
    align := by rw [ha.rsp, hb]; omega
    caller := {
      got := by rw [ha.rsi]; exact h.got
      exec := Fragment.apart_of_disjoint (by decide) (by decide) (g12 (reg mx .rsi, 216) (by simp)).2.1 sX.1 fun q hq hx ↦ (h.own.1 (.inl (hrsi hq))).2.2 (sX.2 q hx)
      lanes := Fragment.apart_of_disjoint (by decide) (by decide) (g12 (reg mx .rsi, 216) (by simp)).2.1 sV.1 fun q hq hx ↦ (h.own.1 (.inl (hrsi hq))).2.2 (sV.2 q hx)
      blocks := fun b hb' q hq hx ↦ (hlive b (g6 b (by rw [List.append_assoc]; exact hb')) q hq).2 (.inl (hrsi hx))
      code := fun b hb' q hq ↦ by
        obtain ⟨i, hi, rfl⟩ := range_offset hq
        exact ⟨fun hx ↦ hbo b hb' i hi (sX.2 _ hx), fun hx ↦ hbo b hb' i hi (sV.2 _ hx)⟩
      new := hnew }
    result := fun q hq hx ↦ h.result q (hrsi hq) (by rwa [ha.rdi] at hx)
    input := fun q hq b hb' hx ↦ (hlive b hb' q hx).2 (hq.imp hrsi fun hq ↦ by rwa [ha.r8] at hq)
    inputGot := by rw [ha.r8]; exact h.inputGot
    inputOff := fun q hq ↦ by
      rw [ha.r8] at hq
      obtain ⟨h1, h2⟩ := h.inputOff q hq
      exact ⟨by rwa [ha.rsi], by rwa [ha.rdi], fun hx ↦ (h.own.1 (.inr hq)).2.2 (sX.2 q hx)⟩
    progLe := hpl
    memLe := hml
    rowsLe := hrl }

/-- **Directive 23 from `execute_with`'s return**, for the page counts that `N` allows. -/
theorem PublishStart.published_of [CallShape] {k : Nat} {N : Execution (EntryTypes RunTrace Block) → Nat → Prop} (h : PublishStart rt tb off S x program bl ρ σ0 H0 m0) (hS : Sc + 1024 ≤ S) {V : ExecVocab} {Z : BitVec 64 → Prop} {st : MachineState}
    (hr : ProverX64V3Clmul.Shim.CpuProve.AtReturn k S m0
      (fun m m' ebl kbl ↦ ∃ σ H σ' H', SharedReturn V.whole (pagedReprOf Block N) rt Sc Z σ0 m0 e ks bl σ H σ' H' m m' ebl kbl) ebl kbl st)
    (he : (pageReprOf Block N P).execAt st.data.dmem (ProverX64V3Clmul.Shim.CpuProve.base m0 + BitVec.ofNat 64 384) e ebl) :
    (∃ σ H, AtPublished k rt V.whole bl (withPages e P) ks ebl kbl m0 σ H st) ∧ N e P ∧ ∀ b ∈ bl, b ∉ ebl ++ kbl := by
  obtain ⟨m, hc, σ, H, σ', H', R⟩ := hr.call
  have hb8 : rspOf st.data = ProverX64V3Clmul.Shim.CpuProve.base m0 + BitVec.ofNat 64 8 := by
    rw [hr.rsp]
    show _ = rspOf m0 - 1024#64 + 8#64
    bv_omega
  have hea : rspOf st.data + BitVec.ofNat 64 376 = ProverX64V3Clmul.Shim.CpuProve.base m0 + BitVec.ofNat 64 384 := by
    rw [hb8, ProverAsm.Runtime.add_ofNat_add]
  have sX := h.slot (by omega) (o := 384) (n := 296) (by decide)
  have sV := h.slot (by omega) (o := 8) (n := 24) (by decide)
  have hat := R.shared.1
  have hlast := R.step.post
  -- a byte of the caller's objects is not written
  have hsame : ∀ q, InRange (reg m0 .rsi) 216 q ∨ InRange (reg m0 .r8) 48 q → st.data.dmem.get? q = m0.dmem.get? q := fun q hq ↦ by
    obtain ⟨-, -, o3⟩ := h.own.1 hq
    have ho : ∃ o ∈ [((reg m .rdi, 296) : HeapBlock), (reg m .rsi, 216), (reg m .r8, 48), (reg m .r9, 24)], InRange o.1 o.2 q := by
      rcases hq with hq | hq
      · exact ⟨(reg m .rsi, 216), by simp, by rw [hc.rsi]; exact hq⟩
      · exact ⟨(reg m .r8, 48), by simp, by rw [hc.r8]; exact hq⟩
    obtain ⟨o, ho, hin⟩ := ho
    have hheld : ¬ HeldMem σ H q := fun hx ↦ (R.shared.2 q hx).2 o ho hin
    obtain ⟨i, hi, e1⟩ := range_offset hin
    have hobj := (R.objs o ho).2.2 i hi
    rw [← e1] at hobj
    rw [← hc.same q o3]
    refine hlast.2.2.2.1 q ?_
    rintro (hx | hx | (hx | hx | ⟨b, hb, hx⟩) | hx)
    · exact hobj.1 hx
    · exact hobj.2 (ProverX64V3Clmul.Shim.ProveExec.scratch_ret hx)
    · rcases hx with hx | hx
      · rw [hc.rdi] at hx
        exact o3 (sX.2 q hx)
      · rw [hc.r9] at hx
        exact o3 (sV.2 q hx)
    · exact hheld (V.whole.writes_held hat hx)
    · obtain ⟨h1, h2⟩ := V.whole.frees_held hat hb (Nat.zero_lt_of_lt hx)
      exact hheld (.inr ⟨b, h1, h2, hx⟩)
    · have hm := (R.objs o ho).1 i hi
      rw [← e1] at hm
      exact ProverAsm.Runtime.not_none_of_some hm hx
  have hbl : ∀ b ∈ bl, b ∈ σ'.live := fun b hb ↦ R.step.keeps b (R.live b hb).1 fun hf ↦ by
    have hpos := (R.pre.2.2.1.2.2 b (R.live b hb).1).2.2.2.2.1
    exact (R.live b hb).2 (V.whole.frees_held hat hf hpos).2
  refine ⟨⟨σ', H', {
    pc := hr.pc
    rsp := hr.rsp
    df := hr.df
    r12 := hr.r12
    tag := by rw [hea, ← hc.rdi]; exact R.tag
    bl := hbl
    same := hsame
    exec := by rw [hea]; exact he.2
    lanes := by rw [hb8, ← hc.r9]; exact R.vec
    wrap := by rw [hea, hb8]; exact ⟨sX.1, sV.1⟩
    run := ⟨hlast.2.1, hlast.2.2.1, hlast.2.2.2.2.2⟩
    live := fun b hb ↦ (R.out.2 b hb).2.1
    nodup := R.out.1
    state := R.step.state
    topo := R.topo }⟩, he.1, fun b hb hx ↦ ?_⟩
  obtain ⟨hpos, -, -, hsrc⟩ := R.out.2 b hx
  have hl := R.live b hb
  rcases hsrc 0 hpos with hs | hs | ⟨c, hf, hs⟩
  · exact R.pre.2.2.1.1 b hl.1 0 hpos hs
  · exact ProverAsm.Runtime.not_none_of_some ((R.pre.2.2.1.2.2 b hl.1).1 0 hpos) hs
  · obtain ⟨h1, h2⟩ := V.whole.frees_held hat hf (Nat.zero_lt_of_lt hs)
    exact hl.2 (liveApart_eq R.pre.2.2.1 hl.1 h1 (inRange_offset hpos) hs ▸ h2)

/-- **Directive 23 from `execute_with`'s return.** -/
theorem PublishStart.published [CallShape] {k : Nat} (h : PublishStart rt tb off S x program bl ρ σ0 H0 m0) (hS : Sc + 1024 ≤ S) {V : ExecVocab} {Z : BitVec 64 → Prop} {st : MachineState}
    (hr : ProverX64V3Clmul.Shim.CpuProve.AtReturn k S m0
      (fun m m' ebl kbl ↦ ∃ σ H σ' H', SharedReturn V.whole (pagedRepr Block) rt Sc Z σ0 m0 e ks bl σ H σ' H' m m' ebl kbl) ebl kbl st)
    (he : (pageRepr Block P).execAt st.data.dmem (ProverX64V3Clmul.Shim.CpuProve.base m0 + BitVec.ofNat 64 384) e ebl) :
    (∃ σ H, AtPublished k rt V.whole bl (withPages e P) ks ebl kbl m0 σ H st) ∧ e.mem.pages ≤ P ∧ ∀ b ∈ bl, b ∉ ebl ++ kbl :=
  h.published_of (N := fun e P ↦ e.mem.pages ≤ P) hS hr he

/-- **`cpu::prove` publishes the run**: directive 23 with it, and from that state directive 69 of the same call. `hone` is `execute_once`'s contract in this call. -/
theorem publish_run [CallShape] {k kx ke So : Nat} (hp : Placed ProverX64V3Clmul.Prove.CpuProve.code k) (hpx : Placed ProverX64V3Clmul.Execute.ExecuteExecuteWith.code kx)
    (hpe : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code ke)
    (h : PublishStart rt tb off S x program bl ρ σ0 H0 m0) {Stp : MachineState → Prop}
    (hone : ExecuteOnceSharedIn Stp (publishVocab tb off σ0 m0 m0.dmem) (callRepr.only (· = program)) (oneRun e ks) (pagedRepr Block) rt So x
      (fun p ↦ callMine S m0 p ∨ HeldMem σ0 H0 p) σ0 m0)
    (hpl : program.decoded.prog.length.log2 ≤ 31) (hml : e.mem.len.log2 ≤ 32) (hrl : ∀ n ∈ ProverX64V3Clmul.Shim.ProveExec.rowCounts e.trace, n ≤ 2 ^ 30)
    (hdk : NativeRustcX64.DfKept) (hmc : MemcpySpec Sc) (hSo : So + 672 ≤ Sc) (hSf : hF.P + 8 ≤ Sc) (hS : Sc + 1024 ≤ S) :
    Eventually (step1 Host.exe) (fun st ↦ Stp st ∨ ∃ P ebl kbl σ H, e.mem.pages ≤ P ∧ AtPublished k rt (publishVocab tb off σ0 m0 m0.dmem) bl (withPages e P) ks ebl kbl m0 σ H st ∧
        (e.unconstrainedReads = [] → Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (ke + 69) ∧ ∃ mx σ1 H1, ExecutionArgs m0 mx ∧ At69 mx st'.data ∧
          ExecEntry rt (publishVocab tb off σ0 m0 m0.dmem).topoed tb off Sc x program bl (withPages e P) ks ebl kbl ρ σ1 H1 mx) st))
      ⟨m0, Kraken.label! ProverX64V3Clmul.Shim.cpuProveLabel⟩ := by
  obtain ⟨C, hC, hrun⟩ := callees_one e ks
  have hV : SharedAt (publishVocab tb off σ0 m0 m0.dmem) S σ0 H0 [(reg m0 .rdi, 296), (reg m0 .rsi, 216), (reg m0 .r8, 48)] m0 := ⟨tabled_start h.shared.1, h.shared.2⟩
  have hpre : CpuProvePreGot (callRepr.only (· = program)) rt S σ0 x program bl ρ m0 := by
    obtain ⟨g1, g2, g3, g4⟩ := h.pre
    exact ⟨g1, g2, ProverAsm.Model.End.programAt_only.2 ⟨g3, rfl⟩, g4⟩
  have hin : InputsOff (callRepr.only (· = program)) H0 (fun _ ↦ False) S σ0 program bl m0 := by
    obtain ⟨g1, wbl, g2, g3⟩ := h.inputs
    exact ⟨g1, wbl, g2, g3⟩
  refine (cpu_prove_shared_mid (Z := callMine S m0) (Stp := Stp) (XR := pagedRepr Block) (XR' := pageRepr Block)
    (Stp' := fun P ebl kbl st' ↦ (∀ b ∈ bl, b ∉ ebl ++ kbl) → e.unconstrainedReads = [] → st'.pc = Host.addrOf (ke + 69) ∧ ∃ mx σ1 H1, ExecutionArgs m0 mx ∧ At69 mx st'.data ∧
      ExecEntry rt (publishVocab tb off σ0 m0 m0.dmem).topoed tb off Sc x program bl (withPages e P) ks ebl kbl ρ σ1 H1 mx)
    hp h.rate hpre hV hin h.image.hole (fun q hq b hb hx ↦ h.own.2 hq (.inr (.inr ⟨b, hb, hx⟩))) (fun _ ↦ .inl) (fun _ ↦ .inr) (fun p ↦ hC p _ _) (fun ⟨P, hP⟩ ↦ ⟨P, hP⟩) (fun _ _ _ _ _ hl ↦ hl)
    (ProverX64V3Clmul.Shim.ExecuteWith.execute_with_spec hpx (hrun x) hone hSo) (fun P σ1 H1 ebl kbl mx g1 g2 g3 g4 _ g5 _ ↦ ?_) hmc hS).mono fun st hst ↦ ?_
  · by_cases hnew : ∀ b ∈ bl, b ∉ ebl ++ kbl
    swap
    · exact .done _ fun h ↦ absurd h hnew
    by_cases hu : e.unconstrainedReads = []
    swap
    · exact .done _ fun _ h ↦ absurd h hu
    have E := h.entry hS g1 g2 g3 g4 g5 hnew hpl hml hrl
    rw [show Kraken.label! proveExecutionLabel = Host.addrOf ke from hpe.label (j := 0) rfl]
    obtain ⟨S', rfl⟩ : ∃ S', Sc = S' + hF.P + 8 := ⟨Sc - (hF.P + 8), by omega⟩
    obtain ⟨a, B, hh, hlen, -⟩ := ProverX64V3Clmul.Shim.ProveExec.headPre_of (headRepr_run Block) E.pre
    exact (ProverX64V3Clmul.Shim.ProveExec.head_ok hpe hdk hh (hlen.trans (congrArg List.length hu))).mono fun st' ⟨hpc, hA⟩ _ _ ↦
      ⟨hpc, mx, σ1, H1, g5, hA, E⟩
  · refine hst.imp_right fun ⟨P, ebl, kbl, g1, g2, g3⟩ ↦ ?_
    obtain ⟨⟨σ1, H1, g4⟩, g5, g6⟩ := h.published hS g1 g2
    exact ⟨P, ebl, kbl, σ1, H1, g5, g4, fun hu ↦ g3.mono fun _ h' ↦ h' g6 hu⟩

end

end

#guard_axioms PublishStart.entry
#guard_axioms PublishStart.published
#guard_axioms publish_run

end ProverAsm.Contract.Prove.EntryImage
