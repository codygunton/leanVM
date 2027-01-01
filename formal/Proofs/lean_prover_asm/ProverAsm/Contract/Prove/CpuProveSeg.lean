module

public import ProverAsm.Contract.Prove.HoldSeg
public import ProverX64V3Clmul.Shim.CpuProveFreed
import ProverAsm.Heavy

/-!
# `cpu::prove` from its entry to `prove_execution`'s, with `NewLiveFrom` and `HoleKept`

`cpu_prove_seg`: a call of `cpu::prove` from `m0`, the runtime at `σ0`, calls `prove_execution` in a state that has
`RunSeg Z σ0 m0` (so `NewLiveFrom` and `HoleKept` from `cpu::prove`'s entry: `RunSeg.clauses`), and returns with
`RunSeg` too. It is `cpu_prove_freed_from` at the runtime `segRt rt Z σ0 m0`: no walk is done again.

`execute_with`'s contract is a premise at that runtime. Two suppliers of it:

- a proof of `execute_with` for each runtime, from the allocator's contracts there (`MallocSpec.hold`, `malloc_hole` and
  their like);
- `ExecuteWithSeg.spec`: a contract at `rt` alone whose post has the two clauses (`ExecuteWithSeg`).

`execute_with_seg_of_rt`: the first one gives the two clauses at `rt`.

`Z` holds the call's stack and its objects.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Prove ProverAsm.Model.End ProverAsm.Statement
open ProverX64V3Clmul.Shim
open ProverX64V3Clmul.KeccakGkr (InBlocks)
open LeanVM LeanVM.Prover ProverAsm.Model.Orch

@[expose] public section

section
variable {Trace Block : Type}

/-! ## The contracts with the two clauses -/

/-- **A call from `m` in the run from `m0`** with `S` bytes of stack, which writes the objects `L`: `RunSeg` from `m0`,
and the call's stack and objects are bytes that this run may write. -/
def SegCall (Z : BitVec 64 → Prop) (σ0 : RtState) (m0 : MachineData) (S : Nat) (L : List (BitVec 64 × Nat))
    (σ : RtState) (m : MachineData) : Prop :=
  RunSeg Z σ0 m0 σ m ∧ ∀ q, scratchRet m S q ∨ (∃ o ∈ L, InRange o.1 o.2 q) → HeapByte Z σ0 m0 q

/-- **The objects `L` that a call in the run from `m0` only reads** are of bytes that this run may write, or in the GOT
slots of the runtime. So they are none of the read-only data. The GOT case is there because `ProveExecutionPre` says
nothing of the GOT slots for these objects. A proof of `prove_execution` may not assume that they are off the slots. -/
def SegReads [Kraken.Labels] (Z : BitVec 64 → Prop) (σ0 : RtState) (m0 : MachineData) (L : List (BitVec 64 × Nat)) :
    Prop :=
  ∀ q, (∃ o ∈ L, InRange o.1 o.2 q) → HeapByte Z σ0 m0 q ∨ GotByte q

/-- `ExecuteWithPostM` with its state `σ'` named. -/
def ExecuteWithEnd [Kraken.Labels] (C : Callees (EntryTypes Trace Block)) (XR : ExecRepr Trace Block) (rt : Runtime)
    (S : Nat) (σ σ' : RtState) (x : Input) (program : ProverAsm.Model.Shim.Program) (m m' : MachineData) : Prop :=
  let res := reg m .rdi; let v := reg m .r9
  let run := C.executeWith program program.decoded.witness (x.input.word0, x.input.word1)
  RtPostW rt S σ σ' (fun p ↦ InRange res 296 p ∨ InRange v 24 p) m m' ∧ m'.df = false ∧
    SlotsKept σ' [(res, 296), (v, 24)] ∧ KeepsLive σ σ' ∧
    ∃ ebl kbl, XR.vecAt m'.dmem v run.2 kbl ∧ Owned σ m σ' (ebl ++ kbl) ∧
    match run.1 with
    | .ok e => fieldOf m'.dmem res 0 ≠ 2 ^ 64 - 1 ∧ XR.execAt m'.dmem res e ebl
    | .error e => fieldOf m'.dmem res 0 = 2 ^ 64 - 1 ∧
      ResultAt (fun e : (EntryTypes Trace Block).ExecError ↦ e.pc)
        (fun e : (EntryTypes Trace Block).ExecError ↦ e.fault)
        (fun k ↦ fieldOf m'.dmem res (k + 1)) m'.dmem (.error (.execution e)) ebl

/-- **`execute_with`'s contract with the two clauses**: a new live block comes from the runtime's memory, unmapped
memory or a block that was live, and the hole stays unmapped. At a return with a run also `K` of the memory. The run
may also end in `Stp`. -/
def ExecuteWithSeg [Host] (K : DataMem → Prop) (S0 : Nat) (Stp : MachineState → Prop) (Z : BitVec 64 → Prop)
    (σ0 : RtState) (m0 : MachineData) (PR : ProgramRepr) (C : Callees (EntryTypes Trace Block))
    (XR : ExecRepr Trace Block) (rt : Runtime) (S : Nat) (x : Input) : Prop :=
  ∀ σ program bl m, ExecuteWithPre PR rt S σ x program bl m ∧
      SegCall Z σ0 m0 S [(reg m .rdi, 296), (reg m .r9, 24)] σ m ∧
      SegReads Z σ0 m0 [(reg m .rsi, 216), (reg m .r8, 48)] ∧ CpuProve.ExecuteCall S0 m0 m →
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
      ∃ σ', ExecuteWithEnd C XR rt S σ σ' x program m st.data ∧ NewLiveFrom σ m σ' ∧ HoleKept m st.data ∧
        ∀ e, (CpuProve.runOf C x program).1 = .ok e → K st.data.dmem) ∨ Stp st)
      ⟨m, Kraken.label! executeWithLabel⟩

/-- `ProveExecutionFreedPost` with its state `σ'` named. -/
def ProveExecutionFreedEnd [Kraken.Labels] (C : Callees (EntryTypes Trace Block)) (rt : Runtime) (S : Nat)
    (σ σ' : RtState) (x : Input) (program : ProverAsm.Model.Shim.Program) (e : Execution (EntryTypes Trace Block))
    (ks : Blocks) (ebl kbl : List HeapBlock) (ρ : Nat) (m m' : MachineData) : Prop :=
  let res := reg m .rdi
  ∃ F, RtPostRel rt S σ σ' (fun p ↦ InRange res 296 p ∨ InRange (reg m .rdx) 296 p ∨ InRange (reg m .rcx) 24 p ∨
      ∃ b ∈ ebl ++ kbl, InRange b.1 b.2 p) (InBlocks F) m m' ∧
    (∀ b ∈ F, b ∈ ebl ++ kbl) ∧ (∀ p, σ'.own p → Source σ m (· ∈ F) p) ∧ m'.df = false ∧
    SlotsKept σ' [(res, 296), (reg m .rdx, 296), (reg m .rcx, 24)] ∧
    (∀ b ∈ σ.live, 0 < b.2 → b ∉ F → b ∈ σ'.live) ∧
    ∃ rbl, ResultAt (fun e : (EntryTypes Trace Block).ExecError ↦ e.pc)
        (fun e : (EntryTypes Trace Block).ExecError ↦ e.fault) (fieldOf m'.dmem res) m'.dmem
        (proveExecBytes C x.prog x.input program e ks ρ) rbl ∧ rbl.Nodup ∧
      (∀ b ∈ rbl, 0 < b.2 ∧ b ∈ σ'.live ∧
        (b ∈ ebl ++ kbl ∧ b ∉ F ∨ ∀ i < b.2, Source σ m (· ∈ F) (b.1 + BitVec.ofNat 64 i))) ∧
      (e.unconstrainedReads ≠ [] → ∀ b ∈ ebl ++ kbl, b ∈ F ∨ b ∈ rbl)

/-- **`prove_execution`'s contract for its call in `cpu::prove`'s run from `m0`**: `ProveExecutionFreedSpec`, whose
entry has also `SegCall` (so `RunSeg Z σ0 m0`) and `SegReads`, and whose end has the two clauses for its own run. -/
def ProveExecutionSeg [Host] (Z : BitVec 64 → Prop) (σ0 : RtState) (m0 : MachineData) (PR : ProgramRepr)
    (C : Callees (EntryTypes Trace Block)) (XR : ExecRepr Trace Block) (rt : Runtime) (S : Nat) (x : Input) : Prop :=
  ∀ σ program bl e ks ebl kbl ρ,
    C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks) →
    SpecOrAlloc (Kraken.label! proveExecutionLabel)
      (fun m ↦ ProveExecutionFreedPre PR XR rt S σ x program bl e ks ebl kbl ρ m ∧
        SegCall Z σ0 m0 S [(reg m .rdi, 296), (reg m .rdx, 296), (reg m .rcx, 24)] σ m ∧
        SegReads Z σ0 m0 [(reg m .rsi, 216), (reg m .r8, 48)])
      (fun m m' ↦ ∃ σ', ProveExecutionFreedEnd C rt S σ σ' x program e ks ebl kbl ρ m m' ∧
        NewLiveFrom σ m σ' ∧ HoleKept m m')

end

section
variable [Host] {Trace Block : Type} {PR : ProgramRepr} {C : Callees (EntryTypes Trace Block)}
  {XR : ExecRepr Trace Block} {rt : Runtime} {Z : BitVec 64 → Prop} {σ0 : RtState} {m0 : MachineData} {S Sc : Nat}
  {x : Input} {K : DataMem → Prop}

/-! ## The callees at `segRt` -/

/-- What `segRt` says of a call's stack and objects: `SegCall`'s second part. -/
theorem segCall_mine {σ : RtState} {m : MachineData} {L L' : List (BitVec 64 × Nat)} (hr : RtPre rt S σ m)
    (hH : SegHeld Z σ0 m0 S σ m) (hL : OffObjs (SegKeep Z σ0 m0) L) (hsub : ∀ o ∈ L', o ∈ L)
    (hg : ∀ o ∈ L', GotApart o.1 o.2) (q : BitVec 64) (hq : scratchRet m S q ∨ ∃ o ∈ L', InRange o.1 o.2 q) :
    HeapByte Z σ0 m0 q := by
  rcases byte_cases Z σ0 m0 q with h | h | h
  · exact h
  · obtain ⟨l, hl, hin⟩ := h
    obtain ⟨i, hi, rfl⟩ := range_offset hin
    rcases hq with hq | ⟨o, ho, hq⟩
    · exact absurd hq (hr.2.2.2.2.2 l hl i hi)
    · exact absurd hq (hg o ho l hl i hi)
  · rcases hq with hq | ⟨o, ho, hq⟩
    · exact absurd hq (hH.stack q (.inl h))
    · exact absurd hq (hL.range (hsub o ho) q h)

/-- **`execute_with`'s contract with the two clauses at `rt` gives the one at `segRt` for its call in this run.** -/
theorem ExecuteWithSeg.spec {S0 : Nat} {Stp : MachineState → Prop} (hu : HoleUnmapped m0.dmem)
    (hg0 : GotSlots σ0 m0.dmem) (h : ExecuteWithSeg K S0 Stp Z σ0 m0 PR C XR rt S x) :
    CpuProve.ExecuteWithFrom K S0 Stp (segSt Z σ0 m0 σ0) m0 PR C XR (segRt rt Z σ0 m0) S x := by
  rintro σ program bl m ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩, hK, hcall⟩
  obtain ⟨r, rfl, hr, hH, hs⟩ := rtPre_unseg hu hg0 h1 hK.1 hK.2
  obtain ⟨hc, hL⟩ := callerObjs_unseg h12
  have hobj : ∀ {o : HeapBlock}, o ∈ _ → ∀ {q}, InRange o.1 o.2 q → (m.dmem.get? q).isSome ∧ ¬ SegKeep Z σ0 m0 q :=
    fun ho _ hx ↦ ⟨callerObjs_some hc ho hx, fun hq ↦ hL.range ho _ hq hx⟩
  obtain ⟨wbl, h7, h7'⟩ := h7
  refine (h r program bl m ⟨⟨hr, h2, h3, fun b hb ↦ mem_seg.mp (h4 b hb), h5, h6,
    ⟨wbl, h7, fun b hb ↦ ⟨mem_seg.mp (h7' b hb).1, (h7' b hb).2⟩⟩, h8, h9, h10, h11, hc, h13⟩,
    ⟨hs, segCall_mine hr hH hL (fun o ho ↦ ?_) h13.1.got⟩, fun q ⟨o, ho, hq⟩ ↦ ?_, hcall⟩).mono fun _ ht ↦
        ht.imp_left fun ⟨a, b, σ', ⟨hp, e1, e2, e3, ebl, kbl, e4, e5, e6⟩, hl, hk, hK'⟩ ↦
      ⟨a, b, ⟨segSt Z σ0 m0 σ', rtPostW_seg hp hH hs (fun q hx ↦ ?_) hl hk, e1,
        slotsKept_seg e2 hc hL hH fun o ho ↦ ?_, fun b hb ↦ mem_seg.mpr (e3 b (mem_seg.mp hb)), ebl, kbl, e4,
            owned_seg e5, e6⟩, hK'⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho ⊢
    exact ho.imp id fun h ↦ .inr (.inr h)
  · refine (byte_cases Z σ0 m0 q).imp_right fun h ↦ h.resolve_right fun h ↦ hL.range (b := o) ?_ q h hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho ⊢
    rcases ho with rfl | rfl <;> simp
  · rcases hx with hx | hx
    · exact hobj (o := (reg m .rdi, 296)) (by simp) hx
    · exact hobj (o := (reg m .r9, 24)) (by simp) hx
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho ⊢
    exact ho.imp id fun h ↦ .inr (.inr h)

/-- **`prove_execution`'s contract for its call in the run from `m0` gives the one at `segRt`.** -/
theorem ProveExecutionSeg.spec {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {ρ : Nat}
    (hu : HoleUnmapped m0.dmem) (hg0 : GotSlots σ0 m0.dmem)
    (h : ProveExecutionSeg Z σ0 m0 PR C XR rt S x) :
    CpuProve.ProveExecutionFrom K AtAllocFailure (segSt Z σ0 m0 σ0) m0 PR C XR (segRt rt Z σ0 m0) S x program bl ρ := by
  rintro σ e ks ebl kbl hrun m ⟨⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩, h13⟩, hK, -⟩
  obtain ⟨r, rfl, hr, hH, hs⟩ := rtPre_unseg hu hg0 h1 hK.1 hK.2
  obtain ⟨hc, hL⟩ := callerObjs_unseg h12
  have hobj : ∀ {o : HeapBlock}, o ∈ _ → ∀ {q}, InRange o.1 o.2 q → (m.dmem.get? q).isSome ∧ ¬ SegKeep Z σ0 m0 q :=
    fun ho _ hx ↦ ⟨callerObjs_some hc ho hx, fun hq ↦ hL.range ho _ hq hx⟩
  have h6' : ∀ b ∈ bl ++ ebl ++ kbl, b ∈ r.live := fun b hb ↦ mem_seg.mp (h6 b hb)
  refine (h r program bl e ks ebl kbl ρ hrun m
    ⟨⟨⟨hr, h2, h3, h4, h5, h6', h7, h8, h9, h10, h11, hc⟩, h13⟩,
      ⟨hs, segCall_mine hr hH hL (fun o ho ↦ ?_) fun o ho ↦ h13.got o ?_⟩, fun q ⟨o, ho, hq⟩ ↦ ?_⟩).mono fun _ ht ↦
          ht.imp_left
      fun ⟨a, b, σ', ⟨F, hp, e1, e2, e3, e4, e5, rbl, e6, e7, e8, e9⟩, hl, hk⟩ ↦
        ⟨a, b, segSt Z σ0 m0 σ', F, rtPostRel_seg hp hH hs (fun q hx ↦ ?_) hl hk, e1, fun p hx ↦ ?_, e3,
          slotsKept_seg e4 hc hL hH fun o ho ↦ ?_,
          fun b hb h0 hn ↦ mem_seg.mpr (e5 b (mem_seg.mp hb) h0 hn), rbl, e6, e7, fun b hb ↦ ⟨(e8 b hb).1,
            mem_seg.mpr (e8 b hb).2.1,
            (e8 b hb).2.2.imp_right fun hx i hi ↦ source_seg (hx i hi)⟩, e9⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho ⊢
    rcases ho with rfl | rfl | rfl <;> simp
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho ⊢
    rcases ho with rfl | rfl | rfl <;> simp
  · refine (byte_cases Z σ0 m0 q).imp_right fun h ↦ h.resolve_right fun h ↦ hL.range (b := o) ?_ q h hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho ⊢
    rcases ho with rfl | rfl <;> simp
  · rcases hx with hx | hx | hx | ⟨b, hb, hx⟩
    · exact hobj (o := (reg m .rdi, 296)) (by simp) hx
    · exact hobj (o := (reg m .rdx, 296)) (by simp) hx
    · exact hobj (o := (reg m .rcx, 24)) (by simp) hx
    · have hbl : b ∈ r.live := h6' b (by rw [List.append_assoc]; exact List.mem_append_right _ hb)
      refine ⟨?_, fun hq ↦ hH.not_live hbl List.not_mem_nil (.inl hq) hx⟩
      obtain ⟨i, hi, rfl⟩ := range_offset hx
      exact (hr.2.2.1.2.2 b hbl).1 i hi
  · exact hx.elim (fun hx ↦ source_seg (e2 p hx)) fun hx ↦ .inl (.inr hx)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho ⊢
    rcases ho with rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (.inr (.inl rfl))
    · exact .inr (.inr (.inr (.inl rfl)))

/-! ## The two clauses from a contract for each runtime -/

/-- **`execute_with`'s contract at `segRt` gives `RunSeg` over the call at `rt`**, so `NewLiveFrom` and `HoleKept`
(`RunSeg.clauses`). -/
theorem execute_with_seg_of_rt {σ : RtState} {m : MachineData} {program : ProverAsm.Model.Shim.Program}
    {bl : List HeapBlock} (hex : ExecuteWithSpec PR C XR (segRt rt Z σ m) S x)
    (hpre : ExecuteWithPre PR rt S σ x program bl m) (hu : HoleUnmapped m.dmem) (hZ : ∀ q, scratchRet m S q → Z q)
    (hO : ∀ q, (∃ o ∈ [(reg m .rdi, 296), (reg m .rsi, 216), (reg m .r8, 48), (reg m .r9, 24)],
      InRange o.1 o.2 q) → Z q) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
      ∃ σ', ExecuteWithEnd C XR rt S σ σ' x program m st.data ∧ RunSeg Z σ m σ' st.data) ∨ AtAllocFailure st)
      ⟨m, Kraken.label! executeWithLabel⟩ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hpre
  obtain ⟨wbl, h7, h7'⟩ := h7
  refine (hex (segSt Z σ m σ) program bl m
    ⟨rtPre_seg h1 hu hZ, h2, h3, fun b hb ↦ mem_seg.mpr (h4 b hb), h5, h6,
      ⟨wbl, h7, fun b hb ↦ ⟨mem_seg.mpr (h7' b hb).1, (h7' b hb).2⟩⟩, h8, h9, h10, h11, callerObjs_seg h12 hu hO,
          h13⟩).mono fun _ ht ↦
      ht.imp_left fun ⟨a, b, σ', hp, e1, e2, e3, ebl, kbl, e4, e5, e6⟩ ↦ ?_
  obtain ⟨r, rfl, hp, hs⟩ := rtPostW_unseg h1 hu hZ hp
  exact ⟨a, b, r, ⟨hp, e1, fun o ho i hi hx ↦ e2 o ho i hi (.inl hx),
    fun b hb ↦ mem_seg.mp (e3 b (mem_seg.mpr hb)), ebl, kbl, e4, owned_unseg hu e5 hs, e6⟩,
    hs⟩

/-! ## `cpu::prove` -/

/-- **A call of `cpu::prove` with `RunSeg` from its entry `m0` at `prove_execution`'s entry and at its return.** `Z`
holds the call's stack and its three objects. The hole is unmapped at `m0` (`RunSeg.holeUnmapped`, from the entry). The
run may also end in `Stp`, where the contracts of `execute_with` and `prove_execution` may end. -/
theorem cpu_prove_seg {k : Nat} (hp : Placed ProverX64V3Clmul.Prove.CpuProve.code k)
    {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {ρ : Nat}
    (hpre : CpuProvePreGot PR rt S σ0 x program bl ρ m0) (hu : HoleUnmapped m0.dmem)
    (hZ : ∀ q, scratchRet m0 S q → Z q)
    (hO : ∀ q, (∃ o ∈ [(reg m0 .rdi, 296), (reg m0 .rsi, 216), (reg m0 .r8, 48)], InRange o.1 o.2 q) → Z q)
    (hKr : CpuProve.FromRuntime (segSt Z σ0 m0 σ0) m0 K) {Stp : MachineState → Prop}
    (hex : CpuProve.ExecuteWithFrom K S Stp (segSt Z σ0 m0 σ0) m0 PR C XR (segRt rt Z σ0 m0) Sc x)
    (hpe : CpuProve.ProveExecutionFrom K Stp (segSt Z σ0 m0 σ0) m0 PR C XR (segRt rt Z σ0 m0) Sc x program bl ρ)
    (hmc : MemcpySpec rt Sc) (hfree : FreeSpec rt Sc) (hS : Sc + 1024 ≤ S) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
      ∃ σ', CpuProveEnd C rt S σ0 σ' x program ρ m0 st.data ∧ RunSeg Z σ0 m0 σ' st.data) ∨ Stp st)
      ⟨m0, Kraken.label! cpuProveLabel⟩ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hpre
  obtain ⟨wbl, h7, h7'⟩ := h7
  refine (CpuProve.cpu_prove_freed_from hp (σ0 := segSt Z σ0 m0 σ0) (program := program) (bl := bl) (ρ := ρ)
    ⟨rtPre_seg h1 hu hZ, h2, h3, fun b hb ↦ mem_seg.mpr (h4 b hb), h5, h6,
      ⟨wbl, h7, fun b hb ↦ ⟨mem_seg.mpr (h7' b hb).1, (h7' b hb).2⟩⟩, h8, h9, h10, callerObjs_seg h11 hu hO, h12⟩
          hKr hex hpe (memcpySpec_seg hmc) (freeSpec_seg hfree) hS).mono fun _ ht ↦
      ht.imp_left fun ⟨a, b, σ', hp, e1, e2, bl', e3, e4⟩ ↦ ?_
  obtain ⟨r, rfl, hp, hs⟩ := rtPostW_unseg h1 hu hZ hp
  exact ⟨a, b, r, ⟨hp, e1, fun b hb h0 ↦ mem_seg.mp (e2 b (mem_seg.mpr hb) h0), bl', e3, owned_unseg hu e4 hs⟩, hs⟩

/-- **The same, from the contract of `execute_with` with the two clauses at `rt`.** -/
theorem cpu_prove_seg_of_clauses {k : Nat} (hp : Placed ProverX64V3Clmul.Prove.CpuProve.code k)
    {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {ρ : Nat}
    (hpre : CpuProvePreGot PR rt S σ0 x program bl ρ m0) (hu : HoleUnmapped m0.dmem)
    (hZ : ∀ q, scratchRet m0 S q → Z q)
    (hO : ∀ q, (∃ o ∈ [(reg m0 .rdi, 296), (reg m0 .rsi, 216), (reg m0 .r8, 48)], InRange o.1 o.2 q) → Z q)
    (hex : ExecuteWithSeg (fun _ ↦ True) S AtAllocFailure Z σ0 m0 PR C XR rt Sc x)
    (hpe : ProveExecutionSeg Z σ0 m0 PR C XR rt Sc x)
    (hmc : MemcpySpec rt Sc) (hfree : FreeSpec rt Sc) (hS : Sc + 1024 ≤ S) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
      ∃ σ', CpuProveEnd C rt S σ0 σ' x program ρ m0 st.data ∧ RunSeg Z σ0 m0 σ' st.data) ∨ AtAllocFailure st)
      ⟨m0, Kraken.label! cpuProveLabel⟩ :=
  cpu_prove_seg hp hpre hu hZ hO (fun _ _ _ h ↦ h) (hex.spec hu hpre.1.2.2.2.2.1)
      (hpe.spec hu hpre.1.2.2.2.2.1) hmc hfree hS

end

end

#guard_axioms ExecuteWithSeg.spec
#guard_axioms ProveExecutionSeg.spec
#guard_axioms execute_with_seg_of_rt
#guard_axioms cpu_prove_seg
#guard_axioms cpu_prove_seg_of_clauses

end ProverAsm.Contract.Prove.EntryImage
