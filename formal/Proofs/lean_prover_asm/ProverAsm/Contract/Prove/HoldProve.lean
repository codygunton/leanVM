module

public import ProverAsm.Contract.Prove.HoldAlloc
public import ProverX64V3Clmul.Shim.CpuProve
import ProverAsm.Heavy

/-!
# The image's bytes from `cpu::prove`'s entry to `prove_execution`'s

`cpu_prove_held`: `cpu::prove`'s contract at the runtime `rt`, for a call that holds the bytes `F` (`HeldAt`), from a
contract of `prove_execution` that may use that its own call holds them too (`ProveExecutionHeld`). It is
`cpu_prove_spec` at the runtime `rt.hold F d₀`: no walk is done again.

- `execute_with`'s contract is a premise at the runtime `rt.hold F d₀`. Its proof is for each runtime, so it gives this
  from the contracts of `HoldAlloc.lean`.
- `RtPostW.hold`, `RtPostW.unhold`, `CallerObjs.hold`, `CallerObjs.unhold`, `Owned.hold`, `Owned.unhold`: the parts of
  these contracts at the two runtimes.
-/

namespace ProverAsm.Contract.Prove

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Model.End ProverAsm.Statement ProverX64V3Clmul.Shim
open LeanVM LeanVM.Prover ProverAsm.Model.Orch

@[expose] public section

/-- No byte of the objects `L` is one of `F`. -/
def OffObjs (F : BitVec 64 → Prop) (L : List (BitVec 64 × Nat)) : Prop :=
  ∀ q ∈ L, ∀ i < q.2, ¬ F (q.1 + BitVec.ofNat 64 i)

section
variable [Kraken.Labels] {rt : Runtime} {F : BitVec 64 → Prop} {d₀ : DataMem} {S : Nat} {σ σ' : RtState}
  {m m' : MachineData} {W : BitVec 64 → Prop} {L : List (BitVec 64 × Nat)} {bl : List HeapBlock}

omit [Kraken.Labels] in
theorem OffObjs.range (h : OffObjs F L) {b : BitVec 64 × Nat} (hb : b ∈ L) : ∀ q, F q → ¬ InRange b.1 b.2 q :=
  fun _ hq hin ↦ by
    obtain ⟨i, hi, rfl⟩ := range_offset hin
    exact h b hb i hi hq

theorem _root_.ProverX64V3Clmul.Shim.CallerObjs.hold (h : CallerObjs σ m S L) (hL : OffObjs F L) :
    CallerObjs (σ.hold F) m S L := fun q hq ↦
  ⟨(h q hq).1, (h q hq).2.1, fun i hi ↦ ⟨fun ho ↦ ho.elim ((h q hq).2.2 i hi).1 (hL q hq i hi), ((h q hq).2.2 i hi).2⟩⟩

theorem _root_.ProverX64V3Clmul.Shim.CallerObjs.unhold (h : CallerObjs (σ.hold F) m S L) :
    CallerObjs σ m S L ∧ OffObjs F L :=
  ⟨fun q hq ↦ ⟨(h q hq).1, (h q hq).2.1, fun i hi ↦ ⟨fun ho ↦ ((h q hq).2.2 i hi).1 (.inl ho), ((h q hq).2.2 i hi).2⟩⟩,
    fun q hq i hi hf ↦ ((h q hq).2.2 i hi).1 (.inr hf)⟩

theorem _root_.ProverX64V3Clmul.Shim.RtPostW.hold (h : RtPostW rt S σ σ' W m m') (hF : HeldAt F d₀ S σ m)
    (hW : ∀ q, F q → ¬ W q) (hl : ∀ b ∈ σ'.live, ∀ i < b.2, ¬ F (b.1 + BitVec.ofNat 64 i)) :
    RtPostW (rt.hold F d₀) S (σ.hold F) (σ'.hold F) W m m' :=
  ⟨RtPostRel.hold h.1 hF hW hl, fun p hp ↦ hp.elim (fun hp ↦ (h.2 p hp).imp_left .inl) fun hp ↦ .inl (.inr hp)⟩

theorem _root_.ProverX64V3Clmul.Shim.RtPostW.unhold (h : RtPostW (rt.hold F d₀) S (σ.hold F) σ' W m m')
    (hF : HeldAt F d₀ S σ m) :
    ∃ r : RtState, σ' = r.hold F ∧ RtPostW rt S σ r W m m' ∧ Held F d₀ r m'.dmem := by
  obtain ⟨r, rfl, h1, hH⟩ := RtPostRel.unhold h.1 hF
  exact ⟨r, rfl, ⟨h1, fun p hp ↦ (h.2 p (.inl hp)).imp_left fun hx ↦ hx.resolve_right fun hf ↦ hH.own p hf hp⟩, hH⟩

omit [Kraken.Labels] in
theorem owned_hold (h : Owned σ m σ' bl) : Owned (σ.hold F) m (σ'.hold F) bl :=
  ⟨h.1, fun b hb ↦ ⟨(h.2 b hb).1, (h.2 b hb).2.1, fun i hi ↦ ((h.2 b hb).2.2 i hi).imp_left .inl⟩⟩

omit [Kraken.Labels] in
theorem owned_unhold (h : Owned (σ.hold F) m (σ'.hold F) bl) (hH : Held F d₀ σ' m'.dmem) : Owned σ m σ' bl :=
  ⟨h.1, fun b hb ↦ ⟨(h.2 b hb).1, (h.2 b hb).2.1, fun i hi ↦ ((h.2 b hb).2.2 i hi).imp_left fun hx ↦
    hx.resolve_right (hH.live b (h.2 b hb).2.1 i hi)⟩⟩

end

section
variable [Host] {Trace Block : Type} {PR : ProgramRepr} {C : Callees (EntryTypes Trace Block)}
  {XR : ExecRepr Trace Block} {rt : Runtime} {F : BitVec 64 → Prop} {d₀ : DataMem} {S Sc : Nat} {x : Input}

/-- `ProveExecutionPostM` with its state `σ'` named. -/
def ProveExecutionEnd (C : Callees (EntryTypes Trace Block)) (rt : Runtime) (S : Nat) (σ σ' : RtState) (x : Input)
    (program : ProverAsm.Model.Shim.Program) (e : Execution (EntryTypes Trace Block)) (ks : Blocks)
    (ebl kbl : List HeapBlock) (ρ : Nat) (m m' : MachineData) : Prop :=
  let res := reg m .rdi
  RtPostW rt S σ σ' (fun p ↦ InRange res 296 p ∨ InRange (reg m .rdx) 296 p ∨
      InRange (reg m .rcx) 24 p ∨ ∃ b ∈ ebl ++ kbl, InRange b.1 b.2 p) m m' ∧ m'.df = false ∧
    SlotsKept σ' [(res, 296), (reg m .rdx, 296), (reg m .rcx, 24)] ∧
    (∀ b ∈ σ.live, 0 < b.2 → b ∉ ebl ++ kbl → b ∈ σ'.live) ∧
    ∃ rbl, ResultAt (fun e : (EntryTypes Trace Block).ExecError ↦ e.pc)
      (fun e : (EntryTypes Trace Block).ExecError ↦ e.fault) (fieldOf m'.dmem res) m'.dmem
      (proveExecBytes C x.prog x.input program e ks ρ) rbl ∧ Owned σ m σ' rbl

/-- **`prove_execution`'s contract for a call that holds the bytes `F`**: `ProveExecutionSpec`, whose entry has also
`HeldAt`, with the bytes `F` off the call's objects, and whose end keeps them off the live blocks. -/
def ProveExecutionHeld (F : BitVec 64 → Prop) (d₀ : DataMem) (PR : ProgramRepr)
    (C : Callees (EntryTypes Trace Block)) (XR : ExecRepr Trace Block) (rt : Runtime) (S : Nat) (x : Input) : Prop :=
  ∀ σ program bl e ks ebl kbl ρ,
    C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks) →
    SpecOrAlloc (Kraken.label! proveExecutionLabel)
      (fun m ↦ ProveExecutionPre PR XR rt S σ x program bl e ks ebl kbl ρ m ∧ HeldAt F d₀ S σ m ∧
        OffObjs F [(reg m .rdi, 296), (reg m .rsi, 216), (reg m .rdx, 296), (reg m .rcx, 24), (reg m .r8, 48)])
      (fun m m' ↦ ∃ σ', ProveExecutionEnd C rt S σ σ' x program e ks ebl kbl ρ m m' ∧
        ∀ b ∈ σ'.live, ∀ i < b.2, ¬ F (b.1 + BitVec.ofNat 64 i))

/-- **It gives the plain contract at the runtime that holds `F`.** -/
theorem ProveExecutionHeld.spec (h : ProveExecutionHeld F d₀ PR C XR rt S x) :
    ProveExecutionSpec PR C XR (rt.hold F d₀) S x := by
  rintro σ program bl e ks ebl kbl ρ hrun m ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  obtain ⟨r, rfl, hr, hF⟩ := h1.unhold
  obtain ⟨hc, hL⟩ := h12.unhold
  refine (h r program bl e ks ebl kbl ρ hrun m ⟨⟨hr, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hc⟩, hF, hL⟩).mono
    fun _ hs ↦ hs.imp_left fun ⟨a, b, σ', ⟨hp, e1, e2, e3, rbl, e4, e5⟩, hl⟩ ↦
      ⟨a, b, σ'.hold F, hp.hold hF (fun q hq hx ↦ ?_) hl, e1, fun q hq i hi ho ↦ ?_, e3, rbl, e4, owned_hold e5⟩
  · rcases hx with hx | hx | hx | ⟨b, hb, hx⟩
    · exact hL.range (b := (reg m .rdi, 296)) (by simp) q hq hx
    · exact hL.range (b := (reg m .rdx, 296)) (by simp) q hq hx
    · exact hL.range (b := (reg m .rcx, 24)) (by simp) q hq hx
    · refine hF.not_live (h6 b ?_) hq hx
      rw [List.append_assoc]
      exact List.mem_append_right _ hb
  · refine ho.elim (e2 q hq i hi) (hL q ?_ i hi)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
    rcases hq with rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (.inr (.inl rfl))
    · exact .inr (.inr (.inr (.inl rfl)))

/-- `CpuProvePostM` with its state `σ'` named. -/
def CpuProveEnd (C : Callees (EntryTypes Trace Block)) (rt : Runtime) (S : Nat) (σ σ' : RtState) (x : Input)
    (program : ProverAsm.Model.Shim.Program) (ρ : Nat) (m m' : MachineData) : Prop :=
  let res := reg m .rdi
  RtPostW rt S σ σ' (InRange res 296) m m' ∧ m'.df = false ∧ KeepsLivePos σ σ' ∧
    CpuProvePost C x program ρ res σ m σ' m'.dmem

/-- **`cpu::prove`'s contract for a call that holds the bytes `F`**: `CpuProveSpec`, whose entry has also `HeldAt`, with
the bytes `F` off the call's objects. They are held at the return. -/
def CpuProveHeld (F : BitVec 64 → Prop) (d₀ : DataMem) (PR : ProgramRepr) (C : Callees (EntryTypes Trace Block))
    (rt : Runtime) (S : Nat) (x : Input) : Prop :=
  ∀ σ program bl ρ, StartProgram x program →
    SpecOrAlloc (Kraken.label! cpuProveLabel)
      (fun m ↦ CpuProvePre PR rt S σ x program bl ρ m ∧ HeldAt F d₀ S σ m ∧
        OffObjs F [(reg m .rdi, 296), (reg m .rsi, 216), (reg m .r8, 48)])
      (fun m m' ↦ ∃ σ', CpuProveEnd C rt S σ σ' x program ρ m m' ∧ Held F d₀ σ' m'.dmem)

/-- **The plain contract at the runtime that holds `F` gives it.** -/
theorem CpuProveHeld.of_spec (h : CpuProveSpec PR C (rt.hold F d₀) S x) : CpuProveHeld F d₀ PR C rt S x := by
  rintro σ program bl ρ hsp m ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩, hF, hL⟩
  refine (h (σ.hold F) program bl ρ hsp m
    ⟨h1.hold hF, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11.hold hL, h12⟩).mono
    fun _ hs ↦ hs.imp_left fun ⟨a, b, σ', hp, e1, e2, bl', e3, e4⟩ ↦ ?_
  obtain ⟨r, rfl, hp, hH⟩ := hp.unhold hF
  exact ⟨a, b, r, ⟨hp, e1, e2, bl', e3, owned_unhold e4 hH⟩, hH⟩

/-- **`cpu::prove`'s contract at the runtime that holds `F`** (`cpu_prove_spec`), from a contract of `prove_execution`
that may use `HeldAt` at its entry. The premise on `execute_with` is its contract at `rt.hold F d₀`. -/
theorem cpu_prove_hold {k : Nat} (hp : Placed ProverX64V3Clmul.Prove.CpuProve.code k)
    (hex : ExecuteWithSpec PR C XR (rt.hold F d₀) Sc x) (hpe : ProveExecutionHeld F d₀ PR C XR rt Sc x)
    (hmc : MemcpySpec Sc) (hfree : FreeSpec rt Sc) (hS : Sc + 1024 ≤ S) : CpuProveSpec PR C (rt.hold F d₀) S x :=
  CpuProve.cpu_prove_spec hp hex hpe.spec hmc hfree.hold hS

/-- **From `cpu::prove`'s entry to `prove_execution`'s, and to its return, the bytes `F` are held.** -/
theorem cpu_prove_held {k : Nat} (hp : Placed ProverX64V3Clmul.Prove.CpuProve.code k)
    (hex : ExecuteWithSpec PR C XR (rt.hold F d₀) Sc x) (hpe : ProveExecutionHeld F d₀ PR C XR rt Sc x)
    (hmc : MemcpySpec Sc) (hfree : FreeSpec rt Sc) (hS : Sc + 1024 ≤ S) : CpuProveHeld F d₀ PR C rt S x :=
  .of_spec (cpu_prove_hold hp hex hpe hmc hfree hS)

end

end

#guard_axioms ProveExecutionHeld.spec
#guard_axioms CpuProveHeld.of_spec
#guard_axioms cpu_prove_held

end ProverAsm.Contract.Prove
