module

public import ProverAsm.Contract.Prove.HoldAlloc
public import ProverAsm.Contract.Prove.ExecutionFreed
public import ProverX64V3Clmul.Shim.CpuProveFreed
public import ProverX64V3Clmul.Shim.CpuProve
import ProverAsm.Heavy

/-!
# The image's bytes from `cpu::prove`'s entry to `prove_execution`'s

`cpu_prove_held`: `cpu::prove`'s contract at the runtime `rt`, for a call that holds `H` (`HeldAt`), from a
contract of `prove_execution` that may use that its own call holds them too (`ProveExecutionHeld`). It is
`cpu_prove_freed_spec` at the runtime `rt.hold H`: no walk is done again.

- `execute_with`'s contract is a premise at the runtime `rt.hold H`. Its proof is for each runtime, so it gives this
  from the contracts of `HoldAlloc.lean`.
- `RtPostW.hold`, `RtPostW.unhold`, `CallerObjs.hold`, `CallerObjs.unhold`, `Owned.hold`, `Owned.unhold`: the parts of
  these contracts at the two runtimes.
-/

namespace ProverAsm.Contract.Prove

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Model.End ProverAsm.Statement ProverX64V3Clmul.Shim
open ProverX64V3Clmul.KeccakGkr (InBlocks)
open LeanVM LeanVM.Prover ProverAsm.Model.Orch

@[expose] public section

/-- No byte of the objects `L` is one of `F`. -/
def OffObjs (F : BitVec 64 → Prop) (L : List (BitVec 64 × Nat)) : Prop :=
  ∀ q ∈ L, ∀ i < q.2, ¬ F (q.1 + BitVec.ofNat 64 i)

section
variable [Kraken.Labels] {rt : Runtime} {H : HoldSet} {F : BitVec 64 → Prop} {S : Nat} {σ σ' : RtState}
  {m m' : MachineData} {W : BitVec 64 → Prop} {L : List (BitVec 64 × Nat)} {bl : List HeapBlock}

omit [Kraken.Labels] in
theorem OffObjs.range (h : OffObjs F L) {b : BitVec 64 × Nat} (hb : b ∈ L) : ∀ q, F q → ¬ InRange b.1 b.2 q :=
  fun _ hq hin ↦ by
    obtain ⟨i, hi, rfl⟩ := range_offset hin
    exact h b hb i hi hq

theorem _root_.ProverX64V3Clmul.Shim.CallerObjs.hold (h : CallerObjs σ m S L) (hL : OffObjs H.F L) :
    CallerObjs (σ.hold H) m S L := fun q hq ↦
  ⟨(h q hq).1, (h q hq).2.1, fun i hi ↦ ⟨fun ho ↦ ho.elim ((h q hq).2.2 i hi).1 (hL q hq i hi), ((h q hq).2.2 i hi).2⟩⟩

theorem _root_.ProverX64V3Clmul.Shim.CallerObjs.unhold (h : CallerObjs (σ.hold H) m S L) :
    CallerObjs σ m S L ∧ OffObjs H.F L :=
  ⟨fun q hq ↦ ⟨(h q hq).1, (h q hq).2.1, fun i hi ↦ ⟨fun ho ↦ ((h q hq).2.2 i hi).1 (.inl ho), ((h q hq).2.2 i hi).2⟩⟩,
    fun q hq i hi hf ↦ ((h q hq).2.2 i hi).1 (.inr hf)⟩

theorem _root_.ProverX64V3Clmul.Shim.RtPostW.hold (h : RtPostW rt S σ σ' W m m') (hF : HeldAt H S σ m)
    (hW : ∀ q, H.F q → ¬ W q) (hl : HoldEnd H σ' m'.dmem) :
    RtPostW (rt.hold H) S (σ.hold H) (σ'.hold H) W m m' :=
  ⟨RtPostRel.hold h.1 hF hW hl, fun p hp ↦ hp.elim (fun hp ↦ (h.2 p hp).imp_left .inl) fun hp ↦ .inl (.inr hp)⟩

theorem _root_.ProverX64V3Clmul.Shim.RtPostW.unhold (h : RtPostW (rt.hold H) S (σ.hold H) σ' W m m')
    (hF : HeldAt H S σ m) :
    ∃ r : RtState, σ' = r.hold H ∧ RtPostW rt S σ r W m m' ∧ Held H r m'.dmem := by
  obtain ⟨r, rfl, h1, hH⟩ := RtPostRel.unhold h.1 hF
  refine ⟨r, rfl, ⟨h1, fun p hp ↦ ?_⟩, hH⟩
  by_cases hf : H.F p
  · exact .inr (hF.isNone hf (hH.new_hole hf (.inl hp)))
  · exact (h.2 p (.inl hp)).imp_left fun hx ↦ hx.resolve_right hf

/-- A block that a call hands out is none of the hidden ones. -/
theorem owned_vis (h : Owned σ m σ' bl) (hF : HeldAt H S σ m) {b : HeapBlock} (hb : b ∈ bl) : b ∉ H.L := fun hL ↦ by
  obtain ⟨-, h1, h2⟩ := hF.hid b hL
  obtain ⟨h3, h4⟩ := h2 0 h1.2.2.2.1
  exact h4 (hF.new_hole h3 ((h.2 b hb).2.2 0 h1.2.2.2.1))

theorem owned_hold (h : Owned σ m σ' bl) (hF : HeldAt H S σ m) : Owned (σ.hold H) m (σ'.hold H) bl :=
  ⟨h.1, fun b hb ↦ ⟨(h.2 b hb).1, mem_hold.mpr ⟨(h.2 b hb).2.1, owned_vis h hF hb⟩,
    fun i hi ↦ ((h.2 b hb).2.2 i hi).imp_left .inl⟩⟩

omit [Kraken.Labels] in
theorem owned_unhold (h : Owned (σ.hold H) m (σ'.hold H) bl) (hH : Held H σ' m'.dmem) : Owned σ m σ' bl :=
  ⟨h.1, fun b hb ↦
    have h1 := mem_hold.mp (h.2 b hb).2.1
    ⟨(h.2 b hb).1, h1.1, fun i hi ↦ ((h.2 b hb).2.2 i hi).imp_left fun hx ↦ hx.resolve_right (hH.vis b h1.1 h1.2 i hi)⟩⟩

end

section
variable [Host] {Trace Block : Type} {PR : ProgramRepr} {C : Callees (EntryTypes Trace Block)}
  {XR : ExecRepr Trace Block} {rt : Runtime} {H : HoldSet} {S Sc : Nat} {x : Input}

/-- `ProveExecutionFreedPost` with its state `σ'` and the freed blocks `F` named. -/
def ProveExecutionEnd (C : Callees (EntryTypes Trace Block)) (rt : Runtime) (S : Nat) (σ σ' : RtState)
    (F : List HeapBlock) (x : Input) (program : ProverAsm.Model.Shim.Program) (e : Execution (EntryTypes Trace Block))
    (ks : Blocks) (ebl kbl : List HeapBlock) (ρ : Nat) (m m' : MachineData) : Prop :=
  let res := reg m .rdi
  RtPostRel rt S σ σ' (fun p ↦ InRange res 296 p ∨ InRange (reg m .rdx) 296 p ∨ InRange (reg m .rcx) 24 p ∨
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

/-- **`prove_execution`'s entry for a call that holds `H`**: `ProveExecutionFreedPre`, `HeldAt`, the held bytes off the
call's objects, and no hidden block one of the call's. -/
def ProveExecutionHeldPre (H : HoldSet) (PR : ProgramRepr) (XR : ExecRepr Trace Block) (rt : Runtime) (S : Nat)
    (σ : RtState) (x : Input) (program : ProverAsm.Model.Shim.Program) (bl : List HeapBlock)
    (e : Execution (EntryTypes Trace Block)) (ks : Blocks) (ebl kbl : List HeapBlock) (ρ : Nat) (m : MachineData) :
    Prop :=
  ProveExecutionFreedPre PR XR rt S σ x program bl e ks ebl kbl ρ m ∧ HeldAt H S σ m ∧
    OffObjs H.F [(reg m .rdi, 296), (reg m .rsi, 216), (reg m .rdx, 296), (reg m .rcx, 24), (reg m .r8, 48)] ∧
    ∀ b ∈ bl ++ ebl ++ kbl, b ∉ H.L

/-- **`prove_execution`'s contract for a call that holds `H`**: `ProveExecutionFreedSpec` from `ProveExecutionHeldPre`,
whose end is as `HoldEnd` says. -/
def ProveExecutionHeld (H : HoldSet) (PR : ProgramRepr)
    (C : Callees (EntryTypes Trace Block)) (XR : ExecRepr Trace Block) (rt : Runtime) (S : Nat) (x : Input) : Prop :=
  ∀ σ program bl e ks ebl kbl ρ,
    C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks) →
    SpecOrAlloc (Kraken.label! proveExecutionLabel)
      (ProveExecutionHeldPre H PR XR rt S σ x program bl e ks ebl kbl ρ)
      (fun m m' ↦ ∃ σ' F, ProveExecutionEnd C rt S σ σ' F x program e ks ebl kbl ρ m m' ∧ HoldEnd H σ' m'.dmem)

/-- **It gives the plain contract at the runtime that holds `H`.** -/
theorem ProveExecutionHeld.spec (h : ProveExecutionHeld H PR C XR rt S x) :
    ProveExecutionFreedSpec PR C XR (rt.hold H) S x := by
  rintro σ program bl e ks ebl kbl ρ hrun m ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩, hO⟩
  obtain ⟨r, rfl, hr, hF⟩ := h1.unhold
  obtain ⟨hc, hL⟩ := h12.unhold
  have hblk : ∀ b ∈ ebl ++ kbl, b ∈ r.live ∧ b ∉ H.L := fun b hb ↦
    mem_hold.mp (h6 b (by rw [List.append_assoc]; exact List.mem_append_right _ hb))
  refine (h r program bl e ks ebl kbl ρ hrun m
    ⟨⟨⟨hr, h2, h3, h4, h5, fun b hb ↦ (mem_hold.mp (h6 b hb)).1, h7, h8, h9, h10, h11, hc⟩, hO⟩, hF, hL,
      fun b hb ↦ (mem_hold.mp (h6 b hb)).2⟩).mono
    fun _ hs ↦ hs.imp_left fun ⟨a, b, σ', F, ⟨hp, hsub, hown, e1, e2, e3, rbl, e4, e5, e6, e7⟩, hl⟩ ↦
      ⟨a, b, σ'.hold H, F, RtPostRel.hold hp hF (fun q hq hx ↦ ?_) hl, hsub, fun p ho ↦ ?_, e1, fun q hq i hi ho ↦ ?_,
        fun b hb h0 hn ↦ mem_hold.mpr ⟨e3 b (mem_hold.mp hb).1 h0 hn, (mem_hold.mp hb).2⟩, rbl, e4, e5,
        fun b hb ↦ ?_, e7⟩
  · rcases hx with hx | hx | hx | ⟨b, hb, hx⟩
    · exact hL.range (b := (reg m .rdi, 296)) (by simp) q hq hx
    · exact hL.range (b := (reg m .rdx, 296)) (by simp) q hq hx
    · exact hL.range (b := (reg m .rcx, 24)) (by simp) q hq hx
    · exact hF.not_live (hblk b hb).1 (hblk b hb).2 hq hx
  · exact ho.elim (fun ho ↦ (hown p ho).imp_left .inl) fun ho ↦ .inl (.inr ho)
  · refine ho.elim (e2 q hq i hi) (hL q ?_ i hi)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
    rcases hq with rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (.inr (.inl rfl))
    · exact .inr (.inr (.inr (.inl rfl)))
  · obtain ⟨f1, f2, f3⟩ := e6 b hb
    refine ⟨f1, mem_hold.mpr ⟨f2, fun hbL ↦ ?_⟩, f3.imp_right fun f i hi ↦ (f i hi).imp_left .inl⟩
    rcases f3 with ⟨f3, -⟩ | f3
    · exact (hblk b f3).2 hbL
    · obtain ⟨g1, g2⟩ := (hF.hid b hbL).2.2 0 f1
      rcases f3 0 f1 with ho | ho | ⟨b', hb', hin⟩
      · exact hF.own _ g1 g2 ho
      · exact isNone_not_some ho (hF.isSome g1 g2)
      · exact hF.not_live (hblk b' (hsub b' hb')).1 (hblk b' (hsub b' hb')).2 g1 hin

/-- `CpuProvePostM` with its state `σ'` named. -/
def CpuProveEnd (C : Callees (EntryTypes Trace Block)) (rt : Runtime) (S : Nat) (σ σ' : RtState) (x : Input)
    (program : ProverAsm.Model.Shim.Program) (ρ : Nat) (m m' : MachineData) : Prop :=
  let res := reg m .rdi
  RtPostW rt S σ σ' (InRange res 296) m m' ∧ m'.df = false ∧ KeepsLivePos σ σ' ∧
    CpuProvePost C x program ρ res σ m σ' m'.dmem

/-- **`cpu::prove`'s entry for a call that holds `H`**: `CpuProvePre`, `HeldAt`, the held bytes off the call's objects,
and no hidden block one of the program's or of the witness's. -/
def CpuProveHeldPre (H : HoldSet) (PR : ProgramRepr) (rt : Runtime) (S : Nat) (σ : RtState) (x : Input)
    (program : ProverAsm.Model.Shim.Program) (bl : List HeapBlock) (ρ : Nat) (m : MachineData) : Prop :=
  CpuProvePre PR rt S σ x program bl ρ m ∧ HeldAt H S σ m ∧
    OffObjs H.F [(reg m .rdi, 296), (reg m .rsi, 216), (reg m .r8, 48)] ∧ (∀ b ∈ bl, b ∉ H.L) ∧
    ∃ wbl, WitnessIn PR m.dmem (reg m .rdx).toNat program.decoded.witness wbl ∧
      ∀ b ∈ wbl, (b ∈ σ.live ∧ b ∉ H.L) ∧ ∀ i < b.2, ¬ scratchRet m S (b.1 + BitVec.ofNat 64 i)

/-- **`cpu::prove`'s contract for a call that holds the bytes `F`**: `CpuProveSpec`, whose entry has also `HeldAt`, with
the bytes `F` off the call's objects and the hidden blocks none of the program's. They are held at the return. -/
def CpuProveHeld (H : HoldSet) (PR : ProgramRepr) (C : Callees (EntryTypes Trace Block))
    (rt : Runtime) (S : Nat) (x : Input) : Prop :=
  ∀ σ program bl ρ, StartProgram x program →
    SpecOrAlloc (Kraken.label! cpuProveLabel)
      (CpuProveHeldPre H PR rt S σ x program bl ρ)
      (fun m m' ↦ ∃ σ', CpuProveEnd C rt S σ σ' x program ρ m m' ∧ Held H σ' m'.dmem)

/-- **The plain contract at the runtime that holds `H` gives it.** -/
theorem CpuProveHeld.of_spec (h : CpuProveSpec PR C (rt.hold H) S x) : CpuProveHeld H PR C rt S x := by
  rintro σ program bl ρ hsp m ⟨⟨h1, h2, h3, h4, h5, h6, -, h8, h9, h10, h11, h12⟩, hF, hL, hv, wbl, h7, hw⟩
  refine (h (σ.hold H) program bl ρ hsp m
    ⟨h1.hold hF, h2, h3, fun b hb ↦ mem_hold.mpr ⟨h4 b hb, hv b hb⟩, h5, h6,
      ⟨wbl, h7, fun b hb ↦ ⟨mem_hold.mpr (hw b hb).1, (hw b hb).2⟩⟩, h8, h9, h10, h11.hold hL, h12⟩).mono
    fun _ hs ↦ hs.imp_left fun ⟨a, b, σ', hp, e1, e2, bl', e3, e4⟩ ↦ ?_
  obtain ⟨r, rfl, hp, hH⟩ := hp.unhold hF
  refine ⟨a, b, r, ⟨hp, e1, fun b hb h0 ↦ ?_, bl', e3, owned_unhold e4 hH⟩, hH⟩
  by_cases hbL : b ∈ H.L
  · exact (hH.hid b hbL).1
  · exact (mem_hold.mp (e2 b (mem_hold.mpr ⟨hb, hbL⟩) h0)).1

/-- **`cpu::prove`'s contract at the runtime that holds `H`** (`cpu_prove_freed_spec`), from a contract of
`prove_execution` that may use `HeldAt` at its entry. The premise on `execute_with` is its contract at `rt.hold H`. -/
theorem cpu_prove_hold {k : Nat} (hp : Placed ProverX64V3Clmul.Prove.CpuProve.code k)
    (hex : ExecuteWithSpec PR C XR (rt.hold H) Sc x) (hpe : ProveExecutionHeld H PR C XR rt Sc x)
    (hmc : MemcpySpec Sc) (hfree : FreeSpec rt Sc) (hS : Sc + 1024 ≤ S) : CpuProveSpec PR C (rt.hold H) S x :=
  CpuProve.cpu_prove_freed_spec hp hex hpe.spec hmc hfree.hold hS

/-- **From `cpu::prove`'s entry to `prove_execution`'s, and to its return, the bytes `F` are held.** -/
theorem cpu_prove_held {k : Nat} (hp : Placed ProverX64V3Clmul.Prove.CpuProve.code k)
    (hex : ExecuteWithSpec PR C XR (rt.hold H) Sc x) (hpe : ProveExecutionHeld H PR C XR rt Sc x)
    (hmc : MemcpySpec Sc) (hfree : FreeSpec rt Sc) (hS : Sc + 1024 ≤ S) : CpuProveHeld H PR C rt S x :=
  .of_spec (cpu_prove_hold hp hex hpe hmc hfree hS)

end

end

#guard_axioms ProveExecutionHeld.spec
#guard_axioms CpuProveHeld.of_spec
#guard_axioms cpu_prove_held

end ProverAsm.Contract.Prove
