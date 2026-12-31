module

public import ProverX64V3Clmul.Execute.ExecOnce.SeedAtRunElems
public import ProverX64V3Clmul.Execute.ExecOnce.SeedOwn
public import ProverX64V3Clmul.Execute.ExecOnce.PublishThroughSecond
import ProverAsm.Contract.Prove.HoldShared
import ProverAsm.Heavy

/-!
# The blocks in which `execute_once` reads the witness (x86-64)

`execute_once`'s precondition says that some live blocks hold the witness. The statement's kit names the blocks that the elements' own words name (`elemsBlocks`), also a buffer that is allocated and holds nothing.

- `OwnElems`: at a call of `execute_once` these blocks are live, have no shared byte and are none of the lanes' buffer;
- **`witness_blocks`**: blocks in which the walk can read the witness, for each call: the elements' own where the call has `OwnElems`, and always among blocks that hold the witness;
- `CallerOwn`: what a caller of `cpu::prove` gives: the witness in memory for a list `Lw` of live blocks that has the elements' own (`owned Lw`);
- **`AtFirstOnce.elems`**: so the first call of `execute_once` has `OwnElems`.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open ProverAsm.Model.End.Repr (CallShape callRepr)
open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement (Input)
open ProverAsm.Statement.TranscriptTier (Region InRegions)
open ProverAsm.Model.End (HeapBlock elemsBlocks elemBlocks)
open ProverX64V3Clmul.Shim (WitnessIn CpuProvePreGot)
open ProverX64V3Clmul.Shim.CpuProve (AtWith)
open ProverX64V3Clmul.Shim.ExecuteWith (AtFirstOnce)

@[expose] public section

/-- **The blocks that the witness's elements name at a call of `execute_once` at `m`**, in the runtime's state `σ` with the shared memory `H`: live, with no shared byte, none of the lanes' buffer. -/
def OwnElems [Kraken.Labels] (σ : RtState) (H : BitVec 64 → Prop) (m : MachineData) (program : ProverAsm.Model.Shim.Program) : Prop :=
  ∀ b ∈ elemsBlocks m.dmem (reg m .rdx) 0 program.decoded.witness.length, b ∈ σ.live ∧ ¬ Meets H b ∧ b ∉ onceBuf m

/-- **What a caller of `cpu::prove` owns at the call at `m`**: the arguments with the witness in memory, where each block that an element names is in `Lw`; and the blocks `Lw` are live. -/
def CallerOwn [CallShape] [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (H : BitVec 64 → Prop) (x : Input) (program : ProverAsm.Model.Shim.Program) (bl : List HeapBlock) (ρ : Nat) (m : MachineData) (Lw : List HeapBlock) : Prop :=
  CpuProvePreGot (owned Lw) rt S σ x program bl ρ m ∧ InputsOff (owned Lw) H (fun _ ↦ False) S σ program bl m ∧ ∀ b ∈ Lw, b ∈ σ.live

end

public section

/-- The shared reads grow with the witness's blocks. -/
theorem eoReadsOf_mono [Kraken.Labels] {f : Call} {wb wb' pb : List Region} {q : BitVec 64} (h : ∀ b ∈ wb, b ∈ wb') (hq : eoReadsOf f wb pb q) : eoReadsOf f wb' pb q :=
  hq.imp_right (.imp_left fun ⟨b, hb, hin⟩ ↦ ⟨b, (List.mem_append.1 hb).elim (List.mem_append_left _) fun hb ↦ List.mem_append_right _ (h b hb), hin⟩)

variable [Host] {rt : Runtime} {S1 : Nat} {V : ExecVocab} {Z H : BitVec 64 → Prop} {σ0 σ : RtState} {m0 m : MachineData} {x : Input} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {seg : Bool}

/-- **Blocks in which the walk reads the witness**, at a call of `execute_once`: `wbl` are the elements' own where the call has them; they are among blocks that hold the witness; each is live and off the lanes' buffer; and the plan's walk finds the
columns in them, in each memory that differs from the call's on the shared memory only. -/
theorem witness_blocks [CallShape] (h : ExecuteOncePre V Z σ0 m0 callRepr rt S1 σ H x program bl seg m) :
    ∃ wbl : List Region, (OwnElems σ H m program → wbl = elemsBlocks m.dmem (reg m .rdx) 0 program.decoded.witness.length) ∧
      (∃ wb, WitnessIn callRepr m.dmem (reg m .rdx).toNat program.decoded.witness wb ∧ ∀ b ∈ wbl, b ∈ wb) ∧
      (∀ b ∈ wbl, b ∈ (view σ (HeldMem σ H) fun _ ↦ False).live ∧ b ∉ onceBuf m) ∧
      ∀ (V' : ExecVocab) (rt' : Runtime) (So : Nat) (w : DataMem), (∀ q, ¬ HeldMem σ H q → w.get? q = m.dmem.get? q) →
        WitSrc wbl w program.decoded.witness (witWe (onceCall V' rt' So σ (HeldMem σ H) program { m with dmem := w })) := by
  obtain ⟨wb, hw, hwb⟩ := h.witness
  have off_ : ∀ {b : HeapBlock}, b ∈ σ.live → ¬ Meets H b → ∀ {q}, InRange b.1 b.2 q → ¬ HeldMem σ H q := fun hl hm _ hx ↦ free_off h.rt.2.2.1 hl hm hx
  have live : ∀ {b : HeapBlock}, b ∈ σ.live → ¬ Meets H b → b ∈ (view σ (HeldMem σ H) fun _ ↦ False).live := fun hl hm ↦
    mem_view.2 ⟨hl, fun hx ↦ hm ((heldMem_held h.rt.2.2.1 hl).1 hx)⟩
  have hsame : ∀ {w : DataMem}, (∀ q, ¬ HeldMem σ H q → w.get? q = m.dmem.get? q) → ∀ b ∈ wb, ∀ j < b.2, w.get? (b.1 + BitVec.ofNat 64 j) = m.dmem.get? (b.1 + BitVec.ofNat 64 j) := fun keep b hm j hj ↦
    keep _ (off_ (hwb b hm).1 (hwb b hm).2.1 (inRange_offset hj))
  by_cases hel : OwnElems σ H m program
  swap
  · refine ⟨wb, fun h ↦ absurd h hel, ⟨wb, hw, fun _ h ↦ h⟩, fun b hb ↦ ⟨live (hwb b hb).1 (hwb b hb).2.1, (hwb b hb).2.2⟩, fun V' rt' So w keep ↦ ?_⟩
    exact witSrc_in (c := onceCall V' rt' So σ (HeldMem σ H) program { m with dmem := w }) (fun b hb ↦ (h.rt.2.2.1.2.2 b (hwb b hb).1).2.2.2.2.2)
      fun d' hd' ↦ hw d' fun b hb i hi ↦ (hd' b hb i hi).trans (hsame keep b hb i hi)
  -- the elements' own blocks
  have hn : (program.decoded.witness.map (·.1)).length = program.decoded.witness.length := List.length_map _
  refine ⟨_, fun _ ↦ rfl, ⟨wb ++ elemsBlocks m.dmem (reg m .rdx) 0 program.decoded.witness.length, fun d' hd' ↦ hw d' fun b hb ↦ hd' b (List.mem_append_left _ hb), fun _ ↦ List.mem_append_right _⟩,
    fun b hb ↦ ⟨live (hel b hb).1 (hel b hb).2.1, (hel b hb).2.2⟩, fun V' rt' So w keep ↦ ?_⟩
  have hlen : ∀ i < program.decoded.witness.length, ∀ b ∈ (reg m .rdx + BitVec.ofNat 64 (48 * i), 48) :: elemBlocks m.dmem (reg m .rdx + BitVec.ofNat 64 (48 * i)),
      ∀ j < b.2, w.get? (b.1 + BitVec.ofNat 64 j) = m.dmem.get? (b.1 + BitVec.ofNat 64 j) := fun i hi b hm j hj ↦ by
    rcases List.mem_cons.mp hm with rfl | hm
    · obtain ⟨c, hc, hx⟩ := witness_array hw hi hj
      exact keep _ (off_ (hwb c hc).1 (hwb c hc).2.1 hx)
    · obtain ⟨g1, g2, -⟩ := hel b (List.mem_flatMap.mpr ⟨i, List.mem_range'_1.mpr ⟨Nat.zero_le _, by omega⟩, hm⟩)
      exact keep _ (off_ g1 g2 (inRange_offset hj))
  have e := elems_same h.slice hlen
  rw [← e]
  exact hn ▸ witSrc_seed (c := onceCall V' rt' So σ (HeldMem σ H) program { m with dmem := w }) (fun b hm ↦ by
    have hm : b ∈ elemsBlocks w (reg m .rdx) 0 program.decoded.witness.length := hn ▸ hm
    exact (h.rt.2.2.1.2.2 b (hel b (e ▸ hm)).1).2.1) rfl (hw w (hsame keep))

/-- **The first call of `execute_once` in a call of `cpu::prove` has the elements' own blocks**, where the caller owns them. -/
theorem _root_.ProverX64V3Clmul.Shim.ExecuteWith.AtFirstOnce.elems [CallShape] {kp kw S Sc So ρ : Nat} {Lw : List HeapBlock} {w c : MachineState} {H0 : BitVec 64 → Prop} (hc : AtFirstOnce kw w.data c) (hw : AtWith kp m0 w) (hρ : 1 ≤ ρ ∧ ρ ≤ 4)
    (O : CallerOwn rt S σ0 H0 x program bl ρ m0 Lw) (hsh : SharedAt V S σ0 H0 [(reg m0 .rdi, 296), (reg m0 .rsi, 216), (reg m0 .r8, 48)] m0) (hu : HoleUnmapped m0.dmem)
    (hl : ∀ q, scratchRet m0 S q → ∀ b ∈ σ0.live, ¬ InRange b.1 b.2 q) (hSo : So + 672 ≤ Sc) (hS : Sc + 1024 ≤ S) : OwnElems σ0 H0 c.data program :=
  ((hc.own (Z := callMine S m0) (So := So) hw hρ O.1 hsh O.2.1 hu hl (fun _ ↦ .inl) (fun _ ↦ .inr) hSo hS).own O.2.2).2

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.witness_blocks
#guard_axioms ProverX64V3Clmul.Shim.ExecuteWith.AtFirstOnce.elems
