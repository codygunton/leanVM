module

public import ProverAsm.Contract.Prove.WarmStart
public import ProverAsm.Contract.Prove.WarmFacts
public import ProverAsm.Contract.Prove.LeftHeld
import ProverAsm.Heavy

/-!
# What the build reads and the layout's blocks at 118, against the warm set

Three clauses of `WarmStart` at directive 118 of `prove_execution`, from the premises of its entry
(`ProveExecutionHeldPre` with the warm set) and the state at 118 (`At118At`):

- `At118At.reads_image`: what the build reads is off the bytes of the image that the call holds (`readsOff`);
- `At118At.tables_reads`: it is off the buffers of `TABLES`;
- `At118At.layout_old`: the layout's blocks are off each block that was live at the entry, so off the blocks that the
build frees, the trace's and, by `At118At.tables_live`, the buffers of `TABLES`.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open ProverAsm.Model.End.Repr (CallShape callRepr)
open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Layout
open ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 (GPowTablesAt gPowBlocks gPowTablesLabel)
open ProverAsm.Contract.Bus.LayoutDrop (layoutBlocks)
open ProverAsm.Model.End (HeapBlock)
open ProverX64V3Clmul.Shim.ProveExec (hF HeadRepr)

public section

variable {cold : Option Nat}
variable [Host] {Trace Block : Type} {XR : ExecRepr Trace Block} {rt : Runtime} {S T n unit cap off : Nat}
  {σ₀ σ σ1 : RtState} {pool wp cell tb buf : BitVec 64} {R : BitVec 64 → Prop} {sc : Scratches}
  {m₀ mx d m1 : MachineData} {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program}
  {bl ebl kbl : List HeapBlock} {e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes Trace Block)}
  {ks : ProverAsm.Model.Orch.Blocks} {ρ : Nat} {q : BitVec 64}

local notation "Hw" => warmHold σ₀ tb T pool wp sc m₀.dmem

theorem WarmBaseAt.list_flat (W : WarmBaseAt cold σ₀ m₀ tb off n unit R buf cap T pool wp cell sc)
    (h : InRegions (warmList tb) q) : WarmFlat tb T sc q := by
  obtain ⟨r, hr, hq⟩ := h
  rcases List.mem_append.mp hr with hr | hr
  · rcases List.mem_append.mp hr with hr | hr
    · exact .inl ⟨r, hr, hq⟩
    · exact .inr (.inl ⟨r, hr, hq⟩)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact .inr (.inr (.inl hq))
    · refine .inr (.inr (.inr ⟨0, W.pos, .inr (.inl ?_)⟩))
      rw [W.tbs]
      exact hq

/-- **What the build reads is off the image's bytes that the call holds.** -/
theorem At118At.reads_image [CallShape] (W : WarmBaseAt cold σ₀ m₀ tb off n unit R buf cap T pool wp cell sc)
    (h1 : At118At cold rt Hw m₀ (S + 8) σ T pool wp cell tb sc mx d σ1 m1) (hX : HeadRepr XR)
    (h : ProveExecutionHeldPre Hw callRepr XR rt (S + hF.P + 8) σ x program bl e ks ebl kbl ρ mx) :
    RegionsApart (warmList tb) (buildReads proveBuildLoc m1) := fun _ hq hx ↦
  h1.reads_off hX h hx (.inr (.inl (W.list_flat hq)))

/-- The buffers of `TABLES` are where they were in the warm state. -/
theorem At118At.tables_same (h1 : At118At cold rt Hw m₀ (S + 8) σ T pool wp cell tb sc mx d σ1 m1) :
    gPowBlocks m1.dmem = gPowBlocks m₀.dmem := gPowBlocks_same fun _ hi ↦
  h1.held.same _ (.inr (.inl (warm_static (l := (gPowTablesLabel, 56)) (by simp [warmStatics]) (Nat.le_refl _)
    (inRange_offset hi))))

/-- **What the build reads is off the buffers of `TABLES`.** -/
theorem At118At.tables_reads [CallShape] (hT : GPowTablesAt σ₀ m₀.dmem)
    (h1 : At118At cold rt Hw m₀ (S + 8) σ T pool wp cell tb sc mx d σ1 m1) (hX : HeadRepr XR)
    (h : ProveExecutionHeldPre Hw callRepr XR rt (S + hF.P + 8) σ x program bl e ks ebl kbl ρ mx) :
    RegionsApart (gPowBlocks m1.dmem) (buildReads proveBuildLoc m1) := fun q ⟨b, hb, hq⟩ hx ↦ by
  rw [h1.tables_same] at hb
  exact h1.reads_off hX h hx (.inr (.inr ⟨b, gPow_live hT hb, .inr (.inr hb), hq⟩))

/-- The buffers of `TABLES` at 118 were live at the entry. -/
theorem At118At.tables_live [CallShape] (hT : GPowTablesAt σ₀ m₀.dmem)
    (h1 : At118At cold rt Hw m₀ (S + 8) σ T pool wp cell tb sc mx d σ1 m1)
    (h : ProveExecutionHeldPre Hw callRepr XR rt (S + hF.P + 8) σ x program bl e ks ebl kbl ρ mx) :
    ∀ b ∈ gPowBlocks m1.dmem, b ∈ σ.live := fun b hb ↦ by
  rw [h1.tables_same] at hb
  exact (h.2.1.hid b (mem_warm.mpr ⟨gPow_live hT hb, .inr (.inr hb)⟩)).1

/-- **The layout's blocks are off each block that was live at the entry.** -/
theorem At118At.layout_old {H : HoldSet} {me : MachineData}
    (h1 : At118At cold rt H me (S + 8) σ T pool wp cell tb sc mx d σ1 m1) {old : List (BitVec 64 × Nat)}
    (hold : ∀ b ∈ old, b ∈ σ.live) :
    RegionsApart (layoutBlocks (proveLayoutOfLoc.layoutRs d) m1.dmem (proveBuildLoc.layout m1)) old := by
  obtain ⟨bs, hfr, -, -, -, -, -, -, hfresh, hleft, -⟩ := h1.layout
  obtain ⟨hr1, hat1, hkl, -⟩ := hfr
  have ha : proveBuildLoc.layout m1 = proveLayoutOfLoc.layout d := by
    show frameAt m1 2432 = frameAt d 2432
    unfold frameAt
    rw [hr1]
  rw [ha, ← (hleft.layout m1.dmem fun _ _ ↦ rfl).2]
  rintro q ⟨b, hb, hq⟩ ⟨b', hb', hq'⟩
  obtain ⟨-, f1, f2⟩ := hfresh b hb
  have hl := hold b' hb'
  obtain rfl := live_eq hat1.2.1 f1 (hkl b' hl) hq hq'
  exact f2 hl

end

#guard_axioms At118At.reads_image
#guard_axioms At118At.tables_reads
#guard_axioms At118At.tables_live
#guard_axioms At118At.layout_old

end ProverAsm.Contract.Prove.EntryImage
