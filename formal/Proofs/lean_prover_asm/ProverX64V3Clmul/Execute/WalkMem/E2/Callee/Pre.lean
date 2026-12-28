module

public import ProverX64V3Clmul.Execute.WalkMem.E2.Callee.Regions

/-!
# A call on the `Mem`'s g-power table: the table's precondition (x86-64)

From a call on the `Mem` at `ma` (`MemCallPre`, stack `n`), the g-power table at `ma + 48` as the
`GPow` callees' contracts ask it: `MemCallPre.gpowHeap` (the table and its blocks, `HeapOk`, apart
from the constants and from `TABLE`), `MemCallPre.gpowPre` (`GPowPre`, RDI the table) and
`MemCallPre.logMissPre` (`LogMissSpec`'s precondition).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2.Callee

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk (inRange_of_off)
open ProverAsm.Model.Execute (Mem)
open ProverAsm.Model.Hints (GPow)

public section

variable [Kraken.Labels] {rt : Runtime} {n : Nat} {σ : RtState} {ma : BitVec 64} {hm : MemHdrs}
  {x : Mem GPow} {tb : Option GPowHdr} {m : MachineData}

/-- **The g-power table in a call on the `Mem`**: its 648 bytes and its blocks as a `GPow` call
asks them (`HeapOk`), apart from the module's constants and from `TABLE` and its blocks. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.MemCallPre.gpowHeap (P : MemCallPre rt n σ ma hm x tb m) :
    HeapOk σ m n (gpowReg ma) (hm.gh.blocks x.g) ∧
      ConstsOff (gpowReg ma :: hm.gh.blocks x.g) ∧ OffTable tb (gpowReg ma :: hm.gh.blocks x.g) := by
  have H := P.held
  have hnwM : NoWrap ma memBytes := (show NoWrap ma memBytes from H.disj.1 _ List.mem_cons_self)
  have hB : ∀ {b}, b ∈ hm.gh.blocks x.g → b ∈ memRegions ma hm x := fun hb ↦
    List.mem_cons_of_mem _ (mem_blocks_gh hb)
  have hP : (hm.gh.blocks x.g).Pairwise fun a b : Region ↦ Apart a.1 a.2 b.1 b.2 :=
    (List.pairwise_append.1 (List.pairwise_cons.1 H.disj.2).2).2.1
  refine ⟨⟨fun b hb ↦ H.live b (mem_blocks_gh hb), E3.sub_mapped (o := 48) (n := gpowBytes) H.mapped (by decide),
    ⟨fun r hr ↦ ?_, ?_⟩, fun p ⟨r, hr, hp⟩ ↦ ?_, fun l hl i hi hin ↦
      H.got _ List.mem_cons_self l hl i hi (H.gpow_sub hin)⟩, fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · -- Each region does not wrap around.
    simp only [List.mem_cons] at hr
    rcases hr with rfl | rfl | hr
    · exact Calib.frame_noWrap P.rt.1
    · exact E3.sub_noWrap (o := 48) (n := gpowBytes) hnwM (by decide) (by decide)
    · exact H.disj.1 r (hB hr)
  · -- The stack, the table and its blocks, pairwise apart.
    refine List.Pairwise.cons (fun r hr ↦ ?_) (List.Pairwise.cons (fun b hb ↦ ?_) hP)
    · rcases List.mem_cons.1 hr with rfl | hr
      · exact (H.gpow_apart (P.stack _ List.mem_cons_self)).symm
      · exact (P.stack r (hB hr)).symm
    · exact H.gpow_apart (H.base_gh List.mem_cons_self b hb).symm
  · rw [List.mem_singleton] at hr
    subst hr
    exact H.notOwned p ⟨_, List.mem_cons_self, H.gpow_sub hp⟩
  · rcases List.mem_cons.1 hr with rfl | hr
    · obtain ⟨hl, hf, he⟩ := H.consts _ List.mem_cons_self
      exact ⟨fun l hl' ↦ (H.gpow_apart (hl l hl').symm).symm, (H.gpow_apart hf.symm).symm, (H.gpow_apart he.symm).symm⟩
    · exact H.consts r (hB hr)
  · rcases List.mem_cons.1 hr with rfl | hr
    · obtain ⟨hT, hTb⟩ := H.offTable _ List.mem_cons_self
      exact ⟨H.gpow_apart hT, fun g hg b hb ↦ H.gpow_apart (hTb g hg b hb)⟩
    · exact H.offTable r (hB hr)

/-- **`GPowPre` from a call on the `Mem`**, RDI the table. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.MemCallPre.gpowPre (P : MemCallPre rt n σ ma hm x tb m) (hdi : reg m .rdi = ma + 48#64) :
    GPowPre rt n σ hm.gh x.g m := by
  obtain ⟨hh, hc, -⟩ := P.gpowHeap
  rw [GPowPre, hdi]
  exact ⟨P.rt, P.df, P.align, P.consts, P.held.full.gpow, P.held.full.inv, hh, hc⟩

/-- **`GPow::log_miss`'s precondition from a call on the `Mem`**, RDI the table, RDX at most
`MAX_INDEX`. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.MemCallPre.logMissPre {S : Nat} (P : MemCallPre rt (S + logMissFrame) σ ma hm x tb m)
    (hdi : reg m .rdi = ma + 48#64) (hdx : (reg m .rdx).toNat ≤ ProverAsm.Model.Hints.maxIndex) :
    GPowPre rt (S + logMissFrame) σ hm.gh x.g m ∧
      (reg m .rdx).toNat ≤ ProverAsm.Model.Hints.maxIndex ∧
      DlogTableAt σ m.dmem tb ∧ TableOffStack m (S + logMissFrame) ∧ VtableAt m.dmem ∧
      VtableOffStack σ m (S + logMissFrame) ∧ ConstsOffTable ∧
      OffTable tb ((reg m .rdi, gpowBytes) :: hm.gh.blocks x.g) ∧
      TableBlocksOffStack tb m (S + logMissFrame) := by
  obtain ⟨-, -, ho⟩ := P.gpowHeap
  rw [hdi]
  exact ⟨P.gpowPre hdi, hdx, P.held.table, P.tableOff.1, P.vtable.1, P.vtable.2, P.constsOff, ho,
    P.tableOff.2⟩

end

end ProverX64V3Clmul.Execute.WalkMem.E2.Callee
