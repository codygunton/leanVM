module

public import ProverX64V3Clmul.Hints.DlogAll
public import ProverX64V3Clmul.Hints.ClaimTable
public import ProverX64V3Clmul.Execute.SegWalk.Callee.Dlog.Confined

/-!
# `bounded_dlog` on the segment's machine in a claim that shares `TABLE` (x86-64)

`bounded_dlog_E`: `BoundedDlogE` under a run in which `TABLE` is the cell `tableCell` (`TableRun … cellView`), from the code that the call
runs (`DlogPlaced`); `once_dlog_E`: under a claim's run `onceCfg tableCell`.

The table that the claim's memory shows (`DlogTableAt`) is the cell as the claim sees it (`TabAt cellView`), its blocks live; after the call the published
table's blocks are live again, whether this claim built it or another did.
-/

namespace ProverX64V3Clmul.Execute.SegWalk

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement (AtAllocFailure)
open ProverAsm.Statement.TranscriptTier (Region)
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Hints.DlogProof (dlogStack)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow babyTable)

public section

/-- **The table in the claim's memory is the cell as the claim sees it.** -/
theorem tabAt_cell [Kraken.Labels] {σ : RtState} {d : DataMem} {tb : Option GPowHdr} {Z : BitVec 64 → Prop} (h : DlogTableAt σ d tb) (hl : LiveApart σ d) (hg : GotSlots σ d)
    (hz : ∀ q, InWords σ.live q → ¬ Z q) :
    TabAt (cellView Z) σ d tb := by
  refine ⟨(TabAt.of_seq h hl).1, ?_⟩
  cases tb with
  | none =>
    exact ⟨h.1, fun h0 ↦ absurd (h.2.2.2.2.2.symm.trans h0.2) (by decide)⟩
  | some x =>
    have H := (TabAt.of_seq h hl).2
    exact ⟨⟨tableCell_built h hl, fun b hb ↦ hg.2.1 b (h.2.2.2.2.2.2.2.1 b hb).1,
      fun q ⟨b, hb, hq⟩ ↦ hz q ⟨b, (h.2.2.2.2.2.2.2.1 b hb).1, hq⟩⟩, H.map, H.word, H.gp, H.giant, H.blk, H.disj, H.coff⟩

variable [Host] {S : Nat}

omit [Host] in
private theorem stack_eq (S : Nat) : dlogStack S = S + 1584 := by
  simp only [dlogStack, Init.initStack, onceStack, closureFrame, onceFrame, initFrame, dlogFrame, Nat.add_assoc, Nat.reduceAdd]

/-- **`bounded_dlog` on the segment's machine under a run in which `TABLE` is a shared cell** (see the module's docstring), `1584` bytes of
stack for the call and the initialization, then `1584` and the runtime's for the table's closure. -/
theorem bounded_dlog_E {E : RunCfg} (P : DlogPlaced) (hE : E.Ok) (hS : E.rt.budget + 3168 ≤ S) {Z : BitVec 64 → Prop} (T : TableRun E (cellView Z) (S - 1584))
    (hz : ∀ σ d, RtAt E.rt σ d → ∀ q, InWords σ.live q → ¬ Z q) :
    BoundedDlogE E E.rt S := by
  obtain ⟨S, rfl⟩ : ∃ S', S = S' + 1584 := ⟨S - 1584, by omega⟩
  have hS' : E.rt.budget + 1584 ≤ S := by omega
  rw [Nat.add_sub_cancel] at T
  rw [← stack_eq]
  intro σ sa h s pg pgt ga n gh tb m ⟨⟨H, hok, hoT, hreg, hemp⟩, hI, hout⟩
  have O := H.toSegOn
  refine Eventually.monoR (dlog_run_all P hE hS' T σ tb m ⟨O.rt, O.df, H.align, O.consts, hok, fun q hq d ↦ hout d q hq, hoT, tabAt_cell O.held.table O.rt.2.2.1 O.rt.2.2.2.2.1 (hz _ _ ⟨O.rt.2.1, O.rt.2.2.1, O.rt.2.2.2.2.1⟩),
    O.tableOff.1, O.tableOff.2, O.vtable.1, O.vtable.2, O.constsOff,
    fun q hq d ↦ hq.elim (hI.consts d q) fun hq ↦ hI.pools d q ⟨_, List.mem_cons_self, hq⟩⟩ hI.stk) fun st hst ↦ ?_
  rcases hst with ⟨hpc, hrsp, hdf, σ', x, D⟩ | hstop
  · have A := D.tab
    have hgot : (cellView Z).got tb x = tableNew tb (some x) := by cases tb <;> rfl
    have hsw := A.swap
    have hha := A.handed
    rw [hgot] at hsw hha
    have htab : DlogTableAt σ' st.data.dmem (some x) := A.tab.to_seq fun b hb ↦ (hsw b).2 (by
      cases tb with
      | none => exact .inr hb
      | some g =>
        cases A.step rfl
        exact .inl ⟨(O.held.table.2.2.2.2.2.2.2.1 b hb).1, List.not_mem_nil⟩)
    exact .inl ⟨hpc, hrsp, O.post_of_table (hok.2.2.1.1 _ (List.mem_cons_of_mem _ List.mem_cons_self)) hreg hemp D.rt hdf D.own htab A.step hsw hha
      ⟨rfl, D.tag, D.val⟩ A.hole⟩
  · exact .inr (hE.stop st hstop.1 hstop.2)

/-- **`bounded_dlog` on the segment's machine in a claim's run** (`ClaimTable`). -/
theorem once_dlog_E {F : List Region} {rt : Runtime} {S0 : Nat} {tb : BitVec 64} {R W Z : BitVec 64 → Prop} {m0 : MachineData} {d0 : DataMem} (P : DlogPlaced)
    (h : ClaimTable F S0 R W Z m0 d0) (hS : rt.budget + 3168 ≤ S) :
    BoundedDlogE (onceCfg (tableCellZ Z) F rt S0 tb R W m0) (onceCfg (tableCellZ Z) F rt S0 tb R W m0).rt S :=
  bounded_dlog_E P h.ok hS (h.run (by omega)) fun _ _ hi q hq hz ↦ GInv.base hi.1 q (.inr (.inr (.inr hz))) hq

/-- **`once_dlog_E` with the claim's stop set `P` named.** -/
theorem once_dlog_at {F : List Region} {rt : Runtime} {S0 : Nat} {tb : BitVec 64} {R W Z : BitVec 64 → Prop} {m0 : MachineData} {d0 : DataMem} (P : DlogPlaced)
    (h : ClaimTable F S0 R W Z m0 d0) (hS : rt.budget + 3168 ≤ S) {Stp : MachineState → Prop} (hP : ∀ st, ProverX64V3Clmul.Runtime.AllocAbort st → Stp st) :
    BoundedDlogE ({ onceCfg (tableCellZ Z) F rt S0 tb R W m0 with Stp := Stp } : RunCfg) (onceCfg (tableCellZ Z) F rt S0 tb R W m0).rt S :=
  bounded_dlog_E P (h.okAt hP) hS (h.runAt (by omega) Stp) fun _ _ hi q hq hz ↦ GInv.base hi.1 q (.inr (.inr (.inr hz))) hq

end

#guard_axioms bounded_dlog_E
#guard_axioms once_dlog_E
#guard_axioms once_dlog_at

end ProverX64V3Clmul.Execute.SegWalk
