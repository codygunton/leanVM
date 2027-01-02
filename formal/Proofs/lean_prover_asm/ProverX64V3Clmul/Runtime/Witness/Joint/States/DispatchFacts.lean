import ProverX64V3Clmul.Runtime.Witness.Joint.States.LowStack
import ProverX64V3Clmul.Runtime.Witness.Joint.States.KeccakTwo.Mem
import ProverAsm.Heavy

/-!
# A dispatch at the entry of a callee of `prove_execution`

`LowStack.lean` has the clauses on regions. Here is the memory that a dispatch shares with the workers, for the same states:

- `At.dispAt`, `At.there`: the dispatch's shared memory (`DispAt`) and the pool ready for it (`Disp.There`);
- `At.sharedAt`: where its bytes are. So none is in an argument (`outShared`), on the callee's stack (`stackShared`) or in an object of the image with a label of its own (`winShared`);
- `At.fixWrite`: a dispatch writes no byte of the image's fixed objects.
-/

namespace ProverAsm.Witness.LowStack

open NativeRustcX64 LeanVM.Parameters
open ProverAsm.Runtime hiding Disp
open ProverAsm.Runtime.LibcWitness.Two (End tbE pE wE)
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.EntryProve ProverAsm.Witness.ImageWindows
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Witness.Commit (Ent)
open ProverAsm.Witness.WarmProve (ThreadFacts scW cellW)
open ProverAsm.Witness.TwoState (Win win_low win_of0 win_of)
open ProverAsm.Witness.Grown hiding At
open ProverAsm.Witness.ColdFill (regs_low)
open ProverAsm.Witness.WriterStart (image_where)
open ProverAsm.Witness.States (holeLib)
open ProverAsm.Witness.KeccakTwo (readLabels vt_label fillConst_label)
open ProverX64V3Clmul.Mle.FillTab (mleDisp DispAt Disp vtLabel vtSlot DispParts fillConst_of_tables constMem_tables vtMem_fillEq)

set_option maxRecDepth 100000

theorem fill_slots : ∀ v ∈ fillEqVtables, (v.1, vtableCall, v.2) ∈ proveImageAll.slots ∧ (v.1, vtableCall + 8) ∈ proveImageAll.reads := by decide +kernel
theorem ood_len : ∀ t ∈ oodTables, 0 < t.2.length := by decide +kernel

/-- The read-only data of a dispatch. -/
abbrev roD [Kraken.Labels] : List (BitVec 64 × Nat) := tableRegions oodTables ++ vtableRegions (dispatchVtables fillEqVtables) ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel]

theorem fix_d [Kraken.Labels] : ∀ r ∈ roD, Fix r := fun r hr ↦ by
  rcases List.mem_append.1 hr with hr | hr
  · rcases List.mem_append.1 hr with hr | hr
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hr
      exact ⟨ood_len t ht, table_fixed (oodTables_mem ht)⟩
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hp
      exact ⟨Nat.succ_pos _, read_fixed (l := (v.1, vtableCall + 8)) (fill_slots v hv).2⟩
  · obtain rfl := List.mem_singleton.1 hr
    exact ⟨Nat.succ_pos _, tls_fixed oodIndex_mem.1⟩

section
variable [Host] [End] {G C : Label → Nat} {S : Nat} {q : BitVec 64} {σ : RtState} {d : DataMem} {ns : List Nat} {es : List Ent} {M m : MachineData} {r : BitVec 64 × Nat}

/-- The dispatch of the pool of two threads. -/
abbrev dispL (C : Label → Nat) (σ : RtState) : Disp := mleDisp 2 pE wE cellW (scW C) (held σ).thr

variable (h : At G C S σ d ns es M m)
include h

theorem At.parts : DispParts holeLib S (held σ) 2 pE wE cellW (scW C) [itR] roD roD m := by
  have kinds : ∀ x ∈ [itR] ++ roD, Out ns x ∨ x = itR ∨ (Fix x ∧ x ∈ roD) := fun x hx ↦
    (List.mem_append.1 hx).elim (fun hx ↦ .inr (.inl (List.mem_singleton.1 hx))) fun hx ↦ .inr (.inr ⟨fix_d x hx, hx⟩)
  have idx := h.base.index oodIndex_mem.1
  have tls : (addrOf inTaskTlsIndexLabel, 16) ∈ roD := List.mem_append_right _ (List.mem_singleton.2 rfl)
  have vt : (addrOf vtLabel, vtableCall + 8) ∈ roD := List.mem_append_left _ (List.mem_append_right _ vtMem_fillEq)
  have ct : (addrOf fillConst, 32) ∈ roD := List.mem_append_left _ (List.mem_append_left _ constMem_tables)
  rw [← h.dmem] at idx
  exact {
    rt := h.rt
    ready := by rw [h.dmem]; exact h.base.ready
    regions := h.regionsRo (rs := []) (fun _ hx ↦ absurd hx List.not_mem_nil) List.Pairwise.nil fix_d
    scratchPre := h.scratch fun x hx ↦ (kinds x hx).imp_right (Or.imp_right (·.1))
    shared := h.shared kinds
    rodata := by rw [h.dmem]; exact h.base.rodata fun x hx ↦ .inl (fix_d x hx).2
    offStack := h.regsOff
    panicNw := (h.panic (L := []) fun _ hx ↦ absurd hx List.not_mem_nil).1.1
    inTask := by rw [h.dmem]; exact h.base.inTask
    itMem := List.mem_singleton_self _
    tlsMem := ⟨tls, tls⟩
    tlsWord := idx.2.2
    tlsMapped := idx.1
    vtMem := ⟨vt, vt⟩
    vt := by rw [h.dmem]; exact h.base.vtables (vs := fillEqVtables) (fun v hv ↦ ⟨(fill_slots v hv).1, read_fixed (l := (v.1, vtableCall + 8)) (fill_slots v hv).2⟩) (vtLabel, fillTrampoline) List.mem_cons_self
    constMem := ⟨ct, ct⟩
    const := fillConst_of_tables (h.tables fun t ht ↦ ⟨oodTables_mem ht, ood_len t ht⟩) }

/-- **The dispatch's shared memory.** -/
theorem At.dispAt : DispAt (dispL C σ) (held σ) (scW C).lines m.dmem := h.parts.dispAt

/-- **The pool is ready for the dispatch.** -/
theorem At.there : (dispL C σ).There (held σ) (scW C).lines m.dmem := h.parts.there (Nat.le_refl 2)

omit h in
/-- **Where a byte is that a dispatch writes.** -/
theorem writeAt (hq : (dispL C σ).W (scW C).lines m.dmem q) : (DispatchReads pE wE 2 cellW m.dmem q ∨ WorkerMem (held σ) wE 2 tbE m.dmem q) ∨ InRange itR.1 itR.2 q ∨ InRegions ((scW C).regions 2) q := by
  rcases hq with ⟨h2, hq | hq⟩ | hq | ⟨i, hi, hq⟩
  · exact .inl (.inl (.inl hq))
  · exact .inl (.inr (ProverX64V3Clmul.Mle.FillTab.Disp.late_work h2 hq))
  · rw [ProverX64V3Clmul.Mle.FillTab.mleDisp_it] at hq
    exact .inr (.inl hq)
  · exact .inr (.inr ⟨_, List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_cons_of_mem _ List.mem_cons_self⟩, hq⟩)

/-- **Where a byte is that a dispatch shares with the workers.** -/
theorem At.sharedAt (hq : (dispL C σ).Shared (scW C).lines m.dmem q) :
    (DispatchReads pE wE 2 cellW m.dmem q ∨ WorkerMem (held σ) wE 2 tbE m.dmem q) ∨ InRange itR.1 itR.2 q ∨ InRegions ((scW C).regions 2) q ∨ q.toNat < 4744 ∨ ∃ l ∈ readLabels, Win l q := by
  have hF := h.base.hF
  have it : InRange (dispL C σ).it 1 q → InRange itR.1 itR.2 q := fun hq ↦ by rwa [ProverX64V3Clmul.Mle.FillTab.mleDisp_it] at hq
  rcases hq with hq | (hq | hq | hq) | hq | ⟨i, hi, hq⟩ | hq | hq | hq | ⟨-, hq⟩
  · exact (writeAt hq).imp_right (Or.imp_right .inl)
  · rcases hq with hq | hq | hq
    · exact .inl (.inl (.inr (.inl hq)))
    · exact .inl (.inl (.inr (.inr (.inl hq))))
    · exact .inl (.inl (.inr (.inr (.inr (.inr hq)))))
  · exact .inr (.inl (it hq))
  · exact .inl (.inl (.inr (.inr (.inr (.inl hq)))))
  · exact .inr (.inr (.inr (.inr ⟨_, List.mem_append_right _ List.mem_cons_self, win_of0 hF (TwoState.tls_label oodIndex_mem.1) (n := 16) (by decide) hq⟩)))
  · exact .inr (.inr (.inl ⟨_, List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_cons_self⟩, hq⟩))
  · exact .inr (.inr (.inr (.inr ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self), win_of hF vt_label (by decide) hq⟩)))
  · exact .inr (.inr (.inr (.inr ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)), win_of0 hF fillConst_label (by decide) hq⟩)))
  · exact .inl (.inr hq)
  · exact .inr (.inr (.inr ((TwoState.ro_at hF hq).imp id fun ⟨l, hl, h⟩ ↦ ⟨l, List.mem_append_left _ hl, h⟩)))

/-- A byte of the callers' frames or of the heap, off what the dispatch names. -/
theorem At.highShared (hn : (0x100000 ≤ q.toNat ∧ q.toNat < 0x400000) ∨ (0x10100760 ≤ q.toNat ∧ q.toNat < 0x1fffff00)) (h1 : ¬ (DispatchReads pE wE 2 cellW m.dmem q ∨ WorkerMem (held σ) wE 2 tbE m.dmem q)) :
    ¬ (dispL C σ).Shared (scW C).lines m.dmem q := fun hq ↦ by
  rcases h.sharedAt hq with hq | hq | hq | hq | ⟨l, -, hq⟩
  · exact h1 hq
  · have hq : InRange (tbP + addrOf inTaskDtpoffLabel) 1 q := by rw [WarmProve.tb_eq]; exact hq
    have := WriterStart.task_at h.base.hF hq
    omega
  · have := regs_low h.base.hT hq
    omega
  · omega
  · have := win_low h.base.hF hq
    omega

/-- No byte of an argument is shared. -/
theorem At.outShared (hr : Out ns r) (hq : InRange r.1 r.2 q) : ¬ (dispL C σ).Shared (scW C).lines m.dmem q := by
  obtain ⟨R, hR, hx⟩ := h.outByte hr hq
  exact h.highShared (h.base.args.byte hR hx) (by rw [h.dmem]; exact (h.base.arg_ok hR hx).work)

/-- No byte of the callee's stack is shared. -/
theorem At.stackShared (hq : scratchRet m S q) : ¬ (dispL C σ).Shared (scW C).lines m.dmem q := by
  have h1 := h.stackAt hq
  unfold Far at h1
  exact h.highShared (by omega) fun hx ↦ h.stackAt hq (h.workAt hx)

/-- No byte of an object of the image is shared, if its label is none of the dispatch's. -/
theorem At.winShared {l : Label} (hl : l ∉ readLabels) (hr : r ∈ proveImageAll.fixed) (hq : InRange r.1 r.2 q) (hw : Win l q) : ¬ (dispL C σ).Shared (scW C).lines m.dmem q := fun hx ↦ by
  have o := h.base.fix_ok hr hq
  have h1 := win_low h.base.hF hw
  rcases h.sharedAt hx with hx | hx | hx | hx | ⟨l', hl', hx⟩
  · rw [h.dmem] at hx
    exact o.work hx
  · have hx : InRange (tbP + addrOf inTaskDtpoffLabel) 1 q := by rw [WarmProve.tb_eq]; exact hx
    have := WriterStart.task_at h.base.hF hx
    omega
  · exact o.regs hx
  · omega
  · exact hl (TwoState.win_one hw hx ▸ hl')

/-- **A dispatch writes no byte of the image's fixed objects.** -/
theorem At.fixWrite (hr : r ∈ proveImageAll.fixed) (hq : InRange r.1 r.2 q) : ¬ (dispL C σ).W (scW C).lines m.dmem q := fun hx ↦ by
  have o := h.base.fix_ok hr hq
  have h1 := image_where h.base.hF (List.mem_append_left _ hr) hq
  rcases writeAt hx with hx | hx | hx
  · rw [h.dmem] at hx
    exact o.work hx
  · have hx : InRange (tbP + addrOf inTaskDtpoffLabel) 1 q := by rw [WarmProve.tb_eq]; exact hx
    have := WriterStart.task_at h.base.hF hx
    omega
  · exact o.regs hx

end

#guard_axioms At.dispAt
#guard_axioms At.there
#guard_axioms At.winShared

end ProverAsm.Witness.LowStack
