module

public import ProverX64V3Clmul.Execute.HeapBaseMiss

/-!
# `heap_base::<Mem>` meets `HeapSpec` (x86-64)

`heap_spec`: from `GPow::log_miss`'s contract, `heap_base::<Mem>` meets `HeapSpec`. The entry
(`entry_step`) reaches the index's probe (`lookup_step`); a key found returns its exponent with
the `GPow` unchanged (`found_post`), a miss calls `GPow::log_miss` (`miss_step`).
-/

namespace ProverX64V3Clmul.Execute.HeapBase

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Calib
open ProverAsm.Statement.TranscriptTier ProverAsm.Model.Hints ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.ExecuteMem2 ProverX64V3Clmul.Execute.Word
open ProverX64V3Clmul.KeccakGkr (Frame Frame.of_writes scratchRet_iff scratch_iff)

public section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {pp pg x : BitVec 64}
  {h : GPowHdr} {t : GPow} {tb : Option GPowHdr} {m0 : MachineData}

omit [Host] in
theorem log_of_found {t : GPow} {y : LeanVM.Parameters.K} {kk : Nat} (hf : t.index.find y = some kk)
    (hlt : kk < 2 ^ 28) : t.log y = (some kk, t) := by
  show t.logBelow y maxCells = _
  unfold GPow.logBelow GPow.lookup
  rw [hf]
  show ((some kk).filter (fun j ↦ decide (j < maxCells)), t) = _
  rw [Option.filter_some, show decide (kk < maxCells) = true from decide_eq_true hlt]
  rfl

omit [Host] in
theorem tableNew_self (tb : Option GPowHdr) : tableNew tb tb = [] := by
  cases tb <;> rfl

/-- **The key found**: `HeapPost` with the `GPow`, the runtime and the table unchanged. -/
theorem found_post (H : HeapPre rt S σ0 pp pg x h t tb m0) {d : DataMem} (P : Pushed m0 d)
    {kk : Nat} {st : MachineState} (F : Found m0 t x d kk st) :
    HeapPost rt S σ0 x h t tb m0 st.data := by
  have hT := H.T
  have htop := H.top
  have hT48 := H.T48
  have hsb := stackBelow_toNat (F := hbFrame) hT48
  have hsb8 : (stackBelow m0 hbFrame + 8#64).toNat = (rspOf m0).toNat - 40 := by
    rw [KeccakGkr.toNat_add_of_lt (i := 8) (by rw [hsb]; unfold hbFrame; omega), hsb]; unfold hbFrame; omega
  have hWf : ∀ p, InRange (stackBelow m0 hbFrame + 8#64) 40 p → scratchRet m0 (budget S) p := by
    intro p hp
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hsb8]; omega), hsb8] at hp
    rw [H.win]; simp only [budget, logMissFrame, hbFrame] at hp ⊢; omega
  have hWs : ∀ p, InRange (stackBelow m0 hbFrame + 8#64) 40 p → scratch m0 (budget S) p := by
    intro p hp
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hsb8]; omega), hsb8] at hp
    rw [scratch_iff hT]; simp only [budget, logMissFrame, hbFrame] at hp ⊢; omega
  have F1 : Frame rt σ0 σ0 (InRange (stackBelow m0 hbFrame + 8#64) 40) (fun _ ↦ False) m0
      { m0 with dmem := d } := Frame.of_writes H.rt P.kept P.same hWf
  have F2 := ProverX64V3Clmul.Hints.IndexNewProof.Frame.ext F1 F.kept F.same
    (fun p hp ↦ (H.out_off (inRange_48 H.outNW hp)).1)
    fun l hl i hi hin ↦ H.outGot l hl i hi (inRange_48 H.outNW hin)
  have hk : Kept m0.dmem st.data.dmem := F2.1
  have hag : ∀ p, ¬ InRange (stackBelow m0 hbFrame + 8#64) 40 p → ¬ InRange (reg m0 .rdi) 8 p →
      st.data.dmem.get? p = m0.dmem.get? p := fun p h1 h2 ↦ (F.same p h2).trans (P.same p h1)
  have hTo : ∀ p, TableMem tb p → ¬ scratchRet m0 (budget S) p :=
    ProverX64V3Clmul.Hints.FindProof.tableMem_off_stack H.rt.1 H.table H.tableStack H.tableBlocks
  have hlog := log_of_found F.find F.lt
  dsimp only [HeapPost]
  rw [hlog]
  refine ⟨σ0, h, tb, kk, rfl, F.w0, F.w4, ⟨F.df, ?_, H.heap.2.2.2.1, ?_, ?_, .inl rfl, ?_,
    ⟨fun r hr ↦ H.constsOff r (List.mem_cons_of_mem _ hr),
      fun r hr ↦ H.heap.2.2.1.1 r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)),
      (List.pairwise_cons.1 (List.pairwise_cons.1 H.heap.2.2.1.2).2).2⟩⟩, ?_, fun _ ↦ rfl,
    fun p hp ↦ .inl hp⟩
  · refine ProverX64V3Clmul.Hints.IndexNewProof.rtPost_of_frame F.saved
      (F2.mono (fun _ h ↦ h) fun _ h ↦ h.elim) fun p hp ↦ ?_
    rcases hp with hp | hp
    · exact .inl (hWs p hp)
    · exact .inr (.inr (.inr (.inr (.inr (.inl hp)))))
  · refine GPowAt.of_agree (H.gpow_at P) fun p hp ↦ F.same p fun hin ↦ ?_
    obtain ⟨-, -, hg, hbl, -⟩ := H.out_off (inRange_48 H.outNW hin)
    rcases hp with hp | hp
    · exact hg hp
    · exact hbl hp
  · intro b
    rw [tableNew_self, List.append_nil]
    constructor
    · intro hb
      by_cases hm : b ∈ h.blocks t
      · exact .inr hm
      · exact .inl ⟨hb, hm⟩
    · rintro (⟨hb, -⟩ | hb)
      · exact hb
      · exact (H.heap.1 b hb).1
  · intro b hb
    rw [tableNew_self] at hb
    exact absurd hb List.not_mem_nil
  · refine DlogTableAt.of_agree H.table hk fun p hp ↦ hag p (fun hin ↦ hTo p hp (hWf p hin)) ?_
    exact fun hin ↦ (H.out_off (inRange_48 H.outNW hin)).2.2.2.2 hp

/-- **`heap_base::<Mem>` meets `HeapSpec`**, given `GPow::log_miss`'s contract. -/
theorem heap_spec (hp : Placed code k) (hlm : LogMissSpec rt S) : HeapSpec rt S := by
  intro σ pp pg x h t tb m H
  rw [hp.label entry_at, heap_entry_zero]
  refine Eventually.bind (entry_step hp H) fun st ⟨hpc, d, P, B⟩ ↦ ?_
  refine Eventually.bind (lookup_step hp H P hpc B) fun st' hst ↦ ?_
  rcases hst with ⟨kk, F⟩ | M
  · exact .done _ (.inl ⟨F.pc, F.rsp, found_post H P F⟩)
  · exact miss_step hp H hlm P M

/-- info: 'ProverX64V3Clmul.Execute.HeapBase.heap_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms heap_spec

end

end ProverX64V3Clmul.Execute.HeapBase
