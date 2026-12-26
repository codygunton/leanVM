module

public import ProverX64V3Clmul.Trace.Append.Publish

/-!
# `Rows::append`'s job on the pool, in `RowSet::append` (x86-64)

`table_drain`: from `drain`'s call (`PCall`) the pool's `drain` leaves the table's rows written (`AppendPost`); `table_drain_rt`: with the runtime after it (`DrainRt`).
-/

namespace ProverX64V3Clmul.Trace.Append

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.Execute.RowSetAppend

public section

section
variable [Host]

/-- **`drain`'s call for table `t`'s job** (`append_site_env`): under the pool's contract and the
trampoline's, from `drain`'s call (`PCall`) with the job's layout `L` (its environment at `F + 96`,
its `n` tasks) and its invariant in memory, the machine returns to `Tbl.pRet` with the table's
rows written (`AppendPost`), or stops. -/
theorem table_drain (t : Tbl) {kp : Nat} {rt : Runtime} {Sd off : Nat} {cell : BitVec 64}
    (hd : DrainSpecRaceFree rt Sd cell off) {σ : RtState} {tbs : Nat → BitVec 64}
    {lines : Nat → BitVec 64 × Nat} {F it : BitVec 64} {n C : Nat} {dp p wp : BitVec 64} {T w0 Sw : Nat}
    {d0 : DataMem} {L : AppendLayout} (hc : Consecutive L.pos L.len)
    (hr : RowsApart t.kind L.chunkPtr (L.pos L.n) cell)
    (hjob : JobSpec rt Sd T tbs off (appendJob t.kind L.data t.vt L.n) cell (AppendInv t.kind L) (L.J t.kind)
      (fun _ _ ↦ True) (appendEff t.kind L.chunkPtr L.bytes L.pos L.len L.n) Eq (fun _ ↦ []))
    (hL : L.data = slot F 96) (hLn : L.n = n) {st : MachineState}
    (h : PCall t kp Sd rt σ F it cell n C dp p wp T w0 Sw d0 st) (hinv : AppendInv t.kind L st.data.dmem)
    (htls : TlsScratch σ T tbs off lines st.data.dmem)
    (hoff : ∀ q, L.J t.kind q ∨ scratchRet st.data (Sd + drainFrame) q → OffRt σ T tbs off lines q)
    (hJ : ∀ q, scratchRet st.data (Sd + drainFrame) q → ¬ L.J t.kind q)
    (hcg : CellsGot T tbs off) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = Host.addrOf (kp + t.pRet) ∧ reg st'.data .rsp = F ∧
      AppendPost t.kind L.chunkPtr L.bytes L.pos L.n Sd σ T lines st.data st'.data) ∨ AtStop st') st := by
  obtain ⟨hpc, hret, hrsp, -, hpre, hrt, -⟩ := h
  rw [← hL, ← hLn] at hpre
  have hs := append_site_env hd (σ := σ) (lines := lines) (w0 := w0) hc hr hjob hcg st.data
    ⟨hpre, hinv, hrt, htls, hoff, hJ⟩
  obtain ⟨d, pc⟩ := st
  simp only at hpc
  subst hpc
  refine hs.mono fun st' h' ↦ h'.imp_left fun ⟨h1, h2, h3⟩ ↦ ⟨h1.trans hret, ?_, h3⟩
  show rspOf st'.data = F
  rw [h2, show rspOf d = F - 8#64 from hrsp, BitVec.sub_add_cancel]

/-! ## `drain`'s call, keeping the runtime -/

/-- **A table's dispatch, with the runtime after it**: `append_site`'s rows (`AppendPost`), and the
runtime stepped (`DrainRt`: its state and the workers' scratches in place, the live blocks but the
scratch lines still live), for the calls after the dispatch. -/
theorem append_site_rt {rt : Runtime} {S off : Nat} {cell : BitVec 64}
    (hd : DrainSpecRaceFree rt S cell off) {σ : RtState} {tbs : Nat → BitVec 64}
    {lines : Nat → BitVec 64 × Nat}
    {T w0 n : Nat} {k : RowKind} {data vt : BitVec 64} {chunkPtr : Nat → BitVec 64}
    {bytes : Nat → Nat → UInt8} {pos len : Nat → Nat} (hc : Consecutive pos len)
    (hr : RowsApart k chunkPtr (pos n) cell) {Inv : DataMem → Prop} {J : BitVec 64 → Prop}
    (hinv : InvFrame Inv (appendW k chunkPtr pos len n))
    (hjob : JobSpec rt S T tbs off (appendJob k data vt n) cell Inv J (fun _ _ ↦ True)
      (appendEff k chunkPtr bytes pos len n) Eq (fun _ ↦ []))
    (hcg : CellsGot T tbs off) :
    SpecOrStop (Kraken.label! drainLabel)
      (fun m ↦ DrainPre S T (appendJob k data vt n) cell 0 w0 m ∧ Inv m.dmem ∧
        RtAt rt σ m.dmem ∧ TlsScratch σ T tbs off lines m.dmem ∧
        (∀ p, J p ∨ scratchRet m (S + drainFrame) p → OffRt σ T tbs off lines p) ∧
        ∀ p, scratchRet m (S + drainFrame) p → ¬ J p)
      (fun m m' ↦ AppendPost k chunkPtr bytes pos n S σ T lines m m' ∧ DrainRt rt T tbs off σ lines m m') := by
  have ht := (rows_taskRegions hr bytes).ranges hc.disjoint n
  have he := regions_commute ht
  intro m hP
  refine (hd T _ 0 w0 _ Eq _ _ _ _ _ _ _ _ _ σ tbs lines _ (fun _ ↦ True) (upToBlocks_eq _) (hjob.in (fun _ ↦ rfl) _)
    (fun _ _ _ ↦ rfl)
    (regions_confined ht) hinv (readyFrame_true _) (invSame_eq _) (readySame_eq _)
    (freeFrame_none _ _ _) (regions_raceFree ht) (fun _ hp ↦ hp.elim) he.upTo hcg m
    ⟨hP.1, hP.2.1, allReady_true _ _ _ _, heapPre_nil, hP.2.2.1, hP.2.2.2.1, hP.2.2.2.2.1, hP.2.2.2.2.2,
      fun _ _ ↦ trivial⟩).mono ?_
  refine fun _ hpo ↦ hpo.imp_left ?_
  rintro ⟨hpc, hsp, hpost⟩
  refine ⟨hpc, hsp, ?_, ?_⟩
  · obtain ⟨⟨cs, d, ht', rfl, hso⟩, hsv⟩ := hpost.inOrder (upToBlocks_eq _) he.upTo
    refine ⟨appendBytes_of_tasksRun hc hr fun p hp ↦ ?_, hsv⟩
    rw [hso p fun h ↦ hp (show DrainFrame S σ T lines m p from
      h.imp_right (·.imp_right (·.resolve_left id)))]
    exact congrArg (fun d ↦ d.get? p) (runClaims_regions (show Tiles T 0 n cs from ht') m.dmem)
  · obtain ⟨⟨_, _, _, σ', lines', _, _, _, _, hst, _⟩, _⟩ := hpost
    exact ⟨σ', lines', hst⟩

/-- **`drain`'s call for table `t`'s job, the runtime kept**: `table_drain` with `DrainRt`. -/
theorem table_drain_rt (t : Tbl) {kp : Nat} {rt : Runtime} {Sd off : Nat} {cell : BitVec 64}
    (hd : DrainSpecRaceFree rt Sd cell off) {σ : RtState} {tbs : Nat → BitVec 64}
    {lines : Nat → BitVec 64 × Nat} {F it : BitVec 64} {n C : Nat} {dp p wp : BitVec 64} {T w0 Sw : Nat}
    {d0 : DataMem} {L : AppendLayout} (hc : Consecutive L.pos L.len)
    (hr : RowsApart t.kind L.chunkPtr (L.pos L.n) cell)
    (hjob : JobSpec rt Sd T tbs off (appendJob t.kind L.data t.vt L.n) cell (AppendInv t.kind L) (L.J t.kind)
      (fun _ _ ↦ True) (appendEff t.kind L.chunkPtr L.bytes L.pos L.len L.n) Eq (fun _ ↦ []))
    (hL : L.data = slot F 96) (hLn : L.n = n) {st : MachineState}
    (h : PCall t kp Sd rt σ F it cell n C dp p wp T w0 Sw d0 st) (hinv : AppendInv t.kind L st.data.dmem)
    (htls : TlsScratch σ T tbs off lines st.data.dmem)
    (hoff : ∀ q, L.J t.kind q ∨ scratchRet st.data (Sd + drainFrame) q → OffRt σ T tbs off lines q)
    (hJ : ∀ q, scratchRet st.data (Sd + drainFrame) q → ¬ L.J t.kind q)
    (hcg : CellsGot T tbs off) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = Host.addrOf (kp + t.pRet) ∧ reg st'.data .rsp = F ∧
      AppendPost t.kind L.chunkPtr L.bytes L.pos L.n Sd σ T lines st.data st'.data ∧
      DrainRt rt T tbs off σ lines st.data st'.data) ∨ AtStop st') st := by
  obtain ⟨hpc, hret, hrsp, -, hpre, hrt, -⟩ := h
  rw [← hL, ← hLn] at hpre
  have hs := append_site_rt hd (σ := σ) (lines := lines) (w0 := w0) hc hr (appendInv_frame hc) hjob hcg st.data
    ⟨hpre, hinv, hrt, htls, hoff, hJ⟩
  obtain ⟨d, pc⟩ := st
  simp only at hpc
  subst hpc
  refine hs.mono fun st' h' ↦ h'.imp_left fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1.trans hret, ?_, h3, h4⟩
  show rspOf st'.data = F
  rw [h2, show rspOf d = F - 8#64 from hrsp, BitVec.sub_add_cancel]

end

end

end ProverX64V3Clmul.Trace.Append
