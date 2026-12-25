module

public import ProverX64V3Clmul.Ntt.Transform.ValDpSink
public import ProverX64V3Clmul.Ntt.Transform.ValHoHead

/-!
# The deep pass's dispatch's head, fusing rows

At `c1022` the sink has not been called yet, so the head's memory is the entry's but for the dispatches' and
`transform`'s writes (`Call.DoneAt.same_nil`), and the sink's facts hold there as at the entry (`Call.ho_midAgree`).

- `Call.dp_xHead`: a byte of the job's regions or its window: off the call's shared bytes, kept by the publication, and
  off the runtime's state or in the kit's frame;
- `Call.DpHead`, `Call.dp_head`: the job's guard, its claims' readiness and its heap at the head and in every memory the
  publication leaves.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverX64V3Clmul.DispKit
open ProverAsm.Contract.Commit.TransformJobs

@[expose] public section

section
variable [Host] {c : Call}

/-- The memory `d'` keeps the bytes of the head `d` that the publication keeps (`drainInLin_of_head`'s condition). -/
abbrev Call.DpKeeps (c : Call) (w0 : Nat) (d : MachineData) (d' : DataMem) : Prop :=
  ∀ q, (¬ dpK.Stk (c.kctx w0) q ∧ ¬ (c.kctx w0).X.Shared (c.hoRt d).2 d.dmem q) ∨
    (InRange (c.kctx w0).base dpK.fsz q ∧ ¬ DispW dpK (c.kctx w0) d q) → d'.get? q = d.dmem.get? q

omit [Host] in
/-- The sink's `call` slot is one of the hand-over's regions. -/
theorem Call.slot_rs (c : Call) : (c.slotA, 8) ∈ c.hoArgs.rs :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))

/-- **A byte of the job's regions or its window at a head**: none of the dispatch's shared bytes; off the call's stack
or a frame byte the dispatch does not write; off the call's stack and the runtime's state, or in the kit's frame from
its `16`. -/
theorem Call.dp_xHead (h : Pre c) (hS : fsz + 8 ≤ c.S) (hs4 : c.SlotR4) {ev tb : BitVec 64} (hok : c.TabOk ev tb)
    {bs : List Nat} {σc : RtState} {lines : Nat → BitVec 64 × Nat} {d : MachineData} (hdn : c.DoneAt bs σc lines d)
    {w0 : Nat} (hI : HeadInv dpK (c.kctx w0) σc lines d) {p : BitVec 64} (hp : c.dpX ev tb p) :
    ¬ (c.kctx w0).X.Shared lines d.dmem p ∧
      (¬ dpK.Stk (c.kctx w0) p ∨ (InRange (c.kctx w0).base dpK.fsz p ∧ ¬ DispW dpK (c.kctx w0) d p)) ∧
      ((¬ dpK.Stk (c.kctx w0) p ∧ OffRt σc c.T c.sc.tbs c.sc.off lines p) ∨
        ∃ o, 16 ≤ o ∧ o < dpK.fsz ∧ p = (c.kctx w0).base + BitVec.ofNat 64 o) := by
  -- a frame byte
  have frm : ∀ {o : Nat}, 40 ≤ o → o < 576 → (o < 104 ∨ 108 ≤ o) → p = c.tpB + BitVec.ofNat 64 o →
      ¬ (c.kctx w0).X.Shared lines d.dmem p ∧
      (¬ dpK.Stk (c.kctx w0) p ∨ (InRange (c.kctx w0).base dpK.fsz p ∧ ¬ DispW dpK (c.kctx w0) d p)) ∧
      ((¬ dpK.Stk (c.kctx w0) p ∧ OffRt σc c.T c.sc.tbs c.sc.off lines p) ∨
        ∃ o, 16 ≤ o ∧ o < dpK.fsz ∧ p = (c.kctx w0).base + BitVec.ofNat 64 o) := by
    intro o h1 h2 h3 he
    have hk := dp_notDispW hI h1 h2 h3
    have hb : p = (c.kctx w0).base + BitVec.ofNat 64 (o + 8) := he.trans (kbase_off (fun _ ↦ c.tpB) o).symm
    refine ⟨?_, .inr (by rw [he]; exact ⟨hk.2, hk.1⟩), .inr ⟨o + 8, by omega, by show o + 8 < 640; omega, hb⟩⟩
    rw [hb]
    exact hI.stackX _ (hI.fr.frame_stack (by show o + 8 < 640; omega))
  -- a safe byte
  have safe : c.ArgSafe p → OffRt σc c.T c.sc.tbs c.sc.off lines p → ¬ (c.kctx w0).X.Shared lines d.dmem p ∧
      (¬ dpK.Stk (c.kctx w0) p ∨ (InRange (c.kctx w0).base dpK.fsz p ∧ ¬ DispW dpK (c.kctx w0) d p)) ∧
      ((¬ dpK.Stk (c.kctx w0) p ∧ OffRt σc c.T c.sc.tbs c.sc.off lines p) ∨
        ∃ o, 16 ≤ o ∧ o < dpK.fsz ∧ p = (c.kctx w0).base + BitVec.ofNat 64 o) := fun hs ho ↦
    ⟨hs.notShared hdn w0, .inl (hs.notStk hS rfl w0), .inl ⟨hs.notStk hS rfl w0, ho⟩⟩
  obtain ⟨r, hr, hin⟩ := hp
  rcases List.mem_append.mp hr with hr | hr
  · rw [Call.dpArgs_rs] at hr
    rcases List.mem_append.mp hr with hr | hA8
    · rcases List.mem_append.mp hr with hr | hSl
      · have hr' : r ∈ c.dpFr ∨ r ∈ c.dpRo ev tb := by
          rcases List.mem_append.mp hr with hr | hTls
          · rcases List.mem_append.mp hr with hr | hTab
            · rcases List.mem_append.mp hr with hFr | hNtt
              · exact .inl hFr
              · exact .inr (List.mem_append_left _ (List.mem_append_left _ hNtt))
            · exact .inr (List.mem_append_left _ (List.mem_append_right _ hTab))
          · exact .inr (List.mem_append_right _ hTls)
        rcases hr' with hr | hr
        · obtain ⟨o, h1, h2, h3, he⟩ := h.dp_frB hr hin
          exact frm h1 h2 h3 he
        · obtain ⟨hs, hg, -⟩ := h.dpRo_safe hok ⟨r, hr, hin⟩
          exact safe hs (hs.offRt hg hdn)
      · obtain ⟨-, rfl⟩ := c.dpSink_toList hSl
        exact safe (hs4.argSafe h hin) (c.ho_offRt h hs4 hdn _ (.inl ⟨_, c.slot_rs, hin⟩))
    · obtain ⟨-, rfl⟩ := c.dpSink_toList hA8
      dsimp only at hin
      rw [add_add_ofNat] at hin
      obtain ⟨o, h1, h2, he⟩ := h.frameByte (by decide) hin
      exact frm (by omega) (by omega) (by omega) he
  · obtain rfl := List.mem_singleton.mp hr
    have hs := h.argSafe (.inl hin)
    exact safe hs (hs.offRt (h.win_got hin) hdn)

/-- **`TransformPre`'s table buffers are the ones the head's phase memory names** (`Call.TabAt`, `nttAt_unique`). -/
theorem Call.dp_tabOk {ev tb : BitVec 64} {k : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 fsz c.Out (c.heap 1022) c1022 (fact c c.pm 1022) g st) (htab : c.DpTab ev tb) :
    c.TabOk ev tb := by
  have hmem := hA.p.2.2.2.2
  rw [c.memAt_eq (i := 1022) (by decide)] at hmem
  obtain ⟨ev', tb', hok', -⟩ := hmem.2
  obtain ⟨rfl, rfl⟩ := nttAt_unique htab.1 hok'.ntt
  exact hok'

/-- **The deep pass's dispatch's head, fusing rows**, at the head's data `d` with the runtime and the scratches chosen
there (`Call.hoRt`): the window and the read-only bytes; the heap's place; and in every memory the publication leaves
the run's precondition, every claim's readiness, the job's heap in place and off the call's stack. -/
structure Call.DpHead (c : Call) (ev tb : BitVec 64) (d : MachineData) : Prop where
  win : c.WinAt c.final d.dmem
  ro : c.RoAt d.dmem
  sk : c.SinkHd d
  roOff : ∀ q, InRegions roRs q → ¬ ProverAsm.Statement.Commit.X64.HeapAt c.H d.dmem q
  pub : ∀ w0 (d' : DataMem), c.DpKeeps w0 d d' → Kept d.dmem d' →
    c.dpPre ev tb d' ∧ (∀ cl : Claim, cl.stop ≤ c.dpN → c.dpReadyS ev tb cl d') ∧
      JobHeap (c.hoRt d).1 c.T c.sc.tbs c.sc.off (c.hoRt d).2 c.H d' ∧
      ∀ b ∈ c.H d', ∀ p, InRange b.1 b.2 p → ¬ dpK.Stk (c.kctx w0) p

/-- **The head's facts** (`Call.DpHead`) at `c1022`, from the fact there and the entry's facts. -/
theorem Call.dp_head (h : Pre c) (hS : fsz + 8 ≤ c.S) (hfr : c.plan.fusesRows = true) (hO : c.DpOpen)
    (hWF : ∀ p, c.dpWin p → ¬ c.j.Fresh p) (hcomp : c.j.Composes c.J c.H) {ev tb : BitVec 64}
    (htab : c.DpTab ev tb) (hok : c.TabOk ev tb) {k : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 fsz c.Out (c.heap 1022) c1022 (fact c c.pm 1022) g st) : c.DpHead ev tb st.data := by
  have hmem := hA.p.2.2.2.2
  rw [c.memAt_eq (i := 1022) (by decide)] at hmem
  obtain ⟨⟨pool, f, z, hT, σ', l', hdn', hJH', hit, hw3, hro⟩, -⟩ := hmem
  obtain ⟨hdn, hJH⟩ := Call.hoRt_spec ⟨σ', l', hdn', hJH'⟩
  set σc := (c.hoRt st.data).1 with hσc
  set lines := (c.hoRt st.data).2 with hlines
  obtain ⟨-, -, -, -, hRdy, -, -, hFit, -, -, _, _, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, hvt, -⟩ := h.pre
  -- the head agrees with the entry on the sink's bytes and the heap's blocks
  obtain ⟨hag, hH0⟩ := c.ho_midAgree h hO.heap hdn
  have agE : AgreeJH c.J c.H c.m0.dmem st.data.dmem := fun p hp ↦ (hag p hp).symm
  have hhE : ∀ {q}, ProverAsm.Statement.Commit.X64.HeapAt c.H st.data.dmem q →
      ProverAsm.Statement.Commit.X64.HeapAt c.H c.m0.dmem q := fun ⟨b, hb, hin⟩ ↦ ⟨b, hH0 ▸ hb, hin⟩
  -- the sink's facts at the head
  have hInv : c.j.Inv st.data.dmem := hcomp.inv _ _ agE hRdy.1
  have hND : ∀ f, c.a.firstRow ≤ f → f < c.a.firstRow + c.a.windowRows → ¬ c.j.Done st.data.dmem f :=
    fun f h1 h2 ↦ hcomp.notDone _ _ agE f (hRdy.2.1 f h1 h2)
  have hFt : ∀ i < c.a.windowRows / 2 ^ c.kL,
      c.j.Fits c.kL (c.a.firstRow + i * 2 ^ c.kL) (2 ^ c.kL * c.a.numNtts) st.data.dmem :=
    fun i hi ↦ hcomp.fits _ _ agE _ _ _ (hFit i hi)
  have hPr : ∀ i < c.a.windowRows / 2 ^ c.kL, c.j.Pre (c.a.firstRow + i * 2 ^ c.kL)
      (blockRows c.a.N c.a.start c.a.numNtts c.kL c.a.lane (c.a.firstRow + i * 2 ^ c.kL)) st.data.dmem :=
    fun i hi ↦ hcomp.pre _ _ agE _ _ (hRdy.2.2 i hi)
  have hwF : c.WinAt c.final st.data.dmem := c.dp_finF h hT (hw3.of_eq (c.dp_modelF h hfr hT f z))
  -- the heap's place
  have hsk : c.SinkHd st.data :=
    ⟨fun q hq ↦ let e := c.entryHeap_off h hO.heap (hhE hq); ⟨e.1, e.2.1, e.2.2.1⟩,
      fun q hq ↦ (c.entryHeap_off h hO.heap (hhE hq)).2.2.2.1,
      fun q hq hw ↦ (c.entryHeap_off h hO.heap (hhE hq)).2.2.2.2 ⟨_, Call.win_rs, hw⟩⟩
  have hoffX : ∀ p, ProverAsm.Statement.Commit.X64.HeapAt c.H st.data.dmem p → ¬ c.dpX ev tb p := fun p hh hp ↦
    (c.dp_X h hO hWF htab hok hp).2.2.2 (hhE hh)
  -- the sink's `call` slot as at the entry
  have hslotE : ∀ q, InRange c.slotA 8 q → st.data.dmem.get? q = c.m0.dmem.get? q := by
    intro q hq
    have hsa := hO.slotR.argSafe h hq
    refine hdn.same_nil q fun h1 ↦ ?_
    rcases h1 with ⟨h2, -⟩ | h2 | h2
    · rcases h2 with h2 | h2 | h2 | h2 | (⟨j, hj, h2 | h2⟩ | h2 | h2)
      · exact hsa.stk (scratch_ret h2)
      · exact hsa.own h2
      · exact not_isNone_of_isSome hsa.mapped h2
      · exact hsa.reads (.inl h2)
      · exact hsa.scr ⟨_, List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, List.mem_cons_self⟩, h2⟩
      · exact hsa.scr ⟨_, List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj,
          List.mem_cons_of_mem _ List.mem_cons_self⟩, h2⟩
      · exact hsa.own h2
      · exact not_isNone_of_isSome hsa.mapped h2
    · exact hO.slotW q hq h2
    · exact hsa.it h2
  have hvtD : VtableSlotAt st.data.dmem c.a.sink.vtable vtableCall c.a.sink.entry :=
    ⟨WordAt.of_agree hvt.1 fun i hi ↦ hslotE _ (ProverAsm.Commit.X64.inRange_add _ hi), hvt.2⟩
  -- the job's invariant's clauses on its regions
  have hE : (c.dpArgs ev tb).E st.data.dmem := (Deep.DArgs.inv_iff.mp (c.dp_inv hA htab fun s hs ↦ by
    obtain ⟨-, rfl⟩ := c.dpSink_mem hs
    refine ⟨hvtD, hInv, fun b hb i hi ↦ ?_⟩
    rw [c.dpH_of_fuses hfr] at hb
    exact hoffX _ ⟨b, hb, ProverAsm.Commit.X64.inRange_add _ hi⟩)).1
  have hg0 : c.dpGuard ev tb st.data.dmem := ⟨hInv, ⟨hE, hwF⟩, hoffX⟩
  refine ⟨hwF, hro, hsk, fun q hq hh ↦ (hO.heapRo ev tb htab q (hhE hh)).2 hq, fun w0 d' hag' hk' ↦ ?_⟩
  -- in a memory the publication leaves: as at the head on the sink's bytes, the heap and the regions
  have hbf : ∀ q, c.J q ∨ ProverAsm.Statement.Commit.X64.HeapAt c.H st.data.dmem q → ¬ dpK.Stk (c.kctx w0) q ∧
      ¬ (c.kctx w0).X.Shared lines st.data.dmem q := fun q hq ↦
    c.hoBf_kit h hS hdn hJH hsk.heapOff w0 q (hq.elim .inl fun h1 ↦ .inr (.inl h1))
  have agD : AgreeJH c.J c.H st.data.dmem d' := fun p hp ↦ (hag' p (.inl (hbf p hp))).symm
  have hHd : c.H st.data.dmem = c.H d' := h.heapReads _ _ agD
  have hInv' : c.j.Inv d' := hcomp.inv _ _ agD hInv
  obtain ⟨w1, hw1, hlt⟩ := hdn.choose_spec.1.2.2.1.1.2.2.1
  have hI1 : HeadInv dpK (c.kctx w1) σc lines st.data := h.headInv hS rfl dpK_vt hdn hit hro hw1 hlt
  have hgd : c.dpGuard ev tb d' := by
    refine Call.dpGuard_agree hg0 hInv' (fun p hp ↦ hag' p ?_) fun p ⟨b, hb, hin⟩ ↦
      hoffX p ⟨b, by rw [hHd]; exact hb, hin⟩
    obtain ⟨h1, h2, -⟩ := c.dp_xHead h hS hO.slotR hok hdn hI1 hp
    exact h2.imp (fun h3 ↦ ⟨h3, h1⟩) id
  have hn := c.dp_nEq hfr
  refine ⟨⟨⟨hInv', fun f h1 h2 ↦ hcomp.notDone _ _ agD f (hND f h1 h2), fun i hi ↦ hcomp.pre _ _ agD _ _ (hPr i hi)⟩,
    hgd.2⟩, fun cl hcl ↦ ⟨fun i _ h2 ↦ ?_, hgd⟩, fun b hb ↦ hJH.1 b (by rw [hHd]; exact hb),
    fun b hb p hin ↦ (hbf p (.inr ⟨b, by rw [hHd]; exact hb, hin⟩)).1⟩
  have hi : i < c.a.windowRows / 2 ^ c.kL := by omega
  exact ⟨hcomp.notDone _ _ agD _ (hND _ (Nat.le_add_right _ _) (by have := blk_lt hi; omega)),
    hcomp.fits _ _ agD _ _ _ (hFt i hi), hcomp.pre _ _ agD _ _ (hPr i hi)⟩

end

#guard_axioms Call.dp_head

end

end ProverX64V3Clmul.Ntt.Transform
