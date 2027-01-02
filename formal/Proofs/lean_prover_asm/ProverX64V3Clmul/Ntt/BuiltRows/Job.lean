module

public import ProverX64V3Clmul.Ntt.BuiltRows.Copy
public import ProverX64V3Clmul.Ntt.BuiltRows.Regrow
public import ProverX64V3Clmul.Ntt.GatheredRun.GrowStates
public import ProverAsm.Runtime.X64.LoneClaim
public import ProverAsm.Runtime.X64.LoneDisp
public import ProverAsm.Runtime.ClaimIn
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Heavy

/-!
# `built_rows`' two closures: the job

- `BrBd.stable`: a boundary holds wherever the claim's stack, its scratch, the shared bytes and its output agree.
- `task_seg`: the last segment of a task: the resize, `run_layers`, the copies, and the next head or the return.
- `localJob`: **the job of `built_rows` is a `LocalJob`**, for both copies of the closure.
- `lone_claim`: the claim of all tasks on the caller's thread.
-/

namespace ProverX64V3Clmul.Ntt.BuiltRows

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime hiding Buf
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.Runtime.SegQuiet ProverX64V3Clmul.Runtime.SegAlloc
open ProverX64V3Clmul.Ntt.Transpose (ScratchF)
open ProverX64V3Clmul.Ntt.GatheredRun (regsOk toRun reserveSym keep_byte scratchF_congr lines_words reserve_at Bare
  lineTok_pos lineTok_zero live_apart wf3 apart_of lines_mapped mid_stable)
open ProverX64V3Clmul.Ntt.Deep

set_option Elab.async false

public section

section
variable [Host] {D : Disp} {x : BrArgs} {k ka kf kr N0 : Nat} {c : Claim} {m0 : MachineData} {γ : Ghost}
  {d : DataMem} {st s : MachineState} {i e : Nat} {line : BitVec 64 × Nat} {len : Nat} {sv : Reg64 → BitVec 64}
  {nc q : BitVec 64}
  {tk : List (BitVec 64 × Nat)} {M : DataMem}

/-! ## Stability -/

omit [Host] in
theorem Rested.stable (h : Rested D c tk d) (hc : ∀ q, InRange (cellOf D c) scratchCellBytes q → M.get? q = d.get? q)
    (hm : ∀ b ∈ tk, Mapped M b.1 b.2) : Rested D c tk M := by
  obtain ⟨line, h1, h2⟩ := h
  exact ⟨line, LocalJob.scratchAt_congr h1 hc (lines_mapped fun b hb => hm b (by rwa [h2])), h2⟩

theorem Ready.stable {cell : BitVec 64} (h : Ready k x m0 i cell line len st)
    (hf : ∀ o, 8 ≤ o → o < 168 → M.get? (fr m0 o) = st.data.dmem.get? (fr m0 o))
    (hc : ∀ q, InRange cell scratchCellBytes q → M.get? q = st.data.dmem.get? q)
    (hm : Mapped M line.1 (lineBytes * line.2)) : Ready k x m0 i cell line len ⟨{ st.data with dmem := M }, st.pc⟩ :=
  ⟨h.rsp, h.df, Frame.body h.frame hf, scratchF_congr h.scr hc hm, ⟨h.task.r12, h.task.r14⟩, h.place⟩

/-- **The place of a claim is stable.** -/
theorem BrAtB.stable (hN : 288 ≤ D.S) (hco : ClaimOf D.T D.job.tasks c) {n : Nat}
    (h : BrAtB k ka kf D x c m0 n tk st) (hm : ∀ b ∈ tk, Mapped M b.1 b.2)
    (hag : ∀ q, D.Local q ∨ Scr D.tbs D.off c.worker tk q → M.get? q = st.data.dmem.get? q) :
    BrAtB k ka kf D x c m0 n tk ⟨{ st.data with dmem := M }, st.pc⟩ := by
  obtain ⟨hpre, hdf, h⟩ := h
  have h0 := hpre.stack
  have hst : ∀ q, scratchRet m0 D.S q → M.get? q = st.data.dmem.get? q := fun q hq =>
    hag q (.inl (LocalJob.scratch_local hpre.stk hco hq))
  have hf : ∀ o, 8 ≤ o → o < 168 → M.get? (fr m0 o) = st.data.dmem.get? (fr m0 o) := fun o _ ho =>
    hst _ (fr_stk h0 (by omega) ho)
  have hg : ∀ o, o < 296 → M.get? (gbase m0 + BitVec.ofNat 64 o) =
      st.data.dmem.get? (gbase m0 + BitVec.ofNat 64 o) := fun o ho => hst _ (gbase_stk h0 hN ho)
  have hc : ∀ q, InRange (cellOf D c) scratchCellBytes q → M.get? q = st.data.dmem.get? q := fun q hq =>
    hag q (.inr (.inl hq))
  have hlm : ∀ {line : BitVec 64 × Nat}, tk = lineTok line → Mapped M line.1 (lineBytes * line.2) := fun e =>
    lines_mapped fun b hb => hm b (by rwa [e])
  have w8 : ∀ (o : Nat) (v : BitVec 64), o + 8 ≤ 296 →
      ReservePcsSeg.W8 st.data.dmem (gbase m0 + BitVec.ofNat 64 o) v →
      ReservePcsSeg.W8 M (gbase m0 + BitVec.ofNat 64 o) v := fun o v ho hw => hw.move fun i hi => by
    rw [ProverAsm.Runtime.add_ofNat_add]
    exact hg _ (by omega)
  refine ⟨hpre, hdf, ?_⟩
  match n, h with
  | 0, ⟨h1, h2, h3, h4⟩ =>
    refine ⟨h1, h2, ⟨fun w hw => absurd hw List.not_mem_nil, fun j hj => ?_⟩, Rested.stable h4 hc hm⟩
    have e := hf (160 + j) (by omega) (by omega)
    rw [← fr_add, fr_top] at e
    exact e.trans (h3.ret j hj)
  | n + 1, .inl ⟨h1, h2, h3, h4, h5, h6⟩ => exact .inl ⟨h1, h2, h3, h4, h5, Rested.stable h6 hc hm⟩
  | n + 1, .inr h =>
    refine .inr ?_
    show BrOwn k ka kf D x c m0 (c.start + n / 4) (n % 4) tk _
    change BrOwn k ka kf D x c m0 (c.start + n / 4) (n % 4) tk st at h
    generalize c.start + n / 4 = i at h ⊢
    generalize n % 4 = e at h ⊢
    match e, h with
    | 0, ⟨hi, h1, h2, h3, h4, h5⟩ =>
      refine ⟨hi, Rested.stable h1 hc hm, h2, h3, h4, h5.imp (fun ⟨a, b, F⟩ => ⟨a, b, ?_⟩) fun ⟨a, b, F⟩ => ⟨a, b, ?_⟩⟩
      · exact Frame.keep F (fun w hw => bodyW_at (x := x) (i := i) (cell := cellOf D c)
          (capW_sub (headW_sub (proW_sub hw)))) hf
      · exact Frame.keep F (fun w hw => bodyW_at (i := i) (capW_sub (headW_sub hw))) hf
    | 1, ⟨hi, h1, h2, h3, h4, h5, h6, h7, h8⟩ =>
      refine ⟨hi, Rested.stable h1 hc hm, h2, h3, h4, h5, ⟨h6.r12, h6.r14⟩,
        Frame.keep h7 (fun w hw => bodyW_at (capW_sub hw)) hf, ?_⟩
      have hin : ∀ w ∈ [blkW x i], 8 ≤ w.1 ∧ w.1 + 8 ≤ 160 := fun w hw => bodyW_at (x := x) (m0 := m0) (i := i)
        (cell := cellOf D c) (by rw [List.mem_singleton.mp hw]; exact List.mem_cons_of_mem _ List.mem_cons_self)
      generalize x.v = v at h8
      cases v
      · exact Frame.keep h8 hin hf
      · exact h8
    | 2, ⟨hi, line, len, h⟩ =>
      refine ⟨hi, line, len, ?_⟩
      rcases h with ⟨ht, R⟩ | ⟨sv, nc, A, F, h⟩
      · exact .inl ⟨ht, R.stable hf hc (hlm ht)⟩
      · have hln : Mapped M line.1 (lineBytes * line.2) := lines_mapped fun b hb => hm b (by
          rcases h with ⟨ht, -⟩ | ⟨q, ht, -⟩
          · rwa [ht]
          · rw [ht]
            exact List.mem_cons_of_mem _ hb)
        refine .inr ⟨sv, nc, ⟨A.rsp, scratchF_congr A.scr hc hln, A.nums, ?_⟩, Frame.body F hf, ?_⟩
        · rcases A.place with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩
          · exact .inl ⟨h1, h2, mid_stable h3 fun o _ ho => hg o (by omega)⟩
          · exact .inr ⟨h1, h2, mid_stable h3 fun o _ ho => hg o (by omega), w8 24 _ (by decide) h4⟩
        · exact h.imp id fun ⟨q, h1, h2, h3, h4⟩ => ⟨q, h1, h2, w8 16 _ (by decide) h3, h4⟩
    | e + 3, ⟨hi, h⟩ =>
      refine ⟨hi, ?_⟩
      rcases h with ⟨line, len, ht, R⟩ | ⟨line, len, sv, nc, q, ht, F, G⟩
      · exact .inl ⟨line, len, ht, R.stable hf hc (hlm ht)⟩
      · exact .inr ⟨line, len, sv, nc, q, ht, ⟨F.pc, F.rsp, F.bare.congr hc, F.nums,
          mid_stable F.mid fun o _ ho => hg o (by omega), F.align⟩, Frame.body G hf⟩

/-! ## The segments, in the job's bytes -/

omit [Host] in
/-- A byte of a row of the output. -/
theorem good_byte {j l t : Nat} (hj : j < (x.part i).live.length) (hl : l < x.lanes) (ht : t < 8) :
    InRange (x.part i).dst (x.outLen i) (off (x.part i).dst (8 * (j * x.lanes + l)) + BitVec.ofNat 64 t) := by
  have h := row_out (x := x) (i := i) hj
  rw [off, ProverAsm.Runtime.add_ofNat_add]
  exact ProverAsm.Runtime.inRange_ofLt (by omega)

omit [Host] in
theorem Good.congr (h : x.Good i d) (hs : ∀ q, InRange (x.part i).dst (x.outLen i) q → M.get? q = d.get? q) :
    x.Good i M := fun j hj l hl t ht =>
  (hs _ (good_byte hj hl (by rwa [ProverAsm.Commit.X64.Keep.length_toBytes] at ht))).trans (h j hj l hl t ht)

/-- A segment's end, with a weaker next boundary. -/
theorem post_mono {B B' : Claim → MachineData → Nat → List (BitVec 64 × Nat) → MachineState → Prop}
    {fr : BitVec 64 → Prop} (hB : ∀ tk s, B c m0 (e + 1) tk s → B' c m0 (e + 1) tk s)
    (h : Post0 D B c m0 e γ st fr s) : Post0 D B' c m0 e γ st fr s := by
  obtain ⟨γ', bs, h1, h2⟩ := h
  exact ⟨γ', bs, hB _ _ h1, h2⟩

/-- Steps within more bytes. -/
theorem run_lift {P : MachineState → Prop}
    (h : Eventually (RunStepIn Host.exe D.rt.loose (Rd0 D x c m0 γ) (Wr0 D c m0 γ)) P st) :
    Eventually (RunStepIn Host.exe D.rt.loose (Rd1 D x c m0 γ) (Wr1 D x c m0 γ)) P st :=
  Eventually.of_imp (fun _ _ h => runStepIn_mono (fun _ => rd_lift) (fun _ => wr_lift) h) h

/-- **The last segment of a task**: from the lines ready to the next boundary: the head for the next task, or the
claim's return. -/
theorem task_seg (C : Cx D x k ka kf kr N0 c m0 γ st.data.dmem) (hlo : c.start ≤ i) (hi : i < c.stop)
    (h : At4 k ka kf D x c m0 i (γ.tok c.worker) st) :
    Eventually (RunStepIn Host.exe D.rt.loose (Rd1 D x c m0 γ) (Wr1 D x c m0 γ)) (fun s => D.stop s ∨
      (Kept st.data.dmem s.data.dmem ∧ SameOutside st.data.dmem s.data.dmem (fun q =>
          Wr0 D c m0 γ q ∨ InRange (x.part i).dst (x.outLen i) q) ∧ x.Good i s.data.dmem ∧ s.data.df = false ∧
        ((i + 1 < c.stop ∧ At1 k D x c m0 (i + 1) (γ.tok c.worker) s) ∨
          (i + 1 = c.stop ∧ BrFin D c m0 (γ.tok c.worker) s)))) st := by
  refine (run_lift (ready_run C h)).bindR fun s1 ⟨a1, a2, line, len, ht, R⟩ => ?_
  have C1 := C.move a1 a2
  refine (run_lift (resize_run C1 ht R)).bindR fun s2 ⟨b1, b2, len, Z⟩ => ?_
  have C2 := C1.move b1 b2
  refine (run_lift (layers_run C2 ht Z hi)).bindR fun s3 hs3 => ?_
  rcases hs3 with hs3 | ⟨c1, c2, W⟩
  · exact .done _ (.inl hs3)
  have C3 := C2.move c1 c2
  refine (rows_run C3 hlo hi ht W).bindR fun s4 E => ?_
  have hcell : ∀ q, InRange (cellOf D c) scratchCellBytes q → s4.data.dmem.get? q = s3.data.dmem.get? q := fun q hq =>
    E.same q fun h' => h'.elim (fun h' => (C3.dst_w hlo hi h').2.2.2 hq) (C3.cell_stk hq)
  have hscr : ScratchF s4.data.dmem (cellOf D c) line (2 ^ 64 - 1) len :=
    scratchF_congr W.scr hcell fun a ha => E.kept _ (W.scr.2.2.2.2.2.2.2.1 a ha)
  refine (run_lift (toRun (back_run E.cx hi E.pc E.rsp E.df E.frame hscr))).monoR fun s ⟨d1, d2, d3, d4, h⟩ => .inr ?_
  refine ⟨fun q hq => d1 q (E.kept q (c1 q (b1 q (a1 q hq)))), fun q hq => ?_, ?_, d3, ?_⟩
  · have h0 : ¬ Wr0 D c m0 γ q := fun h => hq (.inl h)
    refine (d2 q fun h => h0 (jWr_cell h)).trans ((E.same q fun h => ?_).trans ((c2 q h0).trans ((b2 q h0).trans
      (a2 q h0))))
    exact h.elim (fun h => hq (.inr h)) fun h => h0 (jWr_stk h)
  · exact Good.congr E.good fun q hq => d2 q (C3.dst_w hlo hi hq).2.2.2
  · refine h.imp (fun ⟨h1, h2, h3, h4, h5, h6⟩ => ⟨h1, ⟨line, d4, ht⟩, h3, h4, h5, .inr ⟨h2, h6, ?_⟩⟩)
      fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, h4, line, d4, ht⟩
    refine Frame.keep (E.frame.sub fun w hw => List.mem_cons_of_mem _ (capW_sub (headW_sub hw)))
      (fun w hw => bodyW_at (i := i) (capW_sub (headW_sub hw))) fun o _ ho => d2 _ fun h => ?_
    exact C3.cell_stk h (C3.fr_stk ho)

/-- **The end of a segment with writes in the output**, with the same ghost state. -/
theorem Cx.here1 (C : Cx D x k ka kf kr N0 c m0 γ st.data.dmem) (hk : Kept st.data.dmem s.data.dmem)
    (hs : SameOutside st.data.dmem s.data.dmem (Wr1 D x c m0 γ))
    (hB : BrBd k ka kf D x c m0 (e + 1) (γ.tok c.worker) s) (hQ : e + 1 = segs c → x.Q c [] s.data.dmem) :
    SegPost D True False x.W x.Q segs (BrBd k ka kf D x) c m0 e γ st (fun _ => False) s := by
  have hhole : ∀ p, InHole p → (st.data.dmem.get? p).isNone → (s.data.dmem.get? p).isNone := fun p _ hn => by
    rw [hs p fun h => not_isSome hn (C.facts1 h).2.1]
    exact hn
  refine ⟨γ, [], hB, (C.move1 hk hs).ghost, ⟨fun q _ hq => hk q hq, fun _ _ => rfl, fun _ hb => .inl hb,
    fun _ hq => .inl hq, fun _ hb hn => absurd hb hn, fun _ hb => .inl hb, fun _ hq => .inl hq, rfl, rfl⟩,
    fun _ h => h.elim, fun h => absurd trivial h, fun h => h.elim, fun _ hq => .inl hq,
    fun b hb h => .inr (h.resolve_left fun h => h hb), fun _ h => absurd h List.not_mem_nil, hhole,
    fun q hq => hs q fun h => hq (.inl ⟨h, (C.facts1 h).1⟩), ?_⟩
  by_cases h : e + 1 = segs c
  · rw [ite_eq_left h]
    exact hQ h
  · rw [ite_eq_right h]

/-! ## The job -/

omit [Host] in
/-- Task numbers from boundary numbers. -/
theorem div4 (n : Nat) (h : n % 4 < 3) : (n + 1) / 4 = n / 4 ∧ (n + 1) % 4 = n % 4 + 1 := by omega

/-- **A boundary in a task.** -/
theorem own_at {n : Nat} {A : Claim → MachineData → Nat → List (BitVec 64 × Nat) → MachineState → Prop}
    (hA : ∀ tk s, i < c.stop → A c m0 i tk s → BrOwn k ka kf D x c m0 i (n % 4) tk s) (hin : c.start + n / 4 = i)
    (tk : List (BitVec 64 × Nat)) (s : MachineState) (h : Loc D x i A c m0 (n + 1) tk s) :
    BrAtB k ka kf D x c m0 (n + 1) tk s := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, .inr ?_⟩
  show BrOwn k ka kf D x c m0 (c.start + n / 4) (n % 4) tk s
  rw [hin]
  exact hA tk s h3 h4

/-- **The walk of the job's segments.** -/
theorem walk_seg (C : Cx D x k ka kf kr N0 c m0 γ st.data.dmem) (hn : e < segs c)
    (hB : BrBd k ka kf D x c m0 e (γ.tok c.worker) st) :
    Eventually (RunStepIn Host.exe D.rt.loose (Rd1 D x c m0 γ) (Wr1 D x c m0 γ))
      (fun s => D.stop s ∨ SegPost D True False x.W x.Q segs (BrBd k ka kf D x) c m0 e γ st (fun _ => False) s ∨
        FreeIn (D.rt.at γ.rt) (Rd1 D x c m0 γ) (Wr1 D x c m0 γ) s
          (SegPost D True False x.W x.Q segs (BrBd k ka kf D x) c m0 e γ st) ∨
        ReallocIn (D.rt.at γ.rt) (Rd1 D x c m0 γ) (Wr1 D x c m0 γ) s
          (SegPost D True False x.W x.Q segs (BrBd k ka kf D x) c m0 e γ st) ∨
        RtCallIn (D.rt.at γ.rt) (D.tbs c.worker) (Rd1 D x c m0 γ) (Wr1 D x c m0 γ) D.stop s
          (SegPost D True False x.W x.Q segs (BrBd k ka kf D x) c m0 e γ st fun _ => False)) st := by
  obtain ⟨⟨-, hdf, hat⟩, -, hgood⟩ := hB
  have hco := C.co.1
  unfold segs at hn
  match e, hat with
  | 0, ⟨h1, h2, h3, h4⟩ =>
    have go : ∀ fr s, Post0 D (Loc D x c.start (At1 k D x)) c m0 0 γ st fr s →
        SegPost D True False x.W x.Q segs (BrBd k ka kf D x) c m0 0 γ st fr s := fun fr s h =>
      lift C rfl (by unfold segs; omega) (fun i hi1 hi2 => absurd hi2 (by omega)) (by omega)
        (post_mono (fun tk s h => own_at (n := 0) (fun tk s a b => ⟨a, b⟩) rfl tk s h) h)
    exact (run_lift (entry_seg C h1 h2 hdf h3 h4)).monoR fun s h => .inr (.inr (.inr (.inr
      (rtCall_mono (fun _ => rd_lift) (fun _ => wr_lift) (go _) h))))
  | n + 1, .inl ⟨h1, _⟩ => exact absurd h1 (by omega)
  | n + 1, .inr h =>
    change BrOwn k ka kf D x c m0 (c.start + n / 4) (n % 4) (γ.tok c.worker) st at h
    change ∀ i, c.start ≤ i → i < c.start + n / 4 → x.Good i st.data.dmem at hgood
    obtain ⟨i, hin⟩ : ∃ i, i = c.start + n / 4 := ⟨_, rfl⟩
    rw [← hin] at h
    have hlt : i < c.stop := by omega
    have hlo : c.start ≤ i := by omega
    -- a segment before the copies
    have go : ∀ {A : Claim → MachineData → Nat → List (BitVec 64 × Nat) → MachineState → Prop}, n % 4 < 3 →
        (∀ tk s, i < c.stop → A c m0 i tk s → BrOwn k ka kf D x c m0 i ((n + 1) % 4) tk s) →
        ∀ fr s, Post0 D (Loc D x i A) c m0 (n + 1) γ st fr s →
          SegPost D True False x.W x.Q segs (BrBd k ka kf D x) c m0 (n + 1) γ st fr s := fun {A} h3 hA fr s h => by
      have e4 := div4 n h3
      refine lift C rfl (by unfold segs; omega) (fun i hi1 hi2 => hgood i hi1 (by omega)) (by omega)
        (post_mono (fun tk s h => own_at (n := n + 1) hA (by omega) tk s h) h)
    rcases (show n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 by omega) with h4 | h4 | h4 | h4
    · -- the head
      rw [h4] at h
      have g := go (A := At2 k D x) (by omega) fun tk s a b => by
        rw [(div4 n (by omega)).2, h4]
        exact ⟨a, b⟩
      refine (run_lift (head_seg C hlt hdf h.2)).monoR fun s h => .inr (h.imp (g _ s) fun h => .inr (.inr ?_))
      exact rtCall_mono (fun _ => rd_lift) (fun _ => wr_lift) (g _) h
    · -- the borrow
      rw [h4] at h
      have g := go (A := At3 k ka kf D x) (by omega) fun tk s a b => by
        rw [(div4 n (by omega)).2, h4]
        exact ⟨a, b⟩
      refine (run_lift (borrow_seg C hlt hdf h.2)).monoR fun s h => h.imp_right fun h => h.imp (g _ s) fun h =>
        .inr (.inr ?_)
      exact rtCall_mono (fun _ => rd_lift) (fun _ => wr_lift) (g _) h
    · -- the growth
      rw [h4] at h
      have g := go (A := At4 k ka kf D x) (by omega) fun tk s a b => by
        rw [(div4 n (by omega)).2, h4]
        exact ⟨a, b⟩
      refine (run_lift (grow_seg C hlt h.2)).monoR fun s h => h.imp_right fun h => h.imp (g _ s) fun h => .inl ?_
      exact free_mono (fun _ => rd_lift) (fun _ => wr_lift) g h
    · -- the rest of the task
      rw [h4] at h
      refine (task_seg C hlo hlt h.2).monoR fun s h => h.imp_right fun ⟨w1, w2, w3, w4, h⟩ => .inl ?_
      have hs : SameOutside st.data.dmem s.data.dmem (Wr1 D x c m0 γ) := w2.mono fun q hq =>
        hq.elim wr_lift fun hq => .inl ⟨i, hlo, hlt, hq⟩
      have hrows : ∀ i', c.start ≤ i' → i' < i + 1 → x.Good i' s.data.dmem := fun i' h1 h2 => by
        by_cases e : i' = i
        · rw [e]
          exact w3
        · refine Good.congr (hgood i' h1 (by omega)) fun q hq => w2 q fun h => ?_
          have hw := C.dst_w h1 (by omega) hq
          rcases h with h | h
          · rcases jWr_own h with h | h | h
            · exact hw.2.1 h
            · exact hw.2.2.2 h
            · exact hw.2.2.1 h
          · exact C.at_.outApart i' (C.task_lt (by omega)) i (C.task_lt hlt) e q hq h
      refine C.here1 w1 hs ⟨⟨C.pre, w4, ?_⟩, fun q hq => (hs q (C.off_foot1 hq)).trans (C.words q hq),
        fun i' h1 h2 => hrows i' h1 (by omega)⟩ fun he =>
        ⟨rfl, fun i' h1 h2 => hrows i' h1 (by unfold segs at he; omega)⟩
      show (c.start + (n + 1) / 4 = c.stop ∧ (n + 1) % 4 = 0 ∧ BrFin D c m0 (γ.tok c.worker) s) ∨
        BrOwn k ka kf D x c m0 (c.start + (n + 1) / 4) ((n + 1) % 4) (γ.tok c.worker) s
      have e1 : c.start + (n + 1) / 4 = i + 1 := by omega
      have e2 : (n + 1) % 4 = 0 := by omega
      rw [e1, e2]
      exact h.symm.imp (fun h => ⟨h.1, rfl, h.2⟩) fun h => h

/-- The site's facts do not name the cause of a refused request. -/
theorem _root_.ProverX64V3Clmul.Ntt.BuiltRows.BrAt.because (h : BrAt D x k ka kf kr N0) (short : Prop) (hs : ∀ st, @ClaimStop (Host.because short) (@ProverX64V3Clmul.Runtime.ReservePcsSeg.growCalls (Host.because short) kf) st → D.stop st) : @BrAt (Host.because short) D x k ka kf kr N0 := by
  because_of h at short

/-- **The job of `built_rows` is a `LocalJob`**: its claims share what they read, and each claim leaves the rows of its
tasks in the output. -/
theorem localJob (h : BrAt D x k ka kf kr N0) :
    LocalJob D True False (fun _ => x.R) x.W x.Q segs (BrBd k ka kf D x) where
  pos c := by unfold segs; omega
  apart c c' hc hc' hap q hq := by
    refine ⟨fun hq' => ?_, (h.out hc hq).2.2.2.2.1⟩
    obtain ⟨i, h1, h2, h3⟩ := hq
    obtain ⟨j, h4, h5, h6⟩ := hq'
    unfold RangesApart at hap
    exact h.outApart i (h.tasks ▸ claim_lt hc h2) j (h.tasks ▸ claim_lt hc' h5) (by omega) q h3 h6
  bytes c q hc hq := h.bytes q (hq.imp_right fun ⟨i, _, h2, h3⟩ => ⟨i, h.tasks ▸ claim_lt hc h2, h3⟩)
  fixed c q hc hq := (h.out hc hq).2.2.2.1
  frame c bs d d' _ hQ hag := ⟨hQ.1, fun i h1 h2 => Good.congr (hQ.2 i h1 h2) fun q hq =>
    hag q (.inr (.inl ⟨i, h1, h2, hq⟩))⟩
  start c m0 tk _ hp hstk _ hm _ hl := by
    obtain ⟨p1, p2, p3, p4, p5, -, -, -, -, p6⟩ := hp
    exact ⟨⟨⟨p1.trans h.data, p2, p3, p4, p5, hstk⟩, p6, rfl, fun _ => rfl,
      ⟨fun w hw => absurd hw List.not_mem_nil, fun _ _ => rfl⟩, hl⟩, fun q hq => hm q (.inl hq),
      fun i h1 h2 => absurd h2 (by omega)⟩
  stable c m0 n tk st M hco hb hm _ hag := by
    obtain ⟨h1, h2, h3⟩ := hb
    refine ⟨h1.stable (Nat.le_trans (Nat.le_add_left _ _) h.roomRt) hco hm fun q hq => hag q (hq.imp_right fun hq =>
      .inr (.inr hq)), fun q hq => (hag q (.inr (.inl hq))).trans (h2 q hq), fun i hi1 hi2 => ?_⟩
    by_cases hi : i < c.stop
    · exact Good.congr (h3 i hi1 hi2) fun q hq => hag q (.inr (.inr (.inl ⟨i, hi1, hi, hq⟩)))
    · -- no boundary is past the last task
      exfalso
      obtain ⟨-, -, h1⟩ := h1
      match n, h1 with
      | 0, _ => omega
      | n + 1, .inl ⟨h4, _⟩ => omega
      | n + 1, .inr h4 =>
        have : c.start + n / 4 < c.stop := by
          change BrOwn k ka kf D x c m0 (c.start + n / 4) (n % 4) tk st at h4
          generalize n % 4 = e at h4
          match e, h4 with
          | 0, h4 => exact h4.1
          | 1, h4 => exact h4.1
          | 2, h4 => exact h4.1
          | e + 3, h4 => exact h4.1
        omega
  walk c m0 n γ st hco hn hb hg _ hpl htok _ _ _ _ :=
    walk_seg ⟨h, hco, hb.1.1, hb.2.1, hpl, htok, hg⟩ hn hb
  done c m0 tk st hco hb := by
    obtain ⟨⟨-, hdf, h1⟩, -, -⟩ := hb
    have hst := hco.1
    unfold segs at h1
    rw [Nat.add_comm 1] at h1
    rcases h1 with ⟨-, -, a, b, r, l⟩ | h1
    · exact ⟨a, b, r, hdf, l⟩
    · exfalso
      have e1 : 4 * (c.stop - c.start) / 4 = c.stop - c.start := Nat.mul_div_cancel_left _ (by decide)
      have e2 : 4 * (c.stop - c.start) % 4 = 0 := Nat.mul_mod_right _ _
      rw [e1, e2] at h1
      have := h1.1
      omega

end

section
variable [Host] {rt : Runtime} {S T off : Nat} {tbs : Nat → BitVec 64} {job : Job} {cell : BitVec 64} {σ : RtState}
  {lines : Nat → BitVec 64 × Nat} {e : MachineData} {x : BrArgs} {k ka kf kr N0 : Nat}

/-- **The claim of all tasks on the caller's thread.** -/
theorem lone_claim {Stp : MachineState → Prop} (L : LoneLib rt (tbs 0)) (h : BrAt (loneDisp rt S tbs off job cell σ lines e Stp) x k ka kf kr N0)
    (hpos : 0 < job.tasks)
    (hpre : ClaimPre S job cell (fun _ => True) (fun _ => False) (fun _ _ => True) ⟨0, job.tasks, 0⟩ e) (h0 : 0 < T)
    (ht : TlsScratch σ T tbs off lines e.dmem)
    (hoff : ∀ w < T, w ≠ 0 → ∀ q, InRange (scratchCell (tbs w) off) scratchCellBytes q →
      ¬ x.W ⟨0, job.tasks, 0⟩ q ∧ ¬ scratchRet e S q) :
    Eventually (step1 Host.exe) (fun st => Stp st ∨ LoneEnd (loneDisp rt S tbs off job cell σ lines e Stp) T x.W x.Q
      ⟨0, job.tasks, 0⟩ e st) ⟨e, job.entry⟩ :=
  LocalJob.lone (c := ⟨0, job.tasks, 0⟩) (m0 := e) (localJob h) rfl L h.entryOk (fun _ hs => hs)
    ⟨hpos, Nat.le_refl _, Nat.zero_lt_one⟩ hpre rfl (fun hx => hx.elim) rfl h0 ht hoff

end

end

#guard_axioms localJob
#guard_axioms lone_claim

end ProverX64V3Clmul.Ntt.BuiltRows
