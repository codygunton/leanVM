module

public import ProverAsm.Layout.TableFill.Now
public import ProverAsm.Layout.FnSite.Fn
public import ProverAsm.Layout.TableFill.Cols
public import ProverAsm.Layout.FillJob.Dispatch
public import ProverAsm.Commit.X64.Mem

/-!
# `Table::fill`: the job that the function dispatches

- `FillClaimIn`, `FillDispatchAt`: what a table's fill's trampoline supplies: its confined claims (the inline path
  runs one) and its dispatch from the
  pool's contract. Each table's job module proves them (`set_claim`, `set_dispatch`).
- `EnvIn`: the job's environment in the function's frame.
- `fillInv_of`: the job's invariant (`FillInv`) in the function's memory.
- `fillJob_at`: the job at the generic dispatch site (`FnSite.JobAt`): its bytes are the caller's (`Call.Usable`) or the frame's, and its claims write the
  windows of the height only.
-/

namespace ProverAsm.Layout.TableFill

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 ProverAsm.Contract.Layout ProverX64V3Clmul.Runtime
open ProverAsm.Layout.FnSite (SiteC FnC Caller Way JByte FrW JobAt Hole)
open ProverAsm.Commit.X64 (not_inRange_of_apart')
open ProverAsm.Model.Witness.Tables (TableKind runRows)

@[expose] public section

/-- **A table's fill's claims run confined**, with `Sd` bytes of stack. -/
def FillClaimIn [Host] (rt : Runtime) (Sd : Nat) (kind : TableKind) : Prop :=
  ∀ (T : Nat) (y : FillEnv) (vt : BitVec 64) (a : FillArgs) (tb : List (BitVec 64 × Nat)) (cell : BitVec 64),
    ClaimRunIn rt Sd T (fillJob kind y.data vt a.height) cell (FillInv kind y a tb) (FillBytes kind y a tb) (fillEff kind a) (fillW kind a)
      (fun _ ↦ FillRd kind y a tb) AtStop

/-- **A table's fill's claims run confined to any stops that `FillStop` allows**, with `Sd` bytes of stack. -/
def FillClaimS [Host] (rt : Runtime) (Sd : Nat) (kind : TableKind) : Prop :=
  ∀ (T : Nat) (y : FillEnv) (vt : BitVec 64) (a : FillArgs) (tb : List (BitVec 64 × Nat)) (cell : BitVec 64)
    (Stp : MachineState → Prop), FillStop a.trace a.prog Stp →
    ClaimRunIn rt Sd T (fillJob kind y.data vt a.height) cell
      (FillInv kind y a tb) (FillBytes kind y a tb) (fillEff kind a) (fillW kind a)
      (fun _ ↦ FillRd kind y a tb) Stp

/-- **A table's fill's claims run confined to the stops `Stp`**, with `Sd` bytes of stack: `FillClaimS` at one `Stp`. -/
def FillClaimAt [Host] (rt : Runtime) (Sd : Nat) (kind : TableKind) (Stp : MachineState → Prop) : Prop :=
  ∀ (T : Nat) (y : FillEnv) (vt : BitVec 64) (a : FillArgs) (tb : List (BitVec 64 × Nat)) (cell : BitVec 64),
    FillStop a.trace a.prog Stp →
    ClaimRunIn rt Sd T (fillJob kind y.data vt a.height) cell
      (FillInv kind y a tb) (FillBytes kind y a tb) (fillEff kind a) (fillW kind a)
      (fun _ ↦ FillRd kind y a tb) Stp

/-- `FillClaimS` gives the claims at each stop. -/
theorem FillClaimS.claimAt [Host] {rt : Runtime} {Sd : Nat} {kind : TableKind} (h : FillClaimS rt Sd kind)
    (Stp : MachineState → Prop) : FillClaimAt rt Sd kind Stp := fun T y vt a tb cell hst ↦ h T y vt a tb cell Stp hst

/-- `FillClaimIn` is `FillClaimAt` at the stop `AtStop`. -/
theorem FillClaimIn.claimAt [Host] {rt : Runtime} {Sd : Nat} {kind : TableKind} (h : FillClaimIn rt Sd kind) :
    FillClaimAt rt Sd kind AtStop := fun T y vt a tb cell _ ↦ h T y vt a tb cell

/-- Every stop entry is a stop that a dispatch's claims may reach. -/
theorem stopsOk_atStop [Kraken.Labels] : StopsOk AtStop :=
  ⟨fun _ h ↦ h, .inr fun _ h ↦ ⟨resumeUnwindLabel, by simp [resumeUnwindLabel, stopEntries], h⟩⟩

/-- **One table's contract at the stops `Stp`**: `FillClauseS` at one `Stp` (`StopsOk` given), for a caller that has the claims at that stop only. -/
def FillClauseAt [Host] (rt : Runtime) (S : Nat) (cell tb : BitVec 64) (off : Nat) (v : Kraken.Label) (kind : TableKind)
    (Stp : MachineState → Prop) : Prop :=
  ∀ σ T pool wp (sc : Scratches) a, sc.off = off → FillStop a.trace a.prog Stp → StopsOk Stp → ∀ m,
    Entry ⟨rt, S, σ, T, pool, wp, cell, tb, sc, kind, a, m, none⟩ → Eventually (step1 Host.exe)
      (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
        FillPost ⟨rt, S, σ, T, pool, wp, cell, tb, sc, kind, a, m, none⟩ st.data) ∨ Stp st) ⟨m, Kraken.label! v⟩

/-- With every stop entry a stop, it is `FillClaimIn`. -/
theorem FillClaimS.claim [Host] {rt : Runtime} {Sd : Nat} {kind : TableKind} (h : FillClaimS rt Sd kind) :
    FillClaimIn rt Sd kind := fun T y vt a tb cell ↦ h T y vt a tb cell AtStop inferInstance

/-- **A table's fill's dispatch from the pool's one contract**, with `Sd` bytes of stack a claim. -/
def FillDispatchAt [Host] (rt : Runtime) (Sd : Nat) (cell : BitVec 64) (off : Nat) (kind : TableKind)
    (Stp : MachineState → Prop) : Prop :=
  ∀ {T : Nat} {y : FillEnv} {vt : BitVec 64} {a : FillArgs} {tb : List (BitVec 64 × Nat)}
      {wp : BitVec 64} {σ : RtState} {tbs : Nat → BitVec 64}
    {lines : Nat → BitVec 64 × Nat} {o : MachineState} {m : MachineData} {slot priv : BitVec 64 → Prop} {out : Int64} {J₀ I : MachineState → Prop},
    FillStop a.trace a.prog Stp → DispatchAt rt Sd T tbs off (fillJob kind y.data vt a.height) cell σ lines wp o m slot
        priv out J₀ I Stp → FillInv kind y a tb m.dmem →
    (∀ i < 8, ¬ FillBytes kind y a tb (cell + BitVec.ofNat 64 i) ∧ ¬ CallGot (cell + BitVec.ofNat 64 i)) →
    (∀ stk mem, JobOk (dispOf rt Sd T tbs off (fillJob kind y.data vt a.height) cell σ lines 0 m slot priv Stp stk mem)
    (FillBytes kind y a tb)
      (fun _ ↦ FillRd kind y a tb) (fillW kind a)) →
    Eventually (step1 Host.exe) (fun st ↦ Stp st ∨ st.pc = out ∧ I st ∧ (∃ j, Waited (reg m .rdi) j st.data.dmem) ∧
      (∃ σ' lines', DrainEnd Sd T (fillJob kind y.data vt a.height) 0 (fillEff kind a) (LateFree σ wp T tbs) rt σ tbs off
        lines m { m with dmem := st.data.dmem } σ' lines') ∧ Woken T wp σ.thr m.dmem st.data.dmem) o

/-- **The claims give the dispatch.** -/
theorem FillClaimAt.dispatch [Host] {rt : Runtime} {Sd off : Nat} {cell : BitVec 64} {kind : TableKind}
    {Stp : MachineState → Prop} (h : FillClaimAt rt Sd kind Stp)
    (hd : DrainSpecMachine rt Sd cell off) : FillDispatchAt rt Sd cell off kind Stp :=
  fun hst hA hinv hcell hJ ↦ fill_dispatch (h _ _ _ _ _ _ hst) hd hA hinv hcell hJ

/-- **The job's environment `y` in memory `d`**, in the function's frame (`C.fsz` bytes from `F`) but for the context, and off the slots that the site
writes. -/
structure EnvIn [Kraken.Labels] (C : SiteC) (c : Call) (F : BitVec 64) (y : FillEnv) (d : DataMem) : Prop where
  env : FillEnvAt d c.kind y c.a
  data : y.data = F + BitVec.ofNat 64 C.env
  ctx : y.ctx = c.ctx
  frame : ∀ q, InRegions (fillEnvRegions c.kind y) q → ¬ InRange y.ctx 96 q → InRange F C.fsz q ∧ ¬ FrW C F q
  noWrap : ∀ r ∈ fillEnvRegions c.kind y, NoWrap r.1 r.2

end

public section

section
variable {kind : TableKind} {a : FillArgs}

theorem zip_filter_fst {α β : Type} (p : α → Prop) [DecidablePred p] :
    ∀ (l : List α) (m : List β), l.length ≤ m.length → ((l.zip m).filter fun x ↦ decide (p x.1)).map Prod.fst = l.filter fun x ↦ decide (p x)
  | [], _, _ => rfl
  | _ :: _, [], h => by simp at h
  | x :: l, y :: m, h => by
    simp only [List.length_cons, Nat.add_le_add_iff_right] at h
    by_cases hx : p x
    · simp [hx, zip_filter_fst p l m h]
    · simp [hx, zip_filter_fst p l m h]

/-- **The windows of the height are the nonempty windows' regions**, every window empty or of the height. -/
theorem fillColRegions_eq (hw : ∀ w ∈ a.windows, w.2 = 0 ∨ w.2 = a.height) : fillColRegions kind a = a.regions.filter (0 < ·.2) := by
  have h1 : fillColRegions kind a = ((a.windows.zip (kind.fill (a.ctx kind) a.out).toList).filter
      fun x ↦ decide (x.1.2 ≠ 0)).map (fun x ↦ (x.1.1, 8 * a.height)) := by
    simp [fillColRegions, fillCols, List.map_map, Function.comp_def]
  have h2 : ((a.windows.zip (kind.fill (a.ctx kind) a.out).toList).filter
      fun x ↦ decide (x.1.2 ≠ 0)).map (fun x ↦ (x.1.1, 8 * a.height)) =
      (a.windows.filter fun w ↦ decide (w.2 ≠ 0)).map (fun w ↦ (w.1, 8 * a.height)) := by
    rw [← zip_filter_fst (fun w : BitVec 64 × Nat ↦ w.2 ≠ 0) a.windows _
      (by rw [FillTramp.length_fill (kind := kind)]), List.map_map]
    rfl
  rw [h1, h2, FillArgs.regions, List.filter_map]
  have h3 : (a.windows.filter fun w ↦ decide (w.2 ≠ 0)) =
      a.windows.filter ((fun r : BitVec 64 × Nat ↦ decide (0 < r.2)) ∘ fun w ↦ (w.1, 8 * w.2)) :=
    List.filter_congr fun w _ ↦ by
      simp only [Function.comp_def]
      by_cases h : w.2 = 0 <;> simp [h, Nat.pos_of_ne_zero]
  rw [h3]
  refine List.map_congr_left fun w hw' ↦ ?_
  obtain ⟨hm, hne⟩ := List.mem_filter.mp hw'
  rcases hw w hm with h | h
  · simp [h] at hne
  · rw [h]

/-- `TABLES` in memory, for blocks that satisfy another property. -/
theorem gPowTablesMem_blocks [Kraken.Labels] {L L' : BitVec 64 × Nat → Prop} {d : DataMem} (h : GPowTablesMem L d) (hL : ∀ b ∈ gPowBlocks d, L' b) :
    GPowTablesMem L' d := by
  obtain ⟨h1, h2, h3, h4 | ⟨h4, h5⟩⟩ := h
  · exact ⟨h1, h2, h3, .inl h4⟩
  · refine ⟨h1, h2, h3, .inr ⟨h4, fun k hk ↦ ?_⟩⟩
    obtain ⟨buf, cap, a1, a2, a3, a4, -, a6⟩ := h5 k hk
    exact ⟨buf, cap, a1, a2, a3, a4, hL _ (vec_mem_gPowBlocks h4 hk a1 a2), a6⟩

/-- **A run of a tiling of every task leaves each window of the height holding its column.** With height `0` every column is empty. -/
theorem cols_of_run {d : DataMem} (hl : FillLayout kind a)
    (hrun : a.height ≠ 0 → ∃ T cs d0, Tiles T 0 ((a.height + runRows - 1) / runRows) cs ∧
      ∀ q, InRegions (fillColRegions kind a) q → d.get? q = (runClaims (fillEff kind a) cs d0).get? q) :
    ∀ i (h : i < a.windows.length), a.windows[i].2 = a.height → KsAt d a.windows[i].1 ((kind.fill (a.ctx kind) a.out).getD i #[]).toList := by
  intro i hi hh
  by_cases h0 : a.height = 0
  · have hs : ((kind.fill (a.ctx kind) a.out).getD i #[]).size = 0 := by
      have e : (a.out.getD i #[]).size = 0 := by
        simp [FillArgs.out, Array.getD_eq_getD_getElem?, hi, hh.trans h0]
      rw [← e]
      cases kind <;> exact (ProverAsm.Contract.Layout.runs_inv _ _ _ _ _ _ i).1
    rw [Array.eq_empty_of_size_eq_zero hs]
    exact ⟨by unfold NoWrap; simpa using (BitVec.isLt _).le, fun o ho ↦ absurd ho (Nat.not_lt_zero _)⟩
  · obtain ⟨T, cs, d0, ht, hag⟩ := hrun h0
    have hne : a.windows[i].2 ≠ 0 := by rw [hh]; exact h0
    refine ksAt_of_run hl ht (List.Perm.refl _) d0 hi hne fun o ho ↦ hag _ ⟨(a.windows[i].1, 8 * a.height), ?_, inRange_ofLt ho⟩
    have := FillTramp.fillAddrs_mem (kind := kind) hi hne
    obtain ⟨x, hx, e⟩ := List.mem_map.1 this
    exact List.mem_map.2 ⟨x, hx, by rw [e]⟩

end

section
variable [Kraken.Labels] {c : Call} (he : Entry c)
include he

/-- Two nonempty regions of the bytes that the fill writes, one of `l₁` and one of `l₂`, are apart. -/
theorem ws_apart {l₁ l₂ : List (BitVec 64 × Nat)} (hl : c.ws = l₁ ++ l₂) {q : BitVec 64} (h1 : InRegions l₁ q) : ¬ InRegions l₂ q := by
  rintro ⟨r', hr', h'⟩
  obtain ⟨r, hr, h⟩ := h1
  have hp := pos_of_inRange h
  have hp' := pos_of_inRange h'
  have hw := he.wsPw
  rw [hl, List.filter_append, List.pairwise_append] at hw
  have hap := hw.2.2 r (List.mem_filter.mpr ⟨hr, decide_eq_true hp⟩) r' (List.mem_filter.mpr ⟨hr', decide_eq_true hp'⟩)
  exact not_inRange_of_apart' hap (he.wsNw r (by rw [hl]; exact List.mem_append_left _ hr) hp)
    (he.wsNw r' (by rw [hl]; exact List.mem_append_right _ hr') hp') h h'

/-- A window is off `filled` and `IN_TASK`. -/
theorem win_off {q : BitVec 64} (h : InRegions c.a.regions q) : ¬ InRange (off c.ctx 96) 8 q ∧ ¬ InRange c.it 1 q := by
  have hx := ws_apart he (l₁ := c.a.regions) (l₂ := [(off c.ctx 96, 8), (c.it, 1)]) rfl h
  exact ⟨fun h ↦ hx ⟨_, List.mem_cons_self, h⟩, fun h ↦ hx ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, h⟩⟩

/-- `filled` is off `IN_TASK`. -/
theorem filled_off {q : BitVec 64} (h : InRange (off c.ctx 96) 8 q) : ¬ InRange c.it 1 q := fun h' ↦
  ws_apart he (l₁ := c.a.regions ++ [(off c.ctx 96, 8)]) (l₂ := [(c.it, 1)]) (by simp [Call.ws])
    ⟨_, List.mem_append_right _ List.mem_cons_self, h⟩ ⟨_, List.mem_cons_self, h'⟩

/-- A window of the height's byte is a window's. -/
theorem col_win {q : BitVec 64} (h : InRegions (fillColRegions c.kind c.a) q) : InRegions c.a.regions q := by
  rw [fillColRegions_eq he.winsH] at h
  obtain ⟨r, hr, hin⟩ := h
  exact ⟨r, (List.mem_filter.1 hr).1, hin⟩

omit he in
theorem win_ws {q : BitVec 64} (h : InRegions c.a.regions q) : InRegions c.ws q := by
  obtain ⟨r, hr, hin⟩ := h
  exact ⟨r, List.mem_append_left _ hr, hin⟩

/-- **The windows of the height do not wrap around and are pairwise apart.** -/
theorem fill_layout : FillLayout c.kind c.a := by
  have hcol : fillWindows c.kind c.a = c.a.regions.filter (0 < ·.2) := fillColRegions_eq (kind := c.kind) he.winsH
  rw [fillWindows_eq] at hcol
  have hpw := he.wsPw
  rw [show c.ws = c.a.regions ++ [(off c.ctx 96, 8), (c.it, 1)] from rfl, List.filter_append, List.pairwise_append] at hpw
  refine ⟨fun x hx ↦ ?_, by rw [hcol]; exact hpw.1⟩
  have hm : (x, 8 * c.a.height) ∈ c.a.regions.filter (0 < ·.2) := by rw [← hcol]; exact List.mem_map_of_mem hx
  obtain ⟨h1, h2⟩ := List.mem_filter.1 hm
  exact he.wsNw _ (List.mem_append_left _ h1) (of_decide_eq_true h2)

end

section
variable [Kraken.Labels] {C : SiteC} {c : Call} (he : Entry c) {F : BitVec 64} {y : FillEnv} {σ1 : RtState} {l1 : Nat → BitVec 64 × Nat} {d : DataMem}
include he

/-- **What the job's claims read**: the environment in the frame, or bytes that the caller gave and that the fill does not write. -/
theorem rd_cases (E : EnvIn C c F y d) {q : BitVec 64} (h : FillReads c.kind y c.a q ∨ InRegions (gPowBlocks c.m0.dmem) q) :
    (InRegions (fillEnvRegions c.kind y) q ∧ InRange F C.fsz q ∧ ¬ FrW C F q) ∨ c.Src q := by
  rcases h with (⟨r, hr, hin⟩ | h | h) | h
  · rcases List.mem_append.1 hr with hr | hr
    · by_cases hx : InRange y.ctx 96 q
      · refine .inr (.inl ?_)
        rw [E.ctx] at hx
        obtain ⟨j, hj, rfl⟩ := ProverAsm.Layout.FnSite.inRange_split hx
        exact he.ctxReads j hj
      · exact .inl ⟨⟨r, hr, hin⟩, E.frame q ⟨r, hr, hin⟩ hx⟩
    · exact .inr (.inr (.inl ⟨r, hr, hin⟩))
  · exact .inr (.inl h)
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr (.inl h))))

/-- **The job's invariant** in the function's memory `d`, with the environment `y` in its frame. `hF`: the frame is on the call's stack. -/
theorem fillInv_of (N : Now c σ1 l1 d) (E : EnvIn C c F y d) (hF : ∀ q, InRange F C.fsz q → scratchRet c.m0 c.S q) :
    FillInv c.kind y c.a (gPowBlocks c.m0.dmem) d := by
  have hsrc : ∀ q, c.Src q → d.get? q = c.m0.dmem.get? q := fun q h ↦ N.same (he.src q h).1 (he.src q h).2
  have hrdd : ∀ p, c.a.reads p → d.get? p = c.m0.dmem.get? p := fun p h ↦ hsrc p (.inl h)
  have h56 : ∀ q, InRange (addrOf gPowTablesLabel) 56 q → d.get? q = c.m0.dmem.get? q := fun q h ↦ hsrc q (.inr (.inr (.inl h)))
  obtain ⟨ht', hrc', hv'⟩ := rodata_agree (d := c.m0.dmem) (d' := d) (fun p hp ↦ hsrc p (.inr (.inl hp))) he.tables he.rc he.gInitVt
  have hl := fill_layout he
  obtain ⟨-, hb, hgb⟩ := N.tables he
  have stk : ∀ {q}, InRange F C.fsz q → ¬ InRegions c.ws q ∧ ¬ c.Src q := fun hq ↦
    ⟨fun h ↦ (he.wsUse _ h).1.stack (hF _ hq), fun h ↦ (he.src _ h).1.stack (hF _ hq)⟩
  have not_col : ∀ {q}, FillReads c.kind y c.a q ∨ InRegions (gPowBlocks c.m0.dmem) q → ¬ InRegions (fillColRegions c.kind c.a) q := fun h hc ↦ by
    have hw := win_ws (col_win he hc)
    rcases rd_cases he E h with ⟨-, h, -⟩ | h
    · exact (stk h).1 hw
    · exact (he.src _ h).2 hw
  have gm : GPowTablesMem (fun _ ↦ True) d := gPowTablesMem_agree (gPowTablesMem_blocks he.gTables.2 fun _ _ ↦ trivial) fun p hp ↦
    hp.elim (h56 p) fun h ↦ hsrc p (.inr (.inr (.inr (.inl h))))
  refine ⟨E.env, by rw [E.ctx]; exact he.det d hrdd, fun d' h' ↦ by rw [E.ctx]; exact he.det d' fun p hp ↦ (h' p hp).trans (hrdd p hp), he.winLen, he.winsH,
    ht', hrc', hv', ⟨gPowTablesMem_blocks gm fun b hb i hi ↦ ?_, hb, hgb⟩, fun r hr ↦ ?_, fun p hp ↦ ?_, fun p hp ↦ ?_, ⟨fun x hx ↦ ⟨fun i hi ↦ ?_, hl.noWrap x hx⟩, hl.apart, ?_, ?_⟩,
    fun p hp hr ↦ not_col (.inl hr) hp, he.keccakIn, fun p hp ↦ (he.wsUse p (win_ws (col_win he hp))).1.off.2.1⟩
  · -- `TABLES`' buffers: none of the job's other bytes
    rw [hgb] at hb
    have hq : InRegions (gPowBlocks c.m0.dmem) (b.1 + BitVec.ofNat 64 i) := ⟨b, hb, inRange_ofLt hi⟩
    have hs : c.Src (b.1 + BitVec.ofNat 64 i) := .inr (.inr (.inr (.inl hq)))
    refine ⟨?_, not_col (.inr hq)⟩
    rintro (hw | (⟨r, hr, hin⟩ | hr | hr))
    · exact (he.src _ hs).2 (win_ws hw)
    · rcases List.mem_append.1 hr with hr | hr
      · by_cases hx : InRange y.ctx 96 (b.1 + BitVec.ofNat 64 i)
        · rw [E.ctx] at hx
          obtain ⟨j, hj, e⟩ := ProverAsm.Layout.FnSite.inRange_split hx
          exact (he.readsGt _ (by rw [e]; exact he.ctxReads j hj)).2 hq
        · exact (stk (E.frame _ ⟨r, hr, hin⟩ hx).1).2 hs
      · exact (he.gbRod _ hq).1 ⟨r, hr, hin⟩
    · exact (he.readsGt _ hr).2 hq
    · exact (he.gbRod _ hq).2 hr
  · rcases List.mem_append.1 hr with hr | hr
    · exact E.noWrap r hr
    · exact (he.rodNw r hr).1
  · rcases rd_cases he E (.inl hp) with ⟨-, h, -⟩ | h
    · exact (N.stack he (hF _ h)).1
    · exact N.mapped (he.src _ h).1
  · -- what the claims read besides `TABLES`: not `TABLES`
    rcases hp with ⟨r, hr, hin⟩ | h
    · rcases List.mem_append.1 hr with hr | hr
      · by_cases hx : InRange y.ctx 96 p
        · rw [E.ctx] at hx
          obtain ⟨j, hj, rfl⟩ := ProverAsm.Layout.FnSite.inRange_split hx
          exact (he.readsGt _ (he.ctxReads j hj)).1
        · exact fun h ↦ (stk (E.frame _ ⟨r, hr, hin⟩ hx).1).2 (.inr (.inr (.inl h)))
      · obtain ⟨j, hj, rfl⟩ := ProverAsm.Layout.FnSite.inRange_split hin
        exact (he.rodNw r hr).2 j hj
    · exact (he.readsGt _ h).1
  · refine N.mapped (he.wsUse _ (win_ws (col_win he ⟨(x, 8 * c.a.height), ?_, inRange_ofLt hi⟩))).1
    obtain ⟨z, hz, e⟩ := List.mem_map.1 hx
    exact List.mem_map.2 ⟨z, hz, by rw [← e]⟩
  · intro _ _ h; obtain ⟨_, h, _⟩ := h; cases h
  · intro _ h; cases h

end

section
variable [Host] {C : SiteC} {c : Call} (he : Entry c) {Sd : Nat} {F : BitVec 64} {y : FillEnv} {σ1 : RtState} {l1 : Nat → BitVec 64 × Nat} {s : MachineData}
include he

/-- **A byte that the caller gave** is one that a job may use. -/
theorem jbyte (N : Now c σ1 l1 s.dmem) (hF : (rspOf c.m0).toNat - c.S ≤ F.toNat ∧ F.toNat ≤ (rspOf c.m0).toNat + 8) {q : BitVec 64} (h : c.Usable q) :
    JByte c.S c.σ c.T c.pool c.wp c.cell c.sc c.m0 F l1 σ1 s.dmem q := by
  refine ⟨N.mapped h, h.pool, N.off h, fun hx ↦ h.stack ?_⟩
  have h1 := he.rtPre.1.1
  have h2 := he.rtPre.1.2.1
  unfold scratchRet
  rw [Sym.inRange_iff (by rw [ProverAsm.Runtime.Fragment.sub_toNat h1]; omega), ProverAsm.Runtime.Fragment.sub_toNat h1]
  omega

/-- **The job at the site**, from the state `s` before the publication. -/
theorem fillJob_at {v : Label} (hv : (C.vt, v) ∈ tableFillVtables) (hC : C.Ok)
    (H : Caller C c.rt c.S Sd c.σ c.T c.pool c.wp c.cell c.sc [] (Kraken.label! v) c.m0 F) (hT : 2 ≤ c.T)
    (W : Way c.rt c.σ c.T c.pool c.wp c.cell (addrOf C.vt) c.sc [] c.m0 l1 σ1 s.dmem)
    (N : Now c σ1 l1 s.dmem) (E : EnvIn C c F y s.dmem) (hh : c.a.height < 2 ^ 64)
    (hn : (reg s C.nR).toNat = (c.a.height + runRows - 1) / runRows) {Stp : MachineState → Prop}
    (hD : FillDispatchAt c.rt Sd c.cell c.sc.off c.kind Stp) (hst : FillStop c.a.trace c.a.prog Stp) :
    JobAt C c.rt c.S Sd c.σ c.T c.pool c.wp c.cell c.sc c.m0 F l1 σ1 (fillJob c.kind y.data (addrOf C.vt) c.a.height)
      (FillBytes c.kind y c.a (gPowBlocks c.m0.dmem)) (fun _ ↦ FillRd c.kind y c.a (gPowBlocks c.m0.dmem)) (fillW c.kind c.a) (fillEff c.kind c.a)
      (InRegions (fillColRegions c.kind c.a)) Stp s := by
  have h0 := H.low
  have h1 := H.high
  have hF : (rspOf c.m0).toNat - c.S ≤ F.toNat ∧ F.toNat ≤ (rspOf c.m0).toNat + 8 := ⟨by omega, by omega⟩
  have hfs : ∀ q, InRange F C.fsz q → scratchRet c.m0 c.S q := fun q hq ↦ H.frame_stk hq
  have hinv := fillInv_of he N E hfs
  have hl := hinv.layout
  have notFr : ∀ {q}, ¬ scratchRet c.m0 c.S q → ¬ FrW C F q := fun h hx ↦ h (hfs _ (ProverAsm.Layout.FnSite.frW_frame hC hx))
  have hby : ∀ q, FillBytes c.kind y c.a (gPowBlocks c.m0.dmem) q → JByte c.S c.σ c.T c.pool c.wp c.cell c.sc c.m0 F l1 σ1 s.dmem q ∧ ¬ FrW C F q := by
    intro q hq
    have hr : InRegions c.a.regions q ∨ (FillReads c.kind y c.a q ∨ InRegions (gPowBlocks c.m0.dmem) q) := by
      rcases hq with (h | h) | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr h)
    rcases hr with h | h
    · have hu := (he.wsUse q (win_ws h)).1
      exact ⟨jbyte he N hF hu, notFr hu.stack⟩
    · rcases rd_cases he E h with ⟨-, h, hx⟩ | h
      · exact ⟨W.frame H h, hx⟩
      · have hu := (he.src q h).1
        exact ⟨jbyte he N hF hu, notFr hu.stack⟩
  have hcolJ : ∀ {q}, InRegions (fillColRegions c.kind c.a) q → FillBytes c.kind y c.a (gPowBlocks c.m0.dmem) q := fun h ↦ hinv.win_bytes h
  have hcell : ∀ i < 8, DispatchReads c.pool c.wp c.T c.cell c.m0.dmem (c.cell + BitVec.ofNat 64 i) := fun i hi ↦
    .inr (.inr (.inr (.inl (inRange_ofLt hi))))
  exact {
    data := E.data
    vtable := rfl
    tasks := hn.symm
    small := by show (c.a.height + runRows - 1) / runRows < 2 ^ 62; simp only [runRows]; omega
    byte := hby
    reads := fun _ q _ hq ↦ hq.elim (fun h ↦ .inl (.inl (.inr h))) fun h ↦ h.imp_left .inr
    writes := fun _ q _ hq ↦ ⟨hcolJ (fillW_windows hq), fillW_windows hq⟩
    wr := fun q hq ↦ by
      have hw := win_ws (col_win he hq)
      obtain ⟨hu, hp, ht⟩ := he.wsUse q hw
      exact ⟨hcolJ hq, hp, fun h ↦ (he.src q (.inr (.inr (.inr (.inr (.inl ⟨_, hv, h⟩)))))).2 hw, ht hT, fun h ↦
          hu.stack (hfs q h)⟩
    run := fun hA hag hJ ↦ hD hst hA (fillInv_transfer hinv (fun p hp ↦ hag p (hp.elim (fun h ↦ .inl (.inr h)) .inr))
        fun p hp ↦ by rw [hag p (hcolJ hp)]; exact (hby p (hcolJ hp)).1.mapped)
      (fun i hi ↦ ⟨fun h ↦ (hby _ h).1.pool (.inr (.inl (inRange_ofLt hi))), fun h ↦
          h.not_apart (he.shared.2.2.2.1 _ (.inl (hcell i hi))).2.2.1⟩) hJ
    loc := fun {m m' σ' l'} D hag q hn hw ↦ by
      obtain ⟨cs, -, hs⟩ := D.run
      rw [hs q fun hx ↦ hn (by
        rcases hx with h | h | h | ⟨h, -⟩
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inr (.inr (.inl h))
        · exact .inr (.inr (.inr h)))]
      exact runClaims_get?_of (W := fillW c.kind c.a) (fun x d p hp ↦ get?_wordsEff_not hl.noWrap x d fun k hk ↦ hp ⟨k, hk⟩)
        (fun x hx ↦ hw (fillW_windows hx)) cs m.dmem }

end

#guard_axioms ProverAsm.Layout.TableFill.fillInv_of
#guard_axioms ProverAsm.Layout.TableFill.fillJob_at
#guard_axioms ProverAsm.Layout.TableFill.cols_of_run

end

end ProverAsm.Layout.TableFill
