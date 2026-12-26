module

public import ProverX64V3Clmul.Ntt.Transform.ValGaHin
public import ProverX64V3Clmul.Ntt.Transform.ValKitDrain
public import ProverX64V3Clmul.Ntt.Transform.ValDpJob
public import ProverX64V3Clmul.Ntt.Transform.ValDpSeg

/-!
# The deep pass's dispatch's head with no sink (the race-free route)

`Call.dp_hin`: what `Call.seg_dp` takes at the deep pass's head (`c1022`) when the plan does not fuse rows, the
kit's facts there (`KitIn`) at the site's facts `Call.dpValK` (`JobVal` of the claims `Call.dpEffS`, `Same`
`CellSame`, the empty heap) and `drain`'s and the trampoline's preconditions `Call.dpPreDN`, `Call.dpPreIN`: from
the fact at `c1022` (`Call.DpAt`'s task count and TLS block, phase `3`'s `Call.TabAt`), the deep job's contract
(`Call.dp_jobSpec`, `Call.dp_jobSpec_noSink`), the pool's for race-free jobs (`DrainSpecRaceFree`), the futex wake's
(`FutexWakeSpec`) and the stacks within `transform`'s below its frame. `kit_drain` runs the claims in tiling order
(`DrainPost.ranInOrder`); the claims are race-free (`Call.dp_race`) and equal up to worker `0`'s cell
(`Call.dp_upTo`).

- `Call.dp_rsN`: with no sink, a region of the job is a frame word (`Call.dpFr`) or a read-only region.
- `Pre.dp_frB`: a byte of a frame word is at an offset in `[40, 576)` off `[104, 108)` (the kit's lock slot's).
- `Pre.dpRo_safe`: a read-only byte is safe, apart from the GOT slots and off the window's words.
- `Call.dp_invMove`: with no sink, the job's invariant moves to memory that agrees on the job's regions and maps
  the window.

Named hypotheses of `Call.dp_hin` beyond the callees and the allocator (`Call.dp_jobSpec`'s): the pool's `hd`, the
futex wake's `hw`, the stacks `hSd`, `hSw`. `Call.dp_jobSpec`'s `hw0` (the window's address nonzero) is asked only
when the plan fuses rows (the job defers), so here it is vacuous.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverX64V3Clmul.DispKit
open ProverAsm.Contract.Commit.TransformJobs

@[expose] public section

/-- A `JobVal` with no freed byte and its claims keeping the live blocks is one with any freed bytes. -/
theorem jobVal_free [Kraken.Labels] {T n : Nat} {eff : Claim → DataMem → DataMem}
    {Same : DataMem → DataMem → Prop} {Bf Free : BitVec 64 → Prop} {tbs : Nat → BitVec 64} {off : Nat}
    {H : DataMem → List (BitVec 64 × Nat)} {Keep : Prop} {σ σ' : RtState} {lines lines' : Nat → BitVec 64 × Nat}
    {m m' : MachineData} (h : JobVal T n eff Same Bf (fun _ ↦ False) tbs off H Keep σ lines σ' lines' m m')
    (hk : Keep) :
    JobVal T n eff Same Bf Free tbs off H True σ lines σ' lines' m m' :=
  let ⟨⟨cs, d, ht, hs, ho⟩, hj, hl⟩ := h
  ⟨⟨cs, d, ht, hs, fun q hb _ hr ↦ ho q hb id hr⟩, hj, fun _ ↦ hl hk⟩

section
variable [Host] {c : Call}

omit [Host] in
/-- The deep pass's vtable and trampoline are `transform`'s. -/
theorem dpK_vt : (dpK.vt, dpK.tramp) ∈ transformVtables :=
  List.mem_cons_of_mem _ List.mem_cons_self

/-- **`drain`'s precondition at the deep site with no sink**: `TransformPre`'s table buffers `ev`, `tb` (`Call.DpTab`,
`Call.TabOk`) and `DrainIn` for the deep job, its invariant, bytes and readiness, the empty heap, the output's bytes
the window's words and the workers' `SCRATCH` cells. -/
def Call.dpPreDN (Sd : Nat) (σ : RtState) (lines : Nat → BitVec 64 × Nat) (m : MachineData) : Prop :=
  ∃ ev tb, c.DpTab ev tb ∧ c.TabOk ev tb ∧
    DrainIn c.rt Sd c.T c.sc.tbs c.sc.off (dpK.job (c.kctx 0) c.dpN) (c.dpArgs ev tb).Inv
      ((c.dpArgs ev tb).bytes c.J) (c.dpArgs ev tb).ready (fun _ ↦ []) (fun q ↦ c.dpWin q ∨ c.dpFree q) σ lines m

/-- **The trampoline's precondition at the deep site with no sink**, as `Call.dpPreDN`. -/
def Call.dpPreIN (Sd : Nat) (σ : RtState) (lines : Nat → BitVec 64 × Nat) (m : MachineData) : Prop :=
  ∃ ev tb, c.DpTab ev tb ∧ c.TabOk ev tb ∧
    TrampIn c.rt Sd c.T c.sc.tbs c.sc.off (dpK.job (c.kctx 0) c.dpN) c.cell (c.dpArgs ev tb).Inv
      ((c.dpArgs ev tb).bytes c.J) (c.dpArgs ev tb).ready (fun _ ↦ []) (fun q ↦ c.dpWin q ∨ c.dpFree q) σ lines m

/-- The kit's job is the deep job (`Call.dp_envEq`). -/
theorem Call.dp_jobEq (w0 : Nat) (ev tb : BitVec 64) :
    dpK.job (c.kctx w0) c.dpN = (c.dpArgs ev tb).job :=
  congrArg (fun e ↦ (⟨e, addrOf deepInPlaceVtableLabel, c.a.windowRows / 2 ^ c.dpLt,
    vtEntry deepInPlaceVtableLabel⟩ : Job)) (c.dp_envEq (kc := c.kctx w0) (g := fun _ ↦ c.tpB) rfl rfl ev tb).symm

/-- **With no sink, a region of the job is a frame word or a read-only region.** -/
theorem Call.dp_rsN (hnf : c.plan.fusesRows = false) {ev tb : BitVec 64} {r : BitVec 64 × Nat}
    (hr : r ∈ (c.dpArgs ev tb).rs) : r ∈ c.dpFr ∨ r ∈ c.dpRo ev tb := by
  rw [Call.dpArgs_rs] at hr
  rcases List.mem_append.mp hr with hr | hA8
  · rcases List.mem_append.mp hr with hr | hSl
    · rcases List.mem_append.mp hr with hr | hTls
      · rcases List.mem_append.mp hr with hr | hTab
        · rcases List.mem_append.mp hr with hFr | hNtt
          · exact .inl hFr
          · exact .inr (List.mem_append_left _ (List.mem_append_left _ hNtt))
        · exact .inr (List.mem_append_left _ (List.mem_append_right _ hTab))
      · exact .inr (List.mem_append_right _ hTls)
    · have hf := (c.dpSink_toList hSl).1
      rw [hnf] at hf
      cases hf
  · have hf := (c.dpSink_toList hA8).1
    rw [hnf] at hf
    cases hf

/-- **A byte of the job's frame words** is at an offset in `[40, 576)`, off `[104, 108)` (the kit's lock slot's). -/
theorem Pre.dp_frB (h : Pre c) {r : BitVec 64 × Nat} (hr : r ∈ c.dpFr) {q : BitVec 64} (hq : InRange r.1 r.2 q) :
    ∃ o, 40 ≤ o ∧ o < 576 ∧ (o < 104 ∨ 108 ≤ o) ∧ q = c.tpB + BitVec.ofNat 64 o := by
  simp only [Call.dpFr, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals dsimp only at hq
  all_goals first
    | (rw [add_add_ofNat] at hq
       obtain ⟨o', h1, h2, rfl⟩ := h.frameByte (by decide) hq
       exact ⟨o', by omega, by omega, by omega, rfl⟩)
    | (obtain ⟨o', h1, h2, rfl⟩ := h.frameByte (by decide) hq
       exact ⟨o', by omega, by omega, by omega, rfl⟩)

/-- **The head's frame bytes** of the job's frame words are none the deep dispatch writes. -/
theorem dp_notDispW {w0 : Nat} {σc : RtState} {lines : Nat → BitVec 64 × Nat} {d : MachineData}
    (hI : HeadInv dpK (c.kctx w0) σc lines d) {o : Nat} (h1 : 40 ≤ o) (h2 : o < 576) (h3 : o < 104 ∨ 108 ≤ o) :
    ¬ DispW dpK (c.kctx w0) d (c.tpB + BitVec.ofNat 64 o) ∧
      InRange (c.kctx w0).base dpK.fsz (c.tpB + BitVec.ofNat 64 o) := by
  have he : c.tpB + BitVec.ofNat 64 o = (c.kctx w0).base + BitVec.ofNat 64 (o + 8) :=
    (kbase_off (fun _ ↦ c.tpB) o).symm
  rw [he]
  refine ⟨notDispW_frame hI (by omega) (by show o + 8 < 640; omega) fun s hs ↦ ?_,
    inRange_of_lt _ (by show o + 8 < 640; omega)⟩
  have hsl : ∀ s ∈ dpK.slots, s.1 + s.2.1 ≤ 32 ∨ (s.1 = 112 ∧ s.2.1 = 4) := by decide
  have := hsl s hs
  exact offSlot_of hI.fr (by show o + 8 < 640; omega) (by show s.1 + s.2.1 ≤ 640; omega) (by omega)

/-- **A read-only byte of the job** (the table with its buffers, `twiddle`'s tables, `SCRATCH`'s `tls_index`): safe,
apart from the GOT slots, off the window's words. -/
theorem Pre.dpRo_safe (h : Pre c) {ev tb : BitVec 64} (hok : c.TabOk ev tb) {p : BitVec 64}
    (hp : InRegions (c.dpRo ev tb) p) : c.ArgSafe p ∧ GotApart p 1 ∧ ¬ c.dpWin p := by
  obtain ⟨r, hr, hin⟩ := hp
  rcases List.mem_append.mp hr with hr | hr
  · rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨s1, s2, s3, -⟩ := hok.safe p ⟨r, List.mem_cons_of_mem _ (List.mem_append_left _ hr), hin⟩
      exact ⟨s1, s2, s3⟩
    · obtain ⟨s1, s2, s3, -⟩ := hok.safe p ⟨r, List.mem_cons_of_mem _ (List.mem_append_right _ hr), hin⟩
      exact ⟨s1, s2, s3⟩
  · simp only [tlsIndexRegions, List.map_cons, List.map_nil, List.mem_singleton] at hr
    subst hr
    have hro' := h.argSafe_ro ⟨_, List.mem_append_right _ (List.mem_singleton_self _), hin⟩
    exact ⟨hro'.1, (h.jobByte (.inr (.inr (by rw [tlsIndex_eq]; exact hin)))).2, hro'.2⟩

/-- **With no sink, the job's invariant moves** to memory that agrees on the job's regions and maps the window. -/
theorem Call.dp_invMove (hnf : c.plan.fusesRows = false) {ev tb : BitVec 64} {d0 d : DataMem}
    (hI : (c.dpArgs ev tb).Inv d0) (hag : ∀ p, InRegions (c.dpArgs ev tb).rs p → d.get? p = d0.get? p)
    (hwin : Mapped d c.a.w c.dpNB) : (c.dpArgs ev tb).Inv d := by
  have hns : ∀ s, s ∉ (c.dpArgs ev tb).sink := fun s hs ↦ by
    have hf := (c.dpSink_mem hs).1
    rw [hnf] at hf
    cases hf
  exact Deep.DArgs.inv_iff.mpr ⟨Deep.DArgs.E.of_agree (Deep.DArgs.inv_iff.mp hI).1 hag hwin,
    fun s hs ↦ absurd hs (hns s), fun s hs ↦ absurd hs (hns s)⟩

/-- **The deep pass's dispatch's head with no sink**: the kit's facts (`KitIn`) at `c1022`, from the fact there,
under the deep job's contract's premises (`Call.dp_jobSpec`'s callees and allocator), the pool's for
race-free jobs (`DrainSpecRaceFree`, `Deep.deepSd S0 Ss` bytes of stack for the claims), the futex wake's
(`FutexWakeSpec`, `Sw` bytes) and the stacks within `transform`'s below its frame. -/
theorem Call.dp_hin {k Sw : Nat} (h : Pre c) (hnf : c.plan.fusesRows = false) {rt : Runtime} {St Ss : Nat}
    {cl tbk : BitVec 64} {offk : Nat} (hc : c.Of rt St Ss cl tbk offk) {S0 Salloc kd kr ka kf : Nat}
    (hkd : Placed ProverX64V3Clmul.Ntt.DeepDeepPassClosure0.code kd)
    (htls : TlsGetAddrSpec rt (Deep.deepSc S0 Ss) (c.sc.tbs 0)) (hplt : PltJmp "__tls_get_addr")
    (hset : MemsetSpec (Deep.deepSc S0 Ss)) (hpr : Placed ProverX64V3Clmul.Runtime.Register.code kr)
    (hdk : DfKept) (hcxa : CxaThreadAtexitSpec rt (Deep.deepSrg S0 Ss))
    (hpa : Placed ProverX64V3Clmul.Std.AllocGlobal2.code ka)
    (hpf : Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf)
    (hpm : PosixMemalignSpec rt Salloc) (hcpy : MemcpySpec Salloc) (hfree : FreeSpec rt Salloc)
    (hres : Deep.Sres Salloc ProverAsm.Runtime.X64.ReservePcs.Rf ≤ Deep.deepSc S0 Ss)
    (hrl : Deep.RunLayersSpecD (Deep.deepSr S0 Ss))
    (hd : DrainSpecRaceFree rt (Deep.deepSd S0 Ss) c.cell c.sc.off) (hw : FutexWakeSpec Sw)
    (hSd : Deep.deepSd S0 Ss + drainFrame + 8 + fsz ≤ c.S) (hSw : Sw + 8 + fsz ≤ c.S)
    (g : Nat → BitVec 64) (st : MachineState)
    (hA : At2 k c.m0 fsz c.Out (c.heap 1022) c1022 (fact c c.pm 1022) g st) :
    KitIn dpK k c.Out (c.dpBfD st.data) c.dpValK (c.dpPreDN (Deep.deepSd S0 Ss)) (c.dpPreIN (Deep.deepSd S0 Ss))
      g (g 8) c.rt c.tpX (c.DpHd g) st.data := by
  have hrt := hc.hrt
  subst hrt
  have eBf : c.dpBfD st.data = fun q ↦ c.dpWin q ∨ c.dpFree q := by
    funext q
    simp only [Call.dpBfD, hnf, Bool.false_eq_true, ↓reduceIte]
  have eV : c.dpValK = fun σ l σ' l' m m' ↦ JobVal c.T c.dpN c.dpEffS (CellSame (c.sc.tbs 0) c.sc.off)
      (fun q ↦ c.dpWin q ∨ c.dpFree q) c.dpFree c.sc.tbs c.sc.off (fun _ ↦ []) True σ l σ' l' m m' := by
    funext σ l σ' l' m m'
    simp only [Call.dpValK, hnf, Bool.false_eq_true, ↓reduceIte]
  rw [eBf, eV]
  obtain ⟨⟨-, hb⟩, -, h17, h8, hmem⟩ := hA.p
  have hdp : c.DpAt g := hb.seg.2.2.2.2 rfl
  rw [c.memAt_eq (i := 1022) (by decide)] at hmem
  obtain ⟨⟨_, _, _, -, σ', l', hdn', hJH', hit, -, hro⟩, htabP⟩ := hmem
  obtain ⟨hdn, hJH⟩ := Call.hoRt_spec ⟨σ', l', hdn', hJH'⟩
  set σc := (c.hoRt st.data).1
  set lines := (c.hoRt st.data).2
  have hS : fsz + 8 ≤ c.S := by unfold drainFrame at hSd; omega
  have hD := hdn.choose_spec.1
  obtain ⟨w0, hw0', hlt⟩ := hD.2.2.1.1.2.2.1
  have hI : HeadInv dpK (c.kctx w0) σc lines st.data := h.headInv hS rfl dpK_vt hdn hit hro hw0' hlt
  have hkS : (c.kctx w0).S = c.S - fsz := rfl
  -- `TransformPre`'s table buffers, the table as at the entry
  obtain ⟨ev, tb, htab⟩ := h.dpTab
  have hok : c.TabOk ev tb := by
    obtain ⟨ev', tb', hok', -⟩ := htabP
    obtain ⟨rfl, rfl⟩ := nttAt_unique htab.1 hok'.ntt
    exact hok'
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, hIDP, -⟩ := h.pre
  obtain ⟨-, hfr, hheld, -⟩ := h.dp_rows
  have hN : c.dpNB ≤ 2 ^ 64 := Nat.le_trans (Nat.le_add_left _ _) h.win_noWrap
  -- the workers' `SCRATCH` cells: the scratches' regions, none of a safe byte's
  have hsc : ∀ i < c.T, ∀ p, InRange (scratchCell (c.sc.tbs i) c.sc.off) scratchCellBytes p →
      InRegions (c.sc.regions c.T) p := fun i hi p hc ↦
    ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, hc⟩
  have hcell := h.cell_off hS (K := dpK) rfl hdn w0
  have hbf : ∀ q, (c.dpWin q ∨ c.dpFree q) → ¬ dpK.Stk (c.kctx w0) q ∧
      ¬ (c.kctx w0).X.Shared lines st.data.dmem q :=
    fun q hq ↦ hq.elim (fun hw' ↦ let hsf := h.argSafe (.inl hw')
      ⟨hsf.notStk hS rfl w0, hsf.notShared hdn w0⟩) fun ⟨i, hi, hc⟩ ↦ hcell i hi q hc
  have hBfA : ∀ q, (c.dpWin q ∨ c.dpFree q) → c.ArgSafe q → ¬ c.dpWin q → False :=
    fun _ hq hsf hnw' ↦ hq.elim hnw' fun ⟨i, hi, hc⟩ ↦ hsf.scr (hsc i hi _ hc)
  have hwcell : ∀ p, InRange c.a.w c.dpNB p → ¬ ScratchCellByte (c.sc.tbs 0) c.sc.off p :=
    fun p hp hc ↦ (h.argSafe (.inl hp)).scr (hsc 0 h.T_pos p hc)
  have hwc : ∀ i < 8, ¬ InRange c.a.w c.dpNB (c.cell + BitVec.ofNat 64 i) := fun i hi hq ↦
    (h.argSafe (.inl hq)).reads (.inr (.inr (.inr (.inl (ProverAsm.Commit.X64.inRange_add _ hi)))))
  -- a region's byte of the job: off the window's words and off worker `0`'s cell
  have rsOff : ∀ {ev' tb'}, c.DpTab ev' tb' → c.TabOk ev' tb' → ∀ p, InRegions (c.dpArgs ev' tb').rs p →
      ¬ c.dpWin p ∧ ¬ ScratchCellByte (c.sc.tbs 0) c.sc.off p := by
    rintro ev' tb' ⟨-, hR⟩ hok' p ⟨r, hr, hin⟩
    rcases c.dp_rs_cases hr with ⟨o, n, hon, hn, rfl⟩ | hr | ⟨hf, -⟩
    · exact ⟨((c.dp_frame h hon hn).2 p hin).2, fun hc ↦ hIDP.2.1 p (hsc 0 h.T_pos p hc) (h.frame_sr (by omega) hin)⟩
    · exact ⟨(c.dp_ro h hR hr).2 p hin, fun hc ↦ (h.dpRo_safe hok' ⟨r, hr, hin⟩).1.scr (hsc 0 h.T_pos p hc)⟩
    · rw [hnf] at hf
      cases hf
  -- a region's byte of the job at the head: off the call's stack and the shared bytes, or a frame byte the
  -- dispatch does not write; off the runtime's, or in the kit's frame
  have rsHead : ∀ p, InRegions (c.dpArgs ev tb).rs p →
      ((¬ dpK.Stk (c.kctx w0) p ∧ ¬ (c.kctx w0).X.Shared lines st.data.dmem p) ∨
        (InRange (c.kctx w0).base dpK.fsz p ∧ ¬ DispW dpK (c.kctx w0) st.data p)) ∧
      ((¬ dpK.Stk (c.kctx w0) p ∧ OffRt σc (c.kctx w0).X.T (c.kctx w0).X.tbs (c.kctx w0).X.off lines p) ∨
        ∃ o, 16 ≤ o ∧ o < dpK.fsz ∧ p = (c.kctx w0).base + BitVec.ofNat 64 o) := by
    rintro p ⟨r, hr, hin⟩
    rcases c.dp_rsN hnf hr with hr | hr
    · obtain ⟨o, h1, h2, h3, rfl⟩ := h.dp_frB hr hin
      exact ⟨.inr ⟨(dp_notDispW hI h1 h2 h3).2, (dp_notDispW hI h1 h2 h3).1⟩,
        .inr ⟨o + 8, by omega, by show o + 8 < 640; omega, (kbase_off (fun _ ↦ c.tpB) o).symm⟩⟩
    · obtain ⟨hsf, hg, -⟩ := h.dpRo_safe hok ⟨r, hr, hin⟩
      exact ⟨.inl ⟨hsf.notStk hS rfl w0, hsf.notShared hdn w0⟩, .inl ⟨hsf.notStk hS rfl w0, hsf.offRt hg hdn⟩⟩
  -- the job's bytes for `drain` and the trampoline
  have hJ : ∀ p, (c.dpArgs ev tb).bytes c.J p →
      (¬ dpK.Stk (c.kctx w0) p ∧ OffRt σc (c.kctx w0).X.T (c.kctx w0).X.tbs (c.kctx w0).X.off lines p) ∨
      ∃ o, 16 ≤ o ∧ o < dpK.fsz ∧ p = (c.kctx w0).base + BitVec.ofNat 64 o := by
    rintro p (⟨r, hr, hin⟩ | ⟨hs, -⟩)
    · rcases List.mem_append.mp hr with hr | hr
      · exact (rsHead p ⟨r, hr, hin⟩).2
      · obtain rfl := List.mem_singleton.mp hr
        let hsf := h.argSafe (.inl hin)
        exact .inl ⟨hsf.notStk hS rfl w0, hsf.offRt (h.win_got hin) hdn⟩
    · have hn : (c.dpArgs ev tb).sink = none := c.dpSink_of_not hnf
      rw [hn] at hs
      cases hs
  -- the job's invariant at the head, and in any memory that keeps the head's bytes the dispatch keeps
  have hInv0 : (c.dpArgs ev tb).Inv st.data.dmem := c.dp_inv hA htab fun s hs ↦ by
    have hf := (c.dpSink_mem hs).1
    rw [hnf] at hf
    cases hf
  have hmap0 : Mapped st.data.dmem c.a.w c.dpNB := (Deep.DArgs.inv_iff.mp hInv0).1.2.2.2.2.2.1
  have hInvD : ∀ d : DataMem, (∀ q, (¬ dpK.Stk (c.kctx w0) q ∧ ¬ (c.kctx w0).X.Shared lines st.data.dmem q) ∨
      (InRange (c.kctx w0).base dpK.fsz q ∧ ¬ DispW dpK (c.kctx w0) st.data q) →
      d.get? q = st.data.dmem.get? q) → Kept st.data.dmem d → (c.dpArgs ev tb).Inv d := fun d hag hk ↦
    c.dp_invMove hnf hInv0 (fun p hp ↦ hag p (rsHead p hp).1) fun i hi ↦ hk _ (hmap0 i hi)
  -- the claims: race-free, equal up to worker `0`'s cell
  have hu := c.dp_upTo hN hfr hheld hwcell
  obtain ⟨hcf, hrace, hcom⟩ := c.dp_race hN hfr hheld hwc
  have hcom' : CommuteUpTo (CellSame (c.sc.tbs 0) c.sc.off) c.dpEffS := fun c1 c2 hc12 d p _ ↦ by
    rw [hcom c1 c2 hc12 d]
  have hnLt : c.dpN < 2 ^ 64 := hdp.cnt ▸ (g 31).isLt
  have hSd' : Deep.deepSd S0 Ss + drainFrame + 8 ≤ (c.kctx w0).S := by rw [hkS]; omega
  have hSi : Deep.deepSd S0 Ss + 8 ≤ (c.kctx w0).S := by rw [hkS]; unfold drainFrame at hSd; omega
  -- the deep job's contract with no sink, at the kit's job
  have hjs := fun {ev' tb' : BitVec 64} (htab' : c.DpTab ev' tb') ↦
    c.dp_jobSpec_noSink h hnf (c.dp_jobSpec h hc htab' hkd htls hplt hset hpr hdk hcxa hpa hpf hpm hcpy hfree
      hres hrl (fun hf ↦ by rw [hnf] at hf; cases hf) (fun hf ↦ by rw [hnf] at hf; cases hf)
      (fun hf ↦ by rw [hnf] at hf; cases hf) (fun hf ↦ by rw [hnf] at hf; cases hf)
      (fun hf ↦ by rw [hnf] at hf; cases hf))
  refine ⟨c.kctx w0, σc, lines, c.dpN, Deep.deepSd S0 Ss, Deep.deepSd S0 Ss, Sw,
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, by unfold kbase; rw [h17]; rfl, hI, hb.b0.df, ?_, ?_, hnLt, hSd',
      by rw [hkS]; omega, hw, hbf, ?_,
      fun st' hA' ↦ ⟨ev, tb, htab, hok, drainIn_of_head hI hA' hSd'
        (fun d hag hk ↦ ⟨hInvD d hag hk, fun _ _ _ ↦ c.dp_ready_noSink hnf ev tb _ _⟩) hJ hcell hbf⟩,
      c.kit_cov h hS rfl (by decide) hdn hI hbf hBfA h17, c.kit_keep h hS rfl (by decide) hdn hI hbf hBfA h8⟩,
    ⟨hSi, ?_, fun st' hA' ↦ ⟨ev, tb, htab, hok, trampIn_of_head hI hA' hSi
      (fun d hag hk ↦ ⟨hInvD d hag hk, fun _ _ ↦ c.dp_ready_noSink hnf ev tb _ _⟩) hJ hcell hbf⟩, fun hn0' ↦ ?_⟩,
    h, ⟨w0, rfl⟩, rfl, hdn, hJH, hdp, hA.p⟩
  · -- `IN_TASK`'s address: RAX (the dispatcher's block) plus `IN_TASK@DTPOFF`
    show (Sym.bin .add .W64 (.reg .rax) (.label ProverAsm.Runtime.inTaskDtpoffLabel)).eval _ = _
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [show (dpK.headEnv (c.kctx w0) st.data).regs .rax = st.data.regs.get64 .rax from rfl,
      hA.m.regs .rax _ rfl]
    show g 30 + _ = c.sc.tbs 0 + addrOf inTaskDtpoffLabel
    rw [hdp.tls]
    rfl
  · -- the count: R14, the window's rows by `2^log_task`
    show st.data.regs.get64 .r14 = _
    rw [hA.m.regs .r14 _ rfl]
    exact (ofNat_eq_of_toNat hdp.cnt).symm
  · -- `drain`'s contract
    intro m ⟨hpre, ev', tb', htab', hok', hin⟩
    obtain ⟨hjob, -, hkl⟩ := hjs htab'
    rw [← c.dp_jobEq w0 ev' tb'] at hjob hkl
    have hBfK : ∀ q, ¬ (c.dpWin q ∨ c.dpFree q) → (∀ cl, ¬ c.dpWr cl q) ∧ ¬ False ∧ (∀ _d : DataMem, ¬ False) ∧
        ¬ ScratchCellByte (c.sc.tbs 0) c.sc.off q :=
      fun q hq ↦ ⟨fun _ hw' ↦ hq (.inl hw'.1), id, fun _ ↦ id, fun hc ↦ hq (.inr ⟨0, h.T_pos, hc⟩)⟩
    refine (kit_drain (w0 := (c.kctx w0).X.w0) (σ := σc) (lines := lines) hd hu hjob (fun _ ↦ rfl)
      (fun _ _ _ ↦ rfl) hcf
      (fun d d' hI' hk hs ↦ c.dp_invMove hnf hI' (fun p hp ↦ hs p fun ⟨_, hw'⟩ ↦ (rsOff htab' hok' p hp).1 hw'.1)
        fun i hi ↦ hk _ ((Deep.DArgs.inv_iff.mp hI').1.2.2.2.2.2.1 i hi))
      (fun cl _ d' _ _ _ ↦ c.dp_ready_noSink hnf ev' tb' cl d')
      (fun d d' hs hI' ↦ c.dp_invMove hnf hI' (fun p hp ↦ hs p (rsOff htab' hok' p hp).2) fun i hi ↦ by
        rw [hs _ (hwcell _ (ProverAsm.Commit.X64.inRange_add _ hi))]
        exact (Deep.DArgs.inv_iff.mp hI').1.2.2.2.2.2.1 i hi)
      (fun cl _ d' _ _ ↦ c.dp_ready_noSink hnf ev' tb' cl d') (freeFrame_none _ _ _) hrace
      (fun _ hp ↦ False.elim hp) hcom' hBfK h.cellsGot m ⟨hpre, hin⟩).mono fun _ hpo ↦ hpo.imp_left
      fun ⟨h1, h2, hq⟩ ↦ ⟨h1, h2, dispPost_mono (fun _ _ _ _ hv ↦ jobVal_free hv hkl) hq⟩
  · -- the trampoline's contract
    intro m ⟨h1, h2, h3, h4, h5, h6, h7, h8', h9, ev', tb', htab', _, hin⟩
    obtain ⟨-, -, hkl⟩ := hjs htab'
    rw [← c.dp_jobEq w0 ev' tb'] at hkl
    exact kit_tramp (Keep := True) (Free := c.dpFree) (w0 := w0) hkl hu (c.dpEffS_same hN) hnLt
      (fun q hq ↦ ⟨fun _ hw' ↦ hq (.inl hw'.1), fun _ h ↦ h, fun hc ↦ hq (.inr ⟨0, h.T_pos, hc⟩)⟩) h.cellsGot m
      ⟨h1, h2, h3, h4, h5, h6, h7, h8', h9, hin⟩
  · -- no task: no claim
    refine ⟨⟨[], st.data.dmem, by rw [hn0']; exact Nat.le_refl 0, fun _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩,
      ProverAsm.Runtime.jobHeap_nil, fun _ b hb' hnew ↦ ?_⟩
    rcases hnew with hnew | hl
    · exact absurd hb' hnew
    · exact .inr hl

end

end

end ProverX64V3Clmul.Ntt.Transform
