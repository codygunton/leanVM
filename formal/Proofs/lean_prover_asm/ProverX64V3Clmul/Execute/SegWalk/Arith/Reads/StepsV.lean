module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Reads.StepsOwn

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `reads`: an overlay cell's copy

From `C1v` (`C2v`), RAX the overlay cell `over` returned (region 3): the cell's word copied to the
frame, `used` and the abandoned flag written: the machine is `afterOver`'s (`over_seg`). The own
test again then goes to `Q1` (`Q2`); its exits for an own cell (stuck at 8966, 9071) contradict
the cell's not being own, or reach the bounds panic.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Reads

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.ReadK (afterOver read_not_own over_fields)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

public section

variable [Host] {ρ : RunCfg} {k : Nat} {r : RC}

namespace RC

/-- **An overlay cell's leaf**: from a cut whose region 3 is `over c`'s cell (ghost 63), the
machine on its segment as `over c` of `t.ensure c`, the leaf's exact writes `ws` frame words and
`used` (ghost `u`) and the abandoned flag: the machine on its segment as `afterOver t c`. -/
theorem over_seg (P : r.Pre) {A : Cut2} (hrs : A.rs = rsFS ++ [(63, 32)])
    (hArsp : A.S.reg .rsp = some (.ptr 0 8)) {Q : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} (hA : r.At k A Q g st) {t : SegMem GPow}
    {c u : Nat} {X : SegHdrs → Prop} (hS : r.Seg ((t.ensure c).over c).2 X st.data)
    (hcell : CellAt st.data.dmem (g 63) ((t.ensure c).over c).1)
    (hu : g u = BitVec.ofNat 64 (max t.seg.used (c + 1))) {S : SState}
    (hm : Match (A.envAt k g st.data) S st'.data) {ws wsF : List Write} (hw : wrOk S ws = true)
    (hsplit : ∀ w ∈ ws, w ∈ wsF ∨ w ∈ [⟨1, 248, 8, .var u⟩, ⟨1, 264, 1, abS 3⟩])
    (hF : wsF.all (fun w ↦ w.r == 0 && decide (w.off + w.n ≤ 1160)) = true)
    (hwu : ⟨1, 248, 8, .var u⟩ ∈ ws) (hwa : ⟨1, 264, 1, abS 3⟩ ∈ ws)
    (hav1 : avoid A.toCut 1 256 260 (limOf ws) = true)
    (hav2 : avoid A.toCut 1 260 264 (limOf ws) = true)
    (hav3 : avoid A.toCut 1 265 266 (limOf ws) = true) :
    r.Seg (afterOver t c) anyH st'.data := by
  have hg := hA.p.1
  have hreg1 : (A.envAt k g st.data).regions[1]? = some (r.c.sa, 272) := by
    rw [regions_gh (k := k) hrs hg]; rfl
  have hreg1' : (A.regions g)[1]? = some (r.c.sa, 272) := hreg1
  have hb1 : (A.envAt k g st.data).base 1 = r.c.sa := Env.base_eq hreg1
  have hb3 : (A.envAt k g st.data).base 3 = g 63 :=
    Env.base_eq (n := 32) (by rw [regions_gh (k := k) hrs hg]; rfl)
  obtain ⟨-, -, -, -, hused, -, -, -⟩ := over_fields (t.ensure c) c
  have hAo : (afterOver t c).seg.own = ((t.ensure c).over c).2.seg.own := by
    unfold afterOver; dsimp only; split <;> rfl
  have hAg : (afterOver t c).mem.g = ((t.ensure c).over c).2.mem.g := by
    unfold afterOver; dsimp only; split <;> rfl
  refine leaf_seg P hrs hArsp hA hS hm hw hsplit hF hAo hAg ?_
  intro σc hc tbc Hd _ hk hsame hfoot
  have hnwS : NoWrap r.c.sa segBytes := Hd.disj.1 _ List.mem_cons_self
  have e248 : (r.c.sa + 248#64).toNat = r.c.sa.toNat + 248 := by
    unfold NoWrap segBytes at hnwS
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  -- The machine's writes: two scalars.
  have hlim : ∀ p, InLim (A.envAt k g st.data)
      (limOf [⟨1, 248, 8, .var u⟩, ⟨1, 264, 1, abS 3⟩]) p → scalarsAt r.c.sa p := fun p hp ↦ by
    obtain ⟨w, hw, b, sz, hb, h1, h2⟩ := inLim_limOf.1 hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;>
    · have hb' : (A.envAt k g st.data).regions[1]? = some (b, sz) := hb
      rw [hreg1, Option.some.injEq, Prod.mk.injEq] at hb'
      rw [← hb'.1] at h1 h2
      dsimp only at h1 h2
      exact inRange_nat (by rw [e248]; omega) (by rw [e248]; omega)
  have hagS : ∀ p, Foot r.c.sa hc ((t.ensure c).over c).2 r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh tbc p →
      ¬ scalarsAt r.c.sa p → st'.data.dmem.get? p = st.data.dmem.get? p :=
    fun p hp hn ↦ hfoot p hp fun hl ↦ hn (hlim p hl)
  have sc := Scalars.of_full Hd.full
  have L := segLoads Hd hb1
  obtain ⟨-, -, -, -, -, ltu, -, -, -⟩ := L.lt
  have hu' : max t.seg.used (c + 1) < 2 ^ 64 := by
    have : ((t.ensure c).over c).2.seg.used < 2 ^ 64 := ltu
    rw [hused] at this
    exact this
  have wu : WordAt st'.data.dmem (r.c.sa + 248#64) 8 ((t.ensure c).over c).2.seg.used := by
    rw [hused]
    exact write_word hm hw hwu hreg1 (by show 248 + 8 ≤ 272; decide)
      (by show (g u).toNat = _; rw [hu]; exact FrameAddress.toNat_ofNat_lt hu')
      (by show _ < 2 ^ 64; exact hu')
  have wa := write_word hm hw hwa hreg1 (by decide)
    (abS_eval (load_of hb1 sc.abandoned) (load_of hb3 hcell.state)) (by split <;> decide)
  have kp := keep_word hA.wf hsame hreg1' (by decide) hav1 sc.parLo
  have kc := keep_word hA.wf hsame hreg1' (by decide) hav2 sc.counts
  have kn := keep_word hA.wf hsame hreg1' (by decide) hav3 sc.nbump
  refine ⟨fun p hp ↦ .inl (inRange_of_off (o := 248) (k := 18) hnwS (by decide) (hlim p hp)), ?_,
    trivial⟩
  unfold afterOver
  dsimp only
  split <;> rename_i hst
  · exact Hd.scalars hk hagS rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      ⟨wu, kp, kc, by simpa [SegMem.abandon, hst] using wa, kn⟩
  · exact Hd.scalars hk hagS rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      ⟨wu, kp, kc, by simpa [hst] using wa, kn⟩

omit [Host] in
/-- The own test's exits for an own cell, the cell not own. -/
theorem own_absurd {t : SegMem GPow} {c : Nat} (hown : t.own c = false)
    (h : (t.seg.own.1.1 ≤ c ∧ c < t.seg.own.1.2) ∨ (t.seg.own.2.1 ≤ c ∧ c < t.seg.own.2.2)) :
    False := by
  have := (own_iff t c).2 h
  rw [hown] at this
  cases this

omit [Host] in
/-- `wCopy`'s split: the frame's words, the machine's. -/
theorem wCopy_split (q u o : Nat) :
    ∀ w ∈ wCopy q u o, w ∈ [⟨0, o + 8, 8, .load q 8 8⟩, ⟨0, o, 8, .load q 0 8⟩] ∨
      w ∈ [⟨1, 248, 8, .var u⟩, ⟨1, 264, 1, abS q⟩] := by
  intro w hw
  simp only [wCopy, List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
  rcases hw with rfl | rfl | rfl | rfl <;> simp

theorem from_C1v (H : r.Hyp ρ k) (hQ1 : r.From ρ k Q1 r.qQ1) : r.From ρ k C1v r.qC1v := by
  intro g st hA
  have P := H.pre
  have hg := hA.p.1
  have hdf : st.data.df = false := hA.p.2.1
  obtain ⟨hown, hS, h40, h41, h44⟩ := hA.p.2.2
  have hr := cut_rsp (B := C1v) rfl rfl hA
  obtain ⟨σc, hc, tbc, Hd, -, -, hcell⟩ := Seg.held P hS hr hdf
  have hb1 : (C1v.envAt k g st.data).base 1 = r.c.sa :=
    Env.base_eq (n := 272) (by rw [regions_gh (k := k) (B := C1v) rfl hg]; rfl)
  have hb3 : (C1v.envAt k g st.data).base 3 = g 63 :=
    Env.base_eq (n := 32) (by rw [regions_gh (k := k) (B := C1v) rfl hg]; rfl)
  have L := segLoads Hd hb1
  have eo : ((r.s.ensure r.aa).over r.aa).2.seg.own = r.s.seg.own :=
    (over_fields (r.s.ensure r.aa) r.aa).2.1
  obtain ⟨lt1, lt2, lt3, lt4, -, -, -, -, -⟩ := L.lt
  rw [eo] at lt1 lt2 lt3 lt4
  have Llo2 : (Sym.load 1 232 4).eval (C1v.envAt k g st.data) =
      BitVec.ofNat 64 r.s.seg.own.2.1 := by rw [L.lo2, eo]
  have Lhi2 : (Sym.load 1 236 4).eval (C1v.envAt k g st.data) =
      BitVec.ofNat 64 r.s.seg.own.2.2 := by rw [L.hi2, eo]
  have ha32 := aa_lt P
  have he : low .W32 ((Sym.var 12).eval (C1v.envAt k g st.data)) = BitVec.ofNat 32 r.aa :=
    low32_of (ghost_aa P hA) ha32
  have h40' : (Sym.var 40).eval (C1v.envAt k g st.data) = BitVec.ofNat 64 r.s.seg.own.1.1 := h40
  have h41' : (Sym.var 41).eval (C1v.envAt k g st.data) = BitVec.ofNat 64 r.s.seg.own.1.2 := h41
  -- To `Q1`: `afterOver`'s machine, `a`'s lanes the cell's.
  have toQ : ∀ {S : SState}, wrOk S (wCopy 3 44 72) = true →
      edgeOk2 (σva 3) C1v Q1 3 S C1v.dirty = true ∧
        dirtyRs.all (covered (σva 3) [] C1v Q1) = true →
      ∀ st1 : MachineState, Match (C1v.envAt k g st.data) S st1.data →
      st1.pc = Host.addrOf (k + Q1.i) → Eventually ρ.tr (r.Goal ρ k) st1 := by
    intro S hw hok st1 hm hpc
    have hS1 := over_seg P (A := C1v) rfl rfl hA hS hcell h44 hm hw (wCopy_split 3 44 72)
      (by decide) (by simp [wCopy]) (by simp [wCopy]) (by decide) (by decide) (by decide)
    refine hQ1 _ _ (next P hA hm hpc hok.1 hok.2 rfl rfl rfl (by decide) (fresh2_none (by decide))
      (no_al rfl) ⟨⟨hown, hS1⟩, ?_⟩)
    have hl := lanes_cell hb3 hcell
    unfold La LanesAt RC.va
    rw [read_not_own hown]
    show (⟨(Sym.load 3 0 8).eval (C1v.envAt k g st.data),
      (Sym.load 3 8 8).eval (C1v.envAt k g st.data),
      (Sym.load 3 16 8).eval (C1v.envAt k g st.data)⟩ : ProverAsm.FieldE.F192) =
      lanesOf ((r.s.ensure r.aa).over r.aa).1.word
    rw [hl.1, hl.2.1, hl.2.2]
    rfl
  refine At2.walkE H.ok H.placed hA (H.cut_over hA rfl hS fun _ h ↦ h.1) wC1v
    ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      trivial⟩
    ⟨fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_,
      fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_,
      trivial⟩
  all_goals obtain ⟨hm, hcs, hpc⟩ := hl
  all_goals dsimp only [CondsOk, AllOf] at hcs
  · exact toQ wr_C1v.1 ok_C1v_Q1a st1 hm hpc
  · exact toQ wr_C1v.2 ok_C1v_Q1b st1 hm hpc
  · -- 9665, reached only for an own cell (the second range): `a` is not own
    obtain ⟨-, c0, c1, -⟩ := hcs
    rw [past_eval Lhi2 he lt4 ha32] at c0
    rw [below_eval Llo2 he lt3 ha32] at c1
    simp only [decide_eq_false_iff_not] at c0 c1
    exact (own_absurd hown (.inr ⟨by omega, by omega⟩)).elim
  · -- Stuck at 8966: an own cell in the second range.
    obtain ⟨-, c0, c1, c2, -⟩ := hcs
    rw [past_eval Lhi2 he lt4 ha32] at c0
    rw [below_eval Llo2 he lt3 ha32] at c1
    simp only [decide_eq_false_iff_not] at c0 c1
    exact (own_absurd hown (.inr ⟨by omega, by omega⟩)).elim
  · exact toQ wr_C1v.1 ok_C1v_Q1a st1 hm hpc
  · exact toQ wr_C1v.2 ok_C1v_Q1b st1 hm hpc
  · -- 9665, reached only for an own cell (the second range): `a` is not own
    obtain ⟨-, c0, c1, -⟩ := hcs
    rw [past_eval Lhi2 he lt4 ha32] at c0
    rw [below_eval Llo2 he lt3 ha32] at c1
    simp only [decide_eq_false_iff_not] at c0 c1
    exact (own_absurd hown (.inr ⟨by omega, by omega⟩)).elim
  · obtain ⟨-, c0, c1, -, -⟩ := hcs
    rw [past_eval Lhi2 he lt4 ha32] at c0
    rw [below_eval Llo2 he lt3 ha32] at c1
    simp only [decide_eq_false_iff_not] at c0 c1
    exact (own_absurd hown (.inr ⟨by omega, by omega⟩)).elim
  · -- Stuck at 8966: an own cell in the first range.
    obtain ⟨-, c1, c2, -⟩ := hcs
    rw [past_eval h41' he lt2 ha32] at c1
    rw [below_eval h40' he lt1 ha32] at c2
    simp only [decide_eq_false_iff_not] at c1 c2
    exact (own_absurd hown (.inl ⟨by omega, by omega⟩)).elim
  · -- 9665, reached only for an own cell (the first range): `a` is not own
    obtain ⟨-, c1, c2, -⟩ := hcs
    rw [past_eval h41' he lt2 ha32] at c1
    rw [below_eval h40' he lt1 ha32] at c2
    simp only [decide_eq_false_iff_not] at c1 c2
    exact (own_absurd hown (.inl ⟨by omega, by omega⟩)).elim

theorem from_C2v (H : r.Hyp ρ k) (hQ2 : r.From ρ k Q2 r.qQ2) : r.From ρ k C2v r.qC2v := by
  intro g st hA
  have P := H.pre
  have hg := hA.p.1
  have hdf : st.data.df = false := hA.p.2.1
  obtain ⟨⟨hown, hS, h40, h41, h45⟩, hLa⟩ := hA.p.2.2
  have hr := cut_rsp (B := C2v) rfl rfl hA
  obtain ⟨σc, hc, tbc, Hd, -, -, hcell⟩ := Seg.held P hS hr hdf
  have hb1 : (C2v.envAt k g st.data).base 1 = r.c.sa :=
    Env.base_eq (n := 272) (by rw [regions_gh (k := k) (B := C2v) rfl hg]; rfl)
  have hb3 : (C2v.envAt k g st.data).base 3 = g 63 :=
    Env.base_eq (n := 32) (by rw [regions_gh (k := k) (B := C2v) rfl hg]; rfl)
  have L := segLoads Hd hb1
  have eo : ((r.s2.ensure r.ab).over r.ab).2.seg.own = r.s2.seg.own :=
    (over_fields (r.s2.ensure r.ab) r.ab).2.1
  obtain ⟨lt1, lt2, lt3, lt4, -, -, -, -, -⟩ := L.lt
  rw [eo] at lt1 lt2 lt3 lt4
  have Llo2 : (Sym.load 1 232 4).eval (C2v.envAt k g st.data) =
      BitVec.ofNat 64 r.s2.seg.own.2.1 := by rw [L.lo2, eo]
  have Lhi2 : (Sym.load 1 236 4).eval (C2v.envAt k g st.data) =
      BitVec.ofNat 64 r.s2.seg.own.2.2 := by rw [L.hi2, eo]
  have hb32 := ab_lt P
  have he : low .W32 ((Sym.var 7).eval (C2v.envAt k g st.data)) = BitVec.ofNat 32 r.ab :=
    low32_of (ghost_ab P hA) hb32
  have h40' : (Sym.var 40).eval (C2v.envAt k g st.data) = BitVec.ofNat 64 r.s2.seg.own.1.1 := h40
  have h41' : (Sym.var 41).eval (C2v.envAt k g st.data) = BitVec.ofNat 64 r.s2.seg.own.1.2 := h41
  -- To `Q2`: `afterOver`'s machine, `b`'s lanes the cell's.
  have toQ : ∀ {S : SState}, wrOk S (wCopy 3 45 40) = true →
      edgeOk2 (σvb 3) C2v Q2 3 S C2v.dirty = true ∧
        dirtyRs.all (covered (σvb 3) [] C2v Q2) = true →
      ∀ st1 : MachineState, Match (C2v.envAt k g st.data) S st1.data →
      st1.pc = Host.addrOf (k + Q2.i) → Eventually ρ.tr (r.Goal ρ k) st1 := by
    intro S hw hok st1 hm hpc
    have hS1 := over_seg P (A := C2v) rfl rfl hA hS hcell h45 hm hw (wCopy_split 3 45 40)
      (by decide) (by simp [wCopy]) (by simp [wCopy]) (by decide) (by decide) (by decide)
    refine hQ2 _ _ (next P hA hm hpc hok.1 hok.2 rfl rfl rfl (by decide) (fresh2_none (by decide))
      (no_al rfl) ⟨⟨hown, hS1⟩, laK_keep ⟨gOf_keep rfl, gOf_keep rfl, gOf_keep rfl,
        gOf_keep rfl⟩ hLa, ?_⟩)
    have hl := lanes_cell hb3 hcell
    unfold Lb LanesAt RC.vb
    rw [read_not_own hown]
    show (⟨(Sym.load 3 0 8).eval (C2v.envAt k g st.data),
      (Sym.load 3 8 8).eval (C2v.envAt k g st.data),
      (Sym.load 3 16 8).eval (C2v.envAt k g st.data)⟩ : ProverAsm.FieldE.F192) =
      lanesOf ((r.s2.ensure r.ab).over r.ab).1.word
    rw [hl.1, hl.2.1, hl.2.2]
    rfl
  refine At2.walkE H.ok H.placed hA (H.cut_over hA rfl hS fun _ h ↦ h.1) wC2v
    ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      trivial⟩
    ⟨fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_,
      fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_,
      trivial⟩
  all_goals obtain ⟨hm, hcs, hpc⟩ := hl
  all_goals dsimp only [CondsOk, AllOf] at hcs
  · exact toQ wr_C2v.1 ok_C2v_Q2a st1 hm hpc
  · exact toQ wr_C2v.2 ok_C2v_Q2b st1 hm hpc
  · -- 9665, reached only for an own cell (the second range): `b` is not own
    obtain ⟨-, c0, c1, -⟩ := hcs
    rw [past_eval Lhi2 he lt4 hb32] at c0
    rw [below_eval Llo2 he lt3 hb32] at c1
    simp only [decide_eq_false_iff_not] at c0 c1
    exact (own_absurd hown (.inr ⟨by omega, by omega⟩)).elim
  · -- Stuck at 9071: an own cell in the second range.
    obtain ⟨-, c0, c1, c2, -⟩ := hcs
    rw [past_eval Lhi2 he lt4 hb32] at c0
    rw [below_eval Llo2 he lt3 hb32] at c1
    simp only [decide_eq_false_iff_not] at c0 c1
    exact (own_absurd hown (.inr ⟨by omega, by omega⟩)).elim
  · exact toQ wr_C2v.1 ok_C2v_Q2a st1 hm hpc
  · exact toQ wr_C2v.2 ok_C2v_Q2b st1 hm hpc
  · -- 9665, reached only for an own cell (the second range): `b` is not own
    obtain ⟨-, c0, c1, -⟩ := hcs
    rw [past_eval Lhi2 he lt4 hb32] at c0
    rw [below_eval Llo2 he lt3 hb32] at c1
    simp only [decide_eq_false_iff_not] at c0 c1
    exact (own_absurd hown (.inr ⟨by omega, by omega⟩)).elim
  · obtain ⟨-, c0, c1, -, -⟩ := hcs
    rw [past_eval Lhi2 he lt4 hb32] at c0
    rw [below_eval Llo2 he lt3 hb32] at c1
    simp only [decide_eq_false_iff_not] at c0 c1
    exact (own_absurd hown (.inr ⟨by omega, by omega⟩)).elim
  · -- Stuck at 9071: an own cell in the first range.
    obtain ⟨-, c1, c2, -⟩ := hcs
    rw [past_eval h41' he lt2 hb32] at c1
    rw [below_eval h40' he lt1 hb32] at c2
    simp only [decide_eq_false_iff_not] at c1 c2
    exact (own_absurd hown (.inl ⟨by omega, by omega⟩)).elim
  · -- 9665, reached only for an own cell (the first range): `b` is not own
    obtain ⟨-, c1, c2, -⟩ := hcs
    rw [past_eval h41' he lt2 hb32] at c1
    rw [below_eval h40' he lt1 hb32] at c2
    simp only [decide_eq_false_iff_not] at c1 c2
    exact (own_absurd hown (.inl ⟨by omega, by omega⟩)).elim

end RC

end

#guard_axioms RC.from_C1v
#guard_axioms RC.from_C2v

end ProverX64V3Clmul.Execute.SegWalk.Arith.Reads
