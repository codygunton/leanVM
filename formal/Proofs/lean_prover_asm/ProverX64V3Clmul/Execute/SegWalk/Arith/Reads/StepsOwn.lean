module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Reads.StepsE
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Reads.StepsC

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `reads`: an own cell's copy and count

From `C1o` (`C2o`), RAX an own cell (region 4): the cell's word copied to the frame, `used` and
the abandoned flag written, the cell's count and `counts` raised (`SegHeld.ownCount`), for `read
b` `nbump` too: the machine is `readOwn`'s (`own_seg`). The own test again then goes to `J` (to
`M` or `X`); its other exits contradict the cell's being own, or reach the bounds panic.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Reads

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.ReadK (readOwn read_own)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart')
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

public section

section held

variable [Kraken.Labels] {σ : RtState} {d d' : DataMem} {sa : BitVec 64} {h : SegHdrs}
  {s s' : SegMem GPow} {pg : Nat → BitVec 64} {pgt ga : BitVec 64} {n : Nat} {gh : GPowHdr}
  {tb : Option GPowHdr}

/-- **An own cell's count raised, and the scalars written**: memory changed on the footprint only
in the cell's count and the scalars (`248` to `266`), which hold `s'`'s; `s'` the cell's count
raised in its page, its segment alike but for the scalars. -/
theorem _root_.ProverX64V3Clmul.Execute.SegWalk.SegHeld.ownCount (H : SegHeld σ d sa h s pg pgt ga n gh tb) (hk : Kept d d') {c : Nat}
    (hc : s.own c = true) (hcn : c < pageCells * n)
    (hag : ∀ p, Foot sa h s pg pgt ga n gh tb p → ¬ InRange (cellAddr pg c + 24#64) 4 p →
      ¬ scalarsAt sa p → d'.get? p = d.get? p)
    (hcnt : WordAt d' (cellAddr pg c + 24#64) 4 ((s.mem.cells c).count + 1))
    (hmem : s'.mem = s.mem.setCell c { s.mem.cells c with count := (s.mem.cells c).count + 1 })
    (hb : SameBody s.seg s'.seg) (hsc : Scalars d' sa s'.seg) :
    SegHeld σ d' sa h s' pg pgt ga n gh tb := by
  obtain ⟨ec, nc, hj⟩ := cellAddr_toNat H hcn
  have hpm := page_mem (sa := sa) (ga := ga) (pgt := pgt) (pg := pg) (h := h) (gh := gh) hj s.mem.g
  have hnwP := H.disj.1 _ hpm
  have hnwS : NoWrap sa segBytes := H.disj.1 _ List.mem_cons_self
  have hSP : Apart sa segBytes (pg (c / pageCells)) (cellBytes * pageCells) :=
    (List.pairwise_cons.mp H.disj.2).1 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_append_left _ (List.mem_append_left _
        (List.mem_map.2 ⟨_, List.mem_range.2 hj, rfl⟩)))))
  have hm := Nat.mod_lt c (show 0 < pageCells by decide)
  have hnwc : NoWrap (cellAddr pg c) cellBytes := by
    unfold NoWrap; rw [ec]; unfold cellBytes at *; omega
  have hcellP : ∀ {o k : Nat} {p : BitVec 64}, o + k ≤ cellBytes →
      InRange (cellAddr pg c + BitVec.ofNat 64 o) k p →
      InRange (pg (c / pageCells)) (cellBytes * pageCells) p := fun hok hp ↦ by
    rw [cellAddr, BitVec.add_assoc, ← BitVec.ofNat_add] at hp
    exact inRange_of_off hnwP (by unfold cellBytes at *; omega) hp
  -- A cell's byte is not a scalar's.
  have notSc : ∀ {o k : Nat} {p : BitVec 64}, o + k ≤ cellBytes →
      InRange (cellAddr pg c + BitVec.ofNat 64 o) k p → ¬ InRange (sa + 248#64) 18 p :=
    fun hok hp hq ↦ not_inRange_of_apart' hnwP hnwS (Hints.apart_symm hSP) (hcellP hok hp)
      (inRange_of_off (o := 248) (k := 18) hnwS (by decide) hq)
  -- The intermediate memory: `d'` with the scalars as in `d`.
  have hg := patch_get d d' (sa + 248#64) 18
  have hk1 : Kept d (patch d d' (sa + 248#64) 18) := fun p hp ↦ by
    rw [hg]; split
    · exact hp
    · exact hk p hp
  have hr : segReads s.seg c = true := by simp only [segReads, Bool.or_eq_true]; exact .inl hc
  have hC := H.cells c hcn hr
  have agC : ∀ o k, o + k ≤ cellBytes → (o + k ≤ 24 ∨ 28 ≤ o) →
      AgreeAt d (patch d d' (sa + 248#64) 18) (cellAddr pg c + BitVec.ofNat 64 o) k :=
    fun o k hok hsep ↦ AgreeAt.of_inRange fun p hp ↦ by
      rw [patch_off (notSc hok hp)]
      exact hag p (.inl ⟨_, hpm, hcellP hok hp⟩)
        (not_both_off hnwc (o' := 24) (k' := 4) hok (by decide) hsep hp) (notSc hok hp)
  have ag0 : AgreeAt d (patch d d' (sa + 248#64) 18) (cellAddr pg c) 8 := by
    have := agC 0 8 (by decide) (.inl (by decide))
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  have hx1 : CellAt (patch d d' (sa + 248#64) 18) (cellAddr pg c)
      { s.mem.cells c with count := (s.mem.cells c).count + 1 } :=
    ⟨wAgree hC.c0 ag0, wAgree hC.c1 (agC 8 8 (by decide) (.inl (by decide))),
      wAgree hC.c2 (agC 16 8 (by decide) (.inl (by decide))),
      WordAt.of_agree hcnt fun i hi ↦ by
        rw [patch_off (notSc (o := 24) (k := 4) (by decide) (inRange_of_lt _ hi))],
      wAgree hC.state (agC 28 1 (by decide) (.inr (by decide)))⟩
  have H1 := H.setOwn hk1 hc hcn (fun p hp hn ↦ by
      rw [hg]; split
      · rfl
      · next hq =>
        exact hag p hp (fun h' ↦ hn (inRange_widen (o := 24) (k := 4) (by decide) (by decide) h'))
          hq) hx1
  rw [show s.setSlot c { s.mem.cells c with count := (s.mem.cells c).count + 1 } =
      { s with mem := s.mem.setCell c { s.mem.cells c with count := (s.mem.cells c).count + 1 } }
    by simp [SegMem.setSlot, hc]] at H1
  -- Then the scalars.
  refine H1.scalars (fun p hp ↦ ?_) (fun p _ hp ↦ (patch_off hp).symm) hmem hb hsc
  rw [hg] at hp
  split at hp
  · exact hk p hp
  · exact hp

end held

variable [Host] {ρ : RunCfg} {k : Nat} {r : RC}

namespace RC

/-- **An own cell's leaf**: from a cut whose region 4 is the own cell `c` (ghost 63), the machine
on its segment as `t.ensure c`, the leaf's exact writes `ws` frame words (`wsF`) and the machine's
(`wsM`: the cell's count, the scalars): the machine `T` on its segment, `T` `readOwn`'s but for
the scalars, which the caller gives. -/
theorem own_seg (P : r.Pre) {A : Cut2} (hrs : A.rs = rsFS ++ [(60, 8), (63, 32)])
    (hArsp : A.S.reg .rsp = some (.ptr 0 8)) {Q : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} (hA : r.At k A Q g st) {t T : SegMem GPow}
    {c : Nat} (hS : r.Seg (t.ensure c) anyH st.data) (hown : t.own c = true)
    (hcn : c < pageCells * r.c.n) (h63 : g 63 = cellAddr r.c.pg c)
    (hfit : (t.mem.cells c).count + 1 < 2 ^ 32) {S : SState}
    (hm : Match (A.envAt k g st.data) S st'.data) {ws wsF wsM : List Write}
    (hw : wrOk S ws = true) (hsplit : ∀ w ∈ ws, w ∈ wsF ∨ w ∈ wsM)
    (hF : wsF.all (fun w ↦ w.r == 0 && decide (w.off + w.n ≤ 1160)) = true)
    (hM : ∀ w ∈ wsM, (w.r = 1 ∧ 248 ≤ w.off ∧ w.off + w.n ≤ 266) ∨ w = ⟨4, 24, 4, cnt1 4⟩)
    (hcw : ⟨4, 24, 4, cnt1 4⟩ ∈ ws)
    (hTm : T.mem = t.mem.setCell c { t.mem.cells c with count := (t.mem.cells c).count + 1 })
    (hTb : SameBody (t.ensure c).seg T.seg)
    (hsc : ∀ {σc hc tbc},
      SegHeld σc st.data.dmem r.c.sa hc (t.ensure c) r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh tbc →
      SameOutside st.data.dmem st'.data.dmem (InLim (A.envAt k g st.data) (limOf ws)) →
      Scalars st'.data.dmem r.c.sa T.seg) :
    r.Seg T anyH st'.data := by
  have hg := hA.p.1
  have hreg1 : (A.envAt k g st.data).regions[1]? = some (r.c.sa, 272) := by
    rw [regions_gh (k := k) hrs hg]; rfl
  have hreg4 : (A.envAt k g st.data).regions[4]? = some (cellAddr r.c.pg c, 32) := by
    rw [regions_gh (k := k) hrs hg, ← h63]; rfl
  have hb4 : (A.envAt k g st.data).base 4 = cellAddr r.c.pg c := Env.base_eq hreg4
  refine leaf_seg P hrs hArsp hA hS hm hw hsplit hF hTb.own (by rw [hTm]; rfl) ?_
  intro σc hc tbc Hd _ hk hsame hfoot
  have hnwS : NoWrap r.c.sa segBytes := Hd.disj.1 _ List.mem_cons_self
  obtain ⟨ec, nc, hj⟩ := cellAddr_toNat Hd hcn
  have hnwc : NoWrap (cellAddr r.c.pg c) cellBytes := by
    have hm := Nat.mod_lt c (show 0 < pageCells by decide)
    unfold NoWrap; rw [ec]; unfold cellBytes pageCells at *; omega
  have e248 : (r.c.sa + 248#64).toNat = r.c.sa.toNat + 248 := by
    unfold NoWrap segBytes at hnwS
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  -- The machine's writes: the cell's count, the scalars.
  have hlim : ∀ p, InLim (A.envAt k g st.data) (limOf wsM) p →
      InRange (cellAddr r.c.pg c + 24#64) 4 p ∨ scalarsAt r.c.sa p := fun p hp ↦ by
    obtain ⟨w, hw, b, sz, hb, h1, h2⟩ := inLim_limOf.1 hp
    rcases hM w hw with ⟨h1r, ho1, ho2⟩ | rfl
    · rw [h1r, hreg1, Option.some.injEq, Prod.mk.injEq] at hb
      rw [← hb.1] at h1 h2
      exact .inr (inRange_nat (by rw [e248]; omega) (by rw [e248]; omega))
    · have := lim_range (w := ⟨4, 24, 4, cnt1 4⟩) hreg4 hnwc rfl (by decide) hb h1 h2
      exact .inl this
  have hC := Hd.cells c hcn (by simp only [segReads, Bool.or_eq_true]; exact .inl hown)
  have hl24 : (Sym.load 4 24 4).eval (A.envAt k g st.data) =
      BitVec.ofNat 64 (t.mem.cells c).count := load_of hb4 hC.count
  refine ⟨fun p hp ↦ (hlim p hp).elim
      (fun h ↦ .inr (.inr ⟨c, hcn, hown, inRange_of_off hnwc (o := 24) (k := 4) (by decide) h⟩))
      (fun h ↦ .inl (inRange_of_off (o := 248) (k := 18) hnwS (by decide) h)), ?_, trivial⟩
  exact Hd.ownCount hk hown hcn (fun p hp h1 h2 ↦ hfoot p hp fun hl ↦ (hlim p hl).elim h1 h2)
    (write_word hm hw hcw hreg4 (by decide)
      (by rw [cnt1_val hl24 hfit]; exact FrameAddress.toNat_ofNat_lt (by omega))
      (by show _ < 2 ^ 32; exact hfit)) hTm hTb (hsc Hd hsame)

/-- **The scalars after an own cell's leaf**: `used` from the ghost `u`, `counts` and the
abandoned flag from the cell, `parLo` kept, `nbump` kept or raised. -/
theorem own_scalars {A : Cut2} (hrs : A.rs = rsFS ++ [(60, 8), (63, 32)])
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : r.At k A Q g st) {t : SegMem GPow} {c u : Nat} (h63 : g 63 = cellAddr r.c.pg c)
    (hu : g u = BitVec.ofNat 64 (max t.seg.used (c + 1)))
    (hfit : (t.mem.cells c).count + 1 < 2 ^ 32) {σc : RtState} {hc : SegHdrs}
    {tbc : Option GPowHdr}
    (Hd : SegHeld σc st.data.dmem r.c.sa hc (t.ensure c) r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh tbc)
    (hcn : c < pageCells * r.c.n) (hown : t.own c = true) {S : SState}
    (hm : Match (A.envAt k g st.data) S st'.data) {ws : List Write} (hw : wrOk S ws = true)
    (hsame : SameOutside st.data.dmem st'.data.dmem (InLim (A.envAt k g st.data) (limOf ws)))
    (hwu : ⟨1, 248, 8, .var u⟩ ∈ ws) (hwc : ⟨1, 260, 4, ctsS 4⟩ ∈ ws) (hwa : ⟨1, 264, 1, abS 4⟩ ∈ ws)
    (hav : avoid A.toCut 1 256 260 (limOf ws) = true) {nb : Nat}
    (hnb : WordAt st'.data.dmem (r.c.sa + 265#64) 1 nb) :
    Scalars st'.data.dmem r.c.sa { (readOwn t c).seg with nbump := nb } := by
  have hg := hA.p.1
  have hreg1 : (A.envAt k g st.data).regions[1]? = some (r.c.sa, 272) := by
    rw [regions_gh (k := k) hrs hg]; rfl
  have hreg4 : (A.envAt k g st.data).regions[4]? = some (cellAddr r.c.pg c, 32) := by
    rw [regions_gh (k := k) hrs hg, ← h63]; rfl
  have hb1 : (A.envAt k g st.data).base 1 = r.c.sa := Env.base_eq hreg1
  have hb4 : (A.envAt k g st.data).base 4 = cellAddr r.c.pg c := Env.base_eq hreg4
  have L := segLoads Hd hb1
  obtain ⟨-, -, -, -, -, ltu, ltc, -, -⟩ := L.lt
  have hC := Hd.cells c hcn (by simp only [segReads, Bool.or_eq_true]; exact .inl hown)
  have sc := Scalars.of_full Hd.full
  have hl24 : (Sym.load 4 24 4).eval (A.envAt k g st.data) =
      BitVec.ofNat 64 (t.mem.cells c).count := load_of hb4 hC.count
  have hu' : max t.seg.used (c + 1) < 2 ^ 64 := ltu
  refine ⟨?_, ?_, ?_, ?_, hnb⟩
  · exact write_word hm hw hwu hreg1 (by show 248 + 8 ≤ 272; decide)
      (by show (g u).toNat = _; rw [hu]; exact FrameAddress.toNat_ofNat_lt hu')
      (by show _ < 2 ^ 64; exact hu')
  · exact keep_word hA.wf hsame hreg1 (by decide) hav sc.parLo
  · have hct : t.seg.counts < 2 ^ 32 := ltc
    exact write_word hm hw hwc hreg1 (by decide) (ctsS_eval hl24 L.counts hfit hct)
      (by show max t.seg.counts ((t.mem.cells c).count + 1) < 2 ^ 32; omega)
  · refine write_word hm hw hwa hreg1 (by decide) (abS_eval (load_of hb1 sc.abandoned)
      (load_of hb4 hC.state)) (by split <;> decide)

omit [Host] in
/-- The own test's exits after an own cell: the cell is in neither range. -/
theorem not_own {t : SegMem GPow} {c : Nat} (hown : t.own c = true)
    (h : (c < t.seg.own.1.1 ∨ t.seg.own.1.2 ≤ c) ∧ (c < t.seg.own.2.1 ∨ t.seg.own.2.2 ≤ c)) :
    False := by
  rcases (own_iff t c).1 hown with h' | h' <;> omega

/-- **An own cell's count**, as its region 4 reads. -/
theorem own_cnt {env : Env} {a : BitVec 64} {t : SegMem GPow} {c : Nat} (hown : t.own c = true)
    (hb : env.base 4 = a) (hC : CellAt env.mem0 a (t.mem.cells c)) :
    (Sym.load 4 24 4).eval env = BitVec.ofNat 64 (ProverAsm.Model.Segments.segCnt t c) := by
  rw [load_of hb hC.count, ProverAsm.Model.Segments.segCnt, slot_fst]
  simp only [hown, ↓reduceIte]

theorem from_C1o (H : r.Hyp ρ k) (hJ : r.From ρ k J r.qJ) : r.From ρ k C1o r.qC1o := by
  intro g st hA
  have P := H.pre
  have hg := hA.p.1
  have hdf : st.data.df = false := hA.p.2.1
  obtain ⟨⟨hS, hown, hpn, h40, h41, h44, -⟩, h63⟩ := hA.p.2.2
  have hr := cut_rsp (B := C1o) rfl rfl hA
  obtain ⟨σc, hc, tbc, Hd, -, -⟩ := Seg.held P hS hr hdf
  have hb1 : (C1o.envAt k g st.data).base 1 = r.c.sa :=
    Env.base_eq (n := 272) (by rw [regions_gh (k := k) (B := C1o) rfl hg]; rfl)
  have L := segLoads Hd hb1
  obtain ⟨lt1, lt2, lt3, lt4, ltn, -, -, -, -⟩ := L.lt
  have Llo2 : (Sym.load 1 232 4).eval (C1o.envAt k g st.data) =
      BitVec.ofNat 64 r.s.seg.own.2.1 := L.lo2
  have Lhi2 : (Sym.load 1 236 4).eval (C1o.envAt k g st.data) =
      BitVec.ofNat 64 r.s.seg.own.2.2 := L.hi2
  have eo : (r.s.ensure r.aa).seg.own = r.s.seg.own := rfl
  rw [eo] at lt1 lt2 lt3 lt4
  have ha32 := aa_lt P
  have he : low .W32 ((Sym.var 12).eval (C1o.envAt k g st.data)) = BitVec.ofNat 32 r.aa :=
    low32_of (ghost_aa P hA) ha32
  have hcn : r.aa < pageCells * r.c.n := by
    rw [Nat.mul_comm]; exact (Nat.div_lt_iff_lt_mul (by decide)).1 hpn
  -- The page bounds check (9665) passes: `a`'s page is in the table.
  have hpg : (SBool.cmp .ult .W64 (.bin .shr .W32 (.var 56) (.lit 16)) (.load 1 80 8)).eval
      (C1o.envAt k g st.data) = true := by
    have hv : (Sym.var 56).eval (C1o.envAt k g st.data) = BitVec.ofNat 64 r.aa := hg.aa
    rw [page_eval hv L.pages ha32 ltn]
    exact decide_eq_true hpn
  have hfit : (r.s.mem.cells r.aa).count + 1 < 2 ^ 32 := by
    have := P.pre.fit r.aa
    rw [slot_fst] at this
    simp only [hown, ↓reduceIte] at this
    omega
  have hb4 : (C1o.envAt k g st.data).base 4 = cellAddr r.c.pg r.aa :=
    (Env.base_eq (n := 32) (by rw [regions_gh (k := k) (B := C1o) rfl hg]; rfl)).trans h63
  have hC : CellAt st.data.dmem (cellAddr r.c.pg r.aa) (r.s.mem.cells r.aa) :=
    Hd.cells r.aa hcn (by simp only [segReads, Bool.or_eq_true]; exact .inl hown)
  -- To `J`: `readOwn`'s machine but its `nbump`, `a`'s lanes the cell's.
  have toJ : ∀ st1 : MachineState, Match (C1o.envAt k g st.data) wC1o.S3 st1.data →
      st1.pc = Host.addrOf (k + J.i) → Eventually ρ.tr (r.Goal ρ k) st1 := by
    intro st1 hm hpc
    have eJ : r.sJ = { readOwn r.s r.aa with seg.nbump := r.s.seg.nbump } := by
      unfold RC.sJ RC.s2
      rw [read_own hown]
    have hS1 : r.Seg r.sJ anyH st1.data := by
      rw [eJ]
      refine own_seg (ws := wOwnCnt 152 ++ wCopy 4 44 72)
        (wsF := [⟨0, 152, 8, .load 4 24 4⟩, ⟨0, 80, 8, .load 4 8 8⟩, ⟨0, 72, 8, .load 4 0 8⟩])
        (wsM := [⟨1, 260, 4, ctsS 4⟩, ⟨4, 24, 4, cnt1 4⟩, ⟨1, 248, 8, .var 44⟩, ⟨1, 264, 1, abS 4⟩])
        P rfl rfl hA hS hown hcn h63 hfit hm wr_C1o (fun w hw ↦ ?_) (by decide) (fun w hw ↦ ?_)
        (by simp [wOwnCnt]) rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        fun {σc hc tbc} Hd' hsame ↦ ?_
      · simp only [wOwnCnt, wCopy, List.cons_append, List.nil_append, List.mem_cons,
          List.not_mem_nil, or_false] at hw ⊢
        rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl <;> simp
      · have sc := Scalars.of_full Hd'.full
        have hreg1 : (C1o.regions g)[1]? = some (r.c.sa, 272) := reg1 (A := C1o) rfl hg
        exact own_scalars (A := C1o) rfl hA h63 h44 hfit Hd' hcn hown hm wr_C1o hsame
          (by simp [wCopy]) (by simp [wOwnCnt]) (by simp [wCopy]) (by decide)
          (keep_word hA.wf hsame hreg1 (by decide) (by decide) sc.nbump)
    refine hJ _ _ (next P hA hm hpc ok_C1o_J.1 ok_C1o_J.2 rfl rfl rfl (by decide)
      (fresh2_none (by decide)) (no_al rfl) ⟨hS1, ?_, own_cnt hown hb4 hC⟩)
    have hl := lanes_cell hb4 hC
    unfold La LanesAt RC.va
    rw [read_own hown]
    show (⟨(Sym.load 4 0 8).eval (C1o.envAt k g st.data), (Sym.load 4 8 8).eval (C1o.envAt k g st.data),
      (Sym.load 4 16 8).eval (C1o.envAt k g st.data)⟩ : ProverAsm.FieldE.F192) =
      lanesOf (r.s.mem.cells r.aa).word
    rw [hl.1, hl.2.1, hl.2.2]
    rfl
  refine At2.walkE H.ok H.placed hA (H.cut_own hA rfl hA.p.2.2) wC1o
    ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      trivial⟩
    ⟨fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_,
      fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_,
      trivial⟩
  all_goals obtain ⟨hm, hcs, hpc⟩ := hl
  all_goals dsimp only [CondsOk, AllOf] at hcs
  -- The exits the cell's being own excludes.
  · obtain ⟨c1, c2, -⟩ := hcs
    rw [below_eval Llo2 he lt3 ha32] at c1
    rw [below_eval (show (Sym.var 40).eval (C1o.envAt k g st.data) = _ from h40) he lt1 ha32] at c2
    simp only [decide_eq_true_eq] at c1 c2
    exact (not_own hown ⟨.inl c2, .inl c1⟩).elim
  · obtain ⟨c0, c1, c2, -⟩ := hcs
    rw [past_eval Lhi2 he lt4 ha32] at c0
    rw [below_eval Llo2 he lt3 ha32] at c1
    rw [below_eval (show (Sym.var 40).eval (C1o.envAt k g st.data) = _ from h40) he lt1 ha32] at c2
    simp only [decide_eq_true_eq] at c0 c2
    exact (not_own hown ⟨.inl c2, .inr c0⟩).elim
  · obtain ⟨c, -⟩ := hcs
    rw [eval_not, hpg] at c
    exact absurd c (by decide)
  · exact toJ st1 hm hpc
  · obtain ⟨c1, c0, -, -⟩ := hcs
    rw [below_eval Llo2 he lt3 ha32] at c1
    rw [past_eval (show (Sym.var 41).eval (C1o.envAt k g st.data) = _ from h41) he lt2 ha32] at c0
    simp only [decide_eq_true_eq] at c1 c0
    exact (not_own hown ⟨.inr c0, .inl c1⟩).elim
  · obtain ⟨c0, -, c1, -, -⟩ := hcs
    rw [past_eval Lhi2 he lt4 ha32] at c0
    rw [past_eval (show (Sym.var 41).eval (C1o.envAt k g st.data) = _ from h41) he lt2 ha32] at c1
    simp only [decide_eq_true_eq] at c0 c1
    exact (not_own hown ⟨.inr c1, .inr c0⟩).elim
  · obtain ⟨c, -⟩ := hcs
    rw [eval_not, hpg] at c
    exact absurd c (by decide)
  · exact toJ st1 hm hpc
  · exact toJ st1 hm hpc
  · obtain ⟨c, -⟩ := hcs
    rw [hpg] at c
    exact absurd c (by decide)

/-- `read a` bumps once from zero. -/
theorem s2_nbump (P : r.Pre) : r.s2.seg.nbump = 1 := by
  unfold RC.s2
  rw [nbump_read, P.pre.nbump]

/-- `read a` keeps `CountsFit 2`. -/
theorem s2_fit (P : r.Pre) : CountsFit 2 r.s2 := fit_read (j := 2) P.pre.fit r.aa

omit [Host] in
/-- **The machine after the two reads**, `b` own: `readOwn`'s. -/
theorem sOut_own (h : r.s2.own r.ab = true) : r.sOut = readOwn r.s2 r.ab := by
  unfold RC.sOut readsOut
  dsimp only
  have e := read_own (s := r.s2) h
  unfold RC.s2 at e
  rw [e]
  rfl

omit [Host] in
theorem vb_own (h : r.s2.own r.ab = true) : r.vb = (r.s2.mem.cells r.ab).word := by
  unfold RC.vb
  rw [read_own h]

theorem from_C2o (H : r.Hyp ρ k) (hM : r.From ρ k M r.qM) (hX : r.From ρ k X r.qX) :
    r.From ρ k C2o r.qC2o := by
  intro g st hA
  have P := H.pre
  have hg := hA.p.1
  have hdf : st.data.df = false := hA.p.2.1
  obtain ⟨⟨⟨hS, hown, hpn, h40, h41, h45, -⟩, h63⟩, hLa⟩ := hA.p.2.2
  have hr := cut_rsp (B := C2o) rfl rfl hA
  obtain ⟨σc, hc, tbc, Hd, -, -⟩ := Seg.held P hS hr hdf
  have hb1 : (C2o.envAt k g st.data).base 1 = r.c.sa :=
    Env.base_eq (n := 272) (by rw [regions_gh (k := k) (B := C2o) rfl hg]; rfl)
  have L := segLoads Hd hb1
  obtain ⟨lt1, lt2, lt3, lt4, ltn, -, -, -, -⟩ := L.lt
  have Llo2 : (Sym.load 1 232 4).eval (C2o.envAt k g st.data) =
      BitVec.ofNat 64 r.s2.seg.own.2.1 := L.lo2
  have Lhi2 : (Sym.load 1 236 4).eval (C2o.envAt k g st.data) =
      BitVec.ofNat 64 r.s2.seg.own.2.2 := L.hi2
  have eo : (r.s2.ensure r.ab).seg.own = r.s2.seg.own := rfl
  rw [eo] at lt1 lt2 lt3 lt4
  have hb32 := ab_lt P
  have he : low .W32 ((Sym.var 7).eval (C2o.envAt k g st.data)) = BitVec.ofNat 32 r.ab :=
    low32_of (ghost_ab P hA) hb32
  have h40' : (Sym.var 40).eval (C2o.envAt k g st.data) = BitVec.ofNat 64 r.s2.seg.own.1.1 := h40
  have h41' : (Sym.var 41).eval (C2o.envAt k g st.data) = BitVec.ofNat 64 r.s2.seg.own.1.2 := h41
  have hcn : r.ab < pageCells * r.c.n := by
    rw [Nat.mul_comm]; exact (Nat.div_lt_iff_lt_mul (by decide)).1 hpn
  -- The page bounds check (9665) passes: `b`'s page is in the table.
  have hpg : (SBool.cmp .ult .W64 (.bin .shr .W32 (.var 57) (.lit 16)) (.load 1 80 8)).eval
      (C2o.envAt k g st.data) = true := by
    have hv : (Sym.var 57).eval (C2o.envAt k g st.data) = BitVec.ofNat 64 r.ab := hg.ab
    rw [page_eval hv L.pages hb32 ltn]
    exact decide_eq_true hpn
  have hfit : (r.s2.mem.cells r.ab).count + 1 < 2 ^ 32 := by
    have := s2_fit P r.ab
    rw [slot_fst] at this
    simp only [hown, ↓reduceIte] at this
    omega
  have hb4 : (C2o.envAt k g st.data).base 4 = cellAddr r.c.pg r.ab :=
    (Env.base_eq (n := 32) (by rw [regions_gh (k := k) (B := C2o) rfl hg]; rfl)).trans h63
  have hC : CellAt st.data.dmem (cellAddr r.c.pg r.ab) (r.s2.mem.cells r.ab) :=
    Hd.cells r.ab hcn (by simp only [segReads, Bool.or_eq_true]; exact .inl hown)
  have hl := lanes_cell hb4 hC
  have hvb : (⟨(Sym.load 4 0 8).eval (C2o.envAt k g st.data),
      (Sym.load 4 8 8).eval (C2o.envAt k g st.data),
      (Sym.load 4 16 8).eval (C2o.envAt k g st.data)⟩ : ProverAsm.FieldE.F192) = lanesOf r.vb := by
    rw [hl.1, hl.2.1, hl.2.2, vb_own hown]
    rfl
  -- The leaf's machine: `readOwn`'s.
  have segOut : ∀ {S : SState} {st1 : MachineState}, Match (C2o.envAt k g st.data) S st1.data →
      wrOk S (wNb ++ wOwnCnt 32 ++ wCopy 4 45 40) = true → r.Seg r.sOut anyH st1.data := by
    intro S st1 hm hw
    rw [sOut_own hown]
    refine own_seg (ws := wNb ++ wOwnCnt 32 ++ wCopy 4 45 40)
      (wsF := [⟨0, 32, 8, .load 4 24 4⟩, ⟨0, 48, 8, .load 4 8 8⟩, ⟨0, 40, 8, .load 4 0 8⟩])
      (wsM := [⟨1, 265, 1, nbS⟩, ⟨1, 260, 4, ctsS 4⟩, ⟨4, 24, 4, cnt1 4⟩, ⟨1, 248, 8, .var 45⟩,
        ⟨1, 264, 1, abS 4⟩])
      P rfl rfl hA hS hown hcn h63 hfit hm hw (fun w hw ↦ ?_) (by decide) (fun w hw ↦ ?_)
      (by simp [wOwnCnt]) rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      fun {σc hc tbc} Hd' hsame ↦ ?_
    · simp only [wNb, wOwnCnt, wCopy, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at hw ⊢
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl <;> simp
    · have hreg1 : (C2o.envAt k g st.data).regions[1]? = some (r.c.sa, 272) := by
        rw [regions_gh (k := k) (B := C2o) rfl hg]; rfl
      have L' := segLoads Hd' hb1
      have hnb : WordAt st1.data.dmem (r.c.sa + 265#64) 1 (r.s2.seg.nbump + 1) := by
        have h1 : (Sym.load 1 265 1).eval (C2o.envAt k g st.data) =
            BitVec.ofNat 64 r.s2.seg.nbump := L'.nbump
        exact write_word hm hw (w := ⟨1, 265, 1, nbS⟩) (by simp [wNb]) hreg1 (by decide)
          (nbS_eval h1 (by rw [s2_nbump P]; decide)) (by rw [s2_nbump P]; decide)
      exact own_scalars (A := C2o) rfl hA h63 h45 hfit Hd' hcn hown hm hw hsame
        (by simp [wCopy]) (by simp [wOwnCnt]) (by simp [wCopy]) (by decide) hnb
  have toX : ∀ {S : SState}, wrOk S (wNb ++ wOwnCnt 32 ++ wCopy 4 45 40) = true →
      edgeOk2 σxK C2o X 3 S C2o.dirty = true ∧
        dirtyRs.all (covered σxK [] C2o X) = true →
      r.isXor = true → ∀ st1 : MachineState, Match (C2o.envAt k g st.data) S st1.data →
      st1.pc = Host.addrOf (k + X.i) → Eventually ρ.tr (r.Goal ρ k) st1 := by
    intro S hw hok hx st1 hm hpc
    refine hX _ _ (next P hA hm hpc hok.1 hok.2 rfl rfl rfl (by decide) (fresh2_none (by decide))
      (no_al rfl) ⟨segOut hm hw, ?_, (gOf_keep rfl).trans hLa.2, own_cnt hown hb4 hC⟩)
    unfold LanesAt
    rw [show arithVal r.isXor r.va r.vb = r.va + r.vb by simp [arithVal, hx]]
    exact lanes_xor hvb hLa.1
  have toM : r.isXor = false → ∀ st1 : MachineState,
      Match (C2o.envAt k g st.data) wC2o.S4 st1.data → st1.pc = Host.addrOf (k + M.i) →
      Eventually ρ.tr (r.Goal ρ k) st1 := by
    intro hx st1 hm hpc
    exact hM _ _ (next P hA hm hpc ok_C2o_M.1 ok_C2o_M.2 rfl rfl rfl (by decide)
      (fresh2_none (by decide)) (no_al rfl)
      ⟨segOut hm wr_C2o.2, hx, laK_keep ⟨gOf_keep rfl, gOf_keep rfl, gOf_keep rfl, gOf_keep rfl⟩ hLa,
        hvb, own_cnt hown hb4 hC⟩)
  have htag : (SBool.cmp .eq .W8 (.un (.bytes 0 1) .W64 (.var 59)) (.lit 0)).eval
      (C2o.envAt k g st.data) = r.isXor := tag_eval hg.tag
  refine At2.walkE H.ok H.placed hA (H.cut_own hA rfl hA.p.2.2.1) wC2o
    ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      trivial, trivial, trivial, trivial⟩
    ⟨fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_,
      fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_,
      fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, trivial⟩
  all_goals obtain ⟨hm, hcs, hpc⟩ := hl
  all_goals dsimp only [CondsOk, AllOf] at hcs
  · obtain ⟨c1, c2, -⟩ := hcs
    rw [below_eval Llo2 he lt3 hb32] at c1
    rw [below_eval h40' he lt1 hb32] at c2
    simp only [decide_eq_true_eq] at c1 c2
    exact (not_own hown ⟨.inl c2, .inl c1⟩).elim
  · obtain ⟨c0, c1, c2, -⟩ := hcs
    rw [past_eval Lhi2 he lt4 hb32] at c0
    rw [below_eval h40' he lt1 hb32] at c2
    simp only [decide_eq_true_eq] at c0 c2
    exact (not_own hown ⟨.inl c2, .inr c0⟩).elim
  · obtain ⟨c, -⟩ := hcs
    rw [eval_not, hpg] at c
    exact absurd c (by decide)
  · obtain ⟨c, -⟩ := hcs
    exact toX wr_C2o.1 ok_C2o_X (htag ▸ c) st1 hm hpc
  · obtain ⟨c, -⟩ := hcs
    exact toM (htag ▸ c) st1 hm hpc
  · obtain ⟨c1, c0, -, -⟩ := hcs
    rw [below_eval Llo2 he lt3 hb32] at c1
    rw [past_eval h41' he lt2 hb32] at c0
    simp only [decide_eq_true_eq] at c1 c0
    exact (not_own hown ⟨.inr c0, .inl c1⟩).elim
  · obtain ⟨c0, -, c1, -, -⟩ := hcs
    rw [past_eval Lhi2 he lt4 hb32] at c0
    rw [past_eval h41' he lt2 hb32] at c1
    simp only [decide_eq_true_eq] at c0 c1
    exact (not_own hown ⟨.inr c1, .inr c0⟩).elim
  · obtain ⟨c, -⟩ := hcs
    rw [eval_not, hpg] at c
    exact absurd c (by decide)
  · obtain ⟨c, -⟩ := hcs
    exact toX wr_C2o.1 ok_C2o_X (htag ▸ c) st1 hm hpc
  · obtain ⟨c, -⟩ := hcs
    exact toM (htag ▸ c) st1 hm hpc
  · obtain ⟨c, -⟩ := hcs
    exact toX wr_C2o.1 ok_C2o_X (htag ▸ c) st1 hm hpc
  · obtain ⟨c, -⟩ := hcs
    exact toM (htag ▸ c) st1 hm hpc
  · obtain ⟨c, -⟩ := hcs
    rw [hpg] at c
    exact absurd c (by decide)

end RC

end

#guard_axioms SegHeld.ownCount
#guard_axioms RC.from_C1o
#guard_axioms RC.from_C2o

end ProverX64V3Clmul.Execute.SegWalk.Arith.Reads
