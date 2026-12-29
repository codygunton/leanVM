module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Reads.Write
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Reads.StepsP

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `reads`: `ensure` and the own test

From `E` (`read a`) and `J` (`read b`, after `read a`'s `nbump`): `used` raised (`ensure`), then
the own test of the cell (`SegMem.own`) and its page's (`c / 2^16 < n`). An own cell in range goes
to the page table's slot (`P1`, `P2`), another to `over` (`V1`, `V2`), an own cell past the pages
to the bounds panic (9665).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Reads

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

public section

/-- **`Segment::own`** as numbers. -/
theorem own_iff {T : Type} (t : SegMem T) (c : Nat) :
    t.own c = true ↔ (t.seg.own.1.1 ≤ c ∧ c < t.seg.own.1.2) ∨
      (t.seg.own.2.1 ≤ c ∧ c < t.seg.own.2.2) := by
  simp [SegMem.own, ProverAsm.Model.Segments.inRange, Nat.ble_eq, Nat.blt_eq]

theorem own_false {T : Type} {t : SegMem T} {c : Nat}
    (h : ¬ ((t.seg.own.1.1 ≤ c ∧ c < t.seg.own.1.2) ∨ (t.seg.own.2.1 ≤ c ∧ c < t.seg.own.2.2))) :
    t.own c = false := by
  cases hc : t.own c
  · rfl
  · exact absurd ((own_iff t c).1 hc) h

/-- A value whose low 32 bits are `c`. -/
theorem low32_of {x : BitVec 64} {c : Nat} (h : (x.setWidth 32).toNat = c) (hc : c < 2 ^ 32) :
    low .W32 x = BitVec.ofNat 32 c := by
  apply BitVec.eq_of_toNat_eq
  show (x.setWidth 32).toNat = _
  rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]

theorem eval_not [Kraken.Labels] {env : Env} (b : SBool) : (SBool.not b).eval env = !(b.eval env) :=
  rfl

/-- **`read b`'s `ensure`, then `read a`'s `nbump`**: from `t` but its `nbump` (`nb`), memory
changed on the footprint only in the scalars, which hold `t.ensure c`'s. -/
theorem held_J [Kraken.Labels] {σ : RtState} {d d' : DataMem} {sa : BitVec 64} {h : SegHdrs}
    {t : SegMem GPow} {nb c : Nat} {pg : Nat → BitVec 64} {pgt ga : BitVec 64} {n : Nat}
    {gh : GPowHdr} {tb : Option GPowHdr}
    (H : SegHeld σ d sa h { t with seg.nbump := nb } pg pgt ga n gh tb) (hk : Kept d d')
    (hag : ∀ p, Foot sa h { t with seg.nbump := nb } pg pgt ga n gh tb p → ¬ scalarsAt sa p →
      d'.get? p = d.get? p)
    (hu : WordAt d' (sa + 248#64) 8 (max t.seg.used (c + 1)))
    (hp : WordAt d' (sa + 256#64) 4 t.seg.parLo) (hc : WordAt d' (sa + 260#64) 4 t.seg.counts)
    (ha : WordAt d' (sa + 264#64) 1 (if t.seg.abandoned then 1 else 0))
    (hn : WordAt d' (sa + 265#64) 1 t.seg.nbump) :
    SegHeld σ d' sa h (t.ensure c) pg pgt ga n gh tb :=
  H.scalars hk hag rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨hu, hp, hc, ha, hn⟩

variable [Host] {ρ : RunCfg} {k : Nat} {r : RC}

namespace RC

theorem from_E (H : r.Hyp ρ k) (hP1 : r.From ρ k P1 r.qP1) (hV1 : r.From ρ k V1 r.qV1) :
    r.From ρ k E r.qE := by
  intro g st hA
  have P := H.pre
  have hg := hA.p.1
  have hdf : st.data.df = false := hA.p.2.1
  have hS : r.Seg r.s anyH st.data := hA.p.2.2
  have hr := cut_rsp (B := E) rfl rfl hA
  obtain ⟨σc, hc, tbc, Hd, -, -⟩ := Seg.held P hS hr hdf
  have L := segLoads (env := E.envAt k g st.data) Hd
    (Env.base_eq (n := 272) (by rw [regions_gh (k := k) (B := E) (rest := []) rfl hg]; rfl))
  obtain ⟨lt1, lt2, lt3, lt4, ltn, ltu, -, -, -⟩ := L.lt
  have ha32 := aa_lt P
  have hpo : ∀ t, r.s.own t = true → t < pageCells * r.c.n :=
    ownPaged_of_own P.pre.ownPaged P.pre.own
  have he : low .W32 ((Sym.var 12).eval (E.envAt k g st.data)) = BitVec.ofNat 32 r.aa :=
    low32_of (ghost_aa P hA) ha32
  have hv : (Sym.var 56).eval (E.envAt k g st.data) = BitVec.ofNat 64 r.aa := hg.aa
  -- The leaf's machine: `ensure aa`.
  have segE : ∀ {S : SState} {st1 : MachineState}, Match (E.envAt k g st.data) S st1.data →
      wrOk S (wEns 56) = true → r.Seg (r.s.ensure r.aa) anyH st1.data := by
    intro S st1 hm hw
    refine leaf_seg (wsF := []) (wsM := wEns 56) P (A := E) (more := []) rfl rfl hA hS hm hw
      (fun _ h ↦ .inr h) rfl rfl rfl fun {σc hc tbc} Hd _ hk hsame _ ↦ ?_
    have hnwS : NoWrap r.c.sa segBytes := Hd.disj.1 _ List.mem_cons_self
    have e248 : (r.c.sa + 248#64).toNat = r.c.sa.toNat + 248 := by
      unfold NoWrap segBytes at hnwS
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    -- `used`'s 8 bytes, of the segment.
    have hin : ∀ p, InLim (E.envAt k g st.data) (limOf (wEns 56)) p →
        r.c.sa.toNat + 248 ≤ p.toNat ∧ p.toNat < r.c.sa.toNat + 256 := fun p hp ↦ by
      obtain ⟨w, hw, b, sz, hb, h1, h2⟩ := inLim_limOf.1 hp
      simp only [wEns, List.mem_singleton] at hw
      subst hw
      have hb' : (E.regions g)[1]? = some (b, sz) := hb
      rw [reg1 (A := E) (more := []) rfl hg, Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      exact ⟨h1, h2⟩
    refine ⟨fun p hp ↦ .inl (inRange_nat (by have := hin p hp; omega) (by
        have := hin p hp; unfold segBytes; omega)),
      Hd.ensure hk (fun p _ hp ↦ hsame p fun h ↦ hp (inRange_nat (by rw [e248]; exact (hin p h).1)
        (by rw [e248]; exact (hin p h).2))) ?_, trivial⟩
    exact write_word hm hw (w := ⟨1, 248, 8, usedS 56⟩) (List.mem_singleton_self _)
      (reg1 (A := E) (more := []) rfl hg) (by decide)
      (by rw [usedS_eval hv L.used (by omega) ltu]; exact FrameAddress.toNat_ofNat_lt (by omega))
      (by show _ < 2 ^ 64; omega)
  -- The own test's leaves.
  have toP : r.s.own r.aa = true → r.aa / pageCells < r.c.n → ∀ st1 : MachineState,
      Match (E.envAt k g st.data) wE.S0 st1.data → st1.pc = Host.addrOf (k + P1.i) →
      Eventually ρ.tr (r.Goal ρ k) st1 := by
    intro hown hpn st1 hm hpc
    have hS1 := segE hm wr_E.1
    have hr1 := leaf_rsp (A := E) (more := []) rfl hA hm rsp_stop.1
    obtain ⟨σ1, h1, tb1, Hd1, F1, -⟩ := Seg.held P hS1 hr1 (hm.df.trans hdf)
    set g' := gOf (σown ++ [(60, slotA 56), (44, usedS 56)]) (E.envAt k g st.data) with hg'def
    have hg' : Gh r.c r.isXor r.aa r.ab r.ac g' := gh_of (k := k) (A := E) (d := st.data)
      (by decide) hg
    have h60 : g' 60 = r.c.pgt + BitVec.ofNat 64 (8 * (r.aa / pageCells)) :=
      slotA_eval hv L.pgt ha32
    refine hP1 _ _ (next P hA hm hpc ok_E_P1.1 ok_E_P1.2 rfl rfl rfl (by decide)
      (slot_fresh P rfl rfl rfl hg' hpn h60 Hd1 F1) (fun q hq ↦ ?_)
      ⟨hS1, hown, hpn, L.lo1, L.hi1, usedS_eval hv L.used (by omega) ltu, h60⟩)
    obtain rfl : q = (slotA 56, 3, 0) := List.mem_singleton.1 hq
    have L1 := segLoads (env := P1.envAt k g' st1.data) Hd1
      (Env.base_eq (n := 272) (by rw [regions_gh (k := k) (B := P1) rfl hg']; rfl))
    have hv' : (P1.envAt k g' st1.data).vars 56 = BitVec.ofNat 64 r.aa := hg'.aa
    have hb3 : (P1.envAt k g' st1.data).base 3 = g' 60 :=
      Env.base_eq (n := 8) (by rw [regions_gh (k := k) (B := P1) rfl hg']; rfl)
    dsimp only
    rw [hb3, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, h60]
    exact slotA_eval hv' L1.pgt ha32
  have toV : r.s.own r.aa = false → ∀ {S : SState}, wrOk S (wEns 56) = true →
      edgeOk2 [] E V1 3 S E.dirty = true ∧ dirtyRs.all (covered [] [] E V1) = true →
      ∀ st1 : MachineState, Match (E.envAt k g st.data) S st1.data →
      st1.pc = Host.addrOf (k + V1.i) → Eventually ρ.tr (r.Goal ρ k) st1 := by
    intro hown S hw hok st1 hm hpc
    exact hV1 _ _ (next P hA hm hpc hok.1 hok.2 rfl rfl rfl (by decide) (fresh2_none (by decide))
      (no_al rfl) ⟨segE hm hw, hown⟩)
  refine At2.walkE H.ok H.placed hA (H.cut0 hA rfl) wE ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_,
      fun st1 hl ↦ ?_, trivial⟩
  all_goals obtain ⟨hm, hcs, hpc⟩ := hl
  all_goals dsimp only [CondsOk, AllOf] at hcs
  · -- the first own range, the page past the table: dead
    obtain ⟨c1, c2, -⟩ := hcs
    rw [eval_not, page_eval hv L.pages ha32 ltn] at c1
    rw [ownT_eval _ _ L.lo1 L.hi1 he lt1 lt2 ha32] at c2
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, Bool.and_eq_true]
      at c1 c2
    exact absurd (ownPaged_page_lt hpo ((own_iff _ _).2 (.inl c2))) c1
  · obtain ⟨c1, c2, -⟩ := hcs
    rw [eval_not, page_eval hv L.pages ha32 ltn] at c1
    rw [ownT_eval _ _ L.lo1 L.hi1 he lt1 lt2 ha32] at c2
    simp only [Bool.not_eq_false', decide_eq_true_eq, Bool.and_eq_true] at c1 c2
    exact toP ((own_iff _ _).2 (.inl c2)) c1 st1 hm hpc
  · obtain ⟨c1, c2, -⟩ := hcs
    rw [below_eval L.lo2 he lt3 ha32] at c1
    rw [ownT_eval _ _ L.lo1 L.hi1 he lt1 lt2 ha32] at c2
    simp only [decide_eq_true_eq, Bool.and_eq_false_iff, decide_eq_false_iff_not] at c1 c2
    exact toV (own_false (by omega)) wr_E.2.1 ok_E_V1a st1 hm hpc
  · obtain ⟨c0, c1, c2, -⟩ := hcs
    rw [past_eval L.hi2 he lt4 ha32] at c0
    rw [below_eval L.lo2 he lt3 ha32] at c1
    rw [ownT_eval _ _ L.lo1 L.hi1 he lt1 lt2 ha32] at c2
    simp only [decide_eq_true_eq, decide_eq_false_iff_not, Bool.and_eq_false_iff] at c0 c1 c2
    exact toV (own_false (by omega)) wr_E.2.2 ok_E_V1b st1 hm hpc
  · -- the second own range, the page past the table: dead
    obtain ⟨c1, c0, c3, c2, -⟩ := hcs
    rw [eval_not, page_eval hv L.pages ha32 ltn] at c1
    rw [past_eval L.hi2 he lt4 ha32] at c0
    rw [below_eval L.lo2 he lt3 ha32] at c3
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at c1 c0 c3
    exact absurd (ownPaged_page_lt hpo ((own_iff _ _).2 (.inr ⟨by omega, by omega⟩))) c1
  · obtain ⟨c1, c0, c3, c2, -⟩ := hcs
    rw [eval_not, page_eval hv L.pages ha32 ltn] at c1
    rw [past_eval L.hi2 he lt4 ha32] at c0
    rw [below_eval L.lo2 he lt3 ha32] at c3
    simp only [Bool.not_eq_false', decide_eq_true_eq, decide_eq_false_iff_not] at c1 c0 c3
    exact toP ((own_iff _ _).2 (.inr ⟨by omega, by omega⟩)) c1 st1 hm hpc

theorem from_J (H : r.Hyp ρ k) (hP2 : r.From ρ k P2 r.qP2) (hV2 : r.From ρ k V2 r.qV2) :
    r.From ρ k J r.qJ := by
  intro g st hA
  have P := H.pre
  have hg := hA.p.1
  have hdf : st.data.df = false := hA.p.2.1
  obtain ⟨hS, hLa⟩ := hA.p.2.2
  have hr := cut_rsp (B := J) rfl rfl hA
  obtain ⟨σc, hc, tbc, Hd, -, -⟩ := Seg.held P hS hr hdf
  have L := segLoads (env := J.envAt k g st.data) Hd
    (Env.base_eq (n := 272) (by rw [regions_gh (k := k) (B := J) (rest := []) rfl hg]; rfl))
  obtain ⟨lt1, lt2, lt3, lt4, ltn, ltu, -, -, -⟩ := L.lt
  -- `sJ` is `s2` but its `nbump`.
  have eo : r.sJ.seg.own = r.s2.seg.own := rfl
  have hpo : ∀ t, r.s2.own t = true → t < pageCells * r.c.n :=
    ownPaged_of_own (ownPaged_of_own P.pre.ownPaged P.pre.own) (eo.symm.trans hS.1)
  have eu : r.sJ.seg.used = r.s2.seg.used := rfl
  rw [eo] at lt1 lt2 lt3 lt4
  rw [eu] at ltu
  have Llo1 : (Sym.load 1 224 4).eval (J.envAt k g st.data) = BitVec.ofNat 64 r.s2.seg.own.1.1 :=
    L.lo1
  have Lhi1 : (Sym.load 1 228 4).eval (J.envAt k g st.data) = BitVec.ofNat 64 r.s2.seg.own.1.2 :=
    L.hi1
  have Llo2 : (Sym.load 1 232 4).eval (J.envAt k g st.data) = BitVec.ofNat 64 r.s2.seg.own.2.1 :=
    L.lo2
  have Lhi2 : (Sym.load 1 236 4).eval (J.envAt k g st.data) = BitVec.ofNat 64 r.s2.seg.own.2.2 :=
    L.hi2
  have Lused : (Sym.load 1 248 8).eval (J.envAt k g st.data) = BitVec.ofNat 64 r.s2.seg.used :=
    L.used
  have hb32 := ab_lt P
  have he : low .W32 ((Sym.var 7).eval (J.envAt k g st.data)) = BitVec.ofNat 32 r.ab :=
    low32_of (ghost_ab P hA) hb32
  have hv : (Sym.var 57).eval (J.envAt k g st.data) = BitVec.ofNat 64 r.ab := hg.ab
  have hnb2 : r.s2.seg.nbump = 1 := by
    unfold RC.s2
    rw [nbump_read, P.pre.nbump]
  -- The leaf's machine: `read a`'s `nbump`, then `ensure ab`.
  have segJ : ∀ {S : SState} {st1 : MachineState}, Match (J.envAt k g st.data) S st1.data →
      wrOk S (wEns 57 ++ wNb) = true → r.Seg (r.s2.ensure r.ab) anyH st1.data := by
    intro S st1 hm hw
    refine leaf_seg (wsF := []) (wsM := wEns 57 ++ wNb) P (A := J) (more := []) rfl rfl hA hS hm hw
      (fun _ h ↦ .inr h) rfl rfl rfl fun {σc hc tbc} Hd _ hk hsame hfoot ↦ ?_
    have hnwS : NoWrap r.c.sa segBytes := Hd.disj.1 _ List.mem_cons_self
    have e248 : (r.c.sa + 248#64).toNat = r.c.sa.toNat + 248 := by
      unfold NoWrap segBytes at hnwS
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    -- `used`'s 8 bytes and `nbump`'s, of the scalars.
    have hin : ∀ p, InLim (J.envAt k g st.data) (limOf (wEns 57 ++ wNb)) p →
        r.c.sa.toNat + 248 ≤ p.toNat ∧ p.toNat < r.c.sa.toNat + 266 := fun p hp ↦ by
      obtain ⟨w, hw, b, sz, hb, h1, h2⟩ := inLim_limOf.1 hp
      simp only [wEns, wNb, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at hw
      have hb' : (J.regions g)[w.r]? = some (b, sz) := hb
      rcases hw with rfl | rfl <;> dsimp only at hb' h1 h2 <;>
        rw [reg1 (A := J) (more := []) rfl hg, Option.some.injEq, Prod.mk.injEq] at hb' <;>
        obtain ⟨rfl, rfl⟩ := hb' <;> omega
    have hsc : ∀ p, InLim (J.envAt k g st.data) (limOf (wEns 57 ++ wNb)) p → scalarsAt r.c.sa p :=
      fun p hp ↦ inRange_nat (by rw [e248]; exact (hin p hp).1) (by rw [e248]; exact (hin p hp).2)
    have sc := Scalars.of_full Hd.full
    have hreg := reg1 (A := J) (more := []) rfl hg
    refine ⟨fun p hp ↦ .inl (inRange_nat (by have := hin p hp; omega) (by
        have := hin p hp; unfold segBytes; omega)),
      held_J (t := r.s2) Hd hk (fun p hp hn ↦ hfoot p hp fun h ↦ hn (hsc p h)) ?_
        (keep_word hA.wf hsame hreg (by decide) (by decide) sc.parLo)
        (keep_word hA.wf hsame hreg (by decide) (by decide) sc.counts)
        (keep_word hA.wf hsame hreg (by decide) (by decide) sc.abandoned) ?_, trivial⟩
    · exact write_word hm hw (w := ⟨1, 248, 8, usedS 57⟩) (by simp [wEns]) hreg (by decide)
        (by rw [usedS_eval hv Lused (by omega) ltu]; exact FrameAddress.toNat_ofNat_lt (by omega))
        (by show _ < 2 ^ 64; omega)
    · have h265 : (J.envAt k g st.data).load 1 265 1 = BitVec.ofNat 64 0 :=
        L.nbump.trans (by rw [show r.sJ.seg.nbump = 0 from P.pre.nbump])
      rw [hnb2]
      exact write_word hm hw (w := ⟨1, 265, 1, nbS⟩) (by simp [wNb]) hreg (by decide)
        (by show (BinOp.apply .add .W8 ((J.envAt k g st.data).load 1 265 1)
              ((Sym.lit 1).eval (J.envAt k g st.data))).toNat = 1
            rw [h265]; rfl) (by decide)
  have hLa' : ∀ {σ : List (Nat × Sym)}, σ.lookup 25 = none → σ.lookup 26 = none →
      σ.lookup 27 = none → σ.lookup 64 = none → r.LaK (gOf σ (J.envAt k g st.data)) :=
    fun h25 h26 h27 h64 ↦
      laK_keep ⟨gOf_keep h25, gOf_keep h26, gOf_keep h27, gOf_keep h64⟩ hLa
  -- The own test's leaves.
  have toP : r.s2.own r.ab = true → r.ab / pageCells < r.c.n → ∀ st1 : MachineState,
      Match (J.envAt k g st.data) wJ.S0 st1.data → st1.pc = Host.addrOf (k + P2.i) →
      Eventually ρ.tr (r.Goal ρ k) st1 := by
    intro hown hpn st1 hm hpc
    have hS1 := segJ hm wr_J.1
    have hr1 := leaf_rsp (A := J) (more := []) rfl hA hm rsp_stop.2.1
    obtain ⟨σ1, h1, tb1, Hd1, F1, -⟩ := Seg.held P hS1 hr1 (hm.df.trans hdf)
    set g' := gOf (σown ++ [(60, slotA 57), (45, usedS 57)]) (J.envAt k g st.data) with hg'def
    have hg' : Gh r.c r.isXor r.aa r.ab r.ac g' := gh_of (k := k) (A := J) (d := st.data)
      (by decide) hg
    have h60 : g' 60 = r.c.pgt + BitVec.ofNat 64 (8 * (r.ab / pageCells)) :=
      slotA_eval hv L.pgt hb32
    refine hP2 _ _ (next P hA hm hpc ok_J_P2.1 ok_J_P2.2 rfl rfl rfl (by decide)
      (slot_fresh P rfl rfl rfl hg' hpn h60 Hd1 F1) (fun q hq ↦ ?_)
      ⟨⟨hS1, hown, hpn, Llo1, Lhi1, usedS_eval hv Lused (by omega) ltu, h60⟩,
        hLa' rfl rfl rfl rfl⟩)
    obtain rfl : q = (slotA 57, 3, 0) := List.mem_singleton.1 hq
    have L1 := segLoads (env := P2.envAt k g' st1.data) Hd1
      (Env.base_eq (n := 272) (by rw [regions_gh (k := k) (B := P2) rfl hg']; rfl))
    have hv' : (P2.envAt k g' st1.data).vars 57 = BitVec.ofNat 64 r.ab := hg'.ab
    have hb3 : (P2.envAt k g' st1.data).base 3 = g' 60 :=
      Env.base_eq (n := 8) (by rw [regions_gh (k := k) (B := P2) rfl hg']; rfl)
    dsimp only
    rw [hb3, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, h60]
    exact slotA_eval hv' L1.pgt hb32
  have toV : r.s2.own r.ab = false → ∀ {S : SState}, wrOk S (wEns 57 ++ wNb) = true →
      edgeOk2 [] J V2 3 S J.dirty = true ∧ dirtyRs.all (covered [] [] J V2) = true →
      ∀ st1 : MachineState, Match (J.envAt k g st.data) S st1.data →
      st1.pc = Host.addrOf (k + V2.i) → Eventually ρ.tr (r.Goal ρ k) st1 := by
    intro hown S hw hok st1 hm hpc
    exact hV2 _ _ (next P hA hm hpc hok.1 hok.2 rfl rfl rfl (by decide) (fresh2_none (by decide))
      (no_al rfl) ⟨⟨segJ hm hw, hown⟩, hLa' rfl rfl rfl rfl⟩)
  refine At2.walkE H.ok H.placed hA (H.cut0 hA rfl) wJ ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_,
      fun st1 hl ↦ ?_, trivial⟩
  all_goals obtain ⟨hm, hcs, hpc⟩ := hl
  all_goals dsimp only [CondsOk, AllOf] at hcs
  · -- the first own range, the page past the table: dead
    obtain ⟨c1, c2, -⟩ := hcs
    rw [eval_not, page_eval hv L.pages hb32 ltn] at c1
    rw [ownT_eval _ _ Llo1 Lhi1 he lt1 lt2 hb32] at c2
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, Bool.and_eq_true]
      at c1 c2
    exact absurd (ownPaged_page_lt hpo ((own_iff _ _).2 (.inl c2))) c1
  · obtain ⟨c1, c2, -⟩ := hcs
    rw [eval_not, page_eval hv L.pages hb32 ltn] at c1
    rw [ownT_eval _ _ Llo1 Lhi1 he lt1 lt2 hb32] at c2
    simp only [Bool.not_eq_false', decide_eq_true_eq, Bool.and_eq_true] at c1 c2
    exact toP ((own_iff _ _).2 (.inl c2)) c1 st1 hm hpc
  · obtain ⟨c1, c2, -⟩ := hcs
    rw [below_eval Llo2 he lt3 hb32] at c1
    rw [ownT_eval _ _ Llo1 Lhi1 he lt1 lt2 hb32] at c2
    simp only [decide_eq_true_eq, Bool.and_eq_false_iff, decide_eq_false_iff_not] at c1 c2
    exact toV (own_false (by omega)) wr_J.2.1 ok_J_V2a st1 hm hpc
  · obtain ⟨c0, c1, c2, -⟩ := hcs
    rw [past_eval Lhi2 he lt4 hb32] at c0
    rw [below_eval Llo2 he lt3 hb32] at c1
    rw [ownT_eval _ _ Llo1 Lhi1 he lt1 lt2 hb32] at c2
    simp only [decide_eq_true_eq, decide_eq_false_iff_not, Bool.and_eq_false_iff] at c0 c1 c2
    exact toV (own_false (by omega)) wr_J.2.2 ok_J_V2b st1 hm hpc
  · -- the second own range, the page past the table: dead
    obtain ⟨c1, c0, c3, c2, -⟩ := hcs
    rw [eval_not, page_eval hv L.pages hb32 ltn] at c1
    rw [past_eval Lhi2 he lt4 hb32] at c0
    rw [below_eval Llo2 he lt3 hb32] at c3
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at c1 c0 c3
    exact absurd (ownPaged_page_lt hpo ((own_iff _ _).2 (.inr ⟨by omega, by omega⟩))) c1
  · obtain ⟨c1, c0, c3, c2, -⟩ := hcs
    rw [eval_not, page_eval hv L.pages hb32 ltn] at c1
    rw [past_eval Lhi2 he lt4 hb32] at c0
    rw [below_eval Llo2 he lt3 hb32] at c3
    simp only [Bool.not_eq_false', decide_eq_true_eq, decide_eq_false_iff_not] at c1 c0 c3
    exact toP ((own_iff _ _).2 (.inr ⟨by omega, by omega⟩)) c1 st1 hm hpc

end RC

end

#guard_axioms RC.from_E
#guard_axioms RC.from_J

end ProverX64V3Clmul.Execute.SegWalk.Arith.Reads
