module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get.Kit

/-!
# `MUL`'s `get(k)` (x86-64): the first own range

From `KE` (7713): `k` chosen (`cmovel`), the first own range's tests; in it, its page's bound and
its slot (`KO`), its cell (`KC`): `KZ` (kept), or the segment given up on and the zero test (the
zero's path, `CE`); outside it, `KA`. And the leaves' helpers both observes share: a slot's alias
(`slotG_alias`), a cell's lanes (`cell_lanes`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (wordAt_lt toNat_ofNat_lt)
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open LeanVM.Parameters
open ProverAsm.Model.Segments (SegMem inRange)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (Cell CellState)
open ObsAB hiding jt panicI low8_merge call_keep wr_ev wr_ab

public section

/-! ## Helpers -/

section
variable [Kraken.Labels] {env : Env}

/-- **A cell's lanes and state**, region 2 at the cell. -/
theorem cell_lanes {a : BitVec 64} {x : Cell} (hb : env.base 2 = a) (h : CellAt env.mem0 a x) :
    (Sym.load 2 0 8).eval env = x.word.c0.lane.toBitVec ∧
      (Sym.load 2 8 8).eval env = x.word.c1.lane.toBitVec ∧
      (Sym.load 2 16 8).eval env = x.word.c2.lane.toBitVec ∧
      (Sym.load 2 28 1).eval env = BitVec.ofNat 64 (stateCode x.state) := by
  have h0 : WordAt env.mem0 (a + BitVec.ofNat 64 0) 8 x.word.c0.lane.toNat := by
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact h.c0
  exact ⟨(Get.load_of hb h0).trans (ofNat_toNat _), (Get.load_of hb h.c1).trans (ofNat_toNat _),
    (Get.load_of hb h.c2).trans (ofNat_toNat _), Get.load_of hb h.state⟩

end

theorem cells_lt {c : Nat} (h : c < ProverAsm.Model.Execute.maxCells) : c < 2 ^ 32 := by
  unfold ProverAsm.Model.Execute.maxCells at h; omega

theorem kc_lt (r : PC) (ha : Bool) (haa : r.aa < ProverAsm.Model.Execute.maxCells)
    (hab : r.ab < ProverAsm.Model.Execute.maxCells) : kc r ha < 2 ^ 32 := by
  cases ha
  · exact cells_lt hab
  · exact cells_lt haa

variable [Host] {ρ : RunCfg} {k : Nat} {r : PC} {ha : Bool} {A B : Cut2}
  {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}
  {S : SState}

/-- **A slot's cut's alias** (`slotG x`), region 2 at the slot `pt + 8 (c >> 16)`. -/
theorem slotG_alias {x c : Nat} {g' : Nat → BitVec 64} {d : MachineData} {pt : BitVec 64}
    (hB : B.aliases = [(slotG x, 2, 0)]) (hrs : B.rs = rsFS ++ slotR)
    (hx : g' x = BitVec.ofNat 64 c) (hc : c < 2 ^ 32)
    (hL : (Sym.load 1 72 8).eval (B.envAt k g' d) = pt)
    (h60 : g' 60 = pt + BitVec.ofNat 64 (8 * (c / 65536))) :
    ∀ q ∈ B.aliases, q.1.eval (B.envAt k g' d) = (B.envAt k g' d).base q.2.1 +
      BitVec.ofInt 64 q.2.2 := by
  intro q hq
  rw [hB, List.mem_singleton] at hq
  subst hq
  show (slotAt (pageOf (.var x))).eval _ = _ + BitVec.ofInt 64 0
  rw [base2 hrs, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, h60]
  exact slotAt_eval (e := .var x) hx hc hL

/-- **The page table loaded at a cut**, the leaf from `st` writing nothing there. -/
theorem pt_load {more : List (Nat × Nat)} (hBk : CutOk B more) {g' : Nat → BitVec 64}
    (hg' : r.Gh g') {s0 : SegMem GPow} (M : MulMid r.c r.aa r.ab r.ac s0 st.data)
    (hs : ∀ p, st1.data.dmem.get? p = st.data.dmem.get? p) :
    (Sym.load 1 72 8).eval (B.envAt k g' st1.data) = r.c.pgt := by
  obtain ⟨σ1, h1, tb1, H, -⟩ := M.held
  rw [seg_load hBk.rs hg' ((segWords H).1.of_agree fun i _ ↦ hs _), ofNat_toNat]

/-! ## `KE` -/

/-- **From `KE`**: `k` chosen; the first own range's tests; the page's bound and the slot (`KO`),
or the bounds panic (dead: `ownPaged_page_lt`); outside, `KA`. -/
theorem from_KE (Y : r.Run ρ) (hp : Placed code k) (P : r.Pre) (hA : AtP k r KE (QKE r ha) g st)
    (hKO : ∀ {g' st'}, AtP k r KO (QKO r ha) g' st' → Eventually ρ.tr (TG ρ k r ha) st')
    (hKA : ∀ {g' st'}, AtP k r KA (QKA r ha) g' st' → Eventually ρ.tr (TG ρ k r ha) st') :
    Eventually ρ.tr (TG ρ k r ha) st := by
  obtain ⟨hg, M, hX⟩ := hA.p
  obtain ⟨σ1, h1, tb1, H, hF⟩ := M.held
  have W := segWords H
  have hc := kc_lt r ha P.pre.aaLt P.pre.abLt
  have hk : (Sym.ite (.cmp .eq .W8 (.var 64) (.lit 2)) (.un .trunc .W32 (.var 12))
      (.un .trunc .W32 (.var 7))).eval (KE.envAt k g st.data) = BitVec.ofNat 64 (kc r ha) :=
    kSel_eval hX.1 (lo_aa P hA) (lo_ab P hA)
  have hlo := lt32_of_word4 W.2.2.1
  have hhi := lt32_of_word4 W.2.2.2.1
  have hB1 := Get.below_eval (seg_load (k := k) KE_ok.rs hg W.2.2.1) hk hlo hc
  have hP1 := Get.past_eval (seg_load (k := k) KE_ok.rs hg W.2.2.2.1) hk hhi hc
  have hn := nat_lt_of_wordAt8 W.2.1
  have hpage := Get.page_eval hk (seg_load (k := k) KE_ok.rs hg W.2.1) hc hn
  have hpage' : (SBool.not (SBool.cmp .ult .W64 (.bin .shr .W32 (.un .trunc .W32
      (Sym.ite (.cmp .eq .W8 (.var 64) (.lit 2)) (.un .trunc .W32 (.var 12))
        (.un .trunc .W32 (.var 7)))) (.lit 16)) (.load 1 80 8))).eval (KE.envAt k g st.data) = decide (r.c.n ≤ kc r ha / 65536) := by
    simp only [SBool.eval] at hpage ⊢; rw [hpage, pageCells_eq]
    by_cases h : kc r ha / 65536 < r.c.n
    · simp [h, show ¬ r.c.n ≤ kc r ha / 65536 by omega]
    · simp [h, show r.c.n ≤ kc r ha / 65536 by omega]
  have hpt : (Sym.load 1 72 8).eval (KE.envAt k g st.data) = r.c.pgt := by
    rw [seg_load KE_ok.rs hg W.1, ofNat_toNat]
  have toKA : ∀ {st1 : MachineState} {S : SState}, Match (KE.envAt k g st.data) S st1.data →
      st1.pc = Host.addrOf (k + KA.i) → edgeOk2 [(75, kSel)] KE KA 2 S [] = true →
      inRange r.s.seg.own.1 (kc r ha) = false → Eventually ρ.tr (TG ρ k r ha) st1 := by
    intro st1 S hm hpc hok hout
    have hsame := leaf_none hA hm (edgeOk2_writes hok)
    exact hKA (AtP.plain hA KE_ok KA_ok rfl hg hm hpc hok ⟨rfl, rfl, rfl, rfl⟩
      fun hg' hr hdf h12 hbp h15 ↦ ⟨hg', MulMid.frame P.op M (leaf_kept' hA hm) (fun p _ ↦ hsame p)
        hr (hdf.trans M.df) h12 hbp h15, hout, hX.of (gOf_var rfl) (gOf_var rfl), hk⟩)
  refine At2.walkE Y.ok hp hA (Y.cut0 hg rfl) wKE ⟨trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, trivial⟩
  all_goals obtain ⟨hm, hc', hpc⟩ := hl
  all_goals simp only [CondsOk, AllOf, hB1, hP1, hpage', decide_eq_true_eq,
    decide_eq_false_iff_not, and_true] at hc'
  · exact toKA hm hpc ok_KE_KA.1 (by
      rw [inRange_eq]; simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega)
  · exact toKA hm hpc ok_KE_KA.2 (by
      rw [inRange_eq]; simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega)
  · -- the page past the table: dead, an own cell's page is one of the `n`
    have hin : inRange r.s.seg.own.1 (kc r ha) = true := by
      rw [inRange_eq]; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    exact absurd (ownPaged_page_lt (ownPaged_of_own M.ownPaged M.own) (t := kc r ha)
      (by simp [SegMem.own, hin])) (by simp only [pageCells]; omega)
  · obtain ⟨hi, h2, h1'⟩ := hc'
    have hi : kc r ha / 65536 < r.c.n := by omega
    have hin : inRange r.s.seg.own.1 (kc r ha) = true := by
      rw [inRange_eq]; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    have hown : r.s.own (kc r ha) = true := by simp [SegMem.own, hin]
    have hsame := leaf_none hA hm (edgeOk2_writes ok_KE_KO)
    have h60 : gOf [(75, kSel), (60, slotAt (pageOf kSel))] (KE.envAt k g st.data) 60 =
        r.c.pgt + BitVec.ofNat 64 (8 * (kc r ha / 65536)) := slotAt_eval hk hc hpt
    have hg' : r.Gh (gOf [(75, kSel), (60, slotAt (pageOf kSel))] (KE.envAt k g st.data)) :=
      gh_of hg ⟨rfl, rfl, rfl, rfl⟩
    refine hKO (AtP.toNew hA KE_ok KO_ok hg hm hpc ok_KE_KO ⟨rfl, rfl, rfl, rfl⟩ h60
      (slot_region H hF hi) (slotG_alias rfl rfl hk hc (pt_load KO_ok hg' M hsame) h60)
      fun hr hdf h12 hbp h15 ↦ ⟨hg', MulMid.frame P.op M (leaf_kept' hA hm) (fun p _ ↦ hsame p) hr
        (hdf.trans M.df) h12 hbp h15, hown, hi, h60, hX.of (gOf_var rfl) (gOf_var rfl), hk⟩)

/-! ## `KO`, `KC` -/

/-- **From `KO`**: the page's pointer, the cell (`KC`). -/
theorem from_KO (Y : r.Run ρ) (hp : Placed code k) (P : r.Pre) (hA : AtP k r KO (QKO r ha) g st)
    (hKC : ∀ {g' st'}, AtP k r KC (QKC r ha) g' st' → Eventually ρ.tr (TG ρ k r ha) st') :
    Eventually ρ.tr (TG ρ k r ha) st := by
  obtain ⟨hg, M, hown, hi, h60, hX⟩ := hA.p
  obtain ⟨σ1, h1, tb1, H, hF⟩ := M.held
  obtain ⟨hslot, -, -⟩ := slot_own H hown hi
  have hc := kc_lt r ha P.pre.aaLt P.pre.abLt
  have hptr : (Sym.load 2 0 8).eval (KO.envAt k g st.data) = r.c.pg (kc r ha / 65536) := by
    have hw : WordAt st.data.dmem (g 60 + BitVec.ofNat 64 0) 8
        (r.c.pg (kc r ha / 65536)).toNat := by
      rw [h60, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, ← pageCells_eq]
      exact hslot
    rw [Get.load_of (base2 KO_ok.rs) hw, ofNat_toNat]
  have hcell : (mkAdd64 (.load 2 0 8) offK).eval (KO.envAt k g st.data) = cellAddr r.c.pg (kc r ha) := by
    rw [eval_mkAdd64, hptr, offK_eval (env := KO.envAt k g st.data) hX.2 hc, cellAddr_eq]
  refine At2.walkE Y.ok hp hA (Y.cut_slot hg rfl hi h60) wKO ⟨trivial, trivial⟩ ⟨fun st1 hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  have hsame := leaf_none hA hm (edgeOk2_writes ok_KO_KC)
  have hg' : r.Gh (gOf [(71, .load 2 0 8), (63, mkAdd64 (.load 2 0 8) offK)] (KO.envAt k g st.data)) := gh_of hg ⟨rfl, rfl, rfl, rfl⟩
  have h63 : gOf [(71, .load 2 0 8), (63, mkAdd64 (.load 2 0 8) offK)] (KO.envAt k g st.data) 63 = cellAddr r.c.pg (kc r ha) := hcell
  have h71 : gOf [(71, .load 2 0 8), (63, mkAdd64 (.load 2 0 8) offK)] (KO.envAt k g st.data) 71 = r.c.pg (kc r ha / 65536) := hptr
  have h75 : gOf [(71, .load 2 0 8), (63, mkAdd64 (.load 2 0 8) offK)] (KO.envAt k g st.data) 75 = BitVec.ofNat 64 (kc r ha) := (gOf_var rfl).trans hX.2
  exact hKC (AtP.toNew hA KO_ok KC_ok hg hm hpc ok_KO_KC ⟨rfl, rfl, rfl, rfl⟩ h63
    (cell_region H hF hi) (cellKAl_alias rfl rfl h75 hc h71 (by rw [h63, cellAddr_eq]))
    fun hr hdf h12 hbp h15 ↦ ⟨hg', MulMid.frame P.op M (leaf_kept' hA hm) (fun p _ ↦ hsame p) hr
      (hdf.trans M.df) h12 hbp h15, hown, hi, h63,
      hX.of (gOf_var rfl) (gOf_var rfl) (gOf_var rfl)⟩)

/-- **From `KC`**: the cell's state decides; linked, the segment given up on. Then `KZ`, or the
zero test inline: the zero's path, `CE`. -/
theorem from_KC (Y : r.Run ρ) (hp : Placed code k) (P : r.Pre) (hA : AtP k r KC (QKC r ha) g st)
    (hKZ : ∀ {g' st'}, AtP k r KZ (QKZ r ha) g' st' → Eventually ρ.tr (TG ρ k r ha) st')
    (hCE : ∀ {g' st'}, AtP k r CE (QCE r ha) g' st' → Eventually ρ.tr (TG ρ k r ha) st') :
    Eventually ρ.tr (TG ρ k r ha) st := by
  obtain ⟨hg, M, hown, hi, h63, hX⟩ := hA.p
  obtain ⟨σ1, h1, tb1, H, hF⟩ := M.held
  obtain ⟨-, hcell, -⟩ := slot_own H hown hi
  have hb2 : (KC.envAt k g st.data).base 2 = cellAddr r.c.pg (kc r ha) := (base2 KC_ok.rs).trans h63
  obtain ⟨l0, l1, l2, hst⟩ := cell_lanes hb2 hcell
  have hobs := observe_own (s := r.s) hown
  rw [← slot_own_fst hown] at hobs
  have hz := Get.zero_eval (env := KC.envAt k g st.data) (v := (r.s.slot (kc r ha)).1.word) l1 l0 l2
  have hL : GXL (r.s.slot (kc r ha)).1.word 80 (gOf σk (KC.envAt k g st.data)) := ⟨l0, l1, l2⟩
  have hX0 : GX0 r ha (gOf σk (KC.envAt k g st.data)) := hX.1.of (gOf_var rfl) (gOf_var rfl)
  have hg' : r.Gh (gOf σk (KC.envAt k g st.data)) := gh_of hg ⟨rfl, rfl, rfl, rfl⟩
  refine At2.walkE Y.ok hp hA (Y.cut_own (Y.ranges) hg rfl hown hi h63) wKC ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, trivial⟩
  all_goals obtain ⟨hm, hc, hpc⟩ := hl
  · -- not linked: kept
    have h0 : (!(SBool.cmp .eq .W8 (.load 2 28 1) (.lit 1)).eval (KC.envAt k g st.data)) = true := hc.1
    rw [Get.st1b_eval hst] at h0
    have hlk : ¬ (r.s.slot (kc r ha)).1.state = .linked := by simpa using h0
    simp only [hlk, ↓reduceIte] at hobs
    have hsame := leaf_none hA hm (edgeOk2_writes ok_KC_KZ)
    have hs1 : s1 r ha = r.s := by rw [s1, hobs]
    have hv1 : vk r ha = (r.s.slot (kc r ha)).1.word := by rw [vk, hobs]
    exact hKZ (AtP.plain hA KC_ok KZ_ok rfl hg hm hpc ok_KC_KZ ⟨rfl, rfl, rfl, rfl⟩
      fun _ hr hdf h12 hbp h15 ↦ ⟨hg', hs1 ▸ MulMid.frame P.op M (leaf_kept' hA hm)
        (fun p _ ↦ hsame p) hr (hdf.trans M.df) h12 hbp h15, hX0, hv1 ▸ hL⟩)
  all_goals
    have h0 : (!(SBool.cmp .eq .W8 (.load 2 28 1) (.lit 1)).eval (KC.envAt k g st.data)) = false := hc.2.1
    rw [Get.st1b_eval hst] at h0
    have hlk : (r.s.slot (kc r ha)).1.state = .linked := by simpa using h0
    simp only [hlk, ↓reduceIte] at hobs
    have hz1 : (SBool.cmp .eq .W64 (.bin .or .W64 (.bin .or .W64 (.load 2 8 8) (.load 2 0 8))
      (.load 2 16 8)) (.lit 0)).eval (KC.envAt k g st.data) = _ := hc.1
    rw [hz] at hz1
    have hMM : ∀ {st1 : MachineState}, Match (KC.envAt k g st.data) wKC.S1 st1.data → rspOf st1.data = r.c.R →
        st1.data.df = st.data.df → reg st1.data .r12 = reg st.data .r12 →
        reg st1.data .rbp = reg st.data .rbp →
        reg st1.data .r15 = reg st.data .r15 → MulMid r.c r.aa r.ab r.ac (s1 r ha) st1.data :=
      fun hm hr hdf h12 hbp h15 ↦ by
        rw [s1, hobs]
        exact MulMid.abandon P.op M (leaf_kept' hA hm)
          (leaf_mem P hA KC_ok hg hm exit_leaves.1 (by decide))
          (flag_byte KC_ok.rs hg hm wr_ab.1) hr (hdf.trans M.df) h12 hbp h15
  · -- linked, zero: the zero's path
    exact to_zero hA KC_ok hg hm hpc (exit_leaves.2.2.2 _ (by simp))
      (by rw [vk, hobs]; exact of_decide_eq_true hz1) (hMM hm)
  · -- linked, not zero: `get(c)`
    exact hCE (AtP.plain hA KC_ok CE_ok rfl hg hm hpc ok_KC_CE ⟨rfl, rfl, rfl, rfl⟩
      fun _ hr hdf h12 hbp h15 ↦ ⟨hg', hMM hm hr hdf h12 hbp h15, hX0, (by rw [vk, hobs]; exact hL),
        (by rw [vk, hobs]; exact of_decide_eq_false hz1)⟩)

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get
