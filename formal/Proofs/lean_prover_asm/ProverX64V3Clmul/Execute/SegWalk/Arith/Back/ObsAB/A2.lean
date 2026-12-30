module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsAB.A1
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsAB.Tests

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `back` for `MUL`: `written(a)`, its second own range

`observe(aa)` from 6287 (`E2`, `a` outside the first own range): BL the second range's test; in
it, its page's bound and the page table's slot (`PA2`); outside, `Segment::over` (`OA`); then the
cell (`CA`, `QC`): kept, given up on, or an `Unwritten` event (`GA0`, `GA`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsAB

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (wordAt_lt toNat_ofNat_lt)
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverAsm.Model.Segments (SegMem inRange)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (Cell CellState)

@[expose] public section

/-- At `E2` (6287): `a` outside the first own range. -/
def QE2 [Kraken.Labels] (r : PC) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  r.Gh g ∧ MulMid r.c r.aa r.ab r.ac r.s d ∧ inRange r.s.seg.own.1 r.aa = false

/-- At `PA2` (6971): `a` own (second range), its page in range, region 2 its slot, BL `0`. -/
def QPA2 [Kraken.Labels] (r : PC) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  r.Gh g ∧ MulMid r.c r.aa r.ab r.ac r.s d ∧ r.s.own r.aa = true ∧ r.aa / 65536 < r.c.n ∧
    g 60 = r.c.pgt + BitVec.ofNat 64 (8 * (r.aa / 65536)) ∧ low .W8 (g 65) = 0#8

/-- **At a cell's cut** (`CA`, `CB`): `MulMid` at the slot's machine, region 2 (ghost 63) the
slot's cell, BL whether the cell is not own. -/
def QC [Kraken.Labels] (r : PC) (s0 : SegMem GPow) (x : Nat) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  r.Gh g ∧ MulMid r.c r.aa r.ab r.ac (s0.slot x).2 d ∧ CellAt d.dmem (g 63) (s0.slot x).1 ∧
    low .W8 (g 65) = (if !(s0.own x) then 1#8 else 0#8) ∧ CellIn r s0 x d (g 63)

/-- After `over(aa)` (`OA`, 6299): `QO`, BL `1`, `a` not own. -/
def QOA [Kraken.Labels] (r : PC) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  QO r r.s r.aa g d ∧ low .W8 (g 65) = 1#8 ∧ r.s.own r.aa = false

end

public section

variable [Host] {ρ : RunCfg} {k : Nat} {r : PC} {g : Nat → BitVec 64} {st : MachineState}

/-- The second own range's ends, loaded at a cut. -/
theorem own2_loads {A : Cut2} {more : List (Nat × Nat)} (hAk : CutOk A more) (hg : r.Gh g)
    {s0 : SegMem GPow} (M : MulMid r.c r.aa r.ab r.ac s0 st.data) :
    (Sym.load 1 232 4).eval (A.envAt k g st.data) = BitVec.ofNat 64 s0.seg.own.2.1 ∧
      (Sym.load 1 236 4).eval (A.envAt k g st.data) = BitVec.ofNat 64 s0.seg.own.2.2 ∧
      s0.seg.own.2.1 < 2 ^ 32 ∧ s0.seg.own.2.2 < 2 ^ 32 := by
  obtain ⟨σ1, h1, tb1, H, -⟩ := M.held
  have W := segWords H
  exact ⟨seg_load hAk.rs hg W.2.2.2.2.1, seg_load hAk.rs hg W.2.2.2.2.2.1,
    lt32_of_word4 W.2.2.2.2.1, lt32_of_word4 W.2.2.2.2.2.1⟩

/-- **From `PA2`**: the page's pointer, the cell. -/
theorem from_PA2 (Y : r.Run ρ) (hp : Placed code k) (P : r.Pre) (hA : AtP k r PA2 (QPA2 r) g st)
    {T : MachineState → Prop}
    (hnext : ∀ {g' st'}, AtP k r CA (QC r r.s r.aa) g' st' → Eventually ρ.tr T st') :
    Eventually ρ.tr T st := by
  obtain ⟨hg, M, hown, hi, h60, hbl⟩ := hA.p
  obtain ⟨σ1, h1, tb1, H, hF⟩ := M.held
  obtain ⟨hslot, hcell, hsl⟩ := slot_own H hown hi
  have hptr : (Sym.load 2 0 8).eval (PA2.envAt k g st.data) = r.c.pg (r.aa / 65536) := by
    have hw : WordAt st.data.dmem (g 60 + BitVec.ofNat 64 0) 8 (r.c.pg (r.aa / 65536)).toNat := by
      rw [h60, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, ← pageCells_eq]
      exact hslot
    rw [Get.load_of (base2 PA2_ok.rs) hw, ofNat_toNat]
  have haa : r.aa < 2 ^ 64 := by
    have := P.pre.aaLt; unfold ProverAsm.Model.Execute.maxCells at this; omega
  have hca : (cellA 56).eval (PA2.envAt k g st.data) = cellAddr r.c.pg r.aa :=
    (cellA_eval hptr hg.aa haa).trans (cellAddr_eq _ _).symm
  refine At2.walkE Y.ok hp hA (Y.cut_slot hg rfl hi h60) wPA2 ⟨trivial, trivial⟩ ⟨fun st1 hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  have hsame := leaf_none hA hm wr_none.2.2.2.2.2.2.1
  refine hnext (AtP.toNew (σ := [(63, cellA 56)]) hA PA2_ok CA_ok hg hm hpc ok_PA2_CA.1
    ⟨rfl, rfl, rfl, rfl⟩ hca (cell_region H hF hi) (no_alias rfl) fun hr hdf h12 hbp h15 ↦
      ⟨gh_of hg ⟨rfl, rfl, rfl, rfl⟩, ?_, ?_, ?_, .inl ⟨hown, hi, hca⟩⟩)
  · rw [hsl]
    exact MulMid.frame P.op M (leaf_kept' hA hm) (fun p _ ↦ hsame p) hr (hdf.trans M.df) h12 hbp h15
  · show CellAt _ ((cellA 56).eval (PA2.envAt k g st.data)) _
    rw [hca]
    exact ProverX64V3Clmul.Execute.SegWalk.CellAt.agree hcell fun i _ ↦ hsame _
  · show low .W8 (g 65) = _
    rw [hbl, hown]; rfl

omit [Host] in
theorem u32_of_lo {v : BitVec 64} {c : Nat} (hc : c < 2 ^ 32)
    (h : v = BitVec.ofNat 64 c) : ((v.setWidth 32).toNat) = c := by
  subst h
  rw [BitVec.toNat_setWidth, toNat_ofNat_lt (by omega)]
  exact Nat.mod_eq_of_lt hc

/-- **From `E2`**: BL the second range's test; in it, the page's bound and its slot (`PA2`) or the
bounds panic; outside, `Segment::over` (`OA`). -/
theorem from_E2 (Y : r.Run ρ) (hp : Placed code k) (hO : OverE ρ r.c.rt r.c.S) (P : r.Pre)
    (hA : AtP k r E2 (QE2 r) g st) {T : MachineState → Prop}
    (hstop : ∀ st', ρ.Stp st' → T st')
    (hPA2 : ∀ {g' st'}, AtP k r PA2 (QPA2 r) g' st' → Eventually ρ.tr T st')
    (hOA : ∀ {g' st'}, AtP k r OA (QOA r) g' st' → Eventually ρ.tr T st') :
    Eventually ρ.tr T st := by
  obtain ⟨hg, M, hout1⟩ := hA.p
  obtain ⟨σ1, h1, tb1, H, hF⟩ := M.held
  have W := segWords H
  have hx : Lo32 ((E2.envAt k g st.data).vars 12) r.aa := lo_aa P hA
  obtain ⟨hlo, hhi, hlo', hhi'⟩ := own2_loads (k := k) E2_ok hg M
  have hbl := bl_eval hx (.reg .rax) hlo hhi hlo' hhi'
  have hblow := bl_low hx (.reg .rax) hlo hhi hlo' hhi'
  have hown := own_eq (s := r.s) hout1
  rw [← hown] at hbl hblow
  have hn := nat_lt_of_wordAt8 W.2.1
  have hpage := pageLt_eval hx (seg_load (k := k) (A := E2) E2_ok.rs hg W.2.1) hn
  have hpt : (Sym.load 1 72 8).eval (E2.envAt k g st.data) = r.c.pgt := by
    rw [seg_load E2_ok.rs hg W.1, ofNat_toNat]
  refine At2.walkE Y.ok hp hA (Y.cut0 hg rfl) wE2 ⟨trivial, trivial, rfl, trivial⟩
    ⟨fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, trivial⟩
  · -- own, the page past the table: dead, an own cell's page is one of the `n`
    obtain ⟨-, hc, -⟩ := hl
    have h0 : (SBool.not (SBool.cmp .ult .W64 (hiS 12) (.load 1 80 8))).eval
        (E2.envAt k g st.data) = true := hc.1
    have h1' : (SBool.not (.cmp .eq .W8 (blS 12 (.reg .rax)) (.lit 1))).eval
        (E2.envAt k g st.data) = true := hc.2.1
    simp only [SBool.eval] at h0
    rw [show (CmpOp.apply .ult .W64 ((hiS 12).eval (E2.envAt k g st.data))
      ((Sym.load 1 80 8).eval (E2.envAt k g st.data))) = decide (r.aa / 65536 < r.c.n)
      from hpage] at h0
    have hi : ¬ r.aa / 65536 < r.c.n := by simpa using h0
    have ho : r.s.own r.aa = true := by rw [← hbl]; exact h1'
    exact absurd (ownPaged_page_lt (ownPaged_of_own M.ownPaged M.own) ho)
      (by simpa only [pageCells] using hi)
  · -- own, the page in range: its slot
    obtain ⟨hm, hc, hpc⟩ := hl
    have h0 : (SBool.not (SBool.cmp .ult .W64 (hiS 12) (.load 1 80 8))).eval
        (E2.envAt k g st.data) = false := hc.1
    have h1' : (SBool.not (.cmp .eq .W8 (blS 12 (.reg .rax)) (.lit 1))).eval
        (E2.envAt k g st.data) = true := hc.2.1
    simp only [SBool.eval] at h0
    rw [show (CmpOp.apply .ult .W64 ((hiS 12).eval (E2.envAt k g st.data))
      ((Sym.load 1 80 8).eval (E2.envAt k g st.data))) = decide (r.aa / 65536 < r.c.n)
      from hpage] at h0
    have hi : r.aa / 65536 < r.c.n := by simpa using h0
    have ho : r.s.own r.aa = true := by rw [← hbl]; exact h1'
    have hsame := leaf_none hA hm wr_none.2.2.2.2.2.1
    have h60 : gOf ((65, blS 12 (.reg .rax)) :: σslot 12) (E2.envAt k g st.data) 60 =
        r.c.pgt + BitVec.ofNat 64 (8 * (r.aa / 65536)) := slotS_eval hx hpt
    refine hPA2 (AtP.toNew hA E2_ok PA2_ok hg hm hpc ok_E2_PA2.1 ⟨rfl, rfl, rfl, rfl⟩ h60
      (slot_region H hF hi) (slot_alias rfl rfl (by rw [gOf_var rfl]; exact hx) hpt h60)
      fun hr hdf h12 hbp h15 ↦ ⟨gh_of hg ⟨rfl, rfl, rfl, rfl⟩,
        MulMid.frame P.op M (leaf_kept' hA hm) (fun p _ ↦ hsame p) hr (hdf.trans M.df) h12 hbp h15,
        ho, hi, h60, ?_⟩)
    show low .W8 ((blS 12 (.reg .rax)).eval (E2.envAt k g st.data)) = 0#8
    rw [hblow, ho]; rfl
  · -- not own: `Segment::over`
    obtain ⟨hm, hc, hpc⟩ := hl
    have h1' : (SBool.not (.cmp .eq .W8 (blS 12 (.reg .rax)) (.lit 1))).eval
        (E2.envAt k g st.data) = false := hc.1
    have ho : r.s.own r.aa = false := by rw [← hbl]; exact h1'
    have hok := ok_E2_OA.1
    have hrsp := ok_E2_OA.2.2.1
    have hrdi := ok_E2_OA.2.2.2.1
    have hrsi := ok_E2_OA.2.2.2.2
    have hk := call_keep wE2.S2 List.mem_cons_self
    have hc32 : r.aa < 2 ^ 32 := hx.lt
    have hsi : u32Arg st1.data .rsi = r.aa :=
      u32_of_lo hc32 ((hm.regs .rsi _ hrsi).trans (trunc32_eval hx))
    exact AtP.callOver Y (.refl _) hO P hA E2_ok OA_ok hg M hm hpc hok ⟨rfl, rfl, rfl, rfl⟩ (by decide)
      hrsp hk.1 hk.2.1 hk.2.2 hrdi ho hsi rfl
      (fun st2 hB ↦ hOA (hB.withQ ⟨hB.p, by
        rw [gC_sv (by decide) rfl, hblow, ho]; rfl, ho⟩))
      fun st2 h ↦ .done _ (hstop _ h)

/-- **From `OA`**: the cell. -/
theorem from_OA (Y : r.Run ρ) (hp : Placed code k) (P : r.Pre) (hA : AtP k r OA (QOA r) g st)
    {T : MachineState → Prop}
    (hnext : ∀ {g' st'}, AtP k r CA (QC r r.s r.aa) g' st' → Eventually ρ.tr T st') :
    Eventually ρ.tr T st := by
  have hQ : QOA r g st.data := hA.p
  obtain ⟨hQO, hbl, ho⟩ := hQ
  obtain ⟨hg, M, -, hcell, hcl⟩ := hQO
  refine At2.walkE Y.ok hp hA (Y.cut_cell Y.ranges hg rfl hcl) wOA ⟨trivial, trivial⟩ ⟨fun st1 hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  have hsame := leaf_none hA hm wr_none.2.2.2.2.2.2.2.1
  have hg' : r.Gh (gOf [] (OA.envAt k g st.data)) := gh_of hg ⟨rfl, rfl, rfl, rfl⟩
  have h63 : gOf [] (OA.envAt k g st.data) 63 = g 63 := gOf_var rfl
  have h65 : gOf [] (OA.envAt k g st.data) 65 = g 65 := gOf_var rfl
  have hfr := fresh_le (B := CA) (d := st1.data) (g' := gOf [] (OA.envAt k g st.data))
    (p := 3) (by decide)
  have hok : edgeOk2 [] OA CA 3 wOA.S0 OA.dirty = true := ok_OA_CA.1
  have hB := AtP.step (B := CA) (Q' := QC r r.s r.aa) (σ := []) (p := 3) hA hm hpc hok OA_ok CA_ok hfr
    (no_alias rfl) hg' fun hr hdf h12 hbp h15 ↦ by
      refine ⟨hg', ?_, ?_, ?_, h63 ▸ hcl.of_same hsame⟩
      · exact MulMid.frame P.op M (leaf_kept' hA hm) (fun p _ ↦ hsame p) hr
          (hdf.trans M.df) h12 hbp h15
      · rw [h63]
        exact ProverX64V3Clmul.Execute.SegWalk.CellAt.agree hcell fun i _ ↦ hsame _
      · rw [h65, ho]
        exact hbl
  exact hnext hB

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsAB
