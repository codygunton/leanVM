module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsC.Own
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsAB.Gen

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `back` for `MUL`: `written(c)`'s first tests

From the test of `c`'s first own range (`C0`, 4576): in it, its page's bound and the page table's
slot (`P1`), then the cell (`K1`, `from_K1`); else the second own range's test (BL): in it, its
page's bound and the slot (`P2`); else `Segment::over(c)` (`KO`); a page past the table, the
bounds panic. The second range's and `over`'s paths go on through the continuations `hP2`, `hKO`.

- `own1_eval`, `bl_eval`: the two range tests;
- `from_C0`, `from_P1`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsC

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsAB (PC AtP Lo32 gh_of leaf_kept' leaf_none
  fresh_le base2 ult32v ult32v' eq32v' low8_merge low8_ite blS_low pageLt_eval seg_load segWords
  slot_region cell_region QO)
open ProverAsm.Model.Segments (SegMem inRange)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (maxCells)

@[expose] public section

/-- At `C0` (4576): `GhC`, `MulMid` at the entry's machine. -/
def QC0 [Kraken.Labels] (r : PC) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  GhC r g ∧ MulMid r.c r.aa r.ab r.ac r.s d

/-- At `P1` (4590): `c` in the first own range, its page in range, region 2 the page table's
slot; the first own range's bounds in ghosts 40, 41. -/
def QP1 [Kraken.Labels] (r : PC) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  GhC r g ∧ MulMid r.c r.aa r.ab r.ac r.s d ∧ r.s.own r.ac = true ∧ r.ac / 65536 < r.c.n ∧
    g 60 = r.c.pgt + BitVec.ofNat 64 (8 * (r.ac / 65536)) ∧
    g 40 = BitVec.ofNat 64 r.s.seg.own.1.1 ∧ g 41 = BitVec.ofNat 64 r.s.seg.own.1.2

/-- At `P2` (5243): `c` in the second own range, not the first, its page in range, region 2 the
page table's slot, BL zero (own). -/
def QP2 [Kraken.Labels] (r : PC) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  GhC r g ∧ MulMid r.c r.aa r.ab r.ac r.s d ∧ r.s.own r.ac = true ∧
    inRange r.s.seg.own.1 r.ac = false ∧ r.ac / 65536 < r.c.n ∧
    g 60 = r.c.pgt + BitVec.ofNat 64 (8 * (r.ac / 65536)) ∧ g 70 = r.c.pgt ∧
    low .W8 (g 65) = 0#8

/-- At `KO` (4932), after `over(c)`: `ObsAB.QO` at `c`, `ac` in ghost 58, `c` not own, BL one. -/
def QKO [Kraken.Labels] (r : PC) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  QO r r.s r.ac g d ∧ g 58 = BitVec.ofNat 64 r.ac ∧ r.s.own r.ac = false ∧ low .W8 (g 65) = 1#8

end

public section

section
variable [Kraken.Labels] {env : Env}

/-- `lo ≤ c` (`cmpl`, `setae`/`seta` or `sete`), `lo` loaded. -/
theorem atLeastL_eval {L : Sym} {y lo c : Nat} (hL : L.eval env = BitVec.ofNat 64 lo)
    (hlo : lo < 2 ^ 32) (hy : Lo32 (env.vars y) c) :
    ((SBool.cmp .ult .W32 L (.var y)).or (SBool.cmp .eq .W32 L (.var y))).eval env =
      decide (lo ≤ c) := by
  show (CmpOp.apply .ult .W32 (L.eval env) (env.vars y) ||
    CmpOp.apply .eq .W32 (L.eval env) (env.vars y)) = _
  rw [hL, ult32v' hy hlo, eq32v' hy hlo]
  by_cases h : lo < c <;> by_cases h' : lo = c <;> simp [h, h'] <;> omega

omit [Kraken.Labels] in
theorem low8_and (x y : BitVec 64) :
    low .W8 (BinOp.apply .and .W8 x y) = low .W8 x &&& low .W8 y := by
  show low .W8 (ext .W8 (low .W8 x &&& low .W8 y)) = _
  simp only [low, ext, Width.bits]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth]

/-- **The first own range's test** (`setae`, `setb`, `testb`): zero exactly when `c` is outside
`[lo, hi)`. -/
theorem own1_eval {x : Nat} {lo hi c : Nat} (hx : Lo32 (env.vars x) c)
    (hlo : (Sym.load 1 224 4).eval env = BitVec.ofNat 64 lo)
    (hhi : (Sym.load 1 228 4).eval env = BitVec.ofNat 64 hi) (hlo' : lo < 2 ^ 32)
    (hhi' : hi < 2 ^ 32) :
    (SBool.cmp .eq .W8 (.bin .and .W8
      (.bin .merge .W8 (.reg .rdx) (.ite ((SBool.cmp .ult .W32 (.load 1 224 4) (.var x)).or
        (SBool.cmp .eq .W32 (.load 1 224 4) (.var x))) (.lit 1) (.lit 0)))
      (.bin .merge .W8 (.reg .rdi) (.ite (SBool.cmp .ult .W32 (.var x) (.load 1 228 4)) (.lit 1)
        (.lit 0)))) (.lit 0)).eval env = !(decide (lo ≤ c) && decide (c < hi)) := by
  have h1 := atLeastL_eval (y := x) hlo hlo' hx
  have h2 : (SBool.cmp .ult .W32 (.var x) (.load 1 228 4)).eval env = decide (c < hi) := by
    show CmpOp.apply .ult .W32 (env.vars x) ((Sym.load 1 228 4).eval env) = _
    rw [hhi, ult32v hx hhi']
  show (low .W8 (BinOp.apply .and .W8 (BinOp.apply .merge .W8 (env.regs .rdx)
    (if ((SBool.cmp .ult .W32 (.load 1 224 4) (.var x)).or
      (SBool.cmp .eq .W32 (.load 1 224 4) (.var x))).eval env then BitVec.ofNat 64 1
      else BitVec.ofNat 64 0))
    (BinOp.apply .merge .W8 (env.regs .rdi)
      (if (SBool.cmp .ult .W32 (.var x) (.load 1 228 4)).eval env then BitVec.ofNat 64 1
        else BitVec.ofNat 64 0))) == low .W8 (BitVec.ofNat 64 0)) = _
  rw [low8_and, low8_merge, low8_merge, low8_ite, low8_ite, h1, h2]
  cases decide (lo ≤ c) <;> cases decide (c < hi) <;> decide

/-- **The second own range's test**: BL not one exactly when `c` is in `[lo, hi)`. -/
theorem bl_eval {x : Nat} {lo hi c : Nat} (hx : Lo32 (env.vars x) c) (ra : Sym)
    (hlo : (Sym.load 1 232 4).eval env = BitVec.ofNat 64 lo)
    (hhi : (Sym.load 1 236 4).eval env = BitVec.ofNat 64 hi) (hlo' : lo < 2 ^ 32)
    (hhi' : hi < 2 ^ 32) :
    (SBool.cmp .eq .W8 (ObsAB.blS x ra) (.lit 1)).not.eval env =
      (decide (lo ≤ c) && decide (c < hi)) := by
  show (!(low .W8 ((ObsAB.blS x ra).eval env) == low .W8 (BitVec.ofNat 64 1))) = _
  rw [blS_low hx ra hlo hhi hlo' hhi']
  cases decide (lo ≤ c) <;> cases decide (c < hi) <;> decide

end

theorem pageCells_eq : pageCells = 65536 := by unfold pageCells; rfl

theorem cellAddr_eq (pg : Nat → BitVec 64) (c : Nat) :
    cellAddr pg c = pg (c / 65536) + BitVec.ofNat 64 (32 * (c % 65536)) := by
  unfold cellAddr cellBytes; rw [pageCells_eq]

theorem ofNat_toNat (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x := by
  apply BitVec.eq_of_toNat_eq; simp

theorem nat_lt_of_wordAt8 {d : DataMem} {a : BitVec 64} {v : Nat} (h : WordAt d a 8 v) :
    v < 2 ^ 64 := lt_of_lt_of_eq (FrameAddress.wordAt_lt h) (by norm_num)

variable [Host] {ρ : RunCfg} {k : Nat} {r : PC} {g : Nat → BitVec 64} {st : MachineState}

omit [Host] in
theorem inRange_eq (rg : Nat × Nat) (c : Nat) :
    inRange rg c = (decide (rg.1 ≤ c) && decide (c < rg.2)) := by
  simp only [inRange]
  apply Bool.eq_iff_iff.2
  simp

/-- **From `P1`**: the page's pointer, `c`'s cell. -/
theorem from_P1 (Y : r.Run ρ) (hp : Placed code k) (P : r.Pre) (hA : AtP k r P1 (QP1 r) g st) :
    Eventually ρ.tr (Post ρ k r.c r.aa r.ab r.ac r.s) st := by
  obtain ⟨hg, M, hown, hi, h60, h40, h41⟩ := hA.p
  obtain ⟨σ1, h1, tb1, H, hF⟩ := M.held
  obtain ⟨hslot, -, -⟩ := slot_own H hown hi
  have hptr : (Sym.load 2 0 8).eval (P1.envAt k g st.data) = r.c.pg (r.ac / 65536) := by
    have hw : WordAt st.data.dmem (g 60 + BitVec.ofNat 64 0) 8 (r.c.pg (r.ac / 65536)).toNat := by
      rw [h60, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, ← pageCells_eq]
      exact hslot
    rw [Get.load_of (base2 P1_ok.rs) hw, ofNat_toNat]
  have hac : r.ac < 2 ^ 64 := by
    have := P.pre.acLt; unfold maxCells at this; omega
  have hcell : (cellA 58).eval (P1.envAt k g st.data) = cellAddr r.c.pg r.ac := by
    show BinOp.apply .add .W64 ((Sym.load 2 0 8).eval _) ((ObsAB.offS 58).eval _) = _
    rw [hptr, ObsAB.offS_eval (show (P1.envAt k g st.data).vars 58 = _ from hg.ac) hac,
      cellAddr_eq]
    simp only [BinOp.apply, low_W64, ext_W64]
  refine At2.walkE Y.ok hp hA (Y.cut_slot hg.toGh rfl hi h60) wP1 ⟨trivial, trivial⟩ ⟨fun st1 hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  have hk := leaf_kept' hA hm
  have hsame := leaf_none hA hm wr_C0.2.2
  have hg' : r.Gh (gOf σK1 (P1.envAt k g st.data)) := gh_of hg.toGh ⟨rfl, rfl, rfl, rfl⟩
  have h63 : gOf σK1 (P1.envAt k g st.data) 63 = cellAddr r.c.pg r.ac := hcell
  have h71 : gOf σK1 (P1.envAt k g st.data) 71 = r.c.pg (r.ac / 65536) := hptr
  have h58 : gOf σK1 (P1.envAt k g st.data) 58 = BitVec.ofNat 64 r.ac := hg.ac
  obtain ⟨rm, rn, rf, rs⟩ := cell_region H hF hi
  refine from_K1 Y hp P (AtP.step (B := K1) (σ := σK1) (p := 2) hA hm hpc ok_P1_K1.1 P1_ok K1_ok
    (ObsAB.fresh_3 K1_ok.rs hg' (by rw [h63]; exact rm.of_kept hk) (by rw [h63]; exact rn)
      (by rw [h63]; exact rf) (by rw [h63]; exact rs)) ?_ hg'
    fun hr hdf h12 hbp h15 ↦ ⟨⟨hg', h58⟩, MulMid.frame P.op M hk (fun p _ ↦ hsame p) hr
      (hdf.trans M.df) h12 hbp h15, hown, hi, h63, h40, h41⟩)
  exact ObsAB.cellAl_alias rfl K1_ok.rs h58 hac h71 (by rw [h63, cellAddr_eq])

/-- **From `C0`**: `c`'s first own range's test; in it, its page's bound and the slot (`P1`);
else BL, the second own range's test: in it, the page's bound and the slot (`P2`); else
`over(c)` (`KO`); a page past the table (the bounds panic) is dead (`ownPaged_page_lt`). -/
theorem from_C0 (Y : r.Run ρ) (hp : Placed code k) (P : r.Pre) (hO : OverE ρ r.c.rt r.c.S)
    (hA : AtP k r C0 (QC0 r) g st)
    (hP2 : ∀ {g' st'}, AtP k r P2 (QP2 r) g' st' →
      Eventually ρ.tr (Post ρ k r.c r.aa r.ab r.ac r.s) st')
    (hKO : ∀ {g' st'}, AtP k r KO (QKO r) g' st' →
      Eventually ρ.tr (Post ρ k r.c r.aa r.ab r.ac r.s) st') :
    Eventually ρ.tr (Post ρ k r.c r.aa r.ab r.ac r.s) st := by
  obtain ⟨hg, M⟩ := hA.p
  obtain ⟨σ1, h1, tb1, H, hF⟩ := M.held
  have W := segWords H
  have hac32 : r.ac < 2 ^ 32 := by
    have := P.pre.acLt; unfold maxCells at this; omega
  have hx : Lo32 ((C0.envAt k g st.data).vars 58) r.ac := by
    show Lo32 (g 58) r.ac
    rw [hg.ac]; exact ObsAB.Lo32.ofNat hac32
  have hn := nat_lt_of_wordAt8 W.2.1
  have hL := seg_load (k := k) (A := C0) C0_ok.rs hg.toGh W.2.1
  have hpage : (SBool.cmp .ult .W64 (hiS 58) (.load 1 80 8)).eval (C0.envAt k g st.data) =
      decide (r.ac / 65536 < r.c.n) := pageLt_eval hx hL hn
  have hpt : (Sym.load 1 72 8).eval (C0.envAt k g st.data) = r.c.pgt := by
    rw [seg_load C0_ok.rs hg.toGh W.1, ofNat_toNat]
  have b32 : ∀ {o v : Nat}, WordAt st.data.dmem (r.c.sa + BitVec.ofNat 64 o) 4 v → v < 2 ^ 32 :=
    fun h ↦ (FrameAddress.wordAt_lt h).trans_eq (by norm_num)
  have hlo1 := seg_load (k := k) (A := C0) C0_ok.rs hg.toGh W.2.2.1
  have hhi1 := seg_load (k := k) (A := C0) C0_ok.rs hg.toGh W.2.2.2.1
  have hlo2 := seg_load (k := k) (A := C0) C0_ok.rs hg.toGh W.2.2.2.2.1
  have hhi2 := seg_load (k := k) (A := C0) C0_ok.rs hg.toGh W.2.2.2.2.2.1
  have hown1 := own1_eval hx hlo1 hhi1 (b32 W.2.2.1) (b32 W.2.2.2.1)
  have hbl := bl_eval hx (.load 1 224 4) hlo2 hhi2 (b32 W.2.2.2.2.1) (b32 W.2.2.2.2.2.1)
  have hk0 : ∀ {S : SState} {st1 : MachineState}, Match (C0.envAt k g st.data) S st1.data →
      Kept st.data.dmem st1.data.dmem := fun hm ↦ leaf_kept' hA hm
  have hpo := ownPaged_of_own M.ownPaged M.own
  refine At2.walkE Y.ok hp hA (Y.cut0 hg.toGh rfl) wC0 ⟨trivial, trivial, rfl, trivial, trivial, trivial⟩
    ⟨fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_,
      trivial⟩
  · -- the second range's page past the table: dead, an own cell's page is one of the `n`
    obtain ⟨-, hc, -⟩ := hl
    have h0 : (SBool.cmp .ult .W64 (hiS 58) (.load 1 80 8)).not.eval (C0.envAt k g st.data) =
      true := hc.1
    have h2 : (SBool.cmp .eq .W8 (blS 58 (.load 1 224 4)) (.lit 1)).not.eval
      (C0.envAt k g st.data) = true := hc.2.1
    simp only [SBool.eval] at h0
    rw [show (CmpOp.apply .ult .W64 ((hiS 58).eval (C0.envAt k g st.data))
      ((Sym.load 1 80 8).eval (C0.envAt k g st.data))) = decide (r.ac / 65536 < r.c.n)
      from hpage] at h0
    have hi : ¬ r.ac / 65536 < r.c.n := by simpa using h0
    rw [show blS 58 (.load 1 224 4) = ObsAB.blS 58 (.load 1 224 4) from rfl, hbl] at h2
    have hin2 : inRange r.s.seg.own.2 r.ac = true := by rw [inRange_eq]; exact h2
    exact absurd (ownPaged_page_lt hpo (t := r.ac) (by simp [SegMem.own, hin2]))
      (by simpa only [pageCells] using hi)
  · -- the second own range, the page in range: `P2`
    obtain ⟨hm, hc, hpc⟩ := hl
    have h0 : (SBool.cmp .ult .W64 (hiS 58) (.load 1 80 8)).not.eval (C0.envAt k g st.data) =
      false := hc.1
    have h2 : (SBool.cmp .eq .W8 (blS 58 (.load 1 224 4)) (.lit 1)).not.eval
      (C0.envAt k g st.data) = true := hc.2.1
    have h3 := hc.2.2.1
    dsimp only at h3
    simp only [SBool.eval] at h0
    rw [show (CmpOp.apply .ult .W64 ((hiS 58).eval (C0.envAt k g st.data))
      ((Sym.load 1 80 8).eval (C0.envAt k g st.data))) = decide (r.ac / 65536 < r.c.n)
      from hpage] at h0
    have hi : r.ac / 65536 < r.c.n := by simpa using h0
    rw [show blS 58 (.load 1 224 4) = ObsAB.blS 58 (.load 1 224 4) from rfl, hbl] at h2
    rw [hown1] at h3
    have hin2 : inRange r.s.seg.own.2 r.ac = true := by rw [inRange_eq]; exact h2
    have hin1 : inRange r.s.seg.own.1 r.ac = false := by
      rw [inRange_eq]
      revert h3
      cases (decide (r.s.seg.own.1.1 ≤ r.ac) && decide (r.ac < r.s.seg.own.1.2)) <;> simp
    have hown : r.s.own r.ac = true := by simp [SegMem.own, hin2]
    have hk := hk0 hm
    have hsame := leaf_none hA hm wr_C0.1
    have hg' : r.Gh (gOf σP2 (C0.envAt k g st.data)) := gh_of hg.toGh ⟨rfl, rfl, rfl, rfl⟩
    have h60 : gOf σP2 (C0.envAt k g st.data) 60 =
        r.c.pgt + BitVec.ofNat 64 (8 * (r.ac / 65536)) := ObsAB.slotS_eval hx hpt
    have h70 : gOf σP2 (C0.envAt k g st.data) 70 = r.c.pgt := hpt
    have h58 : gOf σP2 (C0.envAt k g st.data) 58 = BitVec.ofNat 64 r.ac := hg.ac
    have h65 : low .W8 (gOf σP2 (C0.envAt k g st.data) 65) = 0#8 := by
      show low .W8 ((ObsAB.blS 58 (.load 1 224 4)).eval (C0.envAt k g st.data)) = 0#8
      rw [blS_low hx _ hlo2 hhi2 (b32 W.2.2.2.2.1) (b32 W.2.2.2.2.2.1)]
      rw [← inRange_eq, hin2]; rfl
    obtain ⟨rm, rn, rf, rs⟩ := slot_region H hF hi
    refine hP2 (AtP.step (B := P2) (σ := σP2) (p := 2) hA hm hpc ok_C0_P2.1 C0_ok
      P2_ok
      (ObsAB.fresh_3 rfl hg' (by rw [h60]; exact rm.of_kept hk) (by rw [h60]; exact rn)
        (by rw [h60]; exact rf) (by rw [h60]; exact rs))
      (ObsAB.slot_alias rfl rfl (by rw [h58]; exact ObsAB.Lo32.ofNat hac32) h70 h60) hg'
      fun hr hdf h12 hbp h15 ↦ ⟨⟨hg', h58⟩, MulMid.frame P.op M hk (fun p _ ↦ hsame p) hr
        (hdf.trans M.df) h12 hbp h15, hown, hin1, hi, h60, h70, h65⟩)
  · -- outside both own ranges: `over(c)`
    obtain ⟨hm, hc, hpc⟩ := hl
    have h2 : (SBool.cmp .eq .W8 (blS 58 (.load 1 224 4)) (.lit 1)).not.eval
      (C0.envAt k g st.data) = false := hc.1
    have h3 := hc.2.1
    dsimp only at h3
    rw [show blS 58 (.load 1 224 4) = ObsAB.blS 58 (.load 1 224 4) from rfl, hbl] at h2
    rw [hown1] at h3
    have hin2 : inRange r.s.seg.own.2 r.ac = false := by rw [inRange_eq]; exact h2
    have hin1 : inRange r.s.seg.own.1 r.ac = false := by
      rw [inRange_eq]
      revert h3
      cases (decide (r.s.seg.own.1.1 ≤ r.ac) && decide (r.ac < r.s.seg.own.1.2)) <;> simp
    have hown : r.s.own r.ac = false := by simp [SegMem.own, hin1, hin2]
    obtain ⟨hok, -, -, hrsp, hrdi, hrsi⟩ := ok_C0_KO
    have hrsi' : u32Arg st1.data .rsi = r.ac := by
      unfold u32Arg
      rw [show reg st1.data .rsi = _ from hm.regs .rsi _ hrsi]
      show ((g 58).setWidth 32).toNat = _
      rw [hg.ac]; exact ObsAB.Lo32.ofNat hac32
    refine AtP.callOver Y (.refl _) hO P hA C0_ok KO_ok
      hg.toGh M hm hpc hok ⟨rfl, rfl, rfl, rfl⟩ (by decide) hrsp ok_C0_KO_regs.1
      ok_C0_KO_regs.2.1 ok_C0_KO_regs.2.2 hrdi hown hrsi' rfl
      (fun st2 hB ↦ hKO (hB.withQ ⟨hB.p, ?_, hown, ?_⟩))
      fun st2 h ↦ .done _ (.inr (.inr h))
    · show (gC σbl [(.rax, 63)] [] (C0.envAt k g st.data) st2.data) 58 = _
      rw [ObsAB.gC_var (by decide) rfl]; exact hg.ac
    · show low .W8 ((gC σbl [(.rax, 63)] [] (C0.envAt k g st.data) st2.data) 65) = _
      rw [ObsAB.gC_sv (by decide) rfl]
      show low .W8 ((ObsAB.blS 58 (.load 1 224 4)).eval (C0.envAt k g st.data)) = _
      rw [blS_low hx _ hlo2 hhi2 (b32 W.2.2.2.2.1) (b32 W.2.2.2.2.2.1)]
      rw [← inRange_eq, hin2]; rfl
  · -- the first range's page past the table: dead, an own cell's page is one of the `n`
    obtain ⟨-, hc, -⟩ := hl
    have h0 : (SBool.cmp .ult .W64 (hiS 58) (.load 1 80 8)).not.eval (C0.envAt k g st.data) =
      true := hc.1
    have h3 := hc.2.1
    dsimp only at h3
    simp only [SBool.eval] at h0
    rw [show (CmpOp.apply .ult .W64 ((hiS 58).eval (C0.envAt k g st.data))
      ((Sym.load 1 80 8).eval (C0.envAt k g st.data))) = decide (r.ac / 65536 < r.c.n)
      from hpage] at h0
    have hi : ¬ r.ac / 65536 < r.c.n := by simpa using h0
    rw [hown1] at h3
    have hin1 : inRange r.s.seg.own.1 r.ac = true := by
      rw [inRange_eq]
      revert h3
      cases (decide (r.s.seg.own.1.1 ≤ r.ac) && decide (r.ac < r.s.seg.own.1.2)) <;> simp
    exact absurd (ownPaged_page_lt hpo (t := r.ac) (by simp [SegMem.own, hin1]))
      (by simpa only [pageCells] using hi)
  · -- the first own range, the page in range: `P1`
    obtain ⟨hm, hc, hpc⟩ := hl
    have h0 : (SBool.cmp .ult .W64 (hiS 58) (.load 1 80 8)).not.eval (C0.envAt k g st.data) =
      false := hc.1
    have h3 := hc.2.1
    dsimp only at h3
    simp only [SBool.eval] at h0
    rw [show (CmpOp.apply .ult .W64 ((hiS 58).eval (C0.envAt k g st.data))
      ((Sym.load 1 80 8).eval (C0.envAt k g st.data))) = decide (r.ac / 65536 < r.c.n)
      from hpage] at h0
    have hi : r.ac / 65536 < r.c.n := by simpa using h0
    rw [hown1] at h3
    have hin1 : inRange r.s.seg.own.1 r.ac = true := by
      rw [inRange_eq]
      revert h3
      cases (decide (r.s.seg.own.1.1 ≤ r.ac) && decide (r.ac < r.s.seg.own.1.2)) <;> simp
    have hown : r.s.own r.ac = true := by simp [SegMem.own, hin1]
    have hk := hk0 hm
    have hsame := leaf_none hA hm wr_C0.2.1
    have hg' : r.Gh (gOf σP1 (C0.envAt k g st.data)) := gh_of hg.toGh ⟨rfl, rfl, rfl, rfl⟩
    have h60 : gOf σP1 (C0.envAt k g st.data) 60 =
        r.c.pgt + BitVec.ofNat 64 (8 * (r.ac / 65536)) := ObsAB.slotS_eval hx hpt
    have h70 : gOf σP1 (C0.envAt k g st.data) 70 = r.c.pgt := hpt
    have h58 : gOf σP1 (C0.envAt k g st.data) 58 = BitVec.ofNat 64 r.ac := hg.ac
    have h40 : gOf σP1 (C0.envAt k g st.data) 40 = BitVec.ofNat 64 r.s.seg.own.1.1 := hlo1
    have h41 : gOf σP1 (C0.envAt k g st.data) 41 = BitVec.ofNat 64 r.s.seg.own.1.2 := hhi1
    obtain ⟨rm, rn, rf, rs⟩ := slot_region H hF hi
    exact from_P1 Y hp P (AtP.step (B := P1) (σ := σP1) (p := 2) hA hm hpc ok_C0_P1.1 C0_ok P1_ok
      (ObsAB.fresh_3 P1_ok.rs hg' (by rw [h60]; exact rm.of_kept hk) (by rw [h60]; exact rn)
        (by rw [h60]; exact rf) (by rw [h60]; exact rs))
      (ObsAB.slot_alias rfl P1_ok.rs (by rw [h58]; exact ObsAB.Lo32.ofNat hac32) h70 h60) hg'
      fun hr hdf h12 hbp h15 ↦ ⟨⟨hg', h58⟩, MulMid.frame P.op M hk (fun p _ ↦ hsame p) hr
        (hdf.trans M.df) h12 hbp h15, hown, hi, h60, h40, h41⟩)

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsC
