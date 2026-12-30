module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsAB.Cert

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `back` for `MUL`: `written(a)`, first own range

`observe(aa)` from 6275 (`E1`, `a` in the first own range): its page's bound, the page table's
slot (`PA1`), the cell (`CA1`), then `J` (7620) with the machine `observe` leaves and `a`'s
state code in ghost 64 (`QJ`); the bounds panic is dead (`ownPaged_page_lt`).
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

/-- **At `J`** (7620): `a` observed, `a`'s state code in ghost 64's low byte. -/
def QJ [Kraken.Labels] (r : PC) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  r.Gh g ∧ MulMid r.c r.aa r.ab r.ac (r.s.observe r.aa).2 d ∧
    (g 64).toNat % 256 = stateCode (r.s.observe r.aa).1.state

/-- `written(a)`'s end: at `J`, or a stop entry. -/
def TA [Host] (ρ : RunCfg) (k : Nat) (r : PC) (st : MachineState) : Prop :=
  (∃ g, AtP k r J (QJ r) g st) ∨ ρ.Stp st

/-- At `E1` (6275): `a` in the first own range. -/
def QE1 [Kraken.Labels] (r : PC) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  r.Gh g ∧ MulMid r.c r.aa r.ab r.ac r.s d ∧ inRange r.s.seg.own.1 r.aa = true

/-- At `PA1` (6280): `a` own, its page in range, region 2 the page table's slot. -/
def QPA1 [Kraken.Labels] (r : PC) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  r.Gh g ∧ MulMid r.c r.aa r.ab r.ac r.s d ∧ r.s.own r.aa = true ∧ r.aa / 65536 < r.c.n ∧
    g 60 = r.c.pgt + BitVec.ofNat 64 (8 * (r.aa / 65536))

/-- At `CA1` (6283): `a` own, its page in range, region 2 the cell. -/
def QCA1 [Kraken.Labels] (r : PC) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  r.Gh g ∧ MulMid r.c r.aa r.ab r.ac r.s d ∧ r.s.own r.aa = true ∧ r.aa / 65536 < r.c.n ∧
    g 63 = cellAddr r.c.pg r.aa

end

public section

variable [Host] {ρ : RunCfg} {k : Nat} {r : PC} {g : Nat → BitVec 64} {st : MachineState}

omit [Host] in
theorem stateCode_lt (x : CellState) : stateCode x < 256 := by cases x <;> decide

omit [Host] in
theorem no_alias {B : Cut2} {P : Sym × Nat × Int → Prop} (h : B.aliases = []) :
    ∀ q ∈ B.aliases, P q := by
  rw [h]; intro q hq; cases hq

omit [Host] in
/-- A slot's own cell, through `slot`. -/
theorem slot_own_fst {s : SegMem GPow} {c : Nat} (h : s.own c = true) :
    (s.slot c).1 = s.mem.cells c := by rw [slot_own_eq h]

/-- **A leaf at `J`** (7620) from a cut over the frame, the segment and `more`, ghost 64 the
value `v`: `MulMid` at `observe(aa)`'s machine and the code's low byte, given the leaf's RSP,
direction flag and registers. -/
theorem to_J {A : Cut2} {Q : (Nat → BitVec 64) → MachineData → Prop} {more : List (Nat × Nat)}
    (hA : AtP k r A Q g st) (hAk : CutOk A more) (hg : r.Gh g) {S : SState} {st1 : MachineState}
    (hm : Match (A.envAt k g st.data) S st1.data) (hpc : st1.pc = Host.addrOf (k + 7620))
    {v : Sym} (hok : edgeOk2 [(64, v)] A J 2 S A.dirty = true)
    (hQ : rspOf st1.data = r.c.R → st1.data.df = st.data.df →
      reg st1.data .r12 = reg st.data .r12 → reg st1.data .rbp = reg st.data .rbp →
      reg st1.data .r15 = reg st.data .r15 →
      MulMid r.c r.aa r.ab r.ac (r.s.observe r.aa).2 st1.data ∧
        (v.eval (A.envAt k g st.data)).toNat % 256 = stateCode (r.s.observe r.aa).1.state) :
    TA ρ k r st1 := by
  have hg' : r.Gh (gOf [(64, v)] (A.envAt k g st.data)) := gh_of hg ⟨rfl, rfl, rfl, rfl⟩
  refine .inl ⟨_, AtP.step (B := J) (σ := [(64, v)]) (p := 2) hA hm hpc hok hAk J_ok
    (fresh_le (by decide)) (no_alias rfl) hg' fun hr hdf h12 hbp h15 ↦ ?_⟩
  obtain ⟨M, hc⟩ := hQ hr hdf h12 hbp h15
  exact ⟨hg', M, hc⟩

/-- **From `CA1`**: `a`'s cell's state decides; linked, the segment given up on. -/
theorem from_CA1 (Y : r.Run ρ) (hp : Placed code k) (P : r.Pre) (hA : AtP k r CA1 (QCA1 r) g st) :
    Eventually ρ.tr (TA ρ k r) st := by
  obtain ⟨hg, M, hown, hpg, h63⟩ := hA.p
  obtain ⟨σ1, h1, tb1, H, hF⟩ := M.held
  obtain ⟨-, hcell, -⟩ := slot_own H hown hpg
  have hrs : CA1.rs = rsFS ++ cellR := rfl
  have hb2 : (CA1.envAt k g st.data).base 2 = cellAddr r.c.pg r.aa := (base2 hrs).trans h63
  have hst : (Sym.load 2 28 1).eval (CA1.envAt k g st.data) =
      BitVec.ofNat 64 (stateCode (r.s.slot r.aa).1.state) := Get.load_of hb2 hcell.state
  have hz := zext8_eval hst (stateCode_lt _)
  have hobs := observe_own (s := r.s) hown
  rw [← slot_own_fst hown] at hobs
  refine At2.walkE Y.ok hp hA (Y.cut_own (Y.ranges) hg rfl hown hpg h63) wCA1 ⟨trivial, trivial, trivial⟩ ⟨fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, trivial⟩
  · -- linked: given up on
    obtain ⟨hm, hc, hpc⟩ := hl
    have h0 : (SBool.cmp .eq .W8 (Sym.un (.zext .W8) .W32 (.load 2 28 1)) (.lit 1)).eval
        (CA1.envAt k g st.data) = true := hc.1
    rw [Get.st1b_eval hz] at h0
    have hlk : (r.s.slot r.aa).1.state = .linked := of_decide_eq_true h0
    simp only [hlk, ↓reduceIte] at hobs
    refine .done _ (to_J hA CA1_ok hg hm hpc ok_CA1_J0.1 fun hr hdf h12 hbp h15 ↦ ⟨?_, ?_⟩)
    · rw [hobs]
      exact MulMid.abandon P.op M (leaf_kept' hA hm)
        ((flag_same hA hrs hg hm wr_ab.1.1).mono fun _ h ↦ .inr h)
        (flag_byte hrs hg hm wr_ab.1.2) hr (hdf.trans M.df) h12 hbp h15
    · rw [hobs, hlk]
      rw [mod256_low]
      show (low .W8 (BinOp.apply .merge .W8 _ (BitVec.ofNat 64 1))).toNat = 1
      rw [low8_merge]
      rfl
  · -- not linked: kept
    obtain ⟨hm, hc, hpc⟩ := hl
    have h0 : (SBool.cmp .eq .W8 (Sym.un (.zext .W8) .W32 (.load 2 28 1)) (.lit 1)).eval
        (CA1.envAt k g st.data) = false := hc.1
    rw [Get.st1b_eval hz] at h0
    have hlk : ¬ (r.s.slot r.aa).1.state = .linked := of_decide_eq_false h0
    simp only [hlk, ↓reduceIte] at hobs
    refine .done _ (to_J hA CA1_ok hg hm hpc ok_CA1_J1.1 fun hr hdf h12 hbp h15 ↦ ⟨?_, ?_⟩)
    · rw [hobs]
      exact MulMid.frame P.op M (leaf_kept' hA hm) (fun p _ ↦ leaf_none hA hm wr_none.2.2.2.1 p)
        hr (hdf.trans M.df) h12 hbp h15
    · rw [hobs]
      rw [show (stS 2).eval (CA1.envAt k g st.data) = _ from hz,
        toNat_ofNat_lt (by have := stateCode_lt (r.s.slot r.aa).1.state; omega)]
      exact Nat.mod_eq_of_lt (stateCode_lt _)

/-! ## The page and the slot -/

omit [Host] in
theorem pageCells_eq : pageCells = 65536 := by unfold pageCells; rfl

omit [Host] in
theorem cellAddr_eq (pg : Nat → BitVec 64) (c : Nat) :
    cellAddr pg c = pg (c / 65536) + BitVec.ofNat 64 (32 * (c % 65536)) := by
  unfold cellAddr cellBytes; rw [pageCells_eq]

omit [Host] in
theorem ofNat_toNat (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x := by
  apply BitVec.eq_of_toNat_eq; simp

omit [Host] in
theorem nat_lt_of_wordAt8 {d : DataMem} {a : BitVec 64} {v : Nat} (h : WordAt d a 8 v) :
    v < 2 ^ 64 := lt_of_lt_of_eq (wordAt_lt h) (by norm_num)

/-- **From `E1`**: the page's bound; the page table's slot; the bounds panic is dead
(`ownPaged_page_lt`). -/
theorem from_E1 (Y : r.Run ρ) (hp : Placed code k) (P : r.Pre) (hA : AtP k r E1 (QE1 r) g st)
    (hnext : ∀ {g' st'}, AtP k r PA1 (QPA1 r) g' st' → Eventually ρ.tr (TA ρ k r) st') :
    Eventually ρ.tr (TA ρ k r) st := by
  obtain ⟨hg, M, hin1⟩ := hA.p
  obtain ⟨σ1, h1, tb1, H, hF⟩ := M.held
  have W := segWords H
  have hown : r.s.own r.aa = true := by simp [SegMem.own, hin1]
  have hx := lo_aa P hA
  have hn := nat_lt_of_wordAt8 W.2.1
  have hL := seg_load (k := k) (A := E1) E1_ok.rs hg W.2.1
  have hpage := pageLt_eval (env := E1.envAt k g st.data) hx hL hn
  have hpt : (Sym.load 1 72 8).eval (E1.envAt k g st.data) = r.c.pgt := by
    rw [seg_load E1_ok.rs hg W.1, ofNat_toNat]
  refine At2.walkE Y.ok hp hA (Y.cut0 hg rfl) wE1 ⟨trivial, trivial, trivial⟩ ⟨fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, trivial⟩
  · -- the page past the table: dead, an own cell's page is one of the `n`
    obtain ⟨-, hc, -⟩ := hl
    have h0 : (SBool.not (SBool.cmp .ult .W64 (hiS 12) (.load 1 80 8))).eval
        (E1.envAt k g st.data) = true := hc.1
    simp only [SBool.eval] at h0
    rw [show (CmpOp.apply .ult .W64 ((hiS 12).eval (E1.envAt k g st.data))
      ((Sym.load 1 80 8).eval (E1.envAt k g st.data))) = decide (r.aa / 65536 < r.c.n)
      from hpage] at h0
    have hi : ¬ r.aa / 65536 < r.c.n := by simpa using h0
    exact absurd (ownPaged_page_lt (ownPaged_of_own M.ownPaged M.own) hown)
      (by simpa only [pageCells] using hi)
  · obtain ⟨hm, hc, hpc⟩ := hl
    have h0 : (SBool.not (SBool.cmp .ult .W64 (hiS 12) (.load 1 80 8))).eval
        (E1.envAt k g st.data) = false := hc.1
    simp only [SBool.eval] at h0
    rw [show (CmpOp.apply .ult .W64 ((hiS 12).eval (E1.envAt k g st.data))
      ((Sym.load 1 80 8).eval (E1.envAt k g st.data))) = decide (r.aa / 65536 < r.c.n)
      from hpage] at h0
    have hi : r.aa / 65536 < r.c.n := by simpa using h0
    have hk := leaf_kept' hA hm
    have hsame := leaf_none hA hm wr_none.2.1
    have hg' : r.Gh (gOf (σslot 12) (E1.envAt k g st.data)) := gh_of hg ⟨rfl, rfl, rfl, rfl⟩
    have h60 : gOf (σslot 12) (E1.envAt k g st.data) 60 =
        r.c.pgt + BitVec.ofNat 64 (8 * (r.aa / 65536)) := slotS_eval hx hpt
    have h70 : gOf (σslot 12) (E1.envAt k g st.data) 70 = r.c.pgt := hpt
    obtain ⟨rm, rn, rf, rs⟩ := slot_region H hF hi
    refine hnext (AtP.step (B := PA1) (σ := σslot 12) (p := 2) hA hm hpc ok_E1_PA1.1 E1_ok PA1_ok
      (fresh_3 PA1_ok.rs hg' (by rw [h60]; exact rm.of_kept hk) (by rw [h60]; exact rn)
        (by rw [h60]; exact rf) (by rw [h60]; exact rs)) ?_ hg'
      fun hr hdf h12 hbp h15 ↦ ⟨hg', MulMid.frame P.op M hk (fun p _ ↦ hsame p) hr (hdf.trans M.df)
        h12 hbp h15, hown, hi, h60⟩)
    intro q hq
    simp only [PA1, mk, List.mem_singleton] at hq
    subst hq
    show (slotS (.var 70) 12).eval _ = _ + BitVec.ofInt 64 0
    rw [base2 PA1_ok.rs, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, h60]
    exact slotS_eval (by show Lo32 (gOf (σslot 12) (E1.envAt k g st.data) 12) _
                         rw [gOf_var rfl]; exact hx) h70

/-- **An own cell's address** `ptr + 32 (c % 2^16)` (`cellA`), the page's pointer at region 2. -/
theorem cellA_eval {A : Cut2} {d : MachineData} {v c : Nat} {ptr : BitVec 64}
    (hp : (Sym.load 2 0 8).eval (A.envAt k g d) = ptr)
    (hv : (A.envAt k g d).vars v = BitVec.ofNat 64 c) (hc : c < 2 ^ 64) :
    (cellA v).eval (A.envAt k g d) = ptr + BitVec.ofNat 64 (32 * (c % 65536)) := by
  show BinOp.apply .add .W64 ((Sym.load 2 0 8).eval _) ((offS v).eval _) = _
  rw [hp, offS_eval hv hc]
  simp only [BinOp.apply, low_W64, ext_W64]

/-- **From `PA1`**: the page's pointer, the cell. -/
theorem from_PA1 (Y : r.Run ρ) (hp : Placed code k) (P : r.Pre) (hA : AtP k r PA1 (QPA1 r) g st)
    (hnext : ∀ {g' st'}, AtP k r CA1 (QCA1 r) g' st' → Eventually ρ.tr (TA ρ k r) st') :
    Eventually ρ.tr (TA ρ k r) st := by
  obtain ⟨hg, M, hown, hi, h60⟩ := hA.p
  obtain ⟨σ1, h1, tb1, H, hF⟩ := M.held
  obtain ⟨hslot, -, -⟩ := slot_own H hown hi
  have hptr : (Sym.load 2 0 8).eval (PA1.envAt k g st.data) = r.c.pg (r.aa / 65536) := by
    have hw : WordAt st.data.dmem (g 60 + BitVec.ofNat 64 0) 8 (r.c.pg (r.aa / 65536)).toNat := by
      rw [h60, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, ← pageCells_eq]
      exact hslot
    rw [Get.load_of (base2 PA1_ok.rs) hw, ofNat_toNat]
  have haa : r.aa < 2 ^ 64 := by
    have := P.pre.aaLt; unfold ProverAsm.Model.Execute.maxCells at this; omega
  have hcell : (cellA 56).eval (PA1.envAt k g st.data) = cellAddr r.c.pg r.aa :=
    (cellA_eval hptr hg.aa haa).trans (cellAddr_eq _ _).symm
  refine At2.walkE Y.ok hp hA (Y.cut_slot hg rfl hi h60) wPA1 ⟨trivial, trivial⟩ ⟨fun st1 hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  have hk := leaf_kept' hA hm
  have hsame := leaf_none hA hm wr_none.2.2.1
  have hg' : r.Gh (gOf (σcell 56) (PA1.envAt k g st.data)) := gh_of hg ⟨rfl, rfl, rfl, rfl⟩
  have h63 : gOf (σcell 56) (PA1.envAt k g st.data) 63 = cellAddr r.c.pg r.aa := hcell
  have h71 : gOf (σcell 56) (PA1.envAt k g st.data) 71 = r.c.pg (r.aa / 65536) := hptr
  have h56 : gOf (σcell 56) (PA1.envAt k g st.data) 56 = BitVec.ofNat 64 r.aa := hg'.aa
  obtain ⟨rm, rn, rf, rs⟩ := cell_region H hF hi
  refine hnext (AtP.step (B := CA1) (σ := σcell 56) (p := 2) hA hm hpc ok_PA1_CA1.1 PA1_ok CA1_ok
    (fresh_3 CA1_ok.rs hg' (by rw [h63]; exact rm.of_kept hk) (by rw [h63]; exact rn)
      (by rw [h63]; exact rf) (by rw [h63]; exact rs)) ?_ hg'
    fun hr hdf h12 hbp h15 ↦ ⟨hg', MulMid.frame P.op M hk (fun p _ ↦ hsame p) hr (hdf.trans M.df)
      h12 hbp h15, hown, hi, h63⟩)
  intro q hq
  simp only [CA1, mk, cellAl, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;> dsimp only <;>
    rw [base2 CA1_ok.rs, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, h63,
      cellAddr_eq]
  · rw [eval_mkAdd64, offS_eval (env := CA1.envAt k (gOf (σcell 56) (PA1.envAt k g st.data)) st1.data) (by rw [envAt_vars]; exact h56) haa]
    exact congrArg (· + _) h71
  · rw [eval_mkAdd64, eval_mkBin, offS_eval (env := CA1.envAt k (gOf (σcell 56) (PA1.envAt k g st.data)) st1.data) (by rw [envAt_vars]; exact h56) haa]
    show _ + BinOp.apply .mul .W64 _ (BitVec.ofNat 64 1) = _
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.mul_one]
    exact congrArg (· + _) h71

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsAB
